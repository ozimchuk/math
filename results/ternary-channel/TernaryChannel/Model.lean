import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-!
# Exact simulation of a three-input channel

A finite seed chooses a table independently of the input symbol. All three
conditional output laws must be reproduced, even on zero-probability inputs.
Costs are in nats until the final conversion to bits.
-/

namespace TernaryChannel
open Real Finset
open scoped Classical
noncomputable section

variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]

structure Prob (P : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ P x
  total : ∑ x, P x = 1

def entropy (P : X → ℝ) := -∑ x, P x * log (P x)

def law (P : X → ℝ) (f : X → Y) (y : Y) := ∑ x, if f x = y then P x else 0

lemma Prob.law {P : X → ℝ} (hp : Prob P) (f : X → Y) : Prob (law P f) := by
  constructor
  · intro y; exact sum_nonneg fun _ _ => by split <;> [exact hp.nn _; exact le_rfl]
  · unfold TernaryChannel.law
    rw [sum_comm]; simpa using hp.total

lemma avg_law (P : X → ℝ) (f : X → Y) (g : Y → ℝ) :
    ∑ y, law P f y * g y = ∑ x, P x * g (f x) := by
  unfold law
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

abbrev I := Fin 3
abbrev Prior := I → ℝ

/-- A distribution of deterministic tables, one output per input row. -/
def Matches (k : I → Y → ℝ) (w : T → ℝ) (f : T → I → Y) :=
  Prob w ∧ ∀ i y, (∑ t, if f t i = y then w t else 0) = k i y

def cost (p : Prior) (w : T → ℝ) (f : T → I → Y) :=
  ∑ t, w t * entropy (law p (f t))

/-- Every value here is the actual cost of a finite mixture of tables. -/
def achievable (p : Prior) (k : I → Y → ℝ) : Set ℝ :=
  {b | ∃ (T : Type) (_ : Fintype T) (w : T → ℝ) (f : T → I → Y),
    Matches k w f ∧ cost p w f = b}

def minimumCost (p : Prior) (k : I → Y → ℝ) := sInf (achievable p k)

def joint (p : Prior) (k : I → Y → ℝ) (a : I × Y) := p a.1 * k a.1 a.2
def marginal (p : Prior) (k : I → Y → ℝ) (y : Y) := ∑ i, p i * k i y
def mutualInfo (p : Prior) (k : I → Y → ℝ) :=
  entropy p + entropy (marginal p k) - entropy (joint p k)

/-- The independent product of the three rows always realizes the channel. -/
lemma filler {k : I → Y → ℝ} (hk : ∀ i, Prob (k i)) :
    ∃ (T : Type) (_ : Fintype T) (w : T → ℝ) (f : T → I → Y), Matches k w f := by
  let w (u : Y × Y × Y) := k 0 u.1 * (k 1 u.2.1 * k 2 u.2.2)
  let f (u : Y × Y × Y) : I → Y := ![u.1, u.2.1, u.2.2]
  refine ⟨_, inferInstance, w, f, ⟨?_, ?_⟩, ?_⟩
  · exact fun u => mul_nonneg ((hk 0).nn _) (mul_nonneg ((hk 1).nn _) ((hk 2).nn _))
  · simp only [w, Fintype.sum_prod_type, ←mul_sum, (hk 2).total, (hk 1).total,
      (hk 0).total, mul_one]
  · intro i y
    rw [Fintype.sum_prod_type]
    fin_cases i
    · change (∑ x, ∑ t : Y × Y, if x = y then k 0 x * (k 1 t.1 * k 2 t.2) else 0) = k 0 y
      have e (x : Y) : (∑ t : Y × Y, if x = y then k 0 x * (k 1 t.1 * k 2 t.2) else 0) =
          if x = y then k 0 x else 0 := by
        by_cases eq : x = y <;> simp [eq, Fintype.sum_prod_type, ←mul_sum,
          (hk 2).total, (hk 1).total]
      simp_rw [e]
      simp
    · change (∑ x, ∑ t : Y × Y, if t.1 = y then k 0 x * (k 1 t.1 * k 2 t.2) else 0) = k 1 y
      have e (x a : Y) : (∑ b, if a = y then k 0 x * (k 1 a * k 2 b) else 0) =
          if a = y then k 0 x * k 1 a else 0 := by
        by_cases eq : a = y <;> simp [eq, ←mul_sum, (hk 2).total]
      simp [Fintype.sum_prod_type, e, ←sum_mul, (hk 0).total]
    · change (∑ x, ∑ t : Y × Y, if t.2 = y then k 0 x * (k 1 t.1 * k 2 t.2) else 0) = k 2 y
      simp [Fintype.sum_prod_type, ←mul_sum, ←sum_mul, (hk 0).total, (hk 1).total]

/-- Averaging a valid table inequality gives a certificate for any simulator. -/
lemma score_lower {p : Prior} {k : I → Y → ℝ} {b : ℝ}
    (hb : b ∈ achievable p k) (g : I → Y → ℝ)
    (test : ∀ f : I → Y, ∑ i, g i (f i) ≤ entropy (law p f)) :
    (∑ i, ∑ y, k i y * g i y) ≤ b := by
  obtain ⟨S, inst, w, f, hw, rfl⟩ := hb
  have e (i : I) : ∑ y, k i y * g i y = ∑ t, w t * g i (f t i) := by
    have h : k i = law w (fun t => f t i) := funext (fun y => (hw.2 i y).symm)
    rw [h, avg_law]
  simp_rw [e]
  rw [sum_comm]
  exact sum_le_sum fun t _ => by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (test (f t)) (hw.1.nn t)

/-- Restore a conditional law on a null event by using the supplied filler. -/
lemma disintegrate {q v : X → ℝ} {z : ℝ} (nn : ∀ x, 0 ≤ q x)
    (total : ∑ x, q x = z) (hv : Prob v) :
    ∃ u, Prob u ∧ ∀ x, z*u x = q x := by
  have h : 0 ≤ z := (sum_nonneg fun i _ => nn i).trans_eq total
  rcases h.eq_or_lt with e|p
  · refine ⟨v,hv,fun x => ?_⟩
    rw [←e,zero_mul]
    exact le_antisymm (nn _) ((single_le_sum (f:=q) (fun i _ => nn i) (mem_univ x)).trans_eq
      (total.trans e.symm))
  refine ⟨fun x => q x/z,⟨fun x => div_nonneg (nn x) h,?_⟩,fun x => mul_div_cancel₀ _ p.ne'⟩
  rw [←sum_div,total,div_self p.ne']

end
end TernaryChannel
