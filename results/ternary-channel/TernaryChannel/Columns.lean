import TernaryChannel.Tables

/-!
# Median layers in each output column

The three shortfalls measure how much mass can be reserved for the pair
omitting a given row. Their sum is the sum of medians minus the common mass.
-/

namespace TernaryChannel
open Real Finset
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y] {P : Prior} {k : I → Y → ℝ} {M : ℝ}

def low (a b c : ℝ) := min a (min b c)
def mid (a b c : ℝ) := a + b + c - low a b c - max a (max b c)

def firstMass (k : Fin 3 → Y → ℝ) := ∑ y, low (k 0 y) (k 1 y) (k 2 y)
def middleMass (k : Fin 3 → Y → ℝ) := ∑ y, mid (k 0 y) (k 1 y) (k 2 y)

lemma order_three (a b c : ℝ) :
    (a ≤ b ∧ b ≤ c ∧ low a b c = a ∧ mid a b c = b) ∨
    (a ≤ c ∧ c ≤ b ∧ low a b c = a ∧ mid a b c = c) ∨
    (b ≤ a ∧ a ≤ c ∧ low a b c = b ∧ mid a b c = a) ∨
    (b ≤ c ∧ c ≤ a ∧ low a b c = b ∧ mid a b c = c) ∨
    (c ≤ a ∧ a ≤ b ∧ low a b c = c ∧ mid a b c = a) ∨
    (c ≤ b ∧ b ≤ a ∧ low a b c = c ∧ mid a b c = b) := by
  unfold mid low
  simp only [min_def,max_def]
  split_ifs <;> grind

def mass (k : Fin 3 → Y → ℝ) (i : Fin 3) :=
  ∑ y, max 0 (mid (k 0 y) (k 1 y) (k 2 y) - k i y)

def branch (P : Fin 3 → ℝ) (k : Fin 3 → Y → ℝ) (M : ℝ) :=
  M - (firstMass k*M + mass k 0*(M-cut P 0) + mass k 1*(M-cut P 1) + mass k 2*(M-cut P 2))

def value (P : Fin 3 → ℝ) (k : Fin 3 → Y → ℝ) :=
  branch P k (entropy P) + (entropy P-best P)*max 0 (middleMass k-1)

lemma mass_nn (k : Fin 3 → Y → ℝ) (i : Fin 3) : 0 ≤ mass k i :=
  sum_nonneg fun _ _ => le_max_left _ _

lemma columns (a b c : ℝ) :
    max 0 (mid a b c-a) + max 0 (mid a b c-b) + max 0 (mid a b c-c) =
      mid a b c-low a b c ∧
    max 0 (mid a b c-b) + max 0 (mid a b c-c) ≤ a-low a b c ∧
    max 0 (mid a b c-a) + max 0 (mid a b c-c) ≤ b-low a b c ∧
    max 0 (mid a b c-a) + max 0 (mid a b c-b) ≤ c-low a b c ∧
    2*mid a b c + low a b c ≤ a+b+c := by
  rcases order_three a b c with ⟨x,y,e,t⟩|⟨x,y,e,t⟩|⟨x,y,e,t⟩|⟨x,y,e,t⟩|
    ⟨x,y,e,t⟩|⟨x,y,e,t⟩ <;>
      simp [e,t,max_eq_right (sub_nonneg.mpr x),max_eq_left (sub_nonpos.mpr y)] <;>
      constructor <;> linarith

lemma mass_total (k : Fin 3 → Y → ℝ) :
    mass k 0+mass k 1+mass k 2=middleMass k-firstMass k := by
  unfold mass firstMass middleMass
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (columns _ _ _).1

lemma mass_pairs (hk : ∀ i, Prob (k i)) :
    mass k 1+mass k 2 ≤ 1-firstMass k ∧ mass k 0+mass k 2 ≤ 1-firstMass k ∧
    mass k 0+mass k 1 ≤ 1-firstMass k := by
  have t (y : Y) := (columns (k 0 y) (k 1 y) (k 2 y)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [mass,firstMass,sum_add_distrib,sum_sub_distrib,(hk 0).total] using
      sum_le_sum (s:=univ) fun y _ => (t y).1
  · simpa only [mass,firstMass,sum_add_distrib,sum_sub_distrib,(hk 1).total] using
      sum_le_sum (s:=univ) fun y _ => (t y).2.1
  · simpa only [mass,firstMass,sum_add_distrib,sum_sub_distrib,(hk 2).total] using
      sum_le_sum (s:=univ) fun y _ => (t y).2.2.1

lemma median_bound (hk : ∀ i, Prob (k i)) :
    2*middleMass k+firstMass k ≤ 3 ∧ middleMass k ≤ 3/2 := by
  have e := sum_le_sum (s:=univ) fun y _ =>
    (columns (k 0 y) (k 1 y) (k 2 y)).2.2.2.2
  simp only [sum_add_distrib,←mul_sum,fun i => (hk i).total] at e
  have t : 0 ≤ firstMass k :=
    sum_nonneg fun y _ => le_min ((hk 0).nn y) (le_min ((hk 1).nn y) ((hk 2).nn y))
  unfold middleMass firstMass at *
  constructor <;> linarith

lemma branch_diff (P : Fin 3 → ℝ) (k : Fin 3 → Y → ℝ) (M : ℝ) :
    branch P k M = branch P k (entropy P) + (entropy P-M)*(middleMass k-1) := by
  unfold branch
  linarith only [congrArg (fun x => x*(entropy P-M)) (mass_total k)]

lemma best_cases (P : Fin 3 → ℝ) :
    best P=cut P 0 ∨ best P=cut P 1 ∨ best P=cut P 2 := by
  unfold best
  rcases max_choice (cut P 0) (max (cut P 1) (cut P 2)) with a|a
  · exact Or.inl a
  rw [a]
  exact Or.inr (max_choice _ _)

end
end TernaryChannel
