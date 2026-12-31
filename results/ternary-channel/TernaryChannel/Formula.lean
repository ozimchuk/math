import TernaryChannel.Lower
import TernaryChannel.Construction

/-!
# The exact optimum and the gap over functional information

The formula gives an attained minimum even if some input probabilities
are zero. Functional information uses the two nontrivial width steps
in each column, without choosing any tie-breaking convention.
-/

namespace TernaryChannel
open Real Finset
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y] {P : Prior} {k : I → Y → ℝ}

/-- There is a matching finite table law of this cost and no cheaper one. -/
theorem least (h : Prob P) (hk : ∀ i, Prob (k i)) :
    IsLeast (achievable P k) (value P k) := by
  obtain ⟨b, hb, ub⟩ := achieve h hk
  have eq := le_antisymm (lower h hk hb) ub
  exact ⟨eq.symm ▸ hb, fun _ hu => lower h hk hu⟩

theorem exact_cost (h : Prob P) (hk : ∀ i, Prob (k i)) :
    minimumCost P k = value P k :=
  (least h hk).csInf_eq

def functionalInfo (P : Fin 3 → ℝ) (k : Fin 3 → Y → ℝ) :=
  ∑ y, ∑ i, (max 0 (k i y-mid (k 0 y) (k 1 y) (k 2 y))*η (P i) +
    max 0 (mid (k 0 y) (k 1 y) (k 2 y)-k i y)*η (1-P i))

lemma top_mass (hk : ∀ i, Prob (k i)) (i : Fin 3) :
    (∑ y, max 0 (k i y-mid (k 0 y) (k 1 y) (k 2 y))) =
      1-middleMass k + mass k i := by
  have top (a b : ℝ) : max 0 (a-b) = a-b+max 0 (b-a) := by
    rcases le_total a b with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
      ring
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),add_zero]
  unfold middleMass mass
  exact (sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun y _ => top (k i y) (mid (k 0 y) (k 1 y) (k 2 y)))).trans
      (by rw [sum_add_distrib,sum_sub_distrib,(hk i).total])

lemma at_entropy (P : Fin 3 → ℝ) (hk : ∀ i, Prob (k i)) :
    functionalInfo P k = branch P k (entropy P) := by
  unfold functionalInfo branch
  rw [sum_comm]
  simp only [sum_add_distrib,←sum_mul,top_mass hk,Fin.sum_univ_three]
  have e := congrArg (fun x => x*entropy P) (mass_total k)
  unfold cut mass at *
  rw [pieces] at e ⊢
  linarith only [e]

theorem exact_gap (h : Prob P) (hk : ∀ i, Prob (k i)) :
    minimumCost P k - functionalInfo P k =
      (entropy P-best P) * max 0 (middleMass k-1) := by
  rw [exact_cost h hk, value, at_entropy P hk]
  ring

lemma strict_split {x y : ℝ} (xp : 0 < x) (yp : 0 < y) : η (x+y) < η x+η y := by
  have a := mul_lt_mul_of_pos_left (log_lt_log xp (lt_add_of_pos_right _ yp)) xp
  have b := mul_lt_mul_of_pos_left (log_lt_log yp (lt_add_of_pos_left _ xp)) yp
  unfold η
  linarith

lemma strict_best (h : Prob P) (hp : ∀ i, 0 < P i) : best P < entropy P := by
  rw [pieces]
  unfold best cut
  rw [show 1-P 0=P 1+P 2 by linarith [components h],
    show 1-P 1=P 0+P 2 by linarith [components h],
    show 1-P 2=P 0+P 1 by linarith [components h]]
  refine max_lt ?_ (max_lt ?_ ?_)
  · linarith only [strict_split (hp 1) (hp 2)]
  · linarith only [strict_split (hp 0) (hp 2)]
  · linarith only [strict_split (hp 0) (hp 1)]

lemma perfect_iff (h : Prob P) (hp : ∀ i, 0 < P i) (hk : ∀ i, Prob (k i)) :
    minimumCost P k = functionalInfo P k ↔ middleMass k ≤ 1 := by
  rw [←sub_eq_zero,exact_gap h hk,mul_eq_zero,
    or_iff_right (sub_pos.mpr (strict_best h hp)).ne']
  exact ⟨fun e => by linarith [le_max_right 0 (middleMass k-1)],
    fun e => max_eq_left (sub_nonpos.mpr e)⟩

end
end TernaryChannel
