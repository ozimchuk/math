import TernaryChannel.Columns

/-!
# Lower bound

For each column we choose three nonnegative penalties whose sum is the
same scalar. Every table, including a constant table, pays that scalar in
entropy plus penalties. Averaging over the seed gives the lower bound.
-/

namespace TernaryChannel
open Real Finset
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y] {P : Prior} {k : I → Y → ℝ} {M b : ℝ}

lemma losses (h : Prob P) (lo : best P ≤ M) (hi : M ≤ entropy P) (a b c : ℝ) :
    ∃ d : Fin 3 → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ cut P i) ∧ d 0+d 1+d 2=M ∧
      a*d 0+b*d 1+c*d 2=low a b c*M + max 0 (mid a b c-a)*(M-cut P 0) +
        max 0 (mid a b c-b)*(M-cut P 1) + max 0 (mid a b c-c)*(M-cut P 2) := by
  have nn (i : Fin 3) := (cuts h i).1
  have pos (i : Fin 3) := sub_nonneg.mpr ((cut_le P i).trans lo)
  obtain ⟨ab,ac,bc⟩ := triangles h
  have m01 : M-cut P 0 ≤ cut P 1 := by linarith
  have m02 : M ≤ cut P 2 + cut P 0 := by linarith
  have m10 : M-cut P 1 ≤ cut P 0 := by linarith
  have m12 : M ≤ cut P 2 + cut P 1 := by linarith
  have m20 : M-cut P 2 ≤ cut P 0 := by linarith
  have m21 : M-cut P 2 ≤ cut P 1 := by linarith
  rcases order_three a b c with ⟨x,y,e,t⟩|⟨x,y,e,t⟩|⟨x,y,e,t⟩|⟨x,y,e,t⟩|
    ⟨x,y,e,t⟩|⟨x,y,e,t⟩
  · refine ⟨![cut P 0,M-cut P 0,0],?_,?_,?_⟩ <;>
      simp [Fin.forall_fin_succ,e,t,max_eq_right (sub_nonneg.mpr x),
        max_eq_left (sub_nonpos.mpr y),nn,pos,m01]
    ring
  · refine ⟨![cut P 0,0,M-cut P 0],?_,?_,?_⟩ <;>
      simp [Fin.forall_fin_succ,e,t,max_eq_right (sub_nonneg.mpr x),
        max_eq_left (sub_nonpos.mpr y),nn,pos,m02]
    ring
  · refine ⟨![M-cut P 1,cut P 1,0],?_,?_,?_⟩ <;>
      simp [Fin.forall_fin_succ,e,t,max_eq_right (sub_nonneg.mpr x),
        max_eq_left (sub_nonpos.mpr y),nn,pos,m10]
    ring
  · refine ⟨![0,cut P 1,M-cut P 1],?_,?_,?_⟩ <;>
      simp [Fin.forall_fin_succ,e,t,max_eq_right (sub_nonneg.mpr x),
        max_eq_left (sub_nonpos.mpr y),nn,pos,m12]
    ring
  · refine ⟨![M-cut P 2,0,cut P 2],?_,?_,?_⟩ <;>
      simp [Fin.forall_fin_succ,e,t,max_eq_right (sub_nonneg.mpr x),
        max_eq_left (sub_nonpos.mpr y),nn,pos,m20]
    ring
  · refine ⟨![0,M-cut P 2,cut P 2],?_,?_,?_⟩ <;>
      simp [Fin.forall_fin_succ,e,t,max_eq_right (sub_nonneg.mpr x),
        max_eq_left (sub_nonpos.mpr y),nn,pos,m21]
    ring

lemma score_valid (h : Prob P) (hi : M ≤ entropy P) (d : Y → Fin 3 → ℝ)
    (bound : ∀ y i, 0 ≤ d y i ∧ d y i ≤ cut P i)
    (total : ∀ y, d y 0+d y 1+d y 2=M) (f : Fin 3 → Y) :
    ∑ i, (M/3-d (f i) i) ≤ entropy (law P f) := by
  rw [Fin.sum_univ_three]
  by_cases u : f 0 = f 1
  · by_cases v : f 1 = f 2
    · rw [constant_case h f u v,u,v]
      linarith [total (f 2)]
    rw [split_two h f u v,u]
    linarith [total (f 1),(bound (f 1) 2).2,(bound (f 2) 2).1]
  by_cases v : f 1 = f 2
  · rw [split_zero h f v (fun w => u (w.trans v.symm)),v]
    linarith [total (f 2),(bound (f 2) 0).2,(bound (f 0) 0).1]
  by_cases w : f 0 = f 2
  · rw [split_one h f w v,w]
    linarith [total (f 2),(bound (f 2) 1).2,(bound (f 1) 1).1]
  rw [distinct_case P f u v w]
  linarith [(bound (f 0) 0).1,(bound (f 1) 1).1,(bound (f 2) 2).1]

lemma price_attained (h : Prob P) (hk : ∀ i, Prob (k i)) (lo : best P ≤ M)
    (hi : M ≤ entropy P) (hb : b ∈ achievable P k) : branch P k M ≤ b := by
  choose d bound total eq using fun y => losses h lo hi (k 0 y) (k 1 y) (k 2 y)
  have g := score_lower hb (fun i y => M/3-d y i) (score_valid h hi d bound total)
  have t := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun y _ => eq y)
  unfold branch firstMass mass
  simp only [sum_add_distrib,←sum_mul] at t
  simp only [mul_sub,sum_sub_distrib,←sum_mul,fun i => (hk i).total,one_mul,
    Fin.sum_univ_three] at g
  linarith only [g,t]

theorem lower (h : Prob P) (hk : ∀ i, Prob (k i)) (hb : b ∈ achievable P k) :
    value P k ≤ b := by
  unfold value
  rcases le_total 0 (middleMass k-1) with a|a
  · rw [max_eq_right a,←branch_diff]
    exact price_attained h hk le_rfl (best_le h) hb
  rw [max_eq_left a,mul_zero,add_zero]
  exact price_attained h hk (best_le h) le_rfl hb

end
end TernaryChannel
