import TernaryChannel.Model

/-!
# Table costs

A deterministic table either has one common label, isolates one row, or is
injective. Two distinct binary indicators together determine the input.
-/

namespace TernaryChannel
open Real Finset
open scoped Classical
noncomputable section

variable {X Y Y' : Type} [Fintype X] [Fintype Y] [Fintype Y']

lemma expand_entropy {P : X → ℝ} (f : X → Y) :
    entropy (law P f) = -∑ x, P x * log (law P f (f x)) := by
  unfold entropy
  rw [avg_law P f (fun y => log (law P f y))]

lemma Prob.le_one {P : X → ℝ} (h : Prob P) (x : X) : P x ≤ 1 :=
  (single_le_sum (f:=P) (fun y _ => h.nn y) (mem_univ _)).trans_eq h.total

lemma Prob.ent_nn {P : X → ℝ} (h : Prob P) : 0 ≤ entropy P :=
  neg_nonneg.mpr (sum_nonpos fun x _ => mul_log_nonpos (h.nn x) (h.le_one x))

lemma project {P : X → ℝ} (h : Prob P) (f : X → Y) (g : Y → Y') :
    entropy (law P (fun x => g (f x))) ≤ entropy (law P f) := by
  rw [expand_entropy,expand_entropy,neg_le_neg_iff]
  apply sum_le_sum
  intro x _
  rcases (h.nn x).eq_or_lt with e|e
  · simp [←e]
  have p : 0 < law P f (f x) := by
    unfold law
    exact (show 0 < (if f x = f x then P x else 0) from by simpa).trans_le
      (single_le_sum (f:=fun z => if f z=f x then P z else 0)
        (fun i _ => by split <;> [exact h.nn _;exact le_rfl]) (mem_univ x))
  refine mul_le_mul_of_nonneg_left (log_le_log p (sum_le_sum fun z _ => ?_)) e.le
  by_cases a : f z = f x
  · simp [a]
  simp only [a,ite_false]
  split <;> [exact h.nn _; exact le_rfl]

lemma law_identity (Q : Y → ℝ) : law Q id = Q := by
  funext y
  simp [law]

variable {P : Fin 3 → ℝ}

def η (z : ℝ) := -(z*log z)
def cut (P : Fin 3 → ℝ) (i : Fin 3) := η (P i) + η (1-P i)
def best (P : Fin 3 → ℝ) := max (cut P 0) (max (cut P 1) (cut P 2))

lemma components (h : Prob P) : P 0+P 1+P 2=1 := by
  simpa [Fin.sum_univ_three] using h.total

lemma pieces (P : Fin 3 → ℝ) : entropy P = η (P 0)+η (P 1)+η (P 2) := by
  simp only [entropy,Fin.sum_univ_three,η]; ring

lemma constant_case (h : Prob P) (f : Fin 3 → Y) (u : f 0 = f 1) (v : f 1 = f 2) :
    entropy (law P f) = 0 := by
  rw [expand_entropy]
  simp [Fin.sum_univ_three,law,u,v,components h]

lemma distinct_case (P : Fin 3 → ℝ) (f : Fin 3 → Y) (u : f 0 ≠ f 1)
    (v : f 1 ≠ f 2) (w : f 0 ≠ f 2) : entropy (law P f) = entropy P := by
  rw [expand_entropy]
  simp [entropy,Fin.sum_univ_three,law,u,v,w,Ne.symm u,Ne.symm v,Ne.symm w]

lemma split_zero (h : Prob P) (f : Fin 3 → Y) (u : f 1 = f 2) (v : f 0 ≠ f 2) :
    entropy (law P f) = cut P 0 := by
  rw [expand_entropy]
  simp [Fin.sum_univ_three,law,u,v,Ne.symm v,cut,η,
    show 1-P 0=P 1+P 2 by linarith [components h]]
  ring

lemma split_one (h : Prob P) (f : Fin 3 → Y) (u : f 0 = f 2) (v : f 1 ≠ f 2) :
    entropy (law P f) = cut P 1 := by
  rw [expand_entropy]
  simp [Fin.sum_univ_three,law,u,v,Ne.symm v,cut,η,
    show 1-P 1=P 0+P 2 by linarith [components h]]
  ring

lemma split_two (h : Prob P) (f : Fin 3 → Y) (u : f 0 = f 1) (v : f 1 ≠ f 2) :
    entropy (law P f) = cut P 2 := by
  rw [expand_entropy]
  simp [Fin.sum_univ_three,law,u,v,Ne.symm v,cut,η,
    show 1-P 2=P 0+P 1 by linarith [components h]]
  ring

lemma table_le (h : Prob P) (f : Fin 3 → Y) : entropy (law P f) ≤ entropy P := by
  simpa only [id_eq,law_identity] using project h id f

lemma cuts (h : Prob P) (i : Fin 3) : 0 ≤ cut P i ∧ cut P i ≤ entropy P := by
  have r (f : Fin 3 → Bool) : 0 ≤ entropy (law P f) ∧ entropy (law P f) ≤ entropy P :=
    ⟨(h.law f).ent_nn,table_le h f⟩
  fin_cases i
  · exact (split_zero h ![true,false,false] rfl (by decide)) ▸ r ![true,false,false]
  · exact (split_one h ![false,true,false] rfl (by decide)) ▸ r ![false,true,false]
  · exact (split_two h ![false,false,true] rfl (by decide)) ▸ r ![false,false,true]

lemma cut_le (P : Fin 3 → ℝ) (i : Fin 3) : cut P i ≤ best P := by
  fin_cases i <;> simp [best]

lemma best_le (h : Prob P) : best P ≤ entropy P :=
  max_le (cuts h 0).2 (max_le (cuts h 1).2 (cuts h 2).2)

lemma zero_le (h : Prob P) (f : Fin 3 → Y) (u : f 1 = f 2) :
    entropy (law P f) ≤ cut P 0 := by
  by_cases v : f 0 = f 2
  · rw [constant_case h f (v.trans u.symm) u]
    exact (cuts h 0).1
  exact (split_zero h f u v).le

lemma one_le (h : Prob P) (f : Fin 3 → Y) (u : f 0 = f 2) :
    entropy (law P f) ≤ cut P 1 := by
  by_cases v : f 1 = f 2
  · rw [constant_case h f (u.trans v.symm) v]
    exact (cuts h 1).1
  exact (split_one h f u v).le

lemma two_le (h : Prob P) (f : Fin 3 → Y) (u : f 0 = f 1) :
    entropy (law P f) ≤ cut P 2 := by
  by_cases v : f 1 = f 2
  · rw [constant_case h f u v]
    exact (cuts h 2).1
  exact (split_two h f u v).le

/-- The two different binary indicators determine the letter. -/
lemma triangle_aux {x y z : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (zp : 0 ≤ z) (e : x+y+z=1) :
    η z ≤ η (1-x)+η (1-y) := by
  have part {a : ℝ} (ap : 0 ≤ a) : a*log (a+z) ≤ a*(a+z-1) := by
    rcases ap.eq_or_lt with r|r
    · simp [←r]
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) ap
  have joint : z*(log (x+z)+log (y+z)-log z) ≤ (x+z)*(y+z)-z := by
    rcases zp.eq_or_lt with r|r
    · simp [←r,mul_nonneg xp yp]
    have a := add_pos_of_nonneg_of_pos xp r
    have b := add_pos_of_nonneg_of_pos yp r
    have u := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos
      (div_pos (mul_pos a b) r)) r.le
    rw [log_div (mul_pos a b).ne' r.ne',log_mul a.ne' b.ne',
      sub_mul,sub_mul,div_mul_cancel₀ _ r.ne',one_mul] at u
    linarith only [u]
  rw [show 1-x=y+z by linarith,show 1-y=x+z by linarith]
  unfold η
  linarith only [part xp,part yp,joint,mul_nonneg xp yp,
    congrArg (fun a => a*x) e,congrArg (fun a => a*y) e,congrArg (fun a => a*z) e]

lemma triangles (h : Prob P) :
    entropy P ≤ cut P 0+cut P 1 ∧ entropy P ≤ cut P 0+cut P 2 ∧
    entropy P ≤ cut P 1+cut P 2 := by
  rw [pieces]
  unfold cut
  refine ⟨?_,?_,?_⟩
  · linarith only [triangle_aux (h.nn 0) (h.nn 1) (h.nn 2) (components h)]
  · linarith only [triangle_aux (h.nn 0) (h.nn 2) (h.nn 1) (by linarith [components h])]
  · linarith only [triangle_aux (h.nn 1) (h.nn 2) (h.nn 0) (by linarith [components h])]

end
end TernaryChannel
