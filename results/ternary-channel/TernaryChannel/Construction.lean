import TernaryChannel.Columns

/-!
# An explicit attaining mixture

Keep common column mass and the three types of pair reservations. Remove
any excess from pairs omitting a row with maximal binary entropy. Fill
each remaining slot from the row's residual distribution. This proof uses
only finite distributions, including for the random seed.
-/

namespace TernaryChannel
open Real Finset
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y] {k : I → Y → ℝ} {p : Prior}

def gap (k : I → Y → ℝ) := max 0 (middleMass k - 1)
def spare (k : I → Y → ℝ) := max 0 (1 - middleMass k)

lemma gap_id (k : I → Y → ℝ) : spare k = 1 - middleMass k + gap k := by
  unfold spare gap
  simp only [max_def]
  split_ifs <;> linarith

lemma row_bound (hk : ∀ i, Prob (k i)) (i : I) : gap k ≤ mass k i := by
  apply max_le (mass_nn _ _)
  obtain ⟨a,b,c⟩ := mass_pairs hk
  have h := mass_total k
  fin_cases i <;> norm_num <;> linarith

/-- How much pair mass to remove for each isolated input. -/
structure Allocation (k : I → Y → ℝ) where
  amount : I → ℝ
  nn : ∀ i, 0 ≤ amount i
  total : amount 0 + amount 1 + amount 2 = gap k

lemma Allocation.le (x : Allocation k) (i : I) : x.amount i ≤ gap k := by
  fin_cases i <;> norm_num <;> linarith [x.nn 0,x.nn 1,x.nn 2,x.total]

def common (k : I → Y → ℝ) (y : Y) := low (k 0 y) (k 1 y) (k 2 y)
def layer (k : I → Y → ℝ) (i : I) (y : Y) :=
  max 0 (mid (k 0 y) (k 1 y) (k 2 y) - k i y)
def retain (k : I → Y → ℝ) (x : Allocation k) (i : I) (y : Y) :=
  layer k i y * (1 - x.amount i / mass k i)

lemma common_nn (hk : ∀ i, Prob (k i)) (y : Y) : 0 ≤ common k y :=
  le_min ((hk 0).nn y) (le_min ((hk 1).nn y) ((hk 2).nn y))

lemma share (hk : ∀ i, Prob (k i)) (x : Allocation k) (i : I) (y : Y) :
    0 ≤ retain k x i y ∧ retain k x i y ≤ layer k i y := by
  have a := x.nn i
  have h : 0 ≤ layer k i y := le_max_left _ _
  have v : 0 ≤ x.amount i / mass k i := div_nonneg (by positivity) (mass_nn _ _)
  have u : x.amount i / mass k i ≤ 1 := by
    rcases (mass_nn k i).eq_or_lt with e|e
    · simp [←e]
    exact (div_le_iff₀ e).mpr (by linarith [row_bound hk i,x.le i])
  exact ⟨mul_nonneg h (by linarith), mul_le_of_le_one_right h (by linarith)⟩

lemma keep_sum (hk : ∀ i, Prob (k i)) (x : Allocation k) (i : I) :
    ∑ y, retain k x i y = mass k i - x.amount i := by
  simp only [retain,←sum_mul]
  change mass k i * _ = _
  have h := row_bound hk i
  rcases (mass_nn k i).eq_or_lt with e|e
  · have n := x.nn i
    rw [show x.amount i = 0 by linarith [x.le i],←e]
    ring
  rw [mul_sub,mul_one,mul_div_cancel₀ _ e.ne']

def fixed (k : I → Y → ℝ) (x : Allocation k) (i : I) (y : Y) :=
  common k y + ∑ j : I, if j = i then 0 else retain k x j y

lemma fixed_le (hk : ∀ i, Prob (k i)) (x : Allocation k) (i : I) (y : Y) :
    fixed k x i y ≤ k i y := by
  obtain ⟨a,b,c,_⟩ := (columns (k 0 y) (k 1 y) (k 2 y)).2
  have r (j : I) := (share hk x j y).2
  unfold layer at r
  fin_cases i <;> norm_num [fixed,common,Fin.sum_univ_three] <;>
    linarith only [a,b,c,r 0,r 1,r 2]

lemma residual_sum (hk : ∀ i, Prob (k i)) (x : Allocation k) (i : I) :
    ∑ y, (k i y - fixed k x i y) = spare k + ∑ y, retain k x i y := by
  have a : ∑ y, common k y = firstMass k := rfl
  rw [sum_sub_distrib,(hk i).total,gap_id]
  fin_cases i <;>
    norm_num [fixed,Fin.sum_univ_three,sum_add_distrib,a,keep_sum hk x] <;>
    linarith only [mass_total k,x.total]

abbrev Event (Y : Type) := Option (Y ⊕ (I × Y))

def wt (k : I → Y → ℝ) (x : Allocation k) : Event Y → ℝ
  | none => spare k
  | some (.inl y) => common k y
  | some (.inr (i,y)) => retain k x i y

def mapOf (g : I → Y) : Event Y → I → Y
  | none => g
  | some (.inl y) => fun _ => y
  | some (.inr (i,y)) => fun j => if i = j then g j else y

lemma wt_prob (hk : ∀ i, Prob (k i)) (x : Allocation k) : Prob (wt k x) := by
  constructor
  · rintro (_|y|⟨i,y⟩)
    · exact le_max_left _ _
    · exact common_nn hk y
    · exact (share hk x i y).1
  have a : ∑ y, common k y = firstMass k := rfl
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [wt, Fin.sum_univ_three,keep_sum hk x, a,gap_id]
  linarith only [mass_total k,x.total]

lemma wt_output (k : I → Y → ℝ) (x : Allocation k) (g : I → Y) (i : I) (y : Y) :
    (∑ e, if mapOf g e i = y then wt k x e else 0) =
      fixed k x i y + if g i = y then spare k + ∑ z, retain k x i z else 0 := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [mapOf,wt]
  erw [show (∑ x, if x=y then common k x else 0) = common k y by simp]
  fin_cases i <;> norm_num [Fin.sum_univ_three,fixed] <;>
    split_ifs with h <;> simp [h] <;> ring

def target (k : I → Y → ℝ) (x : Allocation k) (p : Prior) :=
  spare k * entropy p +
    ∑ i, (mass k i - x.amount i) * cut p i

lemma stage_cost (hk : ∀ i, Prob (k i)) (x : Allocation k) (g : I → Y) (h : Prob p) :
    cost p (wt k x) (mapOf g) ≤ target k x p := by
  unfold cost target
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have z (y : Y) : entropy (law p (fun _ : I => y)) = 0 :=
    constant_case h _ rfl rfl
  simp only [wt,mapOf,z,mul_zero,sum_const_zero,zero_add]
  apply add_le_add (mul_le_mul_of_nonneg_left (table_le h g) (le_max_left _ _))
  refine sum_le_sum (fun i _ => ?_)
  rw [←keep_sum hk x i,sum_mul]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (share hk x i y).1
  fin_cases i
  · exact zero_le h _ (by simp)
  · exact one_le h _ (by simp)
  · exact two_le h _ (by simp)

/-- A single simulator with the same bound for every prior, constructed
by matching the residual row laws independently of the partial event. -/
theorem allocate (hk : ∀ i, Prob (k i)) (x : Allocation k) :
    ∃ (T : Type) (_ : Fintype T) (w : T → ℝ) (f : T → I → Y),
      Matches k w f ∧ ∀ p, Prob p → cost p w f ≤ target k x p := by
  choose r hr he using fun i => disintegrate
    (q:=fun y => k i y - fixed k x i y) (fun y => sub_nonneg.mpr (fixed_le hk x i y))
    (residual_sum hk x i) (hk i)
  obtain ⟨S,inst,w,f,hw,hf⟩ := filler hr
  let q (s : S × Event Y) := w s.1 * wt k x s.2
  let F (s : S × Event Y) := mapOf (f s.1) s.2
  refine ⟨_,inferInstance,q,F,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro s
    exact mul_nonneg (hw.nn _) ((wt_prob hk x).nn _)
  · simp only [Fintype.sum_prod_type,q,←mul_sum,(wt_prob hk x).total,mul_one,hw.total]
  · intro i y
    have a (t : S) :
        (∑ e, if F (t,e) i = y then q (t,e) else 0) =
          w t * fixed k x i y +
          (spare k + ∑ z, retain k x i z) * (if f t i = y then w t else 0) := by
      calc
        _ = w t * (∑ e, if mapOf (f t) e i = y then wt k x e else 0) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro e _
          change (if mapOf (f t) e i = y then w t * wt k x e else 0) = _
          split <;> ring
        _ = _ := by rw [wt_output]; split <;> ring
    rw [Fintype.sum_prod_type]
    simp only [a,sum_add_distrib,←mul_sum,←sum_mul,hw.total,hf,he]
    ring
  · intro p hp
    unfold cost
    rw [Fintype.sum_prod_type]
    have a (s : S) := mul_le_mul_of_nonneg_left (stage_cost hk x (f s) hp) (hw.nn s)
    have t := sum_le_sum (s:=univ) fun s _ => a s
    rw [←sum_mul,hw.total,one_mul] at t
    simpa only [cost,q,F,mul_assoc,mul_sum] using t

def atRow (k : I → Y → ℝ) (i : I) : Allocation k where
  amount j := if j = i then gap k else 0
  nn j := by split <;> [exact le_max_left _ _; exact le_rfl]
  total := by fin_cases i <;> norm_num

lemma atRow_cost (k : I → Y → ℝ) (i : I) (h : best p = cut p i) :
    target k (atRow k i) p = value p k := by
  unfold target value branch
  rw [gap_id]
  have hm := congrArg (fun a => a * entropy p) (mass_total k)
  unfold gap
  fin_cases i <;> simp [Fin.sum_univ_three,atRow,gap,h] <;> linarith only [hm]

theorem achieve (hp : Prob p) (hk : ∀ i, Prob (k i)) :
    ∃ b ∈ achievable p k, b ≤ value p k := by
  obtain ⟨i, hi⟩ : ∃ i, best p = cut p i := by
    rcases best_cases p with h|h|h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨T, inst, w, f, hw, bound⟩ := allocate hk (atRow k i)
  exact ⟨_, ⟨T, inst, w, f, hw, rfl⟩, (bound p hp).trans_eq (atRow_cost k i hi)⟩

end
end TernaryChannel
