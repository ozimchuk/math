import TernaryChannel.Formula
import Mathlib.Data.Fin.Tuple.Sort

/-!
Real-arithmetic specification of the three-positive-row code path.
The order arguments are arbitrary sorting permutations, ties included.
This specification is over the reals. Floating-point operations require separate checks.
-/
namespace TernaryChannel
open Real Finset
open scoped Classical
noncomputable section
abbrev Order3 := Equiv.Perm (Fin 3)

def Asc (v : Fin 3 → ℝ) (s : Order3) : Prop :=
  v (s 0) ≤ v (s 1) ∧ v (s 1) ≤ v (s 2)

lemma sum3 (f : Fin 3 → ℝ) (s : Order3) :
    (∑ i, f i) = f (s 0) + f (s 1) + f (s 2) := by
  rw [←Equiv.sum_comp s f, Fin.sum_univ_three]

lemma sorted_median {v : Fin 3 → ℝ} {s : Order3} (hs : Asc v s) :
    mid (v 0) (v 1) (v 2) = v (s 1) := by
  obtain ⟨u,w⟩ := hs
  have hi (i : Fin 3) : v i ≤ v (s 2) := by
    obtain ⟨i, rfl⟩ := s.surjective i
    fin_cases i
    · exact u.trans w
    · exact w
    · exact le_rfl
  have lo (i : Fin 3) : v (s 0) ≤ v i := by
    obtain ⟨i, rfl⟩ := s.surjective i
    fin_cases i
    · exact le_rfl
    · exact u
    · exact u.trans w
  have maxeq : max (v 0) (max (v 1) (v 2)) = v (s 2) := by
    refine le_antisymm (max_le (hi 0) (max_le (hi 1) (hi 2))) ?_
    generalize s 2 = i
    fin_cases i <;> simp
  have mineq : low (v 0) (v 1) (v 2) = v (s 0) := by
    refine le_antisymm ?_ (le_min (lo 0) (le_min (lo 1) (lo 2)))
    generalize s 0 = i
    fin_cases i <;> simp [low]
  have eq := sum3 v s
  rw [Fin.sum_univ_three] at eq
  unfold mid
  rw [mineq, maxeq, eq]
  ring

lemma cut_bin (p : Fin 3 → ℝ) (i : Fin 3) :
    cut p i = binEntropy (p i) := by
  simp only [binEntropy, cut, η, log_inv]
  ring

lemma bin_compare {x z : ℝ} (hx : 0 ≤ x) (xz : x ≤ z) (total : x + z ≤ 1) :
    binEntropy x ≤ binEntropy z := by
  have a : x ∈ Set.Icc (0 : ℝ) (2⁻¹) := ⟨hx, by linarith⟩
  rcases le_total z (2⁻¹ : ℝ) with h|h
  · exact binEntropy_strictMonoOn.monotoneOn a ⟨hx.trans xz,h⟩ xz
  rw [←binEntropy_one_sub z]
  exact binEntropy_strictMonoOn.monotoneOn a ⟨by linarith, by linarith⟩ (by linarith)

lemma best_last {p : Fin 3 → ℝ} {s : Order3} (hp : Prob p) (hs : Asc p s) :
    best p = cut p (s 2) := by
  have tot : p (s 0) + p (s 1) + p (s 2) = 1 := (sum3 p s).symm.trans hp.total
  have top (i : Fin 3) : cut p i ≤ cut p (s 2) := by
    obtain ⟨i, rfl⟩ := s.surjective i
    rw [cut_bin, cut_bin]
    fin_cases i
    · exact bin_compare (hp.nn _) (hs.1.trans hs.2) (by change p (s 0) + p (s 2) ≤ 1
                                                        linarith [hp.nn (s 1)])
    · exact bin_compare (hp.nn _) hs.2 (by change p (s 1) + p (s 2) ≤ 1; linarith [hp.nn (s 0)])
    · exact le_rfl
  exact le_antisymm (max_le (top 0) (max_le (top 1) (top 2))) (cut_le _ _)

def restTerm (a b : ℝ) :=
  (a+b) * (η (a/(a+b)) + η (b/(a+b)))

lemma rest_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    restTerm a b = η a + η b - η (a+b) := by
  have h := add_pos ha hb
  unfold restTerm η
  rw [log_div ha.ne' h.ne', log_div hb.ne' h.ne']
  field_simp
  ring

lemma penalty {p : Fin 3 → ℝ} {s : Order3} (hp : Prob p)
    (pos : ∀ i, 0 < p i) (hs : Asc p s) :
    restTerm (p (s 0)) (p (s 1)) = entropy p - best p := by
  have tot := (sum3 p s).symm.trans hp.total
  have e : entropy p = ∑ i, η (p i) := by simp [entropy, η]
  rw [rest_eq (pos _) (pos _), best_last hp hs, cut, e, sum3 _ s,
    show 1-p (s 2)=p (s 0)+p (s 1) by linarith]
  ring

/-- The three steps used by the library, read from largest ratio downwards.
The sort stores smallest first here, so index 2 is the largest. -/
def width (p v : Fin 3 → ℝ) (s : Order3) : ℝ :=
  (v (s 2)-v (s 1))*η (p (s 2)) +
  (v (s 1)-v (s 0))*η (p (s 2) + p (s 1)) +
  v (s 0)*η (p (s 2) + p (s 1) + p (s 0))

lemma width_eq {p v : Fin 3 → ℝ} {s : Order3} (hp : Prob p) (hs : Asc v s) :
    width p v s = ∑ i,
        (max 0 (v i-mid (v 0) (v 1) (v 2))*η (p i) +
         max 0 (mid (v 0) (v 1) (v 2)-v i)*η (1-p i)) := by
  have t := (sum3 p s).symm.trans hp.total
  have t3 : p (s 2) + p (s 1) + p (s 0) = 1 := by linarith
  have t2 : p (s 2) + p (s 1) = 1-p (s 0) := by linarith
  rw [width, sum3 _ s, t3, t2, sorted_median hs]
  simp only [max_eq_left (sub_nonpos.mpr hs.1),max_eq_right (sub_nonneg.mpr hs.1),
    max_eq_left (sub_nonpos.mpr hs.2),max_eq_right (sub_nonneg.mpr hs.2),
    sub_self,max_self,show η 1 = 0 by simp [η]]
  ring

variable {Y : Type} [Fintype Y]

def ternaryBits (p : Fin 3 → ℝ) (k : Fin 3 → Y → ℝ)
    (r : Order3) (s : Y → Order3) : ℝ :=
  (∑ y, width p (fun i => k i y) (s y)) / log 2 +
  max 0 ((∑ y, k (s y 1) y)-1) * (restTerm (p (r 0)) (p (r 1)) / log 2)

theorem ternary_correct {p : Fin 3 → ℝ} {k : Fin 3 → Y → ℝ}
    (hp : Prob p) (pos : ∀ i, 0 < p i) (hk : ∀ i, Prob (k i))
    {r : Order3} (hr : Asc p r)
    {s : Y → Order3} (hs : ∀ y, Asc (fun i => k i y) (s y)) :
    ternaryBits p k r s = minimumCost p k / log 2 := by
  have w : (∑ y, width p (fun i => k i y) (s y)) = functionalInfo p k :=
    sum_congr rfl fun y _ => width_eq hp (hs y)
  have med : (∑ y, k (s y 1) y) = middleMass k :=
    sum_congr rfl fun y _ => (sorted_median (hs y)).symm
  have e := exact_gap hp hk
  rw [ternaryBits,w,med,penalty hp pos hr,show minimumCost p k =
    functionalInfo p k + (entropy p-best p) * max 0 (middleMass k-1) by linarith only [e]]
  ring

lemma sortAsc (v : Fin 3 → ℝ) : Asc v (Tuple.sort v) :=
  ⟨Tuple.monotone_sort v (show (0:Fin 3) ≤ 1 by decide),
   Tuple.monotone_sort v (show (1:Fin 3) ≤ 2 by decide)⟩

def row (J : Fin 3 × Y → ℝ) (i : Fin 3) := ∑ y, J (i,y)
def col (J : Fin 3 × Y → ℝ) (y : Y) := ∑ i, J (i,y)
def cond (J : Fin 3 × Y → ℝ) (i : Fin 3) (y : Y) := J (i,y) / row J i

/-- The return tuple (excess, height) of the real-arithmetic three-row branch. -/
def result (J : Fin 3 × Y → ℝ) : ℝ × ℝ :=
  let p := row J
  let k := cond J
  let height := ternaryBits p k (Tuple.sort p) (fun y => Tuple.sort (fun i => k i y))
  let mi := entropy p / log 2 + entropy (col J) / log 2 - entropy J / log 2
  (height - mi, height)

/-- All normalized joint laws with three positive rows, any finite number of columns. -/
theorem result_correct {J : Fin 3 × Y → ℝ} (h : Prob J) (pos : ∀ i, 0 < row J i) :
    result J =
      ((minimumCost (row J) (cond J) - mutualInfo (row J) (cond J)) / log 2,
        minimumCost (row J) (cond J) / log 2) := by
  have hp : Prob (row J) :=
    ⟨fun i => (pos i).le, by simpa only [row, Fintype.sum_prod_type] using h.total⟩
  have hk (i : Fin 3) : Prob (cond J i) := by
    refine ⟨fun y => div_nonneg (h.nn _) (pos i).le, ?_⟩
    simp only [cond, ←sum_div]
    exact div_self (pos i).ne'
  have recover (i : Fin 3) (y : Y) : row J i * cond J i y = J (i,y) :=
    mul_div_cancel₀ _ (pos i).ne'
  have ej : joint (row J) (cond J) = J := by
    funext a
    exact recover _ _
  have ec : marginal (row J) (cond J) = col J := by
    funext y
    exact sum_congr rfl (fun i _ => recover i y)
  have eq := ternary_correct hp pos hk (sortAsc _) (fun y => sortAsc _)
  simp only [result, eq, mutualInfo, ej, ec, Prod.mk.injEq, and_true]
  ring

def normalize (J : Fin 3 × Y → ℝ) (a : Fin 3 × Y) := J a / ∑ b, J b

/-- Normalization before evaluation also works for positive row counts. -/
theorem weights_correct {J : Fin 3 × Y → ℝ} (h : ∀ a, 0 ≤ J a) (pos : ∀ i, 0 < row J i) :
    let p := row (normalize J)
    let k := cond (normalize J)
    result (normalize J) =
      ((minimumCost p k - mutualInfo p k) / log 2, minimumCost p k / log 2) := by
  have total : 0 < ∑ b, J b := by
    rw [Fintype.sum_prod_type]
    exact sum_pos (fun i _ => pos i) univ_nonempty
  apply result_correct
  · refine ⟨fun a => div_nonneg (h _) total.le, ?_⟩
    simp only [normalize, ←sum_div, div_self total.ne']
  intro i
  simp only [row, normalize, ←sum_div]
  exact div_pos (pos i) total

/-- Sensitivity to errors in the information term, penalty and median sum.
This is a real inequality, conditional on the actual errors of intermediates. -/
theorem sensitivity {f g m f' g' m' : ℝ} (hm : m ≤ 3/2) :
    |(f' + max 0 (m'-1) * g') - (f + max 0 (m-1) * g)| ≤
      |f'-f| + |m'-m| * |g'| + (1/2) * |g'-g| := by
  let a := max 0 (m-1)
  let b := max 0 (m'-1)
  have lip : |b-a| ≤ |m'-m| := by
    unfold a b
    rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;>
      linarith [le_abs_self (m'-m), neg_le_abs (m'-m)]
  have bound : |a| ≤ 1/2 := by
    unfold a
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith)
  have idn : f' + b*g' - (f + a*g) = (f'-f) + (b-a)*g' + a*(g'-g) := by ring
  rw [idn]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right lip (abs_nonneg _))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

end
end TernaryChannel
