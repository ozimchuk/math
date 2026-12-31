import FPP.Tally

namespace FPP

abbrev BinaryTasks := (Word → Word → Prop) → Prop

/-- The intended D contains relations with single-exponential verification
and witness bounds. F denotes single-exponential output algorithms. -/
def ExpSearch (D : BinaryTasks) (F : Map → Prop) : Prop :=
  ∀ R, D R → (∀ x, ∃ w, R x w) → ∃ g, F g ∧ ∀ x, R x (g x)

/-- Use index(x) = value(1x) - 1, so even index zero has a word.
The two verifier and two running-time changes are explicit hypotheses. -/
structure Recoding (M : Model) (C : Tasks) (D : BinaryTasks) (F : Map → Prop) where
  index : Word → Nat
  word : Nat → Word
  left : ∀ x, word (index x) = x
  right : ∀ n, index (word n) = n
  toUnary : ∀ R, D R → C (fun n => R (word n))
  toBinary : ∀ R, C R → D (fun x => R (index x))
  binaryTime : ∀ u, Fast M u → F (fun x => u (index x))
  unaryTime : ∀ g, F g → Fast M (fun n => g (word n))

variable {M : Model} {C : Tasks} {D : BinaryTasks} {F : Map → Prop}

theorem tally_iff_exponential (r : Recoding M C D F) :
    Tally M C ↔ ExpSearch D F := by
  constructor
  · intro t R adm total
    obtain ⟨u, fast, ok⟩ := t _ (r.toUnary R adm) (fun n => total _)
    refine ⟨_, r.binaryTime u fast, ?_⟩
    intro x
    have h : R (r.word (r.index x)) (u (r.index x)) := ok _
    rw [r.left] at h
    exact h
  · intro e R adm total
    obtain ⟨g, fast, ok⟩ := e _ (r.toBinary R adm) (fun x => total _)
    refine ⟨_, r.unaryTime g fast, ?_⟩
    intro n
    have h : R (r.index (r.word n)) (g (r.word n)) := ok _
    rw [r.right] at h
    exact h

/-- A leading true bit certifies nonmembership in B. -/
def Tagged (U V : Word → Word → Prop) (x w : Word) : Prop :=
  match w with
  | [] => False
  | false :: t => U x t
  | true :: t => V x t

def First (g : Map) : Language := fun x => (g x).headD false = true

structure PairRules (D : BinaryTasks) (F : Map → Prop) (E coNE : ClassOfLanguages) where
  certificate : ∀ A, coNE A → ∃ U, D U ∧ ∀ x, (∃ w, U x w) ↔ ¬ A x
  tag : ∀ U V, D U → D V → D (Tagged U V)
  read : ∀ g, F g → E (First g)

theorem exponential_separates {E coNE : ClassOfLanguages}
    (r : PairRules D F E coNE) (e : ExpSearch D F) {A B : Language}
    (ha : coNE A) (hb : coNE B) (apart : ∀ x, A x → ¬ B x)
    (dec : ∀ x, A x ∨ ¬ A x) :
    ∃ S, E S ∧ (∀ x, A x → S x) ∧ (∀ x, B x → ¬ S x) := by
  obtain ⟨U, hu, cu⟩ := r.certificate _ ha
  obtain ⟨V, hv, cv⟩ := r.certificate _ hb
  have total (x : Word) : ∃ w, Tagged U V x w := by
    cases dec x with
    | inl h =>
      obtain ⟨w, hw⟩ := (cv x).mpr (apart x h)
      exact ⟨true :: w, hw⟩
    | inr h =>
      obtain ⟨w, hw⟩ := (cu x).mpr h
      exact ⟨false :: w, hw⟩
  obtain ⟨g, fast, ok⟩ := e _ (r.tag U V hu hv) total
  refine ⟨_, r.read g fast, ?_, ?_⟩
  · intro x ax
    have h := ok x
    unfold First
    cases eq : g x with
    | nil => rw [eq] at h; exact False.elim h
    | cons b t =>
      rw [eq] at h
      cases b
      · exact False.elim ((cu x).mp ⟨t, h⟩ ax)
      · rfl
  · intro x bx hit
    have h := ok x
    unfold First at hit
    cases eq : g x with
    | nil => rw [eq] at h; exact h
    | cons b t =>
      rw [eq] at h hit
      cases b
      · exact Bool.noConfusion hit
      · exact (cv x).mp ⟨t, h⟩ bx

end FPP
