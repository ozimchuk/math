import FPP.Consequences

namespace FPP

variable {M : Model}
abbrev Task := Nat → Word → Prop
def Full : Language := fun _ => True
def unary (n : Nat) : Word := List.replicate n false
def Unary : Language := fun y => unary y.length = y

theorem unary_length (n : Nat) : (unary n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem unary_mem (n : Nat) : Unary (unary n) :=
  congrArg unary (unary_length n)

/-- Admissibility means polynomial verification and balance with n in unary.
Totality is kept separate. A solver can ignore the input bits. -/
abbrev Tasks := Task → Prop
def Fast (M : Model) (u : Nat → Word) := M.FP Full (fun y => u y.length)
def Tally (M : Model) (C : Tasks) : Prop :=
  ∀ R, C R → (∀ n, ∃ w, R n w) → ∃ u, Fast M u ∧ ∀ n, R n (u n)

def ChoiceAt (M : Model) (B : Language) : Prop :=
  ∀ I : Instance M, I.B = B → ∃ g, Reverse I g ∧ ∀ y, I.B y → I.f (g y) = y

def InvertibleAt (M : Model) (B : Language) : Prop :=
  ∀ I : Instance M, I.B = B → ∃ g, Reverse I g ∧ InjectiveOn I.B g ∧
    ∃ h, M.FP (fun x => ∃ y, I.B y ∧ g y = x) h ∧ ∀ y, I.B y → h (g y) = y

def PartitionAt (M : Model) (B : Language) : Prop :=
  ∀ I : Instance M, I.B = B → ∃ g, Reverse I g ∧ InjectiveOn I.B g ∧ Honest I.B g

def PopulationAt (M : Model) (B : Language) : Prop :=
  ∀ I : Instance M, I.B = B → ∃ g, Reverse I g ∧ Honest I.B g

theorem choice_at_invertible {B} (hc : ChoiceAt M B) : InvertibleAt M B := by
  intro I eq
  obtain ⟨g, hg, right⟩ := hc I eq
  refine ⟨g, hg, ?_, I.f, M.restrict I.fast ?_, right⟩
  · intro y z hy hz e
    exact (right y hy).symm.trans ((congrArg I.f e).trans (right z hz))
  · rintro _ ⟨y, hy, rfl⟩
    exact hg.2 y hy

theorem invertible_at_partition {B} (hi : InvertibleAt M B) : PartitionAt M B := by
  intro I eq
  obtain ⟨g, hg, inj, h, fast, left⟩ := hi I eq
  obtain ⟨a, pos, bound⟩ := M.outputBound fast
  refine ⟨g, hg, inj, a, pos, ?_⟩
  intro y hy
  have le := bound (g y) ⟨y, hy, rfl⟩
  rw [left y hy] at le
  exact le

theorem partition_at_population {B} (hp : PartitionAt M B) : PopulationAt M B := by
  intro I eq
  obtain ⟨g, hg, _, honest⟩ := hp I eq
  exact ⟨g, hg, honest⟩

/-- The record projection has target B. The slot reader need only be
correct through the record level. It may return a dummy otherwise. -/
structure Records (M : Model) (B : Language) (R : Task) where
  I : Instance M
  target : I.B = B
  slot : Nat → Word → Word
  valid : ∀ n r, I.A r → n ≤ (I.f r).length → R n (slot n r)
  time : ∀ g, M.FP I.B g → ∀ a b, Fast M (fun n => slot n (g (pad a b n)))

def ListsAt (M : Model) (C : Tasks) (B : Language) :=
  ∀ R, C R → (∀ n, ∃ w, R n w) → Nonempty (Records M B R)

variable {C : Tasks}

theorem lists_to_tally {B} (lists : ListsAt M C B) (all : ∀ n, B (unary n))
    (pop : PopulationAt M B) : Tally M C := by
  intro R adm total
  obtain ⟨T⟩ := lists R adm total
  obtain ⟨g, hg, b, _, growth⟩ := pop T.I T.target
  obtain ⟨a, _, size⟩ := T.I.honest
  refine ⟨_, T.time g hg.1 a b, ?_⟩
  intro n
  have ok : T.I.B (pad a b n) := by rw [T.target]; exact all _
  exact T.valid n _ (hg.2 _ ok) (covers (I := T.I) size growth hg.2 n ok)

def Fibers (M : Model) (C : Tasks) :=
  ∀ I : Instance M, C (fun n x => I.A x ∧ I.f x = unary n)

theorem tally_to_unary_choice (fib : Fibers M C) (t : Tally M C) : ChoiceAt M Unary := by
  intro I eq
  obtain ⟨u, fast, ok⟩ := t _ (fib I) (fun n => I.onto _ (eq.symm ▸ unary_mem n))
  refine ⟨fun y => u y.length, ⟨M.restrict fast (fun _ _ => trivial), fun y _ => (ok _).1⟩, ?_⟩
  intro y hy
  exact (ok y.length).2.trans (show Unary y from eq ▸ hy)

theorem unary_equivalences (lists : ListsAt M C Unary) (fib : Fibers M C) :
    (ChoiceAt M Unary ↔ Tally M C) ∧ (InvertibleAt M Unary ↔ Tally M C) ∧
    (PartitionAt M Unary ↔ Tally M C) ∧ (PopulationAt M Unary ↔ Tally M C) := by
  have p := lists_to_tally lists unary_mem
  have t := tally_to_unary_choice fib
  have i := fun h => choice_at_invertible (t h)
  have f := fun h => invertible_at_partition (i h)
  have u := fun h => p (partition_at_population h)
  have v := fun h => u (invertible_at_partition h)
  exact ⟨⟨fun h => v (choice_at_invertible h), t⟩, ⟨v, i⟩, ⟨u, f⟩,
    ⟨p, fun h => partition_at_population (f h)⟩⟩

theorem full_population_iff (lists : ListsAt M C Full) (fib : Fibers M C) :
    PopulationAt M Full ↔ Tally M C := by
  refine ⟨lists_to_tally lists (fun _ => trivial), ?_⟩
  intro t I eq
  obtain ⟨u, fast, ok⟩ := t _ (fib I) (fun n => I.onto (unary n) (by rw [eq]; trivial))
  obtain ⟨a, pos, le⟩ := M.outputBound I.fast
  refine ⟨fun y => u y.length, ⟨M.restrict fast (fun _ _ => trivial),
    fun y _ => (ok _).1⟩, a, pos, ?_⟩
  intro y _
  have h := le _ (ok y.length).1
  rw [(ok y.length).2, unary_length] at h
  exact h

theorem generation_to_tally (lists : ListsAt M C Full)
    (ig : ∀ S : Search M, Generates S) : Tally M C := by
  apply lists_to_tally lists (fun _ => trivial)
  intro I eq
  let S : Search M := ⟨I.A, I.f, I.source, I.fast, I.honest,
    fun y => I.onto y (by rw [eq]; trivial)⟩
  obtain ⟨g, fast, valid, _, honest⟩ := ig S
  exact ⟨g, ⟨M.restrict fast (fun _ _ => trivial), fun i _ => valid i⟩,
    by rw [eq]; exact honest⟩

end FPP
