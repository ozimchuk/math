/-!
Feasible partition principles on binary languages.
The time predicates are parameters. Feasible maps have polynomial output
bounds and remain feasible on smaller promise domains.
-/
namespace FPP

abbrev Word := List Bool
abbrev Language := Word → Prop
abbrev Map := Word → Word

def Maps (A B : Language) (f : Map) : Prop :=
  ∀ x, A x → B (f x)

def InjectiveOn (A : Language) (f : Map) : Prop :=
  ∀ x y, A x → A y → f x = f y → x = y

def Honest (A : Language) (f : Map) : Prop :=
  ∃ a : Nat, 1 ≤ a ∧ ∀ x, A x → x.length ≤ (f x).length ^ a + a

structure Model where
  P : Language → Prop
  FP : Language → Map → Prop
  restrict : ∀ {A D f}, FP A f → (∀ x, D x → A x) → FP D f
  outputBound : ∀ {A f}, FP A f →
    ∃ a : Nat, 1 ≤ a ∧ ∀ x, A x → (f x).length ≤ x.length ^ a + a

/-- A polynomial-time honest surjection between feasible languages. -/
structure Instance (M : Model) where
  A : Language
  B : Language
  f : Map
  source : M.P A
  target : M.P B
  fast : M.FP A f
  maps : Maps A B f
  honest : Honest A f
  onto : ∀ y, B y → ∃ x, A x ∧ f x = y

/-- A reverse map need not select a preimage. -/
def Reverse {M : Model} (I : Instance M) (g : Map) : Prop :=
  M.FP I.B g ∧ Maps I.B I.A g

def Choice (M : Model) : Prop :=
  ∀ I : Instance M, ∃ g, Reverse I g ∧ ∀ y, I.B y → I.f (g y) = y

def InvertiblePartition (M : Model) : Prop :=
  ∀ I : Instance M, ∃ g, Reverse I g ∧ InjectiveOn I.B g ∧
    ∃ h, M.FP (fun x => ∃ y, I.B y ∧ g y = x) h ∧ ∀ y, I.B y → h (g y) = y

def Partition (M : Model) : Prop :=
  ∀ I : Instance M, ∃ g, Reverse I g ∧ InjectiveOn I.B g ∧ Honest I.B g

def Population (M : Model) : Prop :=
  ∀ I : Instance M, ∃ g, Reverse I g ∧ Honest I.B g

variable {M : Model}

/-- The forward map itself inverts a choice function on its range. -/
theorem choice_to_invertible (hc : Choice M) : InvertiblePartition M := by
  intro I
  obtain ⟨g, hg, right⟩ := hc I
  refine ⟨g, hg, ?_, I.f, M.restrict I.fast ?_, right⟩
  · intro y z hy hz eq
    exact (right y hy).symm.trans ((congrArg I.f eq).trans (right z hz))
  · rintro _ ⟨y, hy, rfl⟩
    exact hg.2 y hy

/-- The inverse must have enough time to write the original input. -/
theorem invertible_to_partition (hi : InvertiblePartition M) : Partition M := by
  intro I
  obtain ⟨g, hg, inj, h, fast, left⟩ := hi I
  obtain ⟨a, pos, bound⟩ := M.outputBound fast
  refine ⟨g, hg, inj, a, pos, ?_⟩
  intro y hy
  have le := bound (g y) ⟨y, hy, rfl⟩
  rw [left y hy] at le
  exact le

theorem partition_to_population (hp : Partition M) : Population M := by
  intro I
  obtain ⟨g, hg, _, honest⟩ := hp I
  exact ⟨g, hg, honest⟩

theorem choice_to_partition (hc : Choice M) : Partition M :=
  invertible_to_partition (choice_to_invertible hc)

/-- An encoded search problem. A record contains an instance and its witness.
The projection reads the instance. Totality supplies a record for every word. -/
structure Search (M : Model) where
  valid : Language
  project : Map
  verify : M.P valid
  read : M.FP valid project
  balanced : Honest valid project
  total : ∀ y, ∃ r, valid r ∧ project r = y

def Generates (S : Search M) : Prop :=
  ∃ g, M.FP (fun _ => True) g ∧ (∀ i, S.valid (g i)) ∧
    InjectiveOn (fun _ => True) g ∧ Honest (fun _ => True) g

/-- Projection gives a surjection. The generated record may concern a
different instance from the input index. -/
theorem partition_to_generation (hp : Partition M) (allWords : M.P (fun _ => True))
    (S : Search M) : Generates S := by
  let I : Instance M :=
    ⟨S.valid, fun _ => True, S.project, S.verify, allWords, S.read,
      fun _ _ => trivial, S.balanced, fun y _ => S.total y⟩
  obtain ⟨g, hg, inj, honest⟩ := hp I
  exact ⟨g, hg.1, fun i => hg.2 i trivial, inj, honest⟩

theorem failure_of_generation (allWords : M.P (fun _ => True))
    (S : Search M) (hard : ¬ Generates S) : ¬ Partition M :=
  fun hp => hard (partition_to_generation hp allWords S)

end FPP
