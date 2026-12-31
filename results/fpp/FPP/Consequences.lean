import FPP

/-! Two conditional reductions. The interfaces below isolate the time and
encoding claims that need a concrete complexity model. -/
namespace FPP

variable {M : Model}
abbrev ClassOfLanguages := Language → Prop

def Extends (I : Instance M) (y p : Word) (k : Nat) : Prop :=
  ∃ s : Word, s.length ≤ k ∧ I.A (p ++ s) ∧ I.f (p ++ s) = y

abbrev Test := Word → Word → Nat → Bool

/-- Try both next bits. If neither works, the current prefix is complete. -/
def recover (q : Test) (y p : Word) : Nat → Word
  | 0 => p
  | k+1 =>
    if q y (p ++ [false]) k then recover q y (p ++ [false]) k
    else if q y (p ++ [true]) k then recover q y (p ++ [true]) k
    else p

-- Structural inductions keep the dependency audit free of propext.
private theorem finish (p : Word) : p ++ [] = p := by
  induction p with
  | nil => rfl
  | cons b _ ih => exact congrArg (List.cons b) ih

private theorem step (p : Word) (b : Bool) (t : Word) :
    (p ++ [b]) ++ t = p ++ (b :: t) := by
  induction p with
  | nil => rfl
  | cons c _ ih => exact congrArg (List.cons c) ih

theorem recover_correct (I : Instance M) (q : Test)
    (ok : ∀ y p k, q y p k = true ↔ Extends I y p k)
    (y p : Word) (k : Nat) (ex : Extends I y p k) :
    I.A (recover q y p k) ∧ I.f (recover q y p k) = y := by
  induction k generalizing p with
  | zero =>
    obtain ⟨s, hs, h⟩ := ex
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hs)
    rw [e, finish] at h
    exact h
  | succ k ih =>
    rw [recover]
    split
    · exact ih _ ((ok _ _ _).mp (by assumption))
    split
    · exact ih _ ((ok _ _ _).mp (by assumption))
    · rename_i noZero noOne
      obtain ⟨s, hs, h⟩ := ex
      cases s with
      | nil => rw [finish] at h; exact h
      | cons b t =>
        have hit := (ok y (p ++ [b]) k).mpr
          ⟨t, Nat.le_of_succ_le_succ hs, by rw [step]; exact h⟩
        cases b
        · exact False.elim (noZero hit)
        · exact False.elim (noOne hit)

abbrev Encode := Word → Word → Nat → Word

def query (enc : Encode) (I : Instance M) : Language :=
  fun w => ∃ y p k, enc y p k = w ∧ Extends I y p k

/-- The encoding includes a unary budget. A P decision procedure can
be called on encoded queries in a polynomially bounded loop. -/
structure PrefixRules (M : Model) (NP : ClassOfLanguages) where
  enc : Encode
  unique : ∀ y p k z r n, enc y p k = enc z r n → y = z ∧ p = r ∧ k = n
  inNP : ∀ I : Instance M, NP (query enc I)
  run : ∀ D, M.P D → ∃ d : Word → Bool, (∀ w, d w = true ↔ D w) ∧
    ∀ B, M.P B → ∀ a : Nat,
      M.FP B (fun y => recover (fun z p k => d (enc z p k)) y [] (y.length ^ a + a))

theorem collapse_to_choice {NP : ClassOfLanguages} (R : PrefixRules M NP)
    (collapse : ∀ L, NP L → M.P L) : Choice M := by
  intro I
  obtain ⟨a, _, bound⟩ := I.honest
  obtain ⟨d, spec, run⟩ := R.run _ (collapse _ (R.inNP I))
  let q : Test := fun z p k => d (R.enc z p k)
  have fast := run I.B I.target a
  have ok (y p : Word) (k : Nat) : q y p k = true ↔ Extends I y p k := by
    refine (spec _).trans ⟨?_, fun h => ⟨y, p, k, rfl, h⟩⟩
    rintro ⟨z, r, n, eq, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := R.unique _ _ _ _ _ _ eq
    exact h
  let g := fun y : Word => recover q y [] (y.length ^ a + a)
  have good (y : Word) (hy : I.B y) : I.A (g y) ∧ I.f (g y) = y := by
    obtain ⟨x, hx, eq⟩ := I.onto y hy
    apply recover_correct I q ok
    exact ⟨x, eq ▸ bound x hx, hx, eq⟩
  exact ⟨g, ⟨fast, fun y hy => (good y hy).1⟩, fun y hy => (good y hy).2⟩

theorem not_partition_separates {NP : ClassOfLanguages} (R : PrefixRules M NP)
    (failure : ¬ Partition M) : M.P ≠ NP := by
  intro eq
  exact failure (choice_to_partition (collapse_to_choice R (fun L h => eq.symm ▸ h)))

theorem nongeneration_separates {NP : ClassOfLanguages} (R : PrefixRules M NP)
    (allWords : M.P (fun _ => True)) (S : Search M) (hard : ¬ Generates S) :
    M.P ≠ NP :=
  not_partition_separates R (failure_of_generation allWords S hard)

/-- Padded unary input long enough to force coverage of slot j. -/
def pad (a b j : Nat) : Word :=
  List.replicate ((j ^ a + a) ^ b + b + 1) false

private theorem unaryLength (n : Nat) : (List.replicate n false).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem covers {I : Instance M} {g : Map} {a b : Nat}
    (size : ∀ r, I.A r → r.length ≤ (I.f r).length ^ a + a)
    (growth : ∀ y, I.B y → y.length ≤ (g y).length ^ b + b)
    (maps : Maps I.B I.A g) (j : Nat) (ok : I.B (pad a b j)) :
    j ≤ (I.f (g (pad a b j))).length := by
  apply Nat.le_of_not_gt
  intro small
  have bound := Nat.le_trans (size _ (maps _ ok))
    (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_of_lt small) a) a)
  have bad := Nat.le_trans (growth _ ok) (Nat.add_le_add_right (Nat.pow_le_pow_left bound b) b)
  rw [pad, unaryLength] at bad
  exact Nat.not_succ_le_self _ bad

/-- A tally encoding of a language with certificates for both answers.
The instance projects cumulative records to their unary levels. -/
structure Table (M : Model) (L : Language) where
  I : Instance M
  unary : ∀ n, I.B (List.replicate n false)
  index : Word → Nat
  yes : Word → Word → Prop
  sound : ∀ x r, I.A r → index x ≤ (I.f r).length → (yes x r ↔ L x)

def Reads {L : Language} (T : Table M L) (g : Map) (a b : Nat) : Language :=
  fun x => T.yes x (g (pad a b (T.index x)))

/-- Standard padding and time bounds, stated separately from correctness. -/
structure TallyRules (M : Model) (E NE coNE : ClassOfLanguages) where
  inclusion : ∀ L, E L → NE L ∧ coNE L
  encode : ∀ L, NE L → coNE L → Table M L
  time : ∀ L h k, let T := encode L h k
    ∀ g, M.FP T.I.B g → ∀ a b, E (Reads T g a b)
  respect : ∀ U V, E U → (∀ x, U x ↔ V x) → E V

theorem population_to_exponential {E NE coNE : ClassOfLanguages}
    (R : TallyRules M E NE coNE) (pop : Population M) (L : Language) :
    E L ↔ NE L ∧ coNE L := by
  refine ⟨R.inclusion L, ?_⟩
  rintro ⟨h, k⟩
  let T := R.encode L h k
  obtain ⟨g, hg, b, _, growth⟩ := pop T.I
  obtain ⟨a, _, size⟩ := T.I.honest
  apply R.respect _ L (R.time L h k g hg.1 a b)
  intro x
  have ok : T.I.B (pad a b (T.index x)) := T.unary _
  exact T.sound x _ (hg.2 _ ok) (covers (I := T.I) size growth hg.2 _ ok)

theorem partition_to_exponential {E NE coNE : ClassOfLanguages}
    (R : TallyRules M E NE coNE) (hp : Partition M) (L : Language) :
    E L ↔ NE L ∧ coNE L :=
  population_to_exponential R (partition_to_population hp) L

end FPP
