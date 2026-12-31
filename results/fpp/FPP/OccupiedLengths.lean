import FPP.Tally

namespace FPP

private theorem powOne (n : Nat) : n ^ 1 = n := Nat.one_mul n

def Occupied (B : Language) (n : Nat) := ∃ y, B y ∧ y.length = n
def Near (a b n m : Nat) := n ≤ m ^ a + a ∧ m ≤ n ^ b + b
def Easy (M : Model) (D : Nat → Prop) := M.P (fun y => D y.length)

def Cover (M : Model) (B : Language) : Prop :=
  ∃ D a b, Easy M D ∧ (∀ n, Occupied B n → D n) ∧
    ∀ n, D n → ∃ m, Occupied B m ∧ Near a b n m

def LengthMap (M : Model) (B A : Language) : Prop :=
  ∃ u, Fast M u ∧ Maps B A (fun y => u y.length) ∧ Honest B (fun y => u y.length)

def LengthPopulation (M : Model) (B : Language) :=
  ∀ I : Instance M, I.B = B → LengthMap M B I.A

/-- Outside D use the empty word. Inside D first check membership in A
and only then evaluate the promised forward map. -/
def Request {M} (I : Instance M) (D : Nat → Prop) (a b : Nat) : Task :=
  fun n x => (D n ∧ I.A x ∧ Near a b n (I.f x).length) ∨ (¬ D n ∧ x = [])

structure LengthRules (M : Model) (C : Tasks) where
  identity : ∀ B, M.P B → M.FP B id
  casesOf : ∀ D, Easy M D → ∀ n, D n ∨ ¬ D n
  test : ∀ B, M.P B → ∀ u, Fast M u → ∀ a b,
    Easy M (fun n => B (u n) ∧ Near a b n (u n).length)
  request : ∀ I : Instance M, ∀ D, Easy M D → ∀ a b, C (Request I D a b)
  normalize : ∀ a b : Nat, ∃ c : Nat, 1 ≤ c ∧ ∀ n : Nat, (n ^ b + b) ^ a + a ≤ n ^ c + c

variable {M : Model} {C : Tasks} {B : Language}

theorem cover_to_length_population (rules : LengthRules M C)
    (t : Tally M C) (cover : Cover M B) : LengthPopulation M B := by
  obtain ⟨D, a, b, easy, sub, near⟩ := cover
  intro I eq
  have total (n : Nat) : ∃ x, Request I D a b n x := by
    cases rules.casesOf D easy n with
    | inr h => exact ⟨[], Or.inr ⟨h, rfl⟩⟩
    | inl h =>
      obtain ⟨m, ⟨y, hy, rfl⟩, cmp⟩ := near n h
      obtain ⟨x, hx, e⟩ := I.onto y (eq.symm ▸ hy)
      exact ⟨x, Or.inl ⟨h, hx, by rw [e]; exact cmp⟩⟩
  obtain ⟨u, fast, ok⟩ := t _ (rules.request I D easy a b) total
  have good (y : Word) (hy : B y) :
      I.A (u y.length) ∧ Near a b y.length (I.f (u y.length)).length := by
    cases ok y.length with
    | inl h => exact h.2
    | inr h => exact False.elim (h.1 (sub _ ⟨y, hy, rfl⟩))
  obtain ⟨d, _, bound⟩ := M.outputBound I.fast
  obtain ⟨c, pos, norm⟩ := rules.normalize a d
  refine ⟨u, fast, fun y hy => (good y hy).1, c, pos, ?_⟩
  intro y hy
  have h := good y hy
  exact Nat.le_trans h.2.1 (Nat.le_trans
    (Nat.add_le_add_right (Nat.pow_le_pow_left (bound _ h.1) a) a) (norm _))

theorem length_self_to_cover (rules : LengthRules M C) (feasible : M.P B)
    (self : LengthMap M B B) : Cover M B := by
  obtain ⟨u, fast, maps, a, _, honest⟩ := self
  obtain ⟨b, _, bound⟩ := M.outputBound fast
  refine ⟨_, a, b, rules.test B feasible u fast a b, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨maps y hy, honest y hy, bound y trivial⟩
  · intro n h
    exact ⟨_, ⟨u n, h.1, rfl⟩, h.2⟩

theorem length_population_self (rules : LengthRules M C) (feasible : M.P B)
    (pop : LengthPopulation M B) : LengthMap M B B := by
  have honest : Honest B id :=
    ⟨1, Nat.le_refl _, fun x _ => by rw [id, powOne]; exact Nat.le_succ _⟩
  exact pop ⟨B, B, id, feasible, feasible, rules.identity B feasible,
    fun _ h => h, honest, fun y h => ⟨y, h, rfl⟩⟩ rfl

theorem length_equivalences (rules : LengthRules M C) (feasible : M.P B)
    (t : Tally M C) :
    (Cover M B ↔ LengthMap M B B) ∧ (Cover M B ↔ LengthPopulation M B) := by
  have f := cover_to_length_population (B := B) rules t
  have g := length_population_self rules feasible
  have h := length_self_to_cover rules feasible
  exact ⟨⟨fun x => g (f x), h⟩, ⟨f, fun x => h (g x)⟩⟩

theorem cover_to_population (rules : LengthRules M C) (t : Tally M C)
    (cover : Cover M B) : PopulationAt M B := by
  intro I eq
  obtain ⟨u, fast, maps, honest⟩ := cover_to_length_population rules t cover I eq
  exact ⟨fun y => u y.length, ⟨M.restrict fast (fun _ _ => trivial),
    by rw [eq]; exact maps⟩, by rw [eq]; exact honest⟩

theorem easy_occupied_cover (h : Easy M (Occupied B)) : Cover M B := by
  refine ⟨_, 1, 1, h, fun _ e => e, ?_⟩
  intro n hn
  have le : n ≤ n ^ 1 + 1 := by rw [powOne]; exact Nat.le_succ _
  exact ⟨n, hn, le, le⟩

/-- The union of a tail and a finite set of exceptional small lengths is
decidable by a fixed table. No uniform procedure to find that table is used. -/
theorem dense_occupied_cover (cut b : Nat) (pos : 1 ≤ b)
    (finiteTail : Easy M (fun n => cut ≤ n ∨ Occupied B n))
    (dense : ∀ n, cut ≤ n → ∃ m, Occupied B m ∧ n ≤ m ∧ m ≤ n ^ b + b) :
    Cover M B := by
  refine ⟨_, 1, b, finiteTail, fun _ h => Or.inr h, ?_⟩
  intro n h
  cases h with
  | inl ge =>
    obtain ⟨m, occ, lo, hi⟩ := dense n ge
    exact ⟨m, occ, by rw [powOne]; exact Nat.le_trans lo (Nat.le_succ m), hi⟩
  | inr occ =>
    refine ⟨n, occ, by rw [powOne]; exact Nat.le_succ n, ?_⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      have le := Nat.pow_le_pow_right (Nat.zero_lt_succ k) pos
      rw [powOne] at le
      exact Nat.le_trans le (Nat.le_add_right _ _)

end FPP
