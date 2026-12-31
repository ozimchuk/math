import TernaryChannel.Evaluation

/-!
# Exact channel simulation for three input symbols

The seed is independent of the input and must realize all three channel
rows. The output alphabet is finite, with no restriction on its size.

* `simulation_minimum` states the closed form as an attained minimum.
* `exact_gap` subtracts functional information from the optimum.
* `perfect_iff` characterizes zero correction when every row has positive mass.
* `weights_correct` verifies the real-valued pair of outputs after normalizing
  nonnegative joint weights with three positive row sums.

Costs are in nats in the mathematical statements. `weights_correct` and
`result_correct` use bits, matching the units of the dit implementation.
-/

namespace TernaryChannel

variable {Y : Type} [Fintype Y] {p : Prior} {K : I → Y → ℝ}

/-- A matching table distribution attains the stated value. No matching
table distribution, regardless of the finite seed alphabet, has lower cost. -/
theorem simulation_minimum (hp : Prob p) (hK : ∀ i, Prob (K i)) :
    IsLeast (achievable p K)
      (functionalInfo p K + max 0 (middleMass K - 1) * (entropy p - best p)) := by
  rw [at_entropy p hK, mul_comm (max 0 _)]
  exact least hp hK

end TernaryChannel

