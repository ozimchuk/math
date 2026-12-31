# Exact channel simulation with three inputs

[Two-page proof](proof.pdf) · [Main theorem](TernaryChannel.lean) · [Evaluation in bits](TernaryChannel/Evaluation.lean) · [Build and audit](../../README.md#check-the-proofs)

A sender observes one of three symbols. A receiver needs to produce an output with the correct distribution for that symbol. The sender and receiver share randomness independent of the symbol. This note computes the minimum expected entropy of the output conditional on the shared randomness.

## Statement

Let K be any three-row stochastic matrix with finitely many columns. Let p be an input distribution and X a draw from p. A finite random seed W chooses a deterministic table f independently of X. For every row i and column y the probability of f(i) = y must equal Kᵢᵧ. Even a row with zero input probability must be reproduced. Write R* for the minimum of H(f(X) | W) over these mixtures of tables.

Take M to be the sum of the medians of the three entries in each column. Write h for binary entropy, H for Shannon entropy and I_F for functional information. Use the same logarithm base throughout.

```
R* = I_F + max(0, M − 1) · (H(p) − maxᵢ h(pᵢ)).
```

R* equals I_F when M ≤ 1. For three positive input probabilities the correction is strictly positive whenever M > 1. The [formal theorem](TernaryChannel.lean) asserts a minimum, so a matching finite table distribution exists. Neither the number of columns nor the number of distinct entries in a column is restricted.

To evaluate I_F, order the entries of each column as u ≤ v ≤ w with input indices i, j, k in that order. Add (w − v)η(pₖ) + (v − u)η(1 − pᵢ), where η(t) = −t log t for t > 0 and η(0) = 0. This costs constant work per column in real arithmetic. Ties are allowed.

## Example

For each input, choose uniformly between the two other symbols. The resulting channel has zero diagonal and all other entries 1/2. Every column median equals 1/2, so M = 3/2. With the uniform input law, R* exceeds I_F by 1/3 bit. With p = (1/2, 1/4, 1/4), the optimal cost is h(1/4), approximately 0.811278 bits. Which input is most likely matters when choosing which pair reservations to reduce.

## How to read the formalization

| Step | File | Question answered |
|---|---|---|
| 1 | [Model](TernaryChannel/Model.lean) | What distributions on tables are allowed? What is their cost? |
| 2 | [Tables](TernaryChannel/Tables.lean) | Why do only constant maps, binary splits and injective maps matter? |
| 3 | [Columns](TernaryChannel/Columns.lean) | What does each column contribute to the common and paired masses? |
| 4 | [Lower](TernaryChannel/Lower.lean) | Why is every simulation at least as expensive as the formula? |
| 5 | [Construction](TernaryChannel/Construction.lean) | How do we fit the reservations into one unit of probability and fill all residuals? |
| 6 | [Formula](TernaryChannel/Formula.lean) | Where is optimality proved and when is the correction zero? |
| 7 | [Evaluation](TernaryChannel/Evaluation.lean) | How do sorted columns, normalization and conversion to bits give the returned pair? |
| 8 | [Main result](TernaryChannel.lean) | What is the exact minimum in one statement? |

The lower bound and construction are independent arguments, both using the column identities. The construction uses a product of finite row laws to fill free slots. The proof note describes an equivalent allocation by refining an interval.

## Scope of the implementation claim

The [dit patch](https://github.com/ozimchuk/dit/commit/271c8079ec9c92a92fdd7f9ea0511d92ff674946) evaluates the formula for three positive input rows. `TernaryChannel.weights_correct` proves that the real-arithmetic specification returns (R* − I(X;Y), R*) in bits after normalizing nonnegative weights with positive row sums. The first value is excess functional information. Its reference quantity is mutual information, whereas the correction in the formula above is relative to functional information.

The Lean proof does not model Python, NumPy rounding, the surrounding reduction logic or the wall-clock performance of the implementation. The entropy objective may differ from an integer code length for one message.

## Relation to prior work

[Li and El Gamal, section VI](https://arxiv.org/pdf/1701.02827#page=9) study excess functional information. [Flamich, Hill, Alajaji and Linder, equation (97)](https://arxiv.org/pdf/2611.20279#page=20) give the discrete width calculation for functional information. [Makur and Singh, Proposition 1](https://arxiv.org/pdf/2309.08475#page=6) and [equation (69)](https://arxiv.org/pdf/2309.08475#page=19) provide a closely related three-way coupling and the median threshold. For uniform input their construction also yields the optimal entropy in this setting.

The point of this calculation is to account for the different costs of the three splits under unequal input probabilities. No priority claim is made for the median threshold, the balanced coupling or the uniform case.

