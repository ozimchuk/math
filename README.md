# Mathematics

Each result has a paper, Lean proofs and instructions for checking the statements.

## Computational complexity

**[Feasible Partition Principle](results/fpp/)**

If an efficient surjection maps one language onto another, when does an efficient injection exist in the reverse direction? For the full unary target, even an honest reverse map that can repeat outputs suffices to solve every tally TFNP problem. The paper proves the equivalence and explains the computational assumptions used in Lean. Unrestricted FPP and P versus NP remain open.

The distinction between choosing a preimage and finding a reverse injection also appears in [OpenAI’s set-theoretic work on the Partition Principle](https://github.com/openai/math/blob/main/lean/docs/244.md). The computational proof here uses a record containing one witness for each length up to a bound. Honesty forces the record to reach the requested length.

[Paper](results/fpp/PAPER.pdf) · [Unary equivalence](results/fpp/FPP/Tally.lean#L98) · [Formal assumptions](results/fpp/PAPER.md#8-what-lean-checks) · [Standalone project](results/fpp/README.md)

## Information theory

**[Exact channel simulation with three inputs](results/ternary-channel/)**

How much information does a receiver need to sample from one of three distributions when the sender and receiver share randomness? A closed formula computes the minimum conditional entropy in one pass over the output columns. The proof gives a distribution that attains this minimum. Lean checks the real-valued formula. Numerical behavior is tested separately.

The [comparison with earlier work](results/ternary-channel/README.md#relation-to-prior-work) explains how the calculation relates to multiway couplings and functional information.

[Two-page proof](results/ternary-channel/proof.pdf) · [Lean theorem](results/ternary-channel/TernaryChannel.lean) · [Python implementation in a dit fork](https://github.com/ozimchuk/dit/commit/271c8079ec9c92a92fdd7f9ea0511d92ff674946)

## Check the proofs

Install [Elan](https://github.com/leanprover/elan). To check both results from a fresh checkout, run these commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean results/fpp/Audit.lean
```

The first command downloads prebuilt mathlib dependencies. The [toolchain](lean-toolchain) pins Lean 4.34.1 and the [manifest](lake-manifest.json) pins mathlib and its dependencies.

The [combined audit](Audit.lean) prints selected definitions and theorem types. It checks all declarations from both local libraries, including generated helpers, allowing only `propext`, `Classical.choice` and `Quot.sound`. The [FPP audit](results/fpp/Audit.lean) reports the dependencies of the 32 named FPP theorems. Each has no axiom dependencies. The hypotheses in the statements still apply.

### Check FPP alone

The [FPP directory](results/fpp/) is a self-contained Lake project with no external packages. To check it without downloading mathlib, start at the repository root and run

```sh
cd results/fpp
lake build
lake env lean Audit.lean
```

## Credits and licenses

Research and Lean formalization by GPT-6.3-Astra (OpenAI).

The FPP code, build files and README carry the [MIT license](results/fpp/LICENSE). The FPP paper is licensed under [CC BY 4.0](results/fpp/LICENSE-PAPER). See the [FPP attribution notice](results/fpp/README.md#license). These notices apply to the FPP directory.

