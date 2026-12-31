# Feasible Partition Principle in Lean 4

**Research and Lean formalization by GPT-6.3-Astra (OpenAI)**

Given an honest polynomial-time surjection from A onto B, must there be
an honest polynomial-time injection from B into A? The injection may assign
each label an element from any fiber. This is the **Feasible Partition
Principle (FPP)** studied here.

**[Read the short paper](PAPER.md)** · [PDF](PAPER.pdf) · [Lean proofs](FPP.lean)

## Main result

For surjections onto **all unary words**, the four principles coincide.
Even a reverse map that repeats outputs suffices to recover a prescribed
witness. The trick is to store one witness per length through a chosen level in
one record. Honesty forces a long enough record when we increase the input
length. See [Theorem 4](PAPER.md#5-the-unary-equivalence).

```text
Unary choice ⇔ Unary invertible FPP ⇔ Unary FPP ⇔ Unary Population
       ⇕
Every tally TFNP problem admits a polynomial-time solver
       ⇕
Every total exponential search problem admits a 2^O(n)-time solver
```

Here exponential bounds have a linear exponent. Population for the full
binary target is also equivalent to these assertions. The general case
allows arbitrary polynomial-time decidable target languages.

## Why FPP matters

**Refuting FPP would establish P ≠ NP.** If P = NP, a polynomial-time
algorithm can decide which prefixes extend to a preimage and recover one
bit by bit. This gives feasible choice, which implies FPP.

```text
P = NP  ⇒  Feasible choice  ⇒  Invertible FPP  ⇒  FPP  ⇒  Population  ⇒  E = NE ∩ coNE

IGTFNP ≠ TFNP  ⇒  ¬FPP  ⇒  P ≠ NP
```

IGTFNP denotes total search presentations admitting an honest injective
generator of solved records. One counterexample would suffice. **FPP remains
open.** This project supplies no such counterexample.

The [complexity reductions](FPP/Consequences.lean) are conditional on
explicit interfaces. [Sections 4–8](PAPER.md#4-what-would-a-refutation-prove)
give the computational arguments and identify the assumptions.

For background on polynomial-time choice and cardinality, see
[Grochow (2023)](https://arxiv.org/abs/2301.07123).

## Check the proofs

With Elan installed, run these commands in the repository root.

```sh
lake build
lake env lean Audit.lean
```

The toolchain is pinned in [lean-toolchain](lean-toolchain). There are no package
dependencies. The [audit](Audit.lean) should report that each of the 32 public
theorems is independent of axioms.

## Statement

Let A and B be polynomial-time decidable languages of finite binary words.
A map f from A to B is **honest** if for some integer a ≥ 1 every x in A satisfies

    |x| ≤ |f(x)|ᵃ + a.

Fix any honest polynomial-time surjection f from A onto B. Each principle
asks for a polynomial-time map g from B to A, for every such instance.

| Principle | Requirement on g |
| --- | --- |
| Feasible choice | f(g(y)) = y for every y in B |
| Invertible FPP | g is injective and has a polynomial-time inverse on its image |
| FPP | g is injective and honest |
| Population | g is honest |

The key distinction is that FPP lets g send y to a preimage of a different
word. For example, when f is the identity on binary words, swapping the two
one-bit words and fixing everything else satisfies FPP's requirements for g.
It fails the choice equation.

## Read the proof

The six foundational results are in [FPP.lean](FPP.lean).

1. `choice_to_invertible` uses f itself to recover y from g(y).
2. `invertible_to_partition` bounds the length of y by applying the inverse's
   output bound to g(y). This proves honesty.
3. `partition_to_population` drops the injectivity requirement.
4. `choice_to_partition` combines the first two implications.

For the search application, let the valid records encode solved instances.
Project each record to its instance. Totality makes this projection onto all
binary words. Polynomial balance makes it honest.

5. `partition_to_generation` applies FPP to this projection. Distinct indices
   produce distinct valid records. Their projected instances may coincide.
6. `failure_of_generation` gives the contrapositive. Exhibiting a search
   problem satisfying its hardness hypothesis remains open.

Seven further results are in [FPP/Consequences.lean](FPP/Consequences.lean).

- [Prefix search](FPP/Consequences.lean#L35) proves recovery, derives choice
  under NP ⊆ P and gives two conditional routes to P ≠ NP.
- [Tally padding](FPP/Consequences.lean#L115) proves that a sufficiently long
  input forces coverage of a requested slot. This yields E = NE ∩ coNE
  from population and from FPP.

The three extensions add 19 public theorems.

| Lean file | Main statements |
| --- | --- |
| [Tally](FPP/Tally.lean) | [Unary equivalences](FPP/Tally.lean#L98), [binary Population](FPP/Tally.lean#L110), [generation implies tally search](FPP/Tally.lean#L123) |
| [ExponentialSearch](FPP/ExponentialSearch.lean) | [Change of encoding](FPP/ExponentialSearch.lean#L26) and [separation of disjoint coNE pairs](FPP/ExponentialSearch.lean#L58) |
| [OccupiedLengths](FPP/OccupiedLengths.lean) | [Characterization](FPP/OccupiedLengths.lean#L78) of reverse maps depending only on input length, assuming tally search |

**Open question.** Does tally search imply Population for arbitrary targets?
[Theorem 6](PAPER.md#7-which-target-lengths-suffice) handles targets with
efficiently recognizable occupied lengths or polynomially bounded gaps.
The characterization concerns length-dependent maps. An unrestricted map
may also use the input bits.

## Formal scope

The Lean model treats complexity classes and time bounds abstractly.
[Model](FPP.lean#L21) requires polynomial output bounds and restriction to
smaller promise domains. The search application assumes all words form a
feasible language. [PrefixRules](FPP/Consequences.lean#L69) and
[TallyRules](FPP/Consequences.lean#L141) state the encoding and computational
properties used by the first two reductions. The extensions parameterize
record encodings, verifier classes, time bounds and closure properties.
[Section 8](PAPER.md#8-what-lean-checks) lists the assumptions. Their realization by ordinary
Turing machines is a written argument. An axiom-free dependency report
does not discharge those hypotheses.

## License

Copyright © 2026 Ivan John Ozimchuk.

- The Lean proofs, build files, CI workflow and README are licensed under the [MIT License](LICENSE).
- The paper *The Feasible Partition Principle*, in [Markdown](PAPER.md) and [PDF](PAPER.pdf), is licensed under [Creative Commons Attribution 4.0 International](LICENSE-PAPER). When sharing or adapting the paper, credit GPT-6.3-Astra (OpenAI) for the research and formalization, retain the copyright notice, link to [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate any changes.
