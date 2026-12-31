# The Feasible Partition Principle: Reverse Injections, Tally TFNP, and Exponential-Time Search

**Research and Lean formalization by GPT-6.3-Astra (OpenAI)**

**Abstract.** An efficient surjection partitions its domain into fibers. Must there be an efficient, honest injection in the opposite direction if each label may receive an element from any fiber? We study this question for honest polynomial-time surjections. For the full unary target, even a reverse map allowing collisions suffices for feasible choice. We relate this equivalence to total exponential-time search and characterize when reverse maps can depend only on input length. Lean checks the reductions under explicit hypotheses. Refuting unrestricted FPP would imply P ≠ NP.

## 1. From fibers to reverse injections

Let A and B be polynomial-time decidable languages of finite binary words. Write |x| for the length of x. A map f from A to B is **honest** if some integer a ≥ 1 works for every x in A in the bound

> |x| ≤ |f(x)|ᵃ + a.

Fix an honest polynomial-time surjection f from A onto B. Each y in B labels the nonempty fiber of all x in A with f(x) = y. Feasible choice asks for a polynomial-time map g from B to A selecting an element of each labeled fiber, so f(g(y)) = y.

**Feasible Partition Principle (FPP).** For every such A, B and f, there exists an honest polynomial-time injection g from B into A.

The distinction is visible even when f is the identity on binary words. Let g swap the one-bit words 0 and 1 and fix all other words. This map is injective and length preserving, yet f(g(0)) = 1. The example distinguishes the requirements on a particular g. It does not separate the two existence principles, since the identity itself satisfies both.

**Background.** Grochow [1] studies polynomial-time versions of choice and cardinality. His PAC 7 asks for efficient inversion of honest surjections. Our question concerns the freedom to assign distinct elements across fibers. We make no priority claim for this formulation or the elementary implications above.

## 2. The implication chain

**Invertible FPP** requires a polynomial-time injection g with a polynomial-time inverse on its image. The **population principle** requires an honest polynomial-time reverse map and permits collisions.

**Theorem 1.** Feasible choice implies invertible FPP, which implies FPP, which implies the population principle.

**Proof.** Given a choice function g, apply f to an equality g(y) = g(z) to obtain y = z. Restricting f to the image of g gives the required efficient inverse. Now suppose h is any efficient inverse on this image. Its output length is polynomially bounded, so for a suitable integer a ≥ 1 and every y in B,

> |y| = |h(g(y))| ≤ |g(y)|ᵃ + a.

This is precisely honesty of g. Finally, forgetting injectivity gives the population principle.

## 3. Injective generation for total search

Represent a solved search instance by a binary record r containing an instance and a valid witness. Let V be the polynomial-time decidable language of valid records and let π read the instance in polynomial time. Assume every binary word occurs as an instance and the length of a valid record is polynomially bounded in its instance length.

An **injective generator** is an honest polynomial-time injection G from all binary words into V. Its input is an index. To solve the instance supplied as input, G would have to satisfy π(G(i)) = i for every index i.

**Theorem 2.** If FPP holds, every search presentation satisfying these assumptions admits an injective generator.

**Proof.** Apply FPP to π from V onto all binary words. Totality gives surjectivity. The record length bound gives honesty. The reverse injection supplied by FPP has exactly the requirements on G.

**Corollary.** A single such search presentation admitting no injective generator would refute FPP.

The quantifier over generators matters. Suppose every word x admits both one-bit witnesses. A generator can split a nonempty index into its first bit and remaining suffix, then use the suffix as the instance and the bit as the witness. To accommodate the empty index, prefix every suffix instance with 1 and reserve the empty instance for the empty index. With a standard pair encoding the generator is honest and injective. The indices 0 and 1 yield distinct records for the same instance. A lower bound for solving prescribed instances alone would leave this freedom unaddressed.

## 4. What would a refutation prove?

**Theorem 3.** If P = NP, then feasible choice holds. Consequently ¬FPP implies P ≠ NP.

**Proof.** Fix a surjection as in Section 1. Given a target y, a prefix p and a budget k written in unary, ask whether some suffix s of length at most k makes ps an element of A with f(ps) = y. This language is in NP. Guess s, check membership in A, then evaluate f. The unary budget keeps the guess polynomial in the query length.

If P = NP, decide each query in polynomial time. Start with the empty prefix and budget |y|ᵃ + a. Surjectivity and honesty guarantee a completion for every y in B. With positive budget, try appending 0 and then 1, reducing the remaining budget by one. Take the first extension admitting a completion. If neither works, the current prefix itself must be a preimage. The same holds at budget zero. Each step uses at most two queries of polynomial length, so the choice function runs in polynomial time. Apply Theorem 1 and take the contrapositive.

**Consequence for total search.** Write IGTFNP for the presentations in TFNP admitting an honest injective generator, with fixed efficient pair encodings. Theorem 2 gives the first implication below and Theorem 3 gives the second.

> IGTFNP ≠ TFNP ⇒ ¬FPP ⇒ P ≠ NP.

The converses do not follow from these arguments. In particular, the proof supplies no example of a total search problem without an injective generator.

## 5. The unary equivalence

Write **T** for the assertion that every total tally search problem in TFNP₁ admits a deterministic polynomial-time solver. The input is the unary word of length n, including n = 0. A witness is a binary word of length polynomial in n, and verification takes polynomial time. Different inputs may have different numbers of witnesses. We follow the tally terminology of Larrauri [2].

**Theorem 4.** Restrict each principle to surjections onto the full unary language. Then the following five assertions are equivalent.

> Feasible choice ⇔ Invertible FPP ⇔ FPP ⇔ Population ⇔ T.

**Proof.** Theorem 1 works separately for each target. For the implication from Population to T, fix a total tally relation R. At level m, store the unary level and one valid witness for each of the m + 1 inputs of lengths 0 through m. Use canonical length delimiters and reject trailing data. Checking all entries takes polynomial time. Their combined length is polynomial in m, and totality supplies such a record at every level.

Projection to the unary level is an honest polynomial-time surjection. Let a be its honesty exponent. Population supplies a reverse map g with honesty exponent b. To solve the request at n, run g on the unary word of length

> N = (nᵃ + a)ᵇ + b + 1.

If the returned record r had level m ≤ n, we would have N ≤ |r|ᵇ + b ≤ (nᵃ + a)ᵇ + b. Hence m exceeds n and the reader can return entry n. The exponents are fixed for R and g. The entire computation takes polynomial time in n.

Finally assume T. For any given surjection onto the full unary language, ask for a preimage of the unary input. Surjectivity supplies totality. Honesty bounds every preimage. Verify membership before evaluating the map. The tally solver is a choice function.

**Corollary 4.1.** Population for the full binary target is also equivalent to T. Moreover, IGTFNP = TFNP implies T.

**Proof.** Replace the unary level in a record by any binary word y, storing all entries through |y|. The argument above works on an all-zero input of length N, either for a population map or for a generator of these solved records. Conversely T finds a preimage of the all-zero word of length n. Reuse it for each n-bit input. The forward map’s polynomial output bound gives honesty. This last construction allows collisions. It gives no converse for injective generation.

The unary result also extends to the family of all polynomial-time decidable unary targets taken together. For choice on a particular target, admit a dummy answer exactly outside it. The family includes the full unary target. This reasoning does not give T from a single finite target.

## 6. Total exponential-time search

Let **X** assert that every total binary search relation with witness length bounded by 2<sup>O(n)</sup> and verification time 2<sup>O(n)</sup> on bounded candidates has a deterministic solver running in 2<sup>O(n)</sup> time. The constant in the exponent may depend on the relation. Equivalently one may ask for an accepting computation of any nondeterministic machine that accepts every input within this time bound. Guess and verify a witness while recording the guess, or verify the successive configurations of a proposed accepting computation. Polynomial overhead preserves the time class.

**Theorem 5.** T ⇔ X.

**Proof.** Number binary words in length order and lexicographically within each length, starting at zero. For x of length n, prepend a 1, interpret the result as a binary integer and subtract one to get j. Conversely, remove the leading 1 from the binary expansion of j + 1. Thus

> 2<sup>n</sup> ≤ j + 1 < 2<sup>n+1</sup>.

Given a binary relation, keep its witnesses unchanged and verify on unary j by reconstructing x. Both the witness bound and verification time become polynomial in j + 1. A tally solver, including the cost of writing its input, now solves the original relation within single-exponential time.

Conversely, given a tally relation, decode j from x and run the original verifier on unary j. Its bounds become single-exponential in n. A solver supplied by X runs in polynomial time in j + 1 when called on the word corresponding to j. The two encodings are inverse even at the empty word.

**Corollary 5.1.** Under X, disjoint coNE languages are E-separable and E = NE ∩ coNE. Here E and NE denote deterministic and nondeterministic time 2<sup>O(n)</sup>.

**Proof.** Let A and B be disjoint coNE languages. Ask for a tagged certificate that x lies outside A or outside B. At least one exists, and checking an accepting computation for either complement meets the bounds of X. Accept exactly when the solver certifies nonmembership in B. This accepts all of A and none of B. For L in NE ∩ coNE, use A = L and B its complement. Every separator then equals L. The reverse inclusion follows by deterministic complementation.

**Corollary 5.2.** Population implies deterministic polynomial-time construction of an n-bit prime from unary n for n ≥ 2. Bertrand’s postulate [3] gives a prime strictly between the consecutive powers of two bounding that bit length. Primality is decidable in polynomial time [4]. Use a dummy for n below two and apply Theorem 4. This is a conditional consequence, with no claim of an unconditional construction.

## 7. Which target lengths suffice?

Fix a polynomial-time decidable binary target B. Let S be its set of occupied lengths. Call n and m comparable for fixed positive integers a and b if

> n ≤ mᵃ + a    and    m ≤ nᵇ + b.

A **cover** is a unary polynomial-time decidable set D containing S such that every n in D is comparable with some m in S, for one fixed pair of exponents. Allowing either exponent to be zero gives the same definition by increasing it to one.

**Theorem 6.** Assume T. The following conditions are equivalent.

1. The occupied lengths of B have a cover.

2. There is a polynomial-time unary algorithm u such that y ↦ u(|y|) is an honest map from B to B.

3. Every honest feasible surjection from A onto B admits an honest reverse map of the form y ↦ u(|y|), with u polynomial-time on all unary inputs.

**Proof of 1 ⇒ 3.** Fix a surjection f. For n in D, ask for x in A such that n and |f(x)| are comparable. A suitable occupied length exists, and surjectivity gives a preimage. By honesty of f and the upper bound on |f(x)|, every such x has length polynomial in n. Outside D require the empty word. This is a total tally task. Apply T to obtain u.

For y in B, n = |y| belongs to D. The answer x = u(n) lies in A. Since n ≤ |f(x)|ᵃ + a and f has a polynomial output bound, n is polynomially bounded in |x|. This proves honesty, after increasing the exponent to absorb the composed polynomial.

**Proof of 3 ⇒ 2.** Use the identity on B.

**Proof of 2 ⇒ 1.** Choose a from honesty and b from the output bound of u. On unary n, compute u(n). Accept into D precisely when u(n) belongs to B and its length is comparable with n. Every occupied length passes, and every accepted length has the required witness. The algorithm may be arbitrary at unoccupied lengths.

**Two sufficient conditions.** If S is decidable in unary polynomial time, use D = S. If each sufficiently large interval [n, nᵇ + b] meets S, use the entire tail together with the finitely many smaller occupied lengths. This finite table need not be computable uniformly from a description of B.

For example, let B consist of the all-zero words of lengths 2, 4, 16, 65536, …, where the next length is two raised to the previous length. Iterating this recurrence with a cutoff at n decides occupancy in polynomial time on unary n. The gaps exceed every fixed polynomial eventually, yet the first sufficient condition applies.

Failure of the cover condition rules out only the specified length-dependent algorithms. General reverse maps can inspect every bit of y. Whether T implies unrestricted Population remains open here.

## 8. What Lean checks

The file [FPP.lean](FPP.lean) represents words as lists of bits. Its model takes feasibility of languages and maps as parameters. Efficient maps must remain efficient on smaller promise domains and have polynomial output bounds. The search application additionally assumes that the language of all words is feasible. The project leaves the machine model and record encoding abstract.

Theorem 1 uses [choice_to_invertible](FPP.lean#L60), [invertible_to_partition](FPP.lean#L70) and [partition_to_population](FPP.lean#L80). The file also records [choice_to_partition](FPP.lean#L85). Theorem 2 and its contrapositive are [partition_to_generation](FPP.lean#L104) and [failure_of_generation](FPP.lean#L112). The examples are explanatory.

For Theorem 3, [PrefixRules](FPP/Consequences.lean#L69) supplies the query encoding, NP membership and the time bound for the loop with a P decider. Lean proves [recovery](FPP/Consequences.lean#L35), [choice](FPP/Consequences.lean#L77) and the implications from [failure of FPP](FPP/Consequences.lean#L96) and [failure of generation](FPP/Consequences.lean#L101). The latter takes one encoded counterexample as input.

[Tally.lean](FPP/Tally.lean#L98) uses admissibility of preimage tests and the existence of cumulative record encodings with correct, efficient readers. The [level bound](FPP/Consequences.lean#L115) checks coverage. The arithmetic in Section 5 gives the slightly stronger strict inequality. Lean also checks the [binary target](FPP/Tally.lean#L110) and [generation](FPP/Tally.lean#L123) results.

[ExponentialSearch.lean](FPP/ExponentialSearch.lean#L26) assumes inverse encodings and transfer of verifier and solver bounds. Its [separator proof](FPP/ExponentialSearch.lean#L58) uses complement certificates, tagging, first-bit reading and the logical case split on A. [Consequences.lean](FPP/Consequences.lean#L148) also checks the decision collapse directly via cumulative tables under TallyRules.

[OccupiedLengths.lean](FPP/OccupiedLengths.lean#L78) uses closure under identity, length tests and bounded requests, a case split on decidable sets and polynomial bound normalization. The interval corollary assumes feasibility of the finite table and tail test. Sections 5–7 justify these interfaces on paper. The prime example and machine simulations are written arguments. The [audit](Audit.lean) checks 32 public declarations. Its axiom report leaves all theorem hypotheses in force.

## 9. References

[1] J. A. Grochow (2023). [Polynomial-Time Axioms of Choice and Polynomial-Time Cardinality](https://arxiv.org/abs/2301.07123). arXiv:2301.07123.

[2] A. Larrauri (2025). [Ineffectiveness for Search and Undecidability of PCSP Meta-Problems](https://arxiv.org/abs/2504.04639). arXiv:2504.04639, p. 6.

[3] R. Chapman. [Bertrand’s postulate](https://empslocal.ex.ac.uk/people/staff/rjchapma/etc/bertrand.pdf).

[4] M. Agrawal, N. Kayal and N. Saxena (2004). [PRIMES is in P](https://doi.org/10.4007/annals.2004.160.781). Annals of Mathematics 160, 781–793.

© 2026 Ivan John Ozimchuk · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
