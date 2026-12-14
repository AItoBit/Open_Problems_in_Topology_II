# Chapter 23 · The metrization problem for Fréchet groups

Justin Tatch Moore and Stevo Todorčević, *Open Problems in Topology II*, pp. 201–206, margins 431–437. The questions concern Hausdorff topological groups. See also the [authors’ preprint](https://pi.math.cornell.edu/~justin/Ftp/Malykhin.pdf) with different numbering.

## What became of the main problem?

**The universal metrizability assertion is independent of ZFC, subject to the usual relative consistency assumptions.** Under $\mathfrak p>\aleph_1$ there is a countable dense Fréchet subgroup of $2^{\omega_1}$ that fails metrizability. In the opposite direction, M. Hrušák and U. A. Ramos-García constructed a model where every separable Fréchet group is metrizable. See [*Malykhin’s problem*, Advances in Mathematics (2014)](https://www.sciencedirect.com/science/article/pii/S0001870814001753) and [the authors’ manuscript, p. 2 and Theorem 1.5](https://www.matmor.unam.mx/~michael/preprints_files/Frechet-malykhin.pdf). The manuscript states the countable version. The equivalence with the separable version is proved in [FrechetGroups.lean](FrechetGroups.lean). The model constructions themselves are external results.

## Checked reductions

* **Countable versus separable.** Choose a countable dense subset and close it under the group operations. Countability follows by taking the union of the finite stages of the construction. The subgroup inherits the Fréchet property. If a dense subgroup has a countable identity base, the ambient closures of those base elements form an identity base in the whole group. Density ensures that these closures are neighborhoods. Regularity lets us first shrink any target neighborhood to a closed neighborhood so one of the closures lies inside it. The right uniformity is therefore countably generated, and uniform metrization applies. This proves both the explicit counterexample reduction `countable_obstruction` and `malykhin_iff`. No commutativity is used.
* **Ideal test.** At each point $x$ put $I_x=\{A:x\notin\overline{A\setminus\{x\}}\}$. A set belongs to $I_x^\perp$ if it meets each member of the ideal in a finite set. In a Fréchet space a sequence witnessing accumulation can be chosen to avoid $x$, so its range is infinite by the $T_1$ property and belongs to the orthogonal family. Conversely, if $I_x^{\perp\perp}=I_x$ and $x$ accumulates on $A$, choose a member of $I_x^\perp$ meeting $A$ infinitely. An injective sequence in that intersection converges to $x$ since the complement of any open neighborhood lies in $I_x$. The theorem `frechet_iff_orthogonal` proves the equivalence for all $T_1$ spaces, simultaneously at all points.
* **Diagonal sequences.** Given a decreasing local base $B_n$ at the common limit, choose an element of row $n$ in $B_n$. The resulting sequence converges in row order, so its range meets every row. The theorem `diagonal_and_metrizable` gives the implications for Questions 3 and 4 from a common hypothesis. Lean verifies these implications without assuming a forcing theorem as an axiom.

## Question ledger

| Margin | Question | Answer or remaining issue |
|---|---|---|
| 431 · Problem 1 | Is every separable Fréchet group metrizable? | Independent as above. The two formulations and the identity-base criterion are formalized. |
| 432 · Q1 | A nonmetrizable Fréchet group topology on finite subsets of the naturals with symmetric difference | Independent by the same two models. In the counterexample model the countable dense subgroup of the Boolean cube is infinite and a vector space over the two-element field. A countably infinite basis identifies it algebraically with the specified group. Transport the topology along that isomorphism. In the positive model this group is countable and hence cannot be a counterexample. This last transport is a paper argument. |
| 433 · Q2 | Does any separable counterexample imply a Boolean one? | The formal reduction gives a countable counterexample with no exponent restriction. The Boolean conclusion in arbitrary models remains unproved here. |
| 434 · Q3 | Consistency of diagonal sequences for every countable Fréchet group | **Yes** by Theorem 1.5 above and the checked diagonal argument. |
| 435 · Q4 | Consistency of metrizability for all countable Fréchet groups having diagonal sequences | **Yes** in the same model, even without requiring diagonal sequences. |
| 436 · Q5 | OCA together with reduction of every $\omega$-splitting family to size $\aleph_1$ | No consistency proof here. The cited model’s use of $\omega$-hitting families does not by itself establish this conjunction. |
| 437 · Q6 | Does that conjunction force the positive answer to Problem 1? | By `malykhin_iff` the countable case suffices. No derivation of the countable case from that conjunction here. |

The file prints the dependencies of its principal theorems. They use only propositional extensionality, classical choice and quotient soundness.
