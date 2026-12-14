# Twenty questions in set-theoretic topology

Michael Hrušák and Justin Tatch Moore, *Open Problems in Topology II* (2007), pp. 111–113. The introductory list uses local numbers 1–20. [SetTheoretic.lean](SetTheoretic.lean) treats restricted cases of four questions. The separate [D-space file](../13%20-%20On%20D-spaces/DSpaces.lean) develops the topic of Problem 14.

## What the proofs establish

- **1 and 6.** Start with an injection of the natural numbers into an infinite sequentially compact space. A strictly increasing subsequence converges and remains injective. This works for every first-countable compact space, with no homogeneity assumption. If the limit appears in the sequence, discard the initial segment through its unique occurrence.
- **13.** For a countable family of sequentially compact spaces, the product is sequentially compact and hence countably compact. Enumerate the coordinates, extracting a convergent subsequence at each step. The diagonal is strictly increasing and eventually lies in every chosen row arbitrarily far out. Coordinatewise convergence gives product convergence. The empty product is handled separately. For countable compactness, if no finite initial segment of an open cover sufficed, a point outside the first n sets at stage n would produce a sequence with no convergent subsequence.
- **16.** A Lindelöf countably compact space is compact. Therefore a candidate example must fail Lindelöfness. The proof explicitly enumerates a countable subcover and treats an empty subcover separately.

The definition of countable compactness uses sequences of open sets and a uniform finite cutoff. Every nonempty countable family can be enumerated with repetitions, and a finite set of indices is bounded in the natural numbers.

## Problem ledger

“Pending” identifies a missing result in this project. External evidence is distinguished from Lean verification. No global proof-status claim is implied by a pending entry.

| No. | Subject | Result or remaining obligation |
| --- | --- | --- |
| 1 | Efimov | Injective sequence proved for infinite sequentially compact spaces. The general compact Hausdorff dichotomy with βℕ is pending. |
| 2 | Sequential order | Pending. Decide existence of a uniform finite bound for compact sequential spaces. |
| 3 | Fremlin | Pending. Obtain a metric image with fibers of size at most two under compactness and perfect normality. |
| 4 | Gruenhage | Pending. Test the proposed basis for uncountable first-countable spaces using the three specified topologies on real sets. |
| 5 | van Douwen | Pending. Bound cellularity of compact homogeneous spaces by the continuum. |
| 6 | W. Rudin | The first-countable compact case follows from Problem 1 above. General homogeneity alone is pending. |
| 7 | Howes–Miščenko | Pending. Seek a normal linearly Lindelöf space failing Lindelöfness. |
| 8 | M. E. Rudin | Pending. The requested Dowker space must have size ℵ₁. The [December 2026 preprint](https://arxiv.org/abs/2612.09821) concerns size ℵ₂. |
| 9 | Malykhin | See [Chapter 23](../23%20-%20The%20metrization%20problem%20for%20Frechet%20groups/FrechetGroups.md) for the two consistency directions and the formal countable reduction. [Hrušák and Ramos-García](https://www.sciencedirect.com/science/article/pii/S0001870814001753) give a model of ZFC with the metrizability conclusion. No forcing argument is formalized here. |
| 10 | Arhangel’skiĭ | The chapter records CH examples. A ZFC construction of a nondiscrete extremally disconnected topological group is pending here. |
| 11 | Dow | Pending. Test separability of extremally disconnected continuous images of ℕ*. |
| 12 | Szymański | Pending. Decide the possible homeomorphism of the two indicated Stone–Čech remainders. |
| 13 | Scarborough–Stone | **No for Hausdorff spaces**, by the [formal counterexample in Chapter 29](../29%20-%20The%20Scarborough-Stone%20problem/Scarborough.lean). The countable index case is positive. For stronger separation assumptions, [Corral, Dow and Szeptycki, introduction](https://arxiv.org/pdf/2507.14973) discuss consistent counterexamples for arbitrary products and the further consistency question. |
| 14 | van Douwen | See [Chapter 13](../13%20-%20On%20D-spaces/DSpaces.md). [Tsaban’s preprint](https://arxiv.org/abs/2609.08039) reports a consistency result for regular Lindelöf non-D spaces. Its set theory is outside these proofs. |
| 15 | Ceder | Pending. Derive a σ-closure-preserving base from stratifiability or give a counterexample. |
| 16 | Nyikos | The non-Lindelöf obstruction is proved. Separable and first-countable are insufficient premises for the proof provided. The existence question remains untreated here. |
| 17 | Hušek | Pending. Deduce metrizability from compactness and a small diagonal, or give a counterexample. |
| 18 | van Mill–Wattel | Pending. Construct a compatible weaker order topology from a continuous weak selection. |
| 19 | Erdős–Shelah | Pending. Construct a completely separable maximal almost disjoint family of subsets of the natural numbers without auxiliary set theory. |
| 20 | Michael | Pending. Seek a Lindelöf factor whose product with the irrationals fails Lindelöfness. |

## Reproduction

Run `lean SetTheoretic.lean` in a Lean 4.24.0 environment with built Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` on the import path. The file includes axiom audits of the three sequence and product conclusions, the first-countable specialization and the compactness obstruction. They report only `propext`, `Classical.choice` and `Quot.sound`.
