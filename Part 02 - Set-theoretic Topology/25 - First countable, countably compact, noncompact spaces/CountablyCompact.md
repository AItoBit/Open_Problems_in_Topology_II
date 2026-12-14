# First countable, countably compact, noncompact spaces

Peter J. Nyikos, *Open Problems in Topology II* (2007), pp. 217–224.

[Lean source](CountablyCompact.lean) · Namespace `TopologyII.Nyikos`

**Problem 2 has a published affirmative answer.** The verified results here are the equivalence behind Problem 1 and its variant, a necessary condition in Problem 2, the CH case of Problem 8 and a reduction for Problem 9. They do not decide the remaining existence or consistency questions.

## Problems 1 and 1′ · margin number 454

A countable open cover is encoded as a sequence. A finite subcover can always be enlarged to an initial segment. An ω-bounded space is one in which each countable subset has compact closure.

The theorem `problem1_iff` identifies the existence of a separable, first countable, countably compact, noncompact Hausdorff space with the existence of a first countable, countably compact Hausdorff space failing ω-boundedness.

* In a separable ω-bounded space, the closure of a countable dense set is the entire space and is compact.
* Conversely take the noncompact closure of a countable set witnessing failure of ω-boundedness. This closed subspace is separable, first countable, Hausdorff and countably compact. For the last property extend each relatively open member of a countable cover to an ambient open set and add the complement of the closed subspace to each extension.

The assertion in 1′ inside the consistency operator is thus the negation of the existence assertion in 1. This proof supplies neither a ZFC example nor a consistency proof.

## Problem 2 · 455

L. F. Aurichi, [*Examples from trees, related to discrete subsets, pseudo-radiality and ω-boundedness*](https://doi.org/10.1016/j.topol.2008.09.015), *Topology and its Applications* **156** (2009), 775–782, reports a first countable ω-bounded space that fails strong ω-boundedness. The tree construction is outside this formalization.

The theorem `OmegaBounded.obstruction` proves that every such example must contain a nonseparable compact subspace. Indeed if all compact subspaces were separable, every σ-compact set would be contained in the closure of a countable set, by taking a countable union of countable dense sets. Its closure would then be a closed subspace of a compact set. The lemma `strong_of_small_compacts` only requires that each compact set be contained in a countable set's closure in the ambient space.

## Problems 3–7

| Problem | Scope and remaining question |
|---|---|
| 3(a,b) · 456–457 | No model is produced separating the failure of ω-boundedness in Problem 1 from its validity for all good spaces or for all locally compact first countable countably compact spaces. |
| 4 · 458 | Consistency of a countably compact manifold of weight greater than ω₁ is untreated. |
| 5 · 459 and 6 · 460 | A bound in 5 would work in 6. The verified inclusion `OmegaBounded.countablyCompact` follows by choosing a point outside each initial segment of a purported counterexample cover, then covering the compact closure of the chosen points by finitely many members. Neither cardinal bound is established. |
| 7 · 461 | Dropping zero-dimensionality from Theorem 3.2 leaves the forward construction valid. Deriving a cofinal Kurepa family of size κ from an arbitrary locally metrizable ω-bounded space of weight κ is untreated. |

## Problem 8 · 462

**Under CH there is a cofinal Kurepa family on the reals.** Here `kurepa_of_CH` takes the equality of the continuum and ℵ₁ as a hypothesis. The members are countably infinite as required on p. 222.

Choose a bijection $e:\mathbb R\to\omega_1$ and fix a countably infinite $A\subseteq\mathbb R$. Put

$$C_i=A\cup\{x:e(x)<i\},\qquad i<\omega_1.$$

Each member is countably infinite. Given countable $D$, take $x$ outside the countable set $D\cup\bigcup_{y\in D}C_{e(y)}$. Then $e(x)>e(y)$ for every $y\in D$, so $D\subseteq C_{e(x)}$. All later traces on $D$ equal $D$ and there are only countably many earlier indices. This verifies cofinality and the trace condition. The general case without CH is not decided by this argument.

## Problem 9 · 463

`CountablyCompact.separable_reduction` generalizes the observation on p. 223. Suppose that a countably compact space maps continuously onto a separable first countable Hausdorff space. Choose a lift of each point of a countable dense subset and take the closure of the lifts. This closed subspace is separable and countably compact. Its image is dense and closed, hence surjective.

For closedness, at any putative missing limit point take a decreasing countable neighborhood base $B_n$. The inverse images of the complements of $\overline{B_n}$ cover the domain by Hausdorff separation. An initial segment covers it by countable compactness, so the last neighborhood misses the image, a contradiction. This is `CountablyCompact.closed_range`.

For the interval target, scatteredness and regularity pass to the closed subspace. Thus one may restrict the search to separable spaces. No scattered countably compact T₃ example mapping onto the interval is constructed here.

The source prints the axioms of all ten theorems. Lean reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.
