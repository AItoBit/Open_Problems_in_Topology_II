# A countably compact countable union of D-spaces is compact

**Question 10, margin 345, has an affirmative answer.** In [DSpaces.lean](DSpaces.lean), `compact_of_countablyCompact_countable_union_dSpaces` proves that a countably compact T₁ space covered by countably many D subspaces is compact. The subspaces can overlap and need not be closed.

This formalizes a known result. See L.-X. Peng, [*A note on D-spaces and infinite unions*, Theorem 2](https://doi.org/10.1016/j.topol.2007.01.020), *Topology and its Applications* 154 (2007), 2223–2227. G. Gruenhage’s [*A survey of D-spaces*, Theorem 5.5](https://webhome.auburn.edu/~gruengf/papers/dsurv7.pdf) also credits Juhász and Szentmiklóssy. The proof here uses countably many choices of closed subspaces to minimize the set of occupied layers.

## Proof of Question 10

Write X as the union of D subspaces Sₙ. First take an increasing open cover Uᵢ indexed by a nonempty well-order. Suppose no single member covers X. Call a closed set F *unbounded* if no Uᵢ contains it.

1. **Minimize the layers met.** Start with X. At stage n, pass to a closed unbounded subset missing Sₙ if one exists. Otherwise keep the current set. The intersection F is unbounded. Indeed, for each fixed i, subtracting Uᵢ from the decreasing sequence leaves nonempty closed sets. Countable compactness supplies a point in their intersection. By construction every closed unbounded subset of F must meet every Sₙ met by F.
2. **Bound a layer.** Fix n with F ∩ Sₙ nonempty. Let r(x) be the least i with x ∈ Uᵢ. On Sₙ assign the relative neighborhoods Uᵣ₍ₓ₎ on F and the complement of F elsewhere. By the D property the chosen centers in F form a set D closed discrete relative to Sₙ and their neighborhoods cover F ∩ Sₙ.
3. **Bound the centers.** The accumulation points of D form a closed subset of F missing Sₙ. T₁ ensures this derived set is closed. By Step 1 it lies in some Uᵢ. The centers outside Uᵢ are then closed discrete in X, hence finite by countable compactness. Inside Uᵢ their ranks are at most i. The finitely many remaining ranks have a common bound as well. This bounds F ∩ Sₙ by a cover member.
4. **Reach a contradiction.** Take successive finite maxima of the layer bounds. Subtract the corresponding increasing open sets from F. These nonempty closed sets decrease to the empty set, contrary to countable compactness.
5. **Pass to arbitrary covers.** Well-order an arbitrary open cover and apply the result to its increasing initial unions Wᵢ. A closed subset of Wᵢ has a finite subcover by induction on i. Remove the i-th open set. The closed remainder is covered by the earlier Wⱼ. Adjoin its open complement to each earlier Wⱼ and apply Step 4 to get one earlier bound, then use induction. Start with a bound for X. The proof handles the empty cover separately.

## Further verified results

The Lean predicates are checked against the definitions in Todd Eisworth’s *On D-spaces*, pp. 129–134. The equivalence `closedDiscrete_iff` gives closedness plus open isolating sets. The equivalence `countablyCompact_iff` converts decreasing closed sets to countable open covers with a finite initial subcover.

- `compact_dSpace` proves the compact T₁ case by picking finitely many centers.
- `dSpace_of_closed_prefixes` proves the D property for a countable union of D subspaces if every finite initial union is closed. Recursively choose centers only outside the neighborhoods of earlier centers. The remaining part of each new layer is closed, so its selected centers are closed discrete in X. At any point a neighborhood covered at a finite stage excludes all later centers.
- `sigmaCompact_dSpace` applies this result to a monotone compact covering of a Hausdorff space.

## Results and limitations

Boaz Tsaban’s [2026 preprint](https://arxiv.org/abs/2609.08039) reports a consistent regular Lindelöf non-D space. The consequences below use this **external consistency result**, whose forcing construction has not been formalized here. A regular T₁ Lindelöf space is normal, Tychonoff and paracompact. A locally finite open refinement is point-finite and hence also witnesses the weak θ condition. A countable subcover gives a σ-disjoint refinement by taking one member per layer.

| Question | Margin | Coverage |
| --- | --- | --- |
| 1 | 336 | Hausdorff σ-compact case verified. The cited consistency result gives a negative instance for regular Lindelöf spaces. It does not by itself supply the hereditary version. |
| 2 | 337 | A consistent negative instance follows by paracompactness as above. |
| 3 | 338 | The same example is consistently metacompact and non-D. No unconditional example is constructed here. |
| 4 | 339 | The same example gives a consistent negative instance for countably metacompact weakly θ-refinable Tychonoff spaces. |
| 5 | 340 | Pending for arbitrary metrizable layers. In this context σ-metrizable allows nonclosed layers, so the closed-prefix theorem alone is insufficient. |
| 6 | 341 | The same example gives a consistent negative instance for screenable Tychonoff spaces. |
| 7 | 342 | Pending. The equality of Lindelöf number and extent must hold on every subspace. |
| 8 | 343 | Pending for the pointwise function space Cₚ(X) under the stated Lindelöf assumption. |
| 9 | 344 | Verified when one of the two D subspaces is closed, by taking it first and repeating the other layer. [Soukup and Szeptycki](https://doi.org/10.4064/fm220-2-3) give a Hausdorff counterexample under ◇. Their separation assumption does not establish a regular counterexample. |
| 10 | 345 | **Proved in Lean** under T₁ with the original unrestricted countable cover by D subspaces. |

## Verification

Run `lean DSpaces.lean` with Lean 4.24.0 and compiled Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` on the import path. All six printed dependency reports contain only `propext`, `Classical.choice` and `Quot.sound`.
