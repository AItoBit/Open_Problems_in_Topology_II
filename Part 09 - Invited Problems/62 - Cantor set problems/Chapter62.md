# Cantor set problems

Dennis J. Garity and Dušan Repovš, *Open Problems in Topology II* (2007), pp. 675–678.

[Lean source](Chapter62.lean) · Namespace `TopologyII.CantorEmbeddings`

**Rigid Cantor sets can have different Hausdorff dimensions, even within a single ambient equivalence class.** Full ambient dimension also occurs for both rigid and nonrigid Cantor sets, and for Cantor sets of different genera. These give affirmative existence answers to Questions 11 and 13 and show why dimension alone cannot classify rigidity or genus. The construction below uses two geometric arguments on paper. Lean verifies intermediate steps and their consequences, with the remaining geometric inputs explicit.

## Ambient changes of dimension

Work in the sup metric on $\mathbb R^n$. This and the Euclidean metric are bi-Lipschitz equivalent, so either computes the same Hausdorff dimension. By a similarity put the given Cantor set $C$ in the interior of the unit cube. It is closed with empty interior because it is totally disconnected.

### Full dimension

Choose an atomless probability measure $\nu$ on $C$, for example by transporting fair coin measure from binary sequence space. Regard it as a measure on the cube and take $\mu=(\lambda+\nu)/2$ where $\lambda$ is volume on the unit cube. Both $\mu$ and $\lambda$ are atomless, positive on every nonempty relatively open set, and give the boundary zero measure. By the [von Neumann–Oxtoby–Ulam theorem, stated on p. 169 here](https://sidneymorris.net/Morris69.pdf), a homeomorphism fixing the boundary carries $\mu$ to $\lambda$. Extend it by the identity off the cube. Then $\lambda(h(C))=\mu(C)\ge1/2$, so the image has Hausdorff dimension $n$.

### A realization of dimension strictly below $n$

Fix $n-1<s<n$. For instance take $s=5/2$ in dimension three. Let $P$ be the product of $n$ copies of the group of increasing homeomorphisms of $[0,1]$, acting coordinatewise. Extend each coordinate map by the identity outside its interval, giving ambient homeomorphisms. Use the maximum of the uniform distances of maps and inverses. This metric is complete because uniform limits of a Cauchy sequence and of its inverse sequence are mutually inverse by uniform continuity of the limits. Thus $P$ is Baire.

For $r>0$ require $h(C)$ to have a finite open cover by sets of diameter at most $r$ whose total $s$-cost, the sum of their diameters to the power $s$, is at most 1. This condition is open in $P$ by compactness, retaining the chosen cover.

It is dense for the following reason.

1. Start at $h_0\in P$. Divide each coordinate interval into $m$ equal cells. Postcomposing by maps preserving each cell changes the uniform map distance by at most $1/m$ and the inverse distance by at most the modulus of continuity of $h_0^{-1}$ at $1/m$. Choose $m$ large enough for the prescribed neighborhood.
2. Select one interior coordinate in every cell of each axis, simultaneously avoiding $h_0(C)$ at every grid vertex formed by selecting one cell on each axis. For each of the finitely many vertex choices the evaluation map from arrays of coordinates to $\mathbb R^n$ is a continuous open projection. The inverse image of the dense open complement of $h_0(C)$ is dense open. Intersect these finitely many sets and impose the open cell constraints. Closedness permits replacing each selected coordinate by a short closed interval around it so that all the resulting product boxes still miss $h_0(C)$.
3. For $0<\delta<1/(2m)$ stretch each short interval linearly onto the part of its cell left after trimming $\delta$ from both ends. Extend linearly over both remaining pieces while fixing the cell endpoints. These coordinate homeomorphisms send $h_0(C)$ into the union of the $\delta$-neighborhoods of the grid hyperplanes.
4. There are $n(m+1)$ hyperplanes. Within the unit cube the strip around each can be covered by at most $\lceil1/\delta\rceil^{n-1}$ open boxes of sup diameter at most $4\delta$, by dividing the tangential directions into cells of length at most $\delta$ and enlarging slightly. The total cost is bounded by
   $$n(m+1)\lceil1/\delta\rceil^{n-1}(4\delta)^s.$$
   With $m$ fixed this tends to zero as $\delta$ decreases. Choose $\delta$ making the cost at most 1 and $4\delta\le r$.

Intersect the resulting dense open sets at scales $r=1,1/2,1/3,\ldots$. The common realization has finite Hausdorff $s$-measure and thus dimension at most $s<n$.

### Consequences for Questions 11 and 13 · 1454–1455, 1457–1458

Rigidity is preserved under ambient homeomorphisms by conjugation. Start with a rigid genus-one Cantor set in three-space from [Garity, Repovš and Wright](https://arxiv.org/abs/1411.3514). The two constructions give rigid ambient copies with different Hausdorff dimensions. Conversely the standard middle-thirds set has a nontrivial ambient symmetry by reflection. Its full-dimensional image remains nonrigid. This and a full-dimensional rigid image both have dimension 3.

The standard Cantor set has genus zero, as witnessed by the usual nested disjoint ball neighborhoods of its intervals. Ambient homeomorphisms take defining sequences to defining sequences and preserve handlebody genus. Thus the tame and genus-one examples retain their different genera at equal Hausdorff dimension. These examples do not give a complete description of all possible dimension and genus pairs.

### Lean verification boundary

* `Rigid.image` and `rigid_image_iff` verify conjugation in arbitrary ambient spaces.
* `avoiding_grid` proves simultaneous coordinate selection, accounting for shared coordinates. `cheap_open`, `cheap_dim` and `thin_realization` verify openness, the Hausdorff estimate and the Baire step under the stated density input.
* `full_dimension`, `different_dimensions` and `same_dimension` verify the measure-to-dimension calculation and the rigidity consequences given the realizations.

The piecewise linear stretching and box count, completeness of the parameter group, measure transport theorem, genus invariance and starting examples remain on paper or in the cited literature. Lean reported only subsets of `propext`, `Classical.choice` and `Quot.sound` for the nine checked theorems.

## Other questions

| Question | Answer or limit |
|---|---|
| 1–4 · 1444–1447 | The ambient changes above do not establish strong homogeneity, geometric self-similarity, Lipschitz homogeneity or all prescribed dimensions for wild sets in higher dimensions. |
| 5–6 · 1448–1449 | Yes. [Garity, Repovš and Wright, *Simply connected open 3-manifolds with rigid genus one ends*](https://arxiv.org/abs/1411.3514) construct rigid generalized Bing–Whitehead Cantor sets with simply connected complement and genus one. A genus-one defining sequence bounds local genus by one everywhere. |
| 7 · 1450 | [Garity, Repovš, Wright and Željko, Theorem 2.5 and Remark 2.6](https://arxiv.org/pdf/0810.3431#page=5) give the precise test for the classical Bing–Whitehead coding. Equivalence requires initial segments with equal total numbers of Bing stages and matching remaining tails after those cuts. Disagreement after every such alignment obstructs equivalence. |
| 8–9 · 1451–1452 | No complete knot-theoretic or local genus classification. |
| 10 · 1453 | Total volume cannot distinguish **complete** hyperbolic complements. A [finite-volume orientable hyperbolic 3-manifold has a compact core and finitely many cusp ends](https://www.ux1.eiu.edu/~gslakeland/reidclassnotes.pdf#page=56). Partition the Cantor set into more nonempty clopen pieces than the number of ends and surround them by disjoint open sets. The complement of their union is compact in the manifold. Beyond a sufficiently large truncated core each connected cusp tail lies in one of these open sets. Every piece must meet the closure of some tail, since the core is compact away from the Cantor set and the manifold is dense. This is impossible. Thus any such complete volume is infinite. |
| 12 · 1456 | A minimum among rigid examples is not established by the upper bound. |
| 14 · 1459 | Yes. The uncountably many inequivalent rigid examples in the paper cited for 5–6 all have trivial complement fundamental group. |
| 15 · 1460 | The examples realize the trivial group. No classification of realizable groups is given. |
