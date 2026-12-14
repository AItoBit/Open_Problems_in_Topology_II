# Classical dimension theory

Vitalij A. Chatyrko, Chapter 57 (2007), starting at p. 625. The [Lean development](Chapter57.lean) proves the product theorem with a C-space factor discussed immediately before Question 22. Later papers answer Questions 6 and 17. Their constructions have not been formalized here.

## A product theorem for weak infinite dimensionality

A partition between disjoint closed A and B is the complement of the union of disjoint open neighborhoods of A and B. Requiring a sequence of such partitions to have empty total intersection is exactly the covering clause in `WeakInfinite`.

**Pair covers.** On a compact Hausdorff space X, weak infinite dimensionality is equivalent to the following property, called `TwoC` in the file. For each sequence of two-element open covers (Aₙ,Bₙ), choose disjoint open sets Uₙ ⊆ Aₙ and Vₙ ⊆ Bₙ whose combined union over n covers X. Empty sets and repeated entries are allowed.

* Apply the partition definition to the disjoint closed pairs (X ∖ Bₙ, X ∖ Aₙ). The two neighborhoods necessarily refine the corresponding open sets.
* Conversely, given disjoint closed pairs (Pₙ,Qₙ), use the open pairs (X ∖ Qₙ, X ∖ Pₙ). Shrink the combined selected open cover to a closed cover indexed the same way. To do this, choose a closed neighborhood inside a selected set at every point, take finitely many interiors covering X and group the closed neighborhoods by index. Unite each closed piece with the original closed set on its side. These enlarged closed pairs are still disjoint. Normality gives the desired disjoint open neighborhoods. Their union covers because the closed pieces cover.

**Product proof.** Assume X is compact and satisfies the pair-cover property. Suppose Y has property C, meaning that every sequence of open covers has a sequence of disjoint open refining families whose combined union covers Y.

1. Split a sequence of two-element open covers of X × Y into infinite blocks indexed by n, using a bijection of pairs of naturals with the naturals. For each y and n, solve the pair-cover problem on the slice over y in that block.
2. Pull the resulting open sets back by the first projection and intersect each with its assigned original open set. Within each pair, the two open sets remain disjoint. Their union over the block covers X × {y}. It therefore covers X × Wₙᵧ for an open neighborhood Wₙᵧ of y, since projection onto Y is closed when X is compact.
3. Apply property C to the sequence of covers by the Wₙᵧ. Combine disjoint members assigned to the same y in each block, obtaining disjoint Dₙᵧ ⊆ Wₙᵧ. Restrict each block's solutions to the corresponding cylinders X × Dₙᵧ and take unions over y. Disjointness persists within each pair, and every point is covered by one block.

This proves `product_two`. For compact Hausdorff factors, `weak_iff_two` then yields `product_weak`, the Hattori–Yamada special case in the chapter. The unrestricted Question 22 would require working with a second weakly infinite-dimensional factor. The proof uses property C on covers of unrestricted size at step 3.

## Question ledger

Here UID means equality of covering dimension, small inductive dimension and large inductive dimension. SM means separable metrizable. The chapter changes scope to SM spaces for Questions 18–24.

| Question | Margin | Scope or result |
| --- | --- | --- |
| 1 | 1317 | Maximum gap for cosmic spaces pending. [Charalambous](https://www.impan.pl/shop/en/publication/transaction/download/product/89231) gives gap one in ZFC. |
| 2 | 1318 | UID for arbitrary quotient images of SM spaces pending. |
| 3 | 1319 | Complete metric space with ind zero and Ind above one, including weight and ℕ-compactness variants, pending. |
| 4 | 1320 | UID for compact homogeneous quotients by closed subgroups without local compactness of the acting group pending. |
| 5 | 1321 | Compact examples with dimension triple (1,2,n) for each n ≥ 5 pending. |
| 6 | 1322 | **No.** [Charalambous and Krzempek](https://doi.org/10.4064/fm209-3-3) take n = 1 and α = β = 2 to give a chainable continuum of Dimensionsgrad 2. |
| 7 | 1323 | ZFC manifolds failing UID or with covering dimension different from manifold dimension pending. |
| 8 | 1324 | Compacta with Ind n covered by n closed Ind-one pieces for all n ≥ 4 pending. |
| 9 | 1325 | Prescribed first failure of the finite sum theorem for ind or Ind pending. |
| 10 | 1326 | Two Ind-zero subspaces with union of ind or Ind two, including normality, pending. |
| 11 | 1327 | Failure of decomposition into ind X + 1 subspaces of ind zero in the metric setting pending. |
| 12 | 1328 | Hereditarily normal finite-dimensional examples with the specified decomposition failures pending. |
| 13 | 1329–1330 | The compact ind-one case is excluded by the chapter's p. 630 bound with k = 1, giving product ind at most 2. Remaining cases pending. |
| 14 | 1331 | Covering dimension bound for a paracompact product pending. |
| 15 | 1332 | Finiteness of Ind for normal piecewise rectangular products of finite-Ind factors pending. |
| 16 | 1333 | Normal product of dim-zero factors with dim unequal to Ind pending. |
| 17 | 1334 | **Yes.** [Dranishnikov and Levin](https://arxiv.org/abs/1112.1974) disprove the proposed strengthened union bound even for a compact metric X. Their two pieces need not be compact. |
| 18 | 1335 | Small transfinite inductive dimension of all Smirnov compacta pending. |
| 19 | 1336 | Equality of both transfinite inductive dimensions at each countable ordinal in the SM class pending. Separable first-countable continua alone do not ensure metrizability. |
| 20 | 1337 | Minimum trind of compactifications in full generality pending. See [Chatyrko's compactification theorem](https://www.mscand.dk/article/download/13933/11933/33347). |
| 21 | 1338 | Prescribing the infinite-dimensional Bing-point set invariant in a hereditarily indecomposable continuum pending. The displayed equality between a set and n is ambiguous about the intended invariant. |
| 22 | 1339 | Lean proves the C-factor case. The product of two arbitrary weakly infinite-dimensional compacta remains outside this proof. |
| 23 | 1340 | Exact small inductive compactness degree of the cube with one open face removed for n ≥ 4 pending. |
| 24 | 1341 | SM examples with both compactness degrees one and deficiency n for all positive n pending. |

Pending describes the coverage of this development. Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean Chapter57.lean`. All three printed reports list only `propext`, `Classical.choice` and `Quot.sound`.
