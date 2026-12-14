# Weak bases and products

Chuan Liu and Yoshio Tanaka, [*Spaces and mappings: special networks*](https://www.sciencedirect.com/science/article/abs/pii/B9780444522085500041), pp. 23–34, in E. Pearl (ed.), *Open Problems in Topology II* (2007).

[Networks.lean](Networks.lean) gives two necessary and sufficient conditions for the square of a space, plus a conditional counterexample to Problem 9. The chapter assumes regular T₁ spaces and continuous surjections. Its k-spaces use the final topology from compact subsets, represented by Mathlib’s `CompactlyCoherentSpace`.

## Problem 9 · Weak bases and k-networks

**A negative answer follows under CH.** The topological implication is proved in Lean. The existence of the space under the continuum hypothesis (CH) is a literature input.

A weak base assigns to each point x a family B(x) of sets containing x, closed under binary intersections. A set U is open exactly when each x in U has some member of B(x) contained in U. Weak first countability requires one such assignment with countable local families.

Suppose X is compact Hausdorff and weakly first-countable but fails first countability. Choose countable local families as above. There must be a point x with some A in B(x) that fails to be a neighborhood of x. Otherwise the families would already be countable neighborhood bases.

At every point z, retain precisely the local members C for which either C ⊆ A or x lies outside the closure of C. At x intersect a proposed member with A. At any other point z use disjoint open neighborhoods of z and x to shrink the proposed member by the weak-base condition. The retained system is a weak base with countable local families. In any finite cover by retained sets, intersect the complements of the closures that miss x. The result is a neighborhood of x contained in A, a contradiction. Thus the retained family fails the k-network test on the whole compact space.

- `bad_weakBase_of_not_firstCountable` proves this conditional construction.
- `every_weakBase_kNetwork_iff` proves a finer criterion. On a Hausdorff space, every weak base is a k-network exactly when all its local members, for every weak base, are relative neighborhoods on each compact subset containing their center. The forward proof uses the same restriction. The reverse uses compactness to extract a finite cover by relative neighborhoods.

The example under CH is due to N. N. Jakovlev, cited on p. 27 and as [24] in the chapter. See also U. Abraham, I. Gorelic and I. Juhász, [*On Jakovlev spaces*](https://doi.org/10.1007/BF02771983), Israel J. Math. 152 (2006), 205–219, [institutional abstract](https://www.bgu.ac.il/en/researcher/uri-abraham/publications/350731409/). This argument does not construct an unconditional ZFC example.

## Problems 17(2) and 19(2) · Two criteria using only X

For a family of closed sets F(u) ⊆ X indexed by u ∈ X, allow empty values and write

$$
H(V)=\{u:F(u)\cap V\ne\varnothing\},\qquad
L(x)=\{y:\text{for every neighborhood }V\text{ of }y,\ x\in\overline{H(V)}\}.
$$

The criteria quantify over such families on X. They apply in particular to the spaces with point-countable k-networks in the chapter. Neither criterion requires a choice of network.

### 17(2) · Margin 106

For a regular T₁ k-space X, **X² is a k-space if and only if** every family F with H(K) closed for every compact K satisfies L(x) ⊆ F(x) for all x.

A pair (x,y) belongs to the closure of the graph exactly when y belongs to L(x), by the rectangle basis. Suppose compact hits are closed. To show the graph has closed intersection with a compact C in the square, take a pair in C off the graph. Choose a closed neighborhood V of y disjoint from F(x). The compact set K obtained by intersecting V with the second projection of C has x outside H(K). The complement of H(K) times V is a neighborhood missing the graph within C. Thus if the square is a k-space the whole graph is closed.

Conversely, take a set in the square having closed traces on all compact subsets. Its sections F(x) are closed by the k-space property of X applied to singleton-by-compact rectangles. For compact K and T, the set H(K) ∩ T is the first projection of its closed trace on T × K. This projection is compact and hence closed. Since X is a k-space, H(K) is closed. The criterion now gives closedness of the original set.

### 19(2) · Margin 110

For any X, **X² has countable tightness if and only if** for every family F and every y ∈ L(x) there is a countable D ⊆ X such that

$$
x\in\overline{D\cap H(V)}\quad\text{for every neighborhood }V\text{ of }y.
$$

One countable D must work for all V at once. In the forward direction project a countable witness in the graph onto the first coordinate. Conversely, for an arbitrary set in the square, close its individual fibers. This preserves hits of open sets. The criterion then restricts the first coordinate to a countable D while preserving the original closure point. Swap coordinates and apply the same argument to the restricted set. The surviving pairs lie in a product of two countable sets and still witness the original closure.

These are family-based equivalences. The first-countable or locally kω dichotomy in 17(1) and the metric-cover implication in 19(1) remain separate questions.

## Coverage by chapter number

“Pending” records work left in this development. It does not assert that a problem remains open in the literature. CP denotes closure-preserving and HCP denotes hereditarily closure-preserving.

| Problem | Margin | Result or outstanding obligation |
| --- | --- | --- |
| 1 | 82 | Pending. Obtain a compact-covering s-map from a metric space onto a Fréchet quotient s-image. |
| 2 | 83 | Pending. Produce a point-countable cs*-network assuming a Fréchet space with point-countable k-network and no closed uncountable fan Sω₁. |
| 3 | 84 | Pending. Obtain a closed countable-to-one metric representation from a Fréchet σ-locally finite ℵ₀-weak base. The quotient representation in [Liu, Lin and Li, Thm. 10](https://topology.nipissingu.ca/tp/reprints/v39/tp39014.pdf) lacks the required closedness. |
| 4 | 85 | Pending. Prove the Lašnev conclusion for Fréchet M₃ spaces with point-countable k-network. |
| 5 | 86 | Pending. Characterize closed images of g-metrizable spaces using the k-space and σ-HCP k-network assumptions. |
| 6 | 87 | Pending. Construct a σ-CP k-network from k-semistratifiability. |
| 7 | 88 | Pending. Upgrade the σ-locally countable k-network to an ℵ-space conclusion under both k assumptions. |
| 8 | 89–90 | Pending. Obtain a σ-locally countable weak base under the fan exclusion and a σ-CP weak base in the k-and-ℵ case. |
| 9 | 91 | Conditional counterexample and Hausdorff equivalence proved. The CH construction is external. |
| 10 | 92 | Pending. Test preservation of weak first countability by open closed maps, including compact domains. |
| 11 | 93 | Pending. Derive g-metrizability from a σ-compact-finite weak base. The [2024 survey, paragraph before Question 9](https://www.mdpi.com/2075-1680/13/10/728) still poses the underlying implication. |
| 12 | 94–95 | Pending. Determine the meta-Lindelöf and σ-space conclusions for the weak-base and k-network variants. |
| 13 | 96 | Pending. Establish k-semistratifiability or Gδ points from the σ-compact-finite weak base. |
| 14 | 97–100 | Pending. In the regular setting test closed Gδ sets, Gδ points, subparacompactness and the σ-space property for the specified quotient compact images. |
| 15 | 101–102 | Pending. Prove paracompactness or meta-Lindelöfness in the group and cover cases. |
| 16 | 103–104 | Pending. Prove metrizability for (a) the paracompact first-countable space and (b) the A-space group under their respective determining-cover assumptions. |
| 17 | 105–106 | (1) Pending. (2) Proved by `square_kspace_iff`. |
| 18 | 107–108 | Pending. Bound character given a symmetric square, and prove first countability given a symmetric countable power. |
| 19 | 109–110 | (1) Pending. (2) Proved by `square_countable_tightness_iff`. |

## Verification

The standalone file was checked with Lean 4.24.0 and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Run `lean Networks.lean` in that environment with the built Mathlib and dependency directories on `LEAN_PATH`. All four final declarations report only `propext`, `Classical.choice` and `Quot.sound`. No relative-consistency or novelty claim is part of the Lean file.
