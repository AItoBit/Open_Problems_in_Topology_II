# Chapter 36 · Half-homogeneous continua

S. B. Nadler, Jr., *Open Problems in Topology II* (2007), pp. 335–344.

## Intrinsic conditions for Problems 3.6, 3.8 and 3.9

The tests use only points and distances of a compact metric space $X$. Choose any compatible metric. Their truth is independent of that choice by the equivalence proved below. They give necessary and sufficient conditions, although the infinitely many tests need not constitute a terminating algorithm.

For prescribed pairs $D\subseteq X\times X$, write $M(D)$ for the following property. There is a function $m:(0,\infty)\to(0,\infty)$ such that for every finite sample $A\subseteq X$ and every finite set $E$ of positive tolerances, one can choose two points $v_a,w_a\in X$ for each $a\in A$. Require $v_a=b$ whenever $(a,b)\in D$. For every $a,b\in A$ and $e\in E$ require all four bounds below, with $d_0=m(e)$.

| Hypothesis | Required bound |
|---|---|
| $d(a,b)<d_0$ | $d(v_a,v_b)\le e$ |
| $d(a,b)<d_0$ | $d(w_a,w_b)\le e$ |
| $d(v_a,b)<d_0$ | $d(a,w_b)\le e$ |
| $d(a,w_b)<d_0$ | $d(v_a,b)\le e$ |

Only the scale function must be shared between samples. No prior homeomorphisms or coherent assignments are required.

* **3.6**. For a compactified ray with remainder $R$, the remainder is an orbit exactly when some $x\in X$ satisfies $R=\{y:M(\{(x,y)\})\}$. This is the equivalent remainder formulation given in the chapter.
* **3.9**. The space is 2-homogeneous at $p$ exactly when $M(\{(p,p),(x,y)\})$ holds for every $x,y\ne p$. The point $p$ must stay fixed.
* **3.8**. For a continuum with unique cut point $p$, the same condition characterizes half-homogeneity. No null sequence assumption on the components is needed.

[Chapter36.lean](Chapter36.lean) verifies these statements as `problem36`, `problem39` and `problem38`. The standing hypotheses are compactness and metrizability, with nontriviality for 3.8. The ray-specific equivalence cited in the chapter is not needed to verify the remainder formulation.

### Why the tests work

A homeomorphism realizing the pairs and its inverse are uniformly continuous. Choose the smaller of the two uniform continuity scales for each tolerance. Evaluation of the map and its inverse supplies the two points in the test.

Conversely, fix the scale function. Use the compact product $(X\times X)^X$ of all assignments. Each test defines a closed set in this product, since a violation of one of the four bounds is specified by two strict inequalities. Finitely many tests are simultaneously satisfiable by taking the union of their samples and of their tolerance sets, then extending the resulting assignment arbitrarily off that sample. Compactness gives a simultaneous solution. The first two bounds give continuity of the resulting maps $v,w$. In the third take $b=v_a$, and in the fourth take $a=w_b$. Letting $e$ decrease to zero gives $w(v_a)=a$ and $v(w_b)=b$. Thus the maps are mutually inverse and realize every prescribed pair. This is `finiteTest_iff`.

For 3.8, every homeomorphism preserves cut points and hence fixes the unique one. The second orbit must consist precisely of the remaining points. For a general finite orbit count, `orbit_count` gives a criterion using representatives $x_1,\ldots,x_n$. Distinct representatives must fail the one-pair test against each other, and each point must pass it with at least one representative. These verified theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Problem 3.18 · A graph classification

Here is a separate paper argument. Among connected finite graphs without a cut point, suppress all vertices of degree two. A circle has one orbit and is excluded. In every remaining case the answer is exactly the multigraphs whose incidence automorphism group acts transitively on vertices and transitively on unoriented edges. Parallel edges count separately. This is a finite test.

Indeed, a terminal edge would have cut points in its interior. With the circle excluded, the remaining vertex set is the nonempty set of branch points, intrinsically distinguished by local valence at least three. The components of its complement are the open edges. Every homeomorphism therefore induces an incidence automorphism. Exactly two orbits force transitivity on vertices and on edge interiors, hence on edges. Conversely, an incidence automorphism extends over the closed edges by parametrizing each with matching endpoints. For a selected source and target interior point on corresponding edges, the parametrization can be chosen to match them. Thus precisely the branch points and the ordinary points form the two orbits.

## Question ledger

| Problem | Margin | Coverage |
|---|---|---|
| 3.6 | 764 | Remainder-orbit characterization verified above. |
| 3.7 | 765 | Dense accumulation of full-revolution reversals and three orbits. The metric criterion does not decide existence. |
| 3.8 | 766 | Unique-cut-point characterization verified. |
| 3.9 | 767 | Pointed two-element characterization verified. |
| 3.12 | 768 | Indecomposable arc-like example. No example or impossibility proof here. |
| 3.13 | 769 | **Yes** by the inverse limit in [*Half-homogeneous indecomposable circle-like continuum*](https://ncmm.karlin.mff.cuni.cz/db/attachments/single/13). This example is external to Lean. |
| 3.15 | 770 | The cut-point case is chapter Theorem 3.14. No proof here for the remaining case. |
| 3.18 | 771 | Graph classification above, paper proof only. |
| 4.3 | 772 | Bases of dimension two or three with half-homogeneous cones. Unresolved here. |
| 4.4 | 773 | Recognition of finite-dimensional cones as cells. Unresolved here. |
| 4.13 | 774–775 | Contractible bases and absolute retracts with or without local connectedness. The finite-dimensional case follows from chapter Corollary 4.12. |
| 4.17 | 776 | Further classes of half-homogeneous cones. No new structural class obtained. |
| 4.18 | 777 | See [*½-Homogeneous suspensions*, §4](https://www.sciencedirect.com/science/article/pii/S0166864109004647) for local dendrites, dendroids and spaces with free arcs. |
| 5.5 | 778–779 | Arc or circle for half-homogeneous $C(X)$. [Nadler and Pellicer-Covarrubias](https://hrcak.srce.hr/en/3305) give the locally connected and atriodic cases. No general resolution here. |
| 5.8 | 780–783 | Dimension and decomposability implications. Chapter Theorems 5.6–5.7 give partial results. The four general claims are not proved here. |
| 5.9 | 784 | A sufficient local condition is an arc neighborhood of $p$. A small disk about the singleton in the hyperspace would map injectively and continuously into the closed half-plane via the two interval endpoints, sending its center to the boundary. Invariance of domain excludes this. No full classification here. |
| 5.10 | 785 | Finite-dimensional hyperspace with every singleton interior to some disk. Unresolved here. |
| 5.11 | 786–787 | The generic metric test applies to each compact metric hyperspace with Hausdorff distance. It supplies no structural classification of the underlying continua. |
