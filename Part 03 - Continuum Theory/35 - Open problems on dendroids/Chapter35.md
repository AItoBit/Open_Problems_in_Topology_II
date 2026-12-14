# Chapter 35 · Open problems on dendroids

Veronica Martínez-de-la-Vega and Jorge M. Martínez-Montejano, *Open Problems in Topology II*, pp. 319–334, margins 701–763.

[Chapter35.lean](Chapter35.lean) checks the counterexample and a sufficient condition for **9**, plus complete dynamical arguments for **11** and **13** with the printed definitions. It also checks two steps in the answer to 5–6 and the general metric-space implication used for 12. The other results below are paper arguments or references. An entry marked “unresolved here” records the scope of this work, without asserting a current open-problem status.

## Dynamics on the one-edge tree

On the interval take $T(x)=\min(2x,2-2x)$. For every $x,z$ in the interval and $n\ge0$, there is $y$ with $T^n(y)=z$ and $|x-y|\le2^{-n}$. For the induction step first approximate $T(x)$ by an $n$th preimage of $z$, then use the inverse branch through $x$. Both inverse branches divide distances by two. With $z=x$ and arbitrarily large $n$, this proves every point is nonwandering.

On the other hand, at each point a positive iterate has the form $a+bx$ for integers $a,b$ with $|b|\ge2$. The coefficients may depend on the point. Periodicity forces $x=a/(1-b)$, so only countably many points can be periodic. Thus the two sets even have different cardinalities. This is the negative answer to **13** in `interval_counterexample`. It gives no example with *finitely* many periodic points.

For **11**, page 322 prints $\Omega(f)=P(f)$, with no closure on the right. Every nondegenerate dendrite contains an embedded arc $e:[0,1]\to X$. By the interval form of Tietze extension there is a continuous $r:X\to[0,1]$ satisfying $re=\mathrm{id}$. For $F=eTr$, the arc is invariant, the corresponding interval dynamics give uncountably many nonwandering points, and every periodic point belongs to the arc because it lies in the range of $F$. Thus only a singleton can satisfy the printed property. The theorem `omegaP_iff_subsingleton` works for any arcwise connected normal Hausdorff space, using the explicit arc condition `Arcwise`. Compact metric dendrites satisfy these hypotheses. This argument makes no claim about a version with closure on the right.

For **12**, the answer is **no** by [*Chain recurrent points of a tree map*, Bull. Austral. Math. Soc. 59 (1999), 181–186](https://doi.org/10.1017/S0004972700032809). Its closed-periodic-set theorem implies every chain recurrent point is periodic when the periodic set is finite. Nonwandering points are chain recurrent. Indeed, pick a return $y,f^n(y)$ close to $x$ with $f(y)$ close to $f(x)$. Replace both endpoints of this finite orbit by $x$. The two errors sum to less than the tolerance even when $n=1$. The last step is checked by `nonwandering_chain` and `finite_nonwandering`, with the tree theorem supplied as an explicit hypothesis.

## The lifting test in Problems 5–6

Consider light continuous surjections $f:Y\to Z$ in the chapter’s compact metric setting. The maximal qualifying class consists exactly of those maps such that for every subdendrite $D\subseteq Z$, the restriction $f^{-1}(D)\to D$ is open. Equivalently, every open $U\subseteq Y$ has $f(U)\cap D$ relatively open in $D$.

Necessity follows because the required section through a chosen preimage in $U$ pulls $U$ back to a neighborhood inside that trace. The Lean results `open_trace` and `restricted_open_iff` check necessity and the equivalence of the two tests. For sufficiency, $D$ is compact and closed, its full inverse image is compact, and the restriction remains light and onto. Apply the pointed light-open lifting theorem recalled on p. 320 to this restricted map. The section embeds $D$ since the restriction provides a continuous inverse on its image. This last theorem is external. For any class containing all light open surjections and contained in this maximal class, the pointed condition follows for dendrites, hence so do the weaker conditions. Conversely even the weakest condition tested on light open maps already implies dendriticity by the chapter’s cited equivalence.

The enlargement is strict. Take $Z$ to be the disjoint sum of an interval and the Cantor set. Take $Y$ to be $Z$ plus a new isolated point mapped to a Cantor point, and map the original copy by the identity. The map is finite-to-one and fails openness. Every nondegenerate subdendrite lies in the interval component, and restrictions over singletons are open.

## A counterexample for Problem 9

The answer is **no**, even for an open monotone surjection with locally connected domain. Take $X=[0,1]^2$, $Y=[0,1]$ and $f(x,y)=x$. The fibers are vertical intervals and $x\mapsto(x,0)$ embeds $Y$ in $X$. The bottom edge and the union of the other three edges are compact connected sets whose intersection consists of the two bottom corners. This violates hereditary unicoherence, so $X$ is not a dendrite.

Lean verifies the full counterexample in `problem9_counterexample`. The theorem `segment_target` checks the interval against Theorem 3.1. Straight interpolation supplies arcs, balls give connected neighborhoods, and subcontinua are order intervals. Deleting any point leaves at most two connected components, so the set of ramification points is empty and hence discrete.

One sufficient extra assumption is that a monotone surjection onto $Y$ exists and is also light. Every fiber is then connected and totally disconnected, hence a singleton. The continuous bijection is a homeomorphism by compactness, and `problem9_of_light` transfers all dendrite properties along it. This is a sufficient condition only.

## Complete question ledger

| Problem | Margin | Scope |
|---|---|---|
| 1 | 701 | [Cauty, Theorem 1](https://web.mst.edu/_disabled/continua/dendroides.pdf) states existence of arbitrarily small tree retractions. For the book’s fiber-diameter convention take displacement below $\varepsilon/3$. Two points of a fiber are then at distance below $2\varepsilon/3$. See also the [institutional record](https://scholarsmine.mst.edu/math_stat_facwork/190/). External result only. |
| 2 | 702 | Classification by open images unresolved here. The intended target convention matters because a map onto a singleton is always open. |
| 3 | 703 | Necessity of a copy of $L_0$ under monotone homogeneity unresolved here. |
| 4 | 704–705 | Structural tests for chaos and rigidity, including strong versions, unresolved here. |
| 5 | 706 | Equivalent conditions for the enlarged class follow from the lifting test above and the chapter’s pointed theorem. |
| 6 | 707 | The maximal class and a strict enlargement are given above. |
| 7 | 708 | For the monotone-image embedding property, Theorems 3.1 and 3.4 leave a gap between necessary and sufficient branching conditions. |
| 8 | 709 | The semi-confluent extension of the embedding result is unresolved here. |
| 9 | 710 | Square counterexample and sufficient light-map condition checked in Lean. |
| 10 | 711 | Necessity of discrete ramification outside the arc case unresolved here. |
| 11 | 712 | Only the singleton under the printed definition, or no examples if degeneracy is excluded. Checked in Lean. |
| 12 | 713 | No, by the external tree theorem and the checked chain argument above. |
| 13 | 714 | No, by the checked interval counterexample. |
| 14 | 715 | Classification by endpoint, ordinary-point and branching orbits unresolved here. |
| 15 | 716 | General near-homeomorphism classification unresolved here. Theorem 3.6 settles the standard universal family. |
| 16 and Conjecture 3.7 | 717–718 | Monotone isolation and the proposed finite-ramification criterion unresolved here. |
| 17 | 719 | Classification by monotone homogeneity unresolved here. |
| 18 | 720 | Theorems 4.2 and 4.3 exclude planar targets and some specified domains. The general indecomposable-domain question is unresolved here. |
| 19 | 721 | Two-point fiber characterization for chainable continua unresolved here. |
| 20 | 722 | Structural contractibility classification unresolved here. |
| 21 | 723 | Necessity of a nonempty kernel for noncontractible dendroids unresolved here. |
| 22 | 724–725 | Existence of steady subsets from fixed subsets, and inside the specified continua, unresolved here. A steady subset of $A$ exists exactly when $A$ meets the kernel, since a singleton then suffices. |
| 23 | 726 | Contractibility after collapsing the kernel unresolved here. |
| 24 | 727 | General obstruction from a Q-point unresolved here. |
| 25 | 728 | Converse from pointwise smoothness to hereditary contractibility unresolved here. |
| 26 | 729 | Intrinsic hereditary-contractibility criterion unresolved here. |
| 27 | 730–732 | Cauty’s Corollary 1 states the fixed point property for the two full hyperspaces. For $F_n$, small tree retractions induce small retractions by taking images of finite sets. Compose a self-map with this induced retraction and restrict to the tree hyperspace. Its fixed point exists by the tree case cited on p. 326. These approximate fixed points yield a fixed point by compactness, since $F_n(X)$ is a continuous image of $X^n$. This uses the external approximation theorem. |
| 28 | 733 | Theorem 7.1 gives the Kelley-to-local-connectedness implication for dendroids. General scope unresolved here. |
| 29 | 734 | Full Kelley characterization unresolved here. |
| 30 | 735 | Deformation retractions from the closed-set hyperspace are known for smooth fans by Theorem 8.2. General classification unresolved here. |
| 31 | 736 | General classification for ordinary retractions unresolved here. |
| 32 | 737 | Sufficiency of Kelley for a hyperspace retraction unresolved here. |
| 33 | 738–739 | General mean classifications for metric continua and dendroids unresolved here. |
| 34 | 740 | Separating existence of a mean from hyperspace retractability unresolved here. |
| 35 | 741 | Uniform arcwise connectedness from a mean unresolved here. |
| 36 | 742 | A positive answer to 32 would give a mean by evaluation at two-point sets. A general answer is unresolved here. |
| 37 | 743–744 | Theorem 9.1 supplies both implications in dimension one. Higher-dimensional cases unresolved here. |
| 38 | 745 | Classification of smooth dendroids admitting means unresolved here. |
| 39 | 746–747 | Implications from selectibility and contractibility to means unresolved here. |
| 40 | 748–749 | Intrinsic selectibility classifications for dendroids and fans unresolved here. |
| 41 | 750–752 | Contractible nonselectible examples under the planar, hereditary or fan restrictions unresolved here. |
| 42 | 753 | An interval has an open selection by taking the left endpoint. In interval coordinates $0\le a\le b\le1$, changing $a$ to nearby $a'$ and $b$ to $\max(b,a')$ realizes every nearby output. General finite trees unresolved here. |
| 43 | 754 | A non-locally connected smooth fan is excluded by the cited result on p. 330. General dendroids unresolved here. |
| 44 | 755 | Topological classification of the selection space and the Hilbert-space question unresolved here. |
| 45 | 756 | Common continuous-image models for classes (a), (b), (e), (f) unresolved here. |
| 46 | 757 | Universal embedding spaces for classes (b), (e)–(k) unresolved here. |
| 47 | 758 | Intrinsic planarity classification unresolved here. |
| 48 | 759 | Finiteness of planar non-embedding obstructions in the five specified classes unresolved here. |
| 49 | 760 | Existence with endpoint set outside the indicated Borel class unresolved here. |
| 50 | 761–762 | Preservation of planarity by open maps for dendroids and fans unresolved here. |
| 51 | 763 | **No.** [*Union of shore sets in a dendroid*](https://www.sciencedirect.com/science/article/pii/S0166864113004069) gives a planar counterexample and a positive result in the planar smooth case. External result. |

The file checks dependencies with `#print axioms`. The printed theorems use only propositional extensionality, classical choice and quotient soundness.
