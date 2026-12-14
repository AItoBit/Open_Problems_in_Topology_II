# Chapter 30 · Questions in and out of context

D. P. Bellamy, *Open Problems in Topology II* (2007), pp. 259–262.

## Problem 25 (544) has a negative answer in Lean

Mouron and Ordoñez already constructed a counterexample in [*Meager composants of continua* (2016)](https://doi.org/10.1016/j.topol.2016.07.017). See also [Lipham, Figure 1 and the surrounding text](https://arxiv.org/pdf/1806.10828#page=2). A *meager composant* is the tendril class in this question. Here is a direct construction using two graphs.

### A base continuum

Put $T(t)=2\min(t,1-t)$ on $I=[0,1]$ and let
$$
K=\{x\in I^{\mathbb N}:x_n=T(x_{n+1})\text{ for every }n\}.
$$
This is a closed subspace of a compact metric product. We prove connectedness below using the density of a single tendril class.

Fix $x\in K$ and an integer $m$. For each $n\ge m$ select an inverse branch of $T$, either $t\mapsto t/2$ or $t\mapsto 1-t/2$, carrying $x_n$ to $x_{n+1}$. Let the $m$th coordinate vary in $I$, using these branches to continue to the right and $T$ to continue to the left. The result is a compact arc through $x$, since projection to coordinate $m$ inverts the parametrization. The arc has empty interior. Indeed any nonempty cylinder restricting finitely many coordinates can be continued, after those coordinates, by first reaching a value strictly less than 1 and then choosing the opposite branch at a later step. The two branches at that step have distinct outputs. This gives a point in the cylinder off the arc. As $m$ varies these arcs meet every nonempty cylinder, since we can match any prescribed admissible prefix through $m$. Thus every tendril class is dense.

The constant sequences $0$ and $2/3$ are in different classes. A connected set containing both projects onto at least $[0,2/3]$ in every coordinate. Applying $T$ one step earlier shows that every projection is all of $I$. Such a set realizes every admissible finite prefix. If compact it equals $K$, so it cannot be nowhere dense.

### The verified construction

[Chapter30.lean](Chapter30.lean) proves `problem25_double` for **every** compact connected metric $K$ with multiple dense classes. The unconditional theorem `Bellamy.problem25` supplies this input in Lean. It constructs a compact connected metric space that is decomposable and has at least two tendril classes, each dense.

In `FullTent`, `arc_coord` and `through` show that each coordinate has a continuous section through any chosen point. The lemma `cylinder` uses compactness to find a whole coordinate fiber in a given neighborhood. The two continuations from `fork` show that no section contains an open set. Hence `classes_dense` holds. All continua witnessing membership in a fixed class share the base point and lie within that class, so their union is connected. Its closure is the entire inverse limit, proving `connectedK`. Finally, `separate` proves that no nowhere dense continuum contains both fixed threads. The proof uses the coordinate projections and needs no external indecomposability theorem.

Take distinct $a,b\in K$, let $r=d(a,b)/2$, and define $g(x)=\max(r-d(a,x),0)$. In $K\times\mathbb R$ take the union $Y$ of the zero graph and the graph of $g$. They overlap on an open patch around $b$ and differ at $a$, so they exhibit a decomposition of $Y$ into two proper subcontinua.

Write $p:Y\to K$ for the projection and $s_0,s_1$ for the two graph sections.

* Any nowhere dense continuum downstairs lifts to one on either sheet. A nonempty open subset contained in the lift would pull back to a nonempty open subset of the original continuum.
* For a nowhere dense continuum $C$ upstairs, neither $s_i^{-1}[C]$ contains an open patch. If the sheets agree throughout such a patch, its full inverse image under $p$ would be open and contained in $C$. Otherwise remove the opposite sheet from the inverse image to obtain a nonempty open subset of $C$. Hence $p[C]$ is a union of two closed sets with empty interior and has empty interior. It is also compact and connected. This keeps distinct downstairs classes distinct upstairs.
* Every downstairs class meets the open patch of agreement. A lifted class can therefore move between sheets via a common point. It is dense in both sheets, since a finite union of intersecting nowhere dense continua remains a nowhere dense continuum.

For Problem 24, Lipham [*Meager composants of tree-like continua*](https://arxiv.org/abs/2204.02882) [[1]](https://consensus.app/papers/lipham-meager-composants-of-treelike-continua/w:c3a510ea-9017-4aa3-95b7-686f4d5ae196/?utm_source=chatgpt) rules out proper open classes in tree-like continua. This literature result and the homogeneous-space result below cover different hypotheses. The unrestricted case is unresolved in this project.

## Other checked results

* `conjecture8_local` handles every connected, locally connected space. The diagonal is connected and lies in one component of the given neighborhood. Local connectedness of the product makes that component open.
* `problem24_homogeneous` excludes a proper dense tendril class with nonempty interior in a homogeneous Hausdorff space. Every translate of the class meets it, and two intersecting classes coincide.

The Lean axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.

## Problem 26 · A necessary condition for infinite thin spaces

**An infinite Hausdorff thin space cannot be sequential.** Here thin means that any two homeomorphic subspaces are carried onto one another by some homeomorphism of the whole space. No extension of a prescribed homeomorphism is assumed. The theorems are **thin_seq** and **no_sequential_thin** in the namespace **TopologyII.ThinSpaces**.

Suppose a sequence with range $A$ converges to $p\notin A$. Since the space is Hausdorff, $A$ is infinite and $\overline A=A\cup\{p\}$ by compactness of the convergent sequence with its limit. Each point other than $p$ has a neighborhood meeting $A$ only finitely, by separating it from $p$.

Choose $q\ne p$ and use thinness on singletons to take a homeomorphism $m$ with $m(p)=q$. Let $B=(A\cup m[A])\setminus\{p,q\}$. Both $p$ and $q$ are in the closure of $B$. Each point in $B$ has a neighborhood meeting both sequences in only finitely many points. Removing the other points of this finite set isolates it in $B$. The same argument applies to $A$ alone.

Now $A$ and $B$ are countably infinite discrete spaces, hence homeomorphic. But an ambient homeomorphism would carry $\overline A\setminus A$ onto $\overline B\setminus B$, impossible since the latter contains two distinct points. This proves that every subset is sequentially closed. A sequential space with this property is discrete, and an infinite discrete space is homeomorphic to its one-point deletion. No self-homeomorphism maps the entire space onto a proper subset.

Thus any Hausdorff candidate, including the proposed orbits if infinite and thin, must be nonsequential. The unrestricted existence problem remains.

## Question ledger

The final column records the scope of this contribution. An unresolved entry is not a claim about the full literature.

| Local | Margin | Result or gap |
|---|---|---|
| 1 | 520 | The fixed-point case admits the singleton witness if degenerate continua are allowed. The general tree-like case is unresolved here. |
| 2 | 521 | Pseudo-arc subspaces of the hyperspace and Whitney levels. Unresolved here. |
| 3 | 522 | Cook's plane case is cited by Bellamy. The intended higher-dimensional embedding problem remains here. For $n=1$ the literal universal statement fails since every nondegenerate compact connected subset of the line is an interval. |
| 4 | 523 | Extending hereditarily indecomposable components in one more dimension. General case unresolved here. |
| 5 | 524 | Finite products of pseudo-arcs. Unresolved here. |
| 6 | 525 | The specific $2n+1$ bound would imply 5. No general bound proved here. |
| 7 | 526 | Two factors for planar spaces. Unresolved here. |
| 8 | 527 | Connected open neighborhoods of the diagonal. Locally connected case verified above. |
| 9 | 528 | Connectedness of half-line remainder orbits. Unresolved here. |
| 10 | 529 | Invertible chainable continua. Unresolved here. |
| 11 | 530 | Fixed points for homogeneous tree-like continua. Unresolved here. |
| 12 | 531 | Accessible points and totally disconnected endpoints of plane dendroids. Unresolved here. |
| 13 | 532 | Dense embeddings of widely connected spaces into metric indecomposable continua. No general argument here. |
| 14 | 533 | Indecomposability of the Stone–Čech compactification. See [Lipham's study of sufficient and equivalent conditions](https://doi.org/10.1016/j.topol.2018.05.003). No general deduction here. |
| 15 | 534 | **Yes** by [Lipham, *Large widely-connected spaces*](https://arxiv.org/abs/1611.02303). The large-cardinal-size construction is external to Lean. |
| 16 | 535 | Recognition of spheres among absolute suspensions. Unresolved here. |
| 17 | 536 | Preservation of absolute suspension under suspension. Unresolved here. |
| 18 | 537 | Uniquely arcwise connected homogeneous compact Hausdorff continua. The nonmetric case remains here. |
| 19 | 538 | Simple closed curves of arbitrarily small diameter. Unresolved here. |
| 20 | 539 | Cyclic connectivity of arc components. Unresolved here. |
| 21 | 540 | Follows from 20 by taking the open subset as its sole arc component. |
| 22 | 541 | Continuity of Jones's set function on the full hyperspace from its restriction. Unresolved here. |
| 23 | 542 | Jones's function on one-dimensional homogeneous continua. No general proof here. |
| 24 | 543 | A proper dense open tendril class is impossible under homogeneity as proved above, and in tree-like continua by [Lipham (2022)](https://doi.org/10.1016/j.topol.2022.108214). |
| 25 | 544 | **No.** The full counterexample is checked in `Bellamy.problem25`. |
| 26 | 545 | No in the Hausdorff sequential case. Unrestricted existence remains unresolved here. |
