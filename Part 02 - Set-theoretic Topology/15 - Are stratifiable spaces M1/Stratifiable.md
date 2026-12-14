# Chapter 15 · Are stratifiable spaces M₁?

Gary Gruenhage, *Open Problems in Topology II* (2007), pp. 143–150. Numbers in parentheses identify the questions in the book's margins.

The main implication $M_3\Rightarrow M_1$ remains unproved here. The accompanying [Lean development](Stratifiable.lean) proves the opposite implication, gives an equivalent reformulation of the target class, and checks a construction used in the published solution of Problem 5. Problems 5 and 7 have affirmative answers in the literature.

## Problems 1–4

| Problem | Question | Scope of this contribution |
|---|---|---|
| 1 (353) | Is every stratifiable space $M_1$? | Formal statement `problem1`. The regular-closed criterion, $M_1\Rightarrow M_2\Rightarrow M_3$, and three subspace results are checked. The general converse is missing. |
| 2 (354) | Must a stratifiable space be a Nagami $\mu$-space? | No resolution here. A positive answer would imply 1 by the chapter's Theorem 2.3(1). |
| 3 (355) | Do perfect maps preserve $\mu$-spaces? | No resolution here. The trace argument below concerns subspaces, which do not address this image question. |
| 4.1 (356) | Does strong zero-dimensionality imply $M_0$ within $M_1$ or within perfect images of $M_0$? | The hereditary property of $M_0$ is checked. Neither implication is established. |
| 4.2 (357) | Is each $M_1$ space a perfect or closed image of a (strongly) zero-dimensional $M_1$ space? | No resolution here. |
| 4.3 (358) | On $M_1$ spaces does $\operatorname{Ind}X\le n$ characterize the existence of a $\sigma$-closure-preserving base with boundary dimensions $\operatorname{Ind}\le n-1$? | No resolution here. |
| 4.4 (359) | Do $\dim$ and $\operatorname{Ind}$ agree for stratifiable spaces, at least in the separable case? | Neither case is settled here. |

### A criterion for the missing implication

For a family $\mathcal B$, say that it is closure preserving if every subfamily $\mathcal A$ satisfies
$$
\overline{\bigcup\mathcal A}=\bigcup_{A\in\mathcal A}\overline A.
$$
This is equivalent to saying that every union of closures of members is closed (`cp_iff`). In the reverse direction each such union contains the underlying sets, and each individual closure lies in the closure of their union.

In a regular Hausdorff space, $M_1$ is equivalent to having a countable union of closure-preserving families forming a quasi-base of regular closed sets (`mOne_iff_regular_closed`). For the forward direction, take closures of base elements. Regularity lets one first shrink the given neighborhood to a closed neighborhood inside it. In the reverse direction take interiors. The identity $\overline{\operatorname{int}V}=V$ ensures that closure preservation survives. This identifies the difficulty in passing from an arbitrary closed quasi-base to an open base. Shrinking each member to the closure of its interior could destroy closure preservation.

For a closed quasi-base with closure-preserving levels $\mathcal B_k$, put
$$
G(H,n)=X\setminus\bigcup_{k\le n}\bigcup\{V\in\mathcal B_k:V\subseteq X\setminus H\}.
$$
Each removed union at one level is closed. The resulting open sets contain $H$, decrease in $n$ and are monotone in $H$. If $x\notin H$ and $H$ is closed, some $V\in\mathcal B_k$ satisfies $x\in\operatorname{int}V\subseteq V\subseteq X\setminus H$. Hence $x\notin\overline{G(H,k)}$, proving both intersection identities in the stratification (`mTwo_to_mThree`).

For subspaces, `cp_pullback` isolates the needed hypothesis that inverse image commutes with closure on the family. It holds for open subspace inclusions and for closed members of the family along arbitrary subspace inclusions. This gives `mOne_open_subspace`, `mZero_subspace` and `mTwo_subspace`. The open-subspace argument does not prove the closed-subspace case of Theorem 1.1.

## Problems 5–7

### 5 (360) · Is the compact-open function space on the irrationals M₁?

**Yes.** Kenichi Tamano, [*A base, a quasi-base, and a monotone normality operator for Cₖ(P)*](https://topology.nipissingu.ca/tp/reprints/v32/tp32023.pdf), *Topology Proceedings* 32 (2008), 277–290, proves the result for Polish domains. Here is the part of the proof checked in `problem5_cover`, using Baire space $P=\mathbb N^{\mathbb N}$ as the model of the irrationals and Mathlib's compact-open topology on $C(P,\mathbb R)$.

Write $D_n=\{x:x(k)=0\text{ for }k<n\}$ and
$$
F_n=\{f: \forall x\in D_n,\ |f(x)-f(0)|\le 1\}.
$$
Evaluation at any fixed point is continuous, so the $F_n$ are closed. They increase and cover the space by continuity at the zero sequence. For each fixed $f,n$, form $g_i$ by replacing $f$ on the clopen slab $x(n)=i+1$ by the constant $f(0)+2$. The value at zero is unchanged and the slab meets $D_n$, hence $g_i\notin F_n$. The projection of a compact set onto coordinate $n$ is bounded, so eventually $g_i$ agrees with $f$ on that compact set. Thus $g_i\to f$ in the compact-open topology.

This supplies the increasing closed cover and the external sequences used in Tamano's argument. The general base construction in that paper and the stratifiability theorem for this function space remain external to the Lean proof. The declaration `problem5` records the full target.

### 6 (361) · Does every Polish domain give weak approximation by points in Cₖ?

The formalization proves the property for Hausdorff sequential spaces (`sequential_wap`). From a nonclosed set $A$, take a sequence in $A$ converging to $p\notin A$. Its range $B$ together with $p$ is compact and hence closed. It follows that $\overline B\setminus A=\{p\}$. This applies whenever the function space is sequential (`problem6_sequential`), in particular for a weakly locally compact, $\sigma$-compact domain (`problem6_locally_compact`).

These results leave the full Polish case undecided here. Tamano and Todorčević, [*Weak approximation by points in function spaces and in the power of Arens' space*](https://doi.org/10.1016/j.topol.2025.109629), *Topology and its Applications* 377 (2026), 109629, report a negative WAP result. The accessible abstract omitted the mathematical symbol identifying the space in item (2), so this note does not attribute a specific counterexample to that paper.

### 7 (362) · Does stratifiability of Cₖ force a separable metrizable domain to be Polish?

**Yes.** Evgenii Reznichenko, [*Stratifiability of Cₖ(X) for a class of separable metrizable X*](https://doi.org/10.1016/j.topol.2007.04.030), *Topology and its Applications* 155 (2008), 2060–2062. This is a literature answer only. For the two affirmative results see also Gruenhage's [survey, Theorems 7.3 and 7.4](https://webhome.auburn.edu/~gruengf/papers/genmetricfinalb.pdf).

## Checking the file

Run `lean Stratifiable.lean` in the configured Mathlib environment. The declarations are in `TopologyII.Stratifiable`. The file ends with ten axiom checks. All ten use only the standard Lean principles of propositional extensionality, classical choice and quotient soundness.
