# Chapter 70 · Cardinal sequences and universal spaces

Lajos Soukup, *Open Problems in Topology II*, pp. 743–746. [Lean 4 source](Chapter70.lean) · Namespace **TopologyII.Universal**

**There is a universal space for every infinite initial width and length two in ZFC.** In this case the possible sequences are exactly

$$\mathcal C_\kappa(2)=\{\langle\kappa,\mu\rangle:\kappa\le\mu\le\kappa^{\aleph_0}\}.$$

This gives a counterexample to the proposed equality for all cardinals in Problem 2 with the definition on p. 744, even under GCH. There is a significant convention about countable width, explained below. The consistency question at uncountable regular cardinals remains beyond this proof.

## A sharp upper bound

Write $I$ for the isolated points of a locally compact Hausdorff space and $J$ for the points isolated in $X\setminus I$. For $x\in J$ choose a compact neighborhood $K_x$ meeting $X\setminus I$ exactly at $x$. Such a neighborhood exists by local compactness inside an isolating open set. If $K_x\cap I$ were finite, removing those points from the interior would isolate $x$ in $X$. Choose an injective sequence in $K_x\cap I$.

For distinct $x,y\in J$, the intersection $K_x\cap K_y$ is compact and consists of isolated points, so is finite. Thus their sequences cannot coincide. The injection $J\to I^{\mathbb N}$ proves the bound, even in the presence of higher levels. See **bound**.

## One space realizing every allowed pair

Take an infinite alphabet $A$ of size $\kappa$. Points are finite strings and infinite branches. Finite strings are isolated. A basic neighborhood of a branch $b$ consists of $b$ together with all its finite prefixes of lengths at least $k$.

- Distinct branches differ at some index $i$. Their basic neighborhoods starting at length $i+1$ are disjoint. A node has an open singleton and its complement is open.
- A branch neighborhood is compact because its prefixes converge to the branch. This gives a locally compact Hausdorff space.
- Keep every node and any subset $B$ of branches. The resulting subspace is open. Its isolated points are precisely the nodes. Its first derivative consists of the retained branches, each isolated there. Its second derivative is empty. In particular every nonempty subset has an isolated point.

There are $\kappa$ nodes and $\kappa^{\aleph_0}$ branches. The whole space has a sequence in $\mathcal C_\kappa(2)$. Choosing $|B|=\mu$ realizes each required sequence. This construction needs no cardinal arithmetic hypothesis.

| Lean result | Meaning |
|---|---|
| **arm_open**, **arm_compact**, **arms_disjoint**, **local_compact** | Actual topology, separation and local compactness |
| **levels**, **whole** | Both Cantor–Bendixson levels and exhaustion, using isolation relative to a set |
| **subspaces**, **universal_two** | Open realizations for each allowed width and for the second width of any input space with the same first width |
| **countable_counterexample**, **cof_counterexample** | Failure of successor closure on two indices |

## Why the definition of the comparison class matters

On p. 744 the displayed definition uses both $\kappa$ and $\lambda$. Identify these letters. It requires the indices of minimum width to be successor-closed. For a sequence of length two beginning with $\kappa$ this forces the other term to be $\kappa$. Lean checks this obstruction through **SuccClosedTwo**, without encoding the remaining conditions that cannot fix a failed necessary condition.

For $\kappa=\aleph_0$ the full tree has sequence $\langle\aleph_0,\mathfrak c\rangle$ and $\mathfrak c>\aleph_0$. Under GCH the second width is $\aleph_1$. This agrees with the separate countable-width theorem on p. 743. [Martínez and Soukup, p. 3](https://arxiv.org/pdf/0712.0584#page=3) explicitly define $D_\omega$ separately without successor closure. The countable obstruction disappears under that convention.

The issue persists for the literal quantifier **every cardinal** even after exempting $\aleph_0$. Take $\kappa=\aleph_\omega$. By König's theorem $\kappa^{\aleph_0}>\kappa$ since $\operatorname{cf}(\kappa)=\aleph_0$. Under GCH, $\kappa^{\aleph_0}\le (2^\kappa)^{\aleph_0}=2^\kappa=\kappa^+$. The tree gives a sequence outside the displayed class. The formal theorem is general in an infinite alphabet of countable cofinality. The specialization to $\aleph_\omega$ and the GCH calculation are the mathematical explanation.

## Further universal cases by level bounds

Here is a paper consequence of the [successor and limit bounds in Chapter 11](../../Part%2002%20-%20Set-theoretic%20Topology/11%20-%20Thin-tall%20spaces%20and%20cardinal%20sequences/ThinTall.md). Suppose $\kappa$ is uncountable, $\kappa^{<\kappa}=\kappa$, and $0<\delta\le\kappa$. If $\mathcal C_\kappa(\delta)$ is nonempty then **every witness is universal**. Indeed, proceed by induction below $\delta$. The initial width is $\kappa$. Each successor width is bounded by the previous width to the countable power. At a nonzero limit $\beta<\delta$ the width is bounded by the product of the preceding widths along a cofinal set of size $\operatorname{cf}(\beta)<\kappa$. Both upper bounds are $\kappa$, and membership in the class supplies the lower bound. Thus the class contains just the constant sequence and the whole witness is its required open subspace. The same proof works for all countable lengths assuming only $\kappa^{\aleph_0}=\kappa$.

## Questions 1–7

| Number | Margin | What follows |
|---|---|---|
| 1 | 1609 | No at the countable regular cardinal if the displayed successor clause is applied there. The simultaneous uncountable regular problem remains untreated. |
| 2 | 1610 | No as printed, including at uncountable singular width of countable cofinality. The proof does not refute an uncountable regular version. |
| 3 | 1611 | Simultaneous consistency for all lengths below $\omega_3$ remains unproved here. |
| 4 | 1612 | The small-length result does not characterize singular widths at lengths $\ge\lambda^+$. |
| 5 | 1613 | Maximizing possible widths at height $\omega_2$ remains unproved here. |
| 6 | 1614 | Yes at length two by the construction. At length one a discrete space suffices. For arbitrary length, if there are at most $\lambda$ possible sequences and the class is nonempty, take a topological sum of one representative per sequence. Each component is open, and transfinite induction computes levels componentwise. Truncate each representative before any finite top level. Then the sum has the same length and initial width $\lambda$, with every later width at least $\lambda$. This last argument is outside Lean. |
| 7 | 1615 | No general implication to all lengths below $\omega_3$ is established here. |

[Martínez and Soukup, *Cardinal sequences of LCS spaces under GCH*, Theorem 1.6 and Proposition 1.7](https://arxiv.org/pdf/0712.0584#page=4) treat an uncountable regular cardinal and a prescribed length. Different lengths may use different forcing extensions. The paper's Problems 1.9–1.10 clarify the distinction between individual realizations and simultaneous ones.

[Reproduction instructions](../../VERIFICATION.md). The Lean proofs introduce no GCH or forcing axiom.
