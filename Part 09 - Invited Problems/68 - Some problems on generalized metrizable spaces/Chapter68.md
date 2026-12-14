# Some problems on generalized metrizable spaces

Shou Lin, *Open Problems in Topology II* (2007), pp. 731–736.

[Lean source](Chapter68.lean) · Namespace `TopologyII.SequenceCover`

**Question 3 has an intrinsic characterization.** Every point must have a neighborhood which is a finite union of convergent sequences with their limits. **Question 5 has a negative answer.** The countable product of real lines with its product topology is a connected Hausdorff $k$-space which cannot even be a continuous image of a connected paracompact locally compact space. Both results are proved in Lean.

## Question 3 · 1585

A sequence here is the set consisting of all terms of a convergent sequence together with its limit. Repetitions are permitted. Following the chapter, sequence-covering means that each such set is the exact image of a compact set. The map is assumed continuous and onto, and spaces are Hausdorff.

### A general test

Let $\mathcal A$ be any cover of $Y$ by compact subsets. Call a map $f:X\to Y$ a lift of the family if every $S\in\mathcal A$ is $f[K]$ for some compact $K\subseteq X$. The following conditions are equivalent.

1. Every continuous surjection lifting the family is bi-quotient.
2. Each $y\in Y$ lies in the interior of a finite union of members of $\mathcal A$.

For necessity take the topological sum of all members of $\mathcal A$ and project each summand to $Y$ by the inclusion. This is a continuous surjection between Hausdorff spaces, and each summand supplies a compact lift. Cover the fibre over $y$ with the open summands. Bi-quotience selects finitely many whose images have union containing a neighborhood of $y$.

For sufficiency choose a finite union containing a neighborhood of $y$. Its compact lifts have compact union $K$, with $f[K]$ a neighborhood of $y$. Given an open cover of the fibre, cover the compact set $K\cap f^{-1}(\{y\})$ by finitely many of its members. Let $W$ be their union. The compact image $f[K\setminus W]$ is closed and misses $y$, so

$$f[K]\setminus f[K\setminus W]$$

is a neighborhood of $y$ contained in $f[W]$. This is precisely the required bi-quotient condition.

The formal theorem is `family_test`. Testing maps from spaces in the same universe as $Y$ suffices for necessity. The directly proved sufficiency theorem `LocalFiniteUnion.biquotient` allows arbitrary source universes.

### Specializations

* Applying the test to sequences gives `sequence_characterization`, since a convergent sequence with its limit is compact and constant sequences cover $Y$.
* Applying it to all compact subsets gives the known compact-covering criterion cited on p. 732, since a finite union of compacta is compact. This is `compact_characterization`.

One can simplify the sequence description on paper. At a given $y$, discard from consideration any sequence in the finite family whose limit differs from $y$. Removing $y$ from such a sequence still leaves a compact set, since any occurrence of $y$ can be deleted without removing its limit. Those finitely many compact remainders can be avoided by shrinking the neighborhood. Interleave the remaining sequences converging to $y$, adding the constant sequence if needed. This shows equivalently that each point has a neighborhood consisting of one sequence converging to it and its limit.

## Question 5 · 1587

Let $X$ be connected, paracompact and locally compact. Choose compact neighborhoods $C_x$ and a locally finite open refinement $V_x\subseteq\operatorname{int}(C_x)$ covering $X$. Start with one point as $K_0$ and put

$$K_{n+1}=\bigcup\{C_x:V_x\cap K_n\ne\varnothing\}.$$

At every stage only finitely many terms occur by local finiteness and compactness of $K_n$. Each $K_n$ is compact. The union $S$ of the stages contains every $V_x$ that meets it. Since the $V_x$ cover, $S$ and its complement are open. Connectedness and nonemptiness give $S=X$. This proves `compact_stages`.

Now suppose $f:X\to\mathbb R^{\mathbb N}$ is continuous. For each $n$ choose a bound $b_n$ on the $n$-th coordinate of $f[K_n]$ using compactness. Then $(b_n+1)_n$ is in none of the images and is missed by $f$. Thus a surjection is impossible, proving `no_surjection`. The real product is connected, Hausdorff and first-countable, hence a $k$-space. Lean's `question5` checks the target properties using `CompactlyCoherentSpace` for the $k$-space condition and excludes quotient maps in any source universe.

## Remaining questions

| Questions | Scope |
|---|---|
| 1–2 · 1582–1584 | No replacement of the given metric presentations by sequence-covering π-maps or compact-covering compact or s-maps. |
| 4 · 1586 | No proof of the required metric presentation from a point-regular cs-star network. |
| 6 · 1588 | The compact-stage obstruction uses local compactness of the domain. It does not answer the connected metrizable open-image question. |
| 7–8 · 1589–1590 | No control of exceptional fibres in the stated semi-stratifiable or Σ-star cases. |
| 9–10 · 1591–1592 | The σ-discrete quasi-network and product recognition questions remain untreated. |
| 11 · 1593 | Preservation of the ℵ₀-space property under open compact maps with regular target is untreated. |
| 12–13 · 1594–1595 | No dichotomy or metrization proof under the stated σ-CF-star pseudo-base or σ-CF quasi-base hypotheses. |

The file checks all sixteen theorem dependencies. Lean reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.
