# Chapter 31 · An update on the elusive fixed-point property

Charles L. Hagopian, *Open Problems in Topology II* (2007), pp. 263–273 and references. Write FPP for the property that every continuous self-map has a fixed point. The accompanying [Lean development](Chapter31.lean) proves restricted cases and reductions. It does not settle the general plane fixed-point problem or all the questions below.

## Triods and inverse limits · Problems 2 and 4

Use the concrete triod consisting of the three coordinate segments in $[0,1]^3$. More generally `fan_fpp` works for the union of the coordinate segments in any product $[0,1]^A$, including their common origin. This subspace is closed since every pair of distinct coordinates has at least one zero entry.

If a continuous self-map $f$ moves the origin, choose the arm $i$ containing its image. On this arm the continuous function $g(t)=f(te_i)_i$ maps the interval to itself and $g(0)>0$. The intermediate value theorem gives $g(t)=t$, necessarily with $t>0$. All other coordinates of $f(te_i)$ vanish, proving the claim.

### Inverse limits with sections

Let $T$ be compact Hausdorff with FPP and suppose every continuous bonding map $b_n:T\to T$ has a continuous right inverse $s_n$. The inverse limit $L$ has FPP (`limit_fpp`). In particular this gives the triod case in `problem2_split`.

1. Each coordinate map $q_n:L\to T$ has a continuous section $a_n$. Place the supplied value at position $n$, apply the bonding maps to obtain earlier coordinates, and use the right inverses for later ones. Each coordinate is continuous. The Lean proof constructs these functions recursively.
2. Given a continuous $f:L\to L$, the map $q_n f a_n$ has a fixed point in $T$. Consequently $E_n=\{x:q_n f(x)=q_n x\}$ is nonempty.
3. The $E_n$ are closed and $E_{n+1}\subseteq E_n$ by the thread equations. The space of threads is closed in the compact product, hence the intersection is nonempty. Every point in it is fixed.

The section hypothesis constrains the bonding maps. Fixing particular points or an arm by itself has not been used to construct sections.

### Coincidence obstruction

If one triod map $f$ has a continuous right inverse $s$, every continuous $g$ has a coincidence with $f$ by applying FPP to $gs$ (`problem4_split`). Commutativity is unnecessary in this case.

For a pair of commuting maps without coincidence, the induced map on the stationary limit for $f$ is $F(x)_n=g(x_{n+1})$. Commutation gives the thread identities. A fixed thread would imply $f(x_1)=x_0=g(x_1)$. This implication is checked in `problem4_to_obstruction`. It formalizes the obstruction described on p. 264 without claiming existence of such a pair.

## Almost continuous retracts · Problem 14

The choice of codomain matters. In [B. D. Garrett, *Almost continuous retracts and the fixed point property*, Definitions 1–2, p. 135](https://topology.nipissingu.ca/tp/reprints/v28/tp28108.pdf), the retraction onto $S\subseteq X$ is almost continuous as a self-map of $X$. Its continuous graph approximations may leave $S$.

An almost continuous self-map of a Hausdorff space with FPP has a fixed point. Otherwise the complement of the diagonal contains its graph, hence contains the graph of some continuous fixed-point-free self-map. Almost continuity is preserved by continuous postcomposition, by pulling back open graph neighborhoods.

Given such a retraction $r$ and a map $f:S\to S$ extending to a continuous $g:X\to X$, the map $gr$ has a fixed point. This lies in $S$ and is fixed by $f$ (`problem14_extendible`). For a closed almost continuous retract of the square, the needed extensions exist by Tietze, coordinatewise with values clipped to the interval. The Lean proof takes Brouwer's theorem for the square as an explicit hypothesis. At the second stage, `problem14_two_steps` requires extension of the smaller continuum's self-maps into the intermediate continuum. The general question would require removing this extra hypothesis or supplying another argument.

## Other verified cases

* **Problems 15–16.** If the map respects the decomposition into fibers of a continuous surjection from a compact space to the interval, it induces a continuous self-map of the interval by the quotient property. A fixed value gives an invariant fiber. Its FPP suffices (`problem15_16_fibers`).
* **Problem 23.** Two closed FPP pieces meeting in exactly one point $p$ have FPP union. Choose the piece containing $f(p)$, collapse the other piece to $p$, and apply FPP on the chosen piece. A projected fixed point with image outside that piece would have to be $p$, which is impossible (`problem23_point`).
* **Problems 24–27 and Bing 10.** Let $X$ be compact Hausdorff with FPP and let $f=(f_1,f_2)$ act on $X\times[0,1]$. If every $E_t=\{x:f_1(x,t)=x\}$ is connected, then $f$ has a fixed point. The sets of $t$ admitting a witness in $E_t$ with $f_2(x,t)\le t$, respectively $f_2(x,t)\ge t$, are closed by compactness, contain opposite endpoints and cover the interval. At a common parameter, apply the intermediate value theorem on $E_t$. See `problem24_27_connected`. A separate theorem, `problem24_27_product`, applies whenever $f_2$ depends only on $t$. For a result unrestricted in the choice of map on a special class of domains see [Roman Mańka's main theorem for planar λ-dendroids](https://www.impan.pl/shop/publication/transaction/download/product/88985).

## Inventory and limits

The book uses two numbering systems. The following entries distinguish results attributed to prior work in the chapter from the present partial proofs.

| Bing question | Status covered here |
|---|---|
| 1 and 8 (546, 573) | Two-dimensional polyhedron with FPP and even Euler characteristic, and minimum dimension in the Lopez attachment construction. Neither is decided here. |
| 2 | Negative by Bellamy as recorded on p. 263. Special triod bonding conditions (549–551) are unresolved here. The chapter credits Marsh with the affirmative two-arm case. |
| 3 (561) | Decreasing intersection of disks. No general answer here. |
| 4–7 | The chapter reports affirmative answers for uniquely arcwise connected plane continua, Bing's particular cylinder, and homeomorphisms of uniquely arcwise connected continua, then a negative answer for adjoining a disk along an arc. |
| 9–12 | The chapter reports negative answers for 9, 11 and 12. The plane cylinder question 10 (575) is treated under extra hypotheses above. |

| Problem (margin) | Scope |
|---|---|
| 1 (547) | Embedding Bellamy's second example in the plane remains outside the proof. |
| 2–5 (548, 552–554) | Triod-like spaces and arc continua, commuting triod maps, fan-like spaces. Sections and the coincidence reduction above give restricted results. |
| 6–7 (555–556) | Weakly chainable tree-like arc continua and periodic-point-free homeomorphisms. No resolution here. |
| 8–11 (557–560) | Absolute retracts for hereditarily unicoherent continua, pointwise periodic actions and homogeneous tree-like continua. No resolution here. |
| 12–14 (562–564) | Mayer's continuum, cut disks and the two-step retraction question. Only the extension case of 14 is proved here. |
| 15–17 (565–567) | Type λ continua and hereditarily indecomposable nonseparating plane continua. The fiber result applies to 15 and 16 with a map condition. |
| 18–20 (568–570) | Arcwise connected disk-like spaces, disk-like products and the hyperspace characterization without δ-connectedness. No resolution here. |
| 21–22 (571–572) | Deformations on disk-like or hereditarily decomposable spaces. No resolution here. |
| 23 (574) | The singleton intersection case is proved. General arcwise connected intersections remain untreated. |
| 24–27 (576–579) | Cylinders over tree-like, uniquely arcwise connected, planar and simply connected examples. Two sufficient conditions are proved above. |
| 28–32 (580–584) | Two-dimensional contractible continua and the four cone questions. No general answers here. |

Run `lean Chapter31.lean` in the configured Mathlib environment. The nine audited declarations in `TopologyII.Chapter31` use only propositional extensionality, classical choice and quotient soundness.
