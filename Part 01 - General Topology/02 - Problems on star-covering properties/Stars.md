# Star-covering properties

M. Bonanzinga and M. Matveev, *Open Problems in Topology II* (2007), pp. 9–13. The problem numbers below are local to the chapter. The book's margin numbers run from 33 to 52.

## Question 12 • Margin 49

**Characterization.** Keep the open upper half-plane and precisely the bottom points indexed by a set $X\subseteq\mathbb R$ in the Niemytzki plane. The resulting space has property (a) if and only if $X$ is a **Δ-set** in the ordinary real line.

Here a Δ-set means that every increasing cover $A_0\subseteq A_1\subseteq\cdots$ of $X$ by arbitrary subsets has an increasing closed refinement $K_n\cap X\subseteq A_n$ covering $X$, where $K_n$ is closed in the real line. Taking complements gives the decreasing open expansion definition. Relative closed sets suffice, since each is the trace of a closed set in the line and finite initial unions preserve the refinement. Equivalently, given *any* positive function $f$ on $X$, the closed sets can be chosen with $1/(n+1)\le f(x)$ on $X\cap K_n$. Apply the cover property to these level sets. Conversely use the reciprocal of one plus the first index at which $x$ enters the given cover.

[Stars.lean](Stars.lean) proves both implications as `StarCovering.niemytzki_propertyA_iff_deltaSet`. No additional size or set-theoretic hypotheses enter this result. This proof makes no priority claim.

### Coordinates and correspondence

Write $(a,y)$ for the point at ordinary height $y^2>0$. Squaring is a homeomorphism of the positive real line, with continuous inverse the positive square root. In these coordinates use the following upper portions of basic neighbourhoods at a bottom point $x$.

$$
H(x,r)=\{(a,y):0<y<r,\ |x-a|<ry\}.
$$

The ordinary open disc tangent at $x$ of radius $r^2/2$ lies inside $H(x,r)$, which lies inside the tangent disc of radius $r^2$. Expanding the equation of the circle gives these inclusions. The theorem `open_iff_discs` checks the resulting open-set equivalence in the chosen coordinates. The elementary change of height above explains how to read the coordinates. The Lean file defines the topology directly in these coordinates.

The two summands in `Plane X` distinguish interior and bottom points. The explicitly supplied `planeTopology` gives the tangent-disc topology. The predicate `PropertyA` quantifies over every open cover and dense set. It asks for a subset $E$ of that dense set such that every point has a neighbourhood meeting $E$ only possibly at itself, and every point shares a cover member with some point of $E$. The first condition is equivalent to closedness and discreteness. The second says its star covers the space.

### Proof

**Necessity.** Given a positive $f$, use as cover the whole open upper half-plane and, for each $x\in X$, its singleton together with $H(x,f(x))$. Take the upper half-plane as the dense set. The resulting closed discrete kernel $E$ must hit each of those basic neighbourhoods, since each bottom point belongs to just one cover member. Set

$$
K_n=\{z\in\mathbb R:H(z,1/(n+1))\cap E=\varnothing\}.
$$

The complement is a union of open shadows of points of $E$, so $K_n$ is closed. Closedness of $E$ gives coverage of $X$. Since the kernel hits the prescribed neighbourhood of each $x$, membership in $K_n$ forces $1/(n+1)\le f(x)$.

**Sufficiency.** Let an open cover and a dense set be given. Its interior trace $D$ is dense in the open upper half-plane. For each bottom point choose one cover member containing its basic neighbourhood of radius $f(x)>0$ in the above coordinates. Take $K_n$ as in the positive-function criterion.

1. For each $n$ put $V=\mathbb R\setminus\bigcup_{i<n}K_i$ and $t=1/(n+1)$. Exhaust $V$ by compact sets $L_j$ with $L_j\subseteq\operatorname{int}L_{j+1}$, putting $L_{-2}=L_{-1}=\varnothing$. Work on the compact shell $L_j\setminus\operatorname{int}L_{j-1}$. Each $x$ there admits a point $p\in D\cap H(x,t)$ with $y_p<1/(j+1)$ and with unit shadow $\{z:p\in H(z,1)\}$ inside $V\setminus L_{j-2}$. Indeed take the height parameter sufficiently small and the horizontal coordinate sufficiently close to $x$. These strict inequalities hold on a nonempty open set. The radius-$t$ shadows are open, so finitely many suffice on each shell.
2. Let $B$ be the union of all these finite selections over $n,j$. Every bottom point is hit at the first $n$ with $x\in K_n$. Only finitely many points of $B$ lie above any given positive height because both indices bound the height. For fixed $x\in X$, all sufficiently large $n$ exclude it from the unit shadows, and for each earlier $n$ only finitely many shells can contribute such shadows at $x$. Shrinking the radius excludes the remaining finite set. Thus the kernel has no accumulation on the bottom line.
3. The interior outside the star of $B$ is relatively closed. Exhaust the upper half-plane by compact sets as before. In each compact residual shell choose finitely many additional points $p\in D$ outside the two-steps-earlier compact set. Each selected point shares a cover member with some residual $q$ and satisfies $y_q<2y_p$, $y_p<2y_q$ and $|a_p-a_q|<\min(y_p^2,y_q^2)$. These are open conditions in either variable and hold at equality of the points, so density and compactness give the selections covering that shell. They form a locally finite set in the interior. If such a $p$ belonged to $H(x,r/4)$, the inequalities would put its corresponding $q$ in $H(x,r)$. For $r=f(x)$ this contradicts the choice of $q$ outside the star of $B$. Hence the enlarged kernel still avoids a neighbourhood of each bottom point. It is closed discrete and its star covers the entire space.

## Other questions and verification scope

The remaining entries record the obligations of this development. A pending entry does not assert that a problem remains open in the literature. The chapter uses a **countable point kernel** for star-Lindelöfness. Some later papers call this star countability and reserve star-Lindelöfness for a Lindelöf subspace kernel.

| Question | Margin | Status in this development |
| --- | --- | --- |
| 1 | 33 | Pending. Compactness of every 1½-starcompact Moore space without the chapter's extra hypothesis on the bounding number. |
| 2 | 34 | Pending. A ccc pseudocompact space failing 2-starcompactness, or its exclusion. |
| 3 | 35 | Pending. Same existence question for pseudocompact topological groups. |
| 4 | 36–37 | Pending. Normal star-Lindelöf examples of uncountable or continuum extent, and attainment by a closed discrete subset of continuum size. |
| 5 | 38–39 | Pending. Closed embeddings in the Tychonoff and normal cases. A sufficient condition for the Tychonoff case is given by [Song](https://doi.org/10.2478/s11533-013-0276-y). |
| 6 | 40–41 | Pending. Extent of normal discretely star-Lindelöf spaces and ZFC uncountability. |
| 7 | 42 | Pending. Determine the strict steps in the integer and half-integer star-refinement paracompactness hierarchy. |
| 8 | 43 | Pending. Existence of an (a)-space whose product with the convergent sequence fails (a). |
| 9 | 44–45 | Pending. Consistency of a successor-size closed discrete set above the density with strictly increasing power sets, including the separable case. See [da Silva](https://dml.cz/handle/10338.dmlcz/119558). |
| 10 | 46–47 | Pending. The corresponding question with the product of cellularity and character, including the first-countable ccc case. |
| 11 | 48 | Pending. Property (a) for normal or countably paracompact almost-disjoint-family spaces. |
| **12** | **49** | **Both directions proved in Lean** as above. |
| 13 | 50–51 | Pending. Conditions on X for property (a) or absolute countable compactness of its product with its Stone–Čech compactification. |
| 14 | 52 | Pending. Sharp extent bounds for star-Lindelöf spaces with property (a). |

Lean 4.24.0 and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` were used. With that Mathlib on the search path run `lean Stars.lean`. The two directions, both equivalences with the auxiliary positive-function condition, the disc test and the final theorem print only `propext`, `Classical.choice` and `Quot.sound`.
