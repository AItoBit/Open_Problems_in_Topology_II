# The dynamics of tiling spaces

Alex Clark, chapter 46 of *Open Problems in Topology II* (2007), pp. 463–467, questions 1079–1094. We treat labelled one-dimensional interval tilings with a fixed Sturmian language. The Lean file constructs the suspension quotients and their maps explicitly.

## Q7 and Q10

**All positive choices of the two tile lengths are linearly equivalent. None of these flows is topologically weakly mixing or topologically mixing.** No restriction on the continued fraction of the irrational slope is needed. The result is consistent with the balanced-sequence criterion in [Sadun, *Finitely Balanced Sequences and Plasticity of 1-Dimensional Tilings*](https://arxiv.org/abs/1501.05328).

### Coding

Fix $0<\alpha<1$. Take the closure $H$ in $[0,1]^{\mathbb Z}$ of all phase sequences $w_i=\{t+i\alpha\}$, allowing any real intercept $t$ and using braces for fractional part. Write $T$ for left shift and set $s_i=\alpha+w_i-w_{i+1}$. On an original sequence this is the difference of the floors at the next and current positions. Thus the symbols are zero or one and remain so under passage to the closure.

For irrational slope this model is conjugate to the usual Sturmian subshift. Its image under the continuous symbol map is the closure of the mechanical words, by compactness. Equivalently a single irrational rotation orbit approximates every finite mechanical block because its interval of intercepts has nonempty interior. The phases modulo one advance by $\alpha$ even at limits, by continuity into the circle. Dense irrational rotation therefore brings each trajectory arbitrarily close to zero from above. If two phase trajectories give the same symbols, their difference is constant. Since both come arbitrarily close to zero and never go negative, the constant is zero. This argument also handles the two limiting codings at a boundary.

The file proves compactness, the formula for mechanical words, the binary symbol property, shift compatibility and the last injectivity argument with the endpoint approximation hypothesis explicit. The dense irrational rotation step and the identification with the geometric tiling hull are ordinary mathematics here. In the geometric identification, $[w,t]$ places the origin at vertical offset $t$ from the left endpoint of the tile labelled $s_0$. Moving through a tile changes representatives by the seam below. The local matching topology agrees with the suspension topology by agreement of long finite words and small changes of offset.

### Change of lengths

Let $r(w)=a+(b-a)s_0$ for positive lengths $a,b$. With $m=(1-\alpha)a+\alpha b$ and $v(w)=(b-a)w_0$ we have
$$r=m+v-v\circ T.$$
For a second choice write $r'=m'+v'-v'\circ T$. Put $c=m'/m>0$ and $u=v'-cv$. Thus $r'=cr+u-u\circ T$. This computation is `normalized_tile` and `equivalent_normalized`.

The suspension relation identifies $(w,t+r(w))$ with $(Tw,t)$ for every real $t$. The map
$$[w,t]_r\longmapsto[w,ct+u(w)]_{r'}$$
respects that relation because $cr(w)+u(w)=r'(w)+u(Tw)$. It is continuous by the quotient topology. The inverse uses slope $1/c$ and correction $-u/c$. Vertical translation by $a_0$ becomes translation by $ca_0$. Lean constructs the inverse and proves these identities in `changeHomeo`, `transfer_flow`, and `q7_mechanical`.

Taking the target roof to be one and projecting vertical time modulo one gives the continuous onto circle factor in `q10_mechanical`. A circle factor of positive speed $c$ precludes mixing. Pull back disjoint open arcs. At each time $n/c$ the phase is unchanged, and these times are arbitrarily large. This is the general Lean theorem `factor_not_mixing`.

### Finite local changes

There is also a direct extension to positive roof functions depending on a fixed finite window of labels, given here in ordinary mathematics. Shift the window to indices $0,\ldots,N-1$. Shifting a function by a finite number of iterates changes it by a continuous coboundary, by telescoping. On the lower mechanical sequences a window function is a step function of the intercept $t\in[0,1)$ with cuts among $\{-j\alpha\}$ for $1\leq j\leq N$. Each indicator of the interval from such a cut up to 1 equals
$$\lfloor t+j\alpha\rfloor-\lfloor j\alpha\rfloor
=\sum_{i=0}^{j-1}s_i-\lfloor j\alpha\rfloor.$$
The constant function and these indicators span the step functions on this finite partition. Each sum is $j\alpha+w_0-w_j$ and hence constant modulo a continuous coboundary. The resulting identity extends by continuity from the mechanical sequences to the hull. The constant is positive since it is the average with respect to uniform intercepts. This covers finite local relabelling before length assignment. Arbitrary continuous nonlocal roof changes are outside the conclusion.

## Question ledger

| Q | Scope of answer |
|---|---|
| 1 | Linear equivalence is proved for the preceding roof changes. No classification of homeomorphic self-similar tiling spaces here. |
| 2–3 | The chapter supplies the Sturmian shape calculation. The Penrose and general polyhedral-shape assertions remain untreated. |
| 4–5 | The explicit circle factor above does not prescribe a homotopy class of a given bundle projection. These bundle questions remain. |
| 6 | Linear equivalences with nonzero time scaling preserve proximity by uniform continuity on the compact hull and divergence of the rescaled times. This does not address arbitrary homeomorphisms. |
| 7 | Yes for the Sturmian deformations above. |
| 8 | The continuous roof equation gives a sufficient criterion. No necessity is asserted for arbitrary conjugacies. |
| 9 | Mixing excludes a circle factor for real flows. The reverse implication for larger alphabets is not proved here. |
| 10 | No for Sturmian length suspensions, including finite local changes. Neither mixing property holds. |
| 11–13 | The obstruction requires a circle factor. No decision for the pinwheel mixing questions or general arithmetic characterization is claimed. |
| 14–15 | [Best and Peres, *The Pisot substitution conjecture via edit exponents*, Theorem 1](https://hexagonmath.org/pdf/2612.00557v1) reports pure point spectrum for the irreducible Pisot shift and its Perron tiling flow, including the unimodular case. This December 2026 manuscript is a recent external claim. Its proof and the external formalization discussed in §1 have not been independently checked here. |
| 16 | No quiver invariant is constructed in this module. |

## Verification

The 24 named theorems in `Chapter46.lean` use only standard Lean foundations. In particular the two mechanical-model theorems require only a slope strictly between zero and one and the stated positive lengths.
