# Problems about the uniform structures of topological groups

Ahmed Bouziad and Jean-Pierre Troallic, *Open Problems in Topology II* (2007), pp. 359–366.

[Lean source](Chapter38.lean) · Namespace `TopologyII.FunctionalBalance`

**Question 6(b) has a negative answer.** The proof below, including the construction of the Hausdorff group topology, is verified in Lean. The other questions have answers reported in two 2026 preprints or follow from their conclusions. Their main results are external to this development.

## A bounded Hausdorff group that is not functionally balanced

Let $I=[0,1]$ and let $G$ consist of all increasing order automorphisms of $I$, with multiplication by composition. Use the identity neighborhood basis

$$U_\delta=\{g\in G:\forall z\in I,\ |g(z)-z|<\delta\},\qquad \delta>0.$$

Finite intersections use the smaller radius, a product of two elements of $U_{\delta/2}$ lies in $U_\delta$, and inversion preserves $U_\delta$ by substitution. For fixed $g$, uniform continuity of $g$ on the compact interval gives $gU_\eta g^{-1}\subseteq U_\delta$ for some $\eta>0$. These conditions construct a group topology. Point evaluations are continuous and separate the elements, so the topology is Hausdorff. See `basis`, `continuous_eval` and `hausdorff`.

### Boundedness in the uniform sense

Given a left uniformly continuous real-valued $f$, put $F(g)=f(g^{-1})$. Choose $\delta>0$ so that whenever $|g(z)-h(z)|<\delta$ for every $z$, one has $|F(g)-F(h)|\leq 1$. This uses $g h^{-1}\in U_\delta$.

The pointwise midpoint $k=(g+h)/2$ is a strictly increasing continuous map fixing both endpoints, hence an automorphism by the intermediate value theorem. Induction using this midpoint proves

$$\left(\forall z,\ |g(z)-h(z)|<2^n\delta\right)\quad\Longrightarrow\quad |F(g)-F(h)|\leq 2^n.$$

Take $n$ with $2^n\delta>1$ and put $h=1_G$. Then $|f|$ is bounded by $2^n+|F(1_G)|$ everywhere. This proves boundedness in the chapter's sense. See `make_aut`, `midpoint`, `dyadic_bound` and `bounded_aut`.

### A witness against FSIN

Set $m=1/2$ and $w(g)=g^{-1}(m)$. This function takes values in $I$. If $x^{-1}y\in U_\epsilon$, evaluate the displacement inequality at $y^{-1}(m)$ to get $|w(x)-w(y)|<\epsilon$.

Given $\delta>0$, set $t=\min(\delta,1)/2$ and $a(z)=(1-t)z+tz^2$. Then $a\in U_\delta$ and $p=a(m)<m$. Define

$$r(z)=\min\!\left(1,\max\!\left(0,\frac{z-p}{m-p}\right)\right),\qquad
g(z)=\frac{z+r(z)}{2}.$$

This $g$ is strictly increasing, continuous and fixes the endpoints. Since $r(p)=0$ and $r(m)=1$, we have $g(m)-g(p)>1/2$. Taking $x=g^{-1}$ and $y=(ga)^{-1}$ gives $xy^{-1}=a\in U_\delta$ while $|w(x)-w(y)|>1/2$. Hence $w$ fails right uniform continuity. See `perturb`, `stretch`, `witness_luc`, `witness_not_ruc` and `bounded_counterexample` (margin 826).

## Other questions and verification boundary

Two relevant research reports are D. Peng, L.-H. Xie and J. Yang, [*The answer about Itzkowitz's Problems on FSIN groups*, Theorem 1.3](https://arxiv.org/abs/2609.07438) (A), and the same authors, [*Uniform retractions onto a probability measure algebra and an application to topological groups*, Theorem A](https://arxiv.org/abs/2611.01802) (B). The indexed preprint statements were checked. Their proofs have not been independently audited here. A reports that every Hausdorff FSIN group is SIN. B reports an injective Polish group failing FSIN. The following consequences use those reports explicitly.

| Question | Answer and support |
|---|---|
| 1–3 · 821–823 | Yes by A together with the verified inclusions $\mathrm{SIN}\subseteq\mathrm{SFSIN}\subseteq\mathrm{FSIN}$. The bounded-group equivalence of the two functional properties is also verified independently in `BoundedGroup.equiv`. |
| 4 · no printed margin number | Yes by A. Uniform discreteness transfers using one smaller entourage, verified in `SIN.discrete_family`. |
| 5 · 824 | Yes by A, without the boundedness hypothesis. |
| 6(a) · 825 | No according to B. The interval group argument above does not establish injectivity. |
| 6(b) · 826 | No by the full Lean counterexample above. |
| 7 · 827 | Yes by A and the discrete-family argument applied to singletons. |
| 8 · 828 | Yes by A. Inversion converts the uniformity comparison to the reverse one, so a finite left net at a sufficiently small entourage is a right net at the requested entourage. See `SIN.opposite` and `SIN.precompact`. |
| 9 · 829 | Yes by A, independently of the precompactness assumption. |
| 10 · 830 | Yes by A and the balanced-group embedding theorem cited by Bouziad and Troallic on p. 363, reference [9] there. This additional theorem is external. |
| 11–13 · 831–833 | Yes by A, without assumptions on product embeddings, narrowness or countability. |

The file prints the axioms of its twenty theorems. Lean reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.
