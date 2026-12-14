# Chapter 43 · Topological transformation groups, selected topics

Michael Megrelishvili, *Open Problems in Topology II* (2007), pp. 423–434 and references. The accompanying [Lean development](Chapter43.lean) addresses Question 2.5. Other answers below use published results and are not represented as machine-checked proofs.

## Question 2.5 (991) · The weak ball need not be maximal

**No.** The Lean proof `question2_5` uses an infinite-dimensional example and the defining factorization property of the maximal compactification. The group is the full group of surjective real linear isometries with the strong operator topology.

### A separable reflexive example

Let $H=\ell^2(\mathbb N,\mathbb R)$ and give $V=\mathbb R\times H$ the maximum norm. The countable orthonormal basis of $H$ is linearly independent and has dense span. This proves infinite dimension and separability. Both factors are complete, so $V$ is Banach.

Lean verifies reflexivity as surjectivity of the canonical map into the double strong dual. For $H$ this follows by applying Riesz representation to a bidual functional composed with the Riesz map. For $V$, write $p,q$ for the scalar and Hilbert projections. If $\Phi\in V^{**}$, the map $g\mapsto\Phi(g\circ q)$ is evaluation at some $w\in H$. Every $f\in V^*$ has the decomposition
$$f=f(1,0)\,p+g\circ q,\qquad g(v)=f(0,v).$$
Thus $\Phi(f)=f(\Phi(p),w)$. The formal results are `hilbert_reflexive`, `max_product_reflexive` and `example_space`.

### A function missing from the weak ball

Put $a=(1,0)$. For every finite set $F$ of continuous linear functionals on $V$, the linear map $w\mapsto(\phi(0,w))_{\phi\in F}$ has a nonzero kernel. Choose a unit vector $w_F$ in that kernel. The points $z_F=(1,w_F)$ lie on the sphere and converge weakly to $a$ as $F$ increases by inclusion. Each functional eventually agrees exactly with its value at $a$, yet $d(z_F,a)=1$ always.

Consequently inclusion of the norm sphere into the weak ball is not an embedding. The function $u(x)=d(x,a)$ has no continuous extension to that ball. The proofs `flat_net` and `question2_5_distance` work for every infinite-dimensional real normed second factor. Also $|u(gx)-u(x)|\le d(ga,a)$, so $u$ is right uniformly continuous for the action. The theorem `strong_not_maximal` proves failure of the RUC extension property.

### Direct obstruction to maximality

The chapter allows compactifications whose dense image map need not embed the domain. To handle that convention directly, let $S$ be the norm sphere and form
$$j(x)(y)=d(x,y),\qquad K=\overline{j(S)}\subseteq[0,2]^S.$$
The closure is compact Hausdorff in the product topology. Each member is 1-Lipschitz because the defining inequalities are closed under pointwise limits. The action $(g\cdot f)(y)=f(g^{-1}y)$ preserves $K$ and satisfies $j(gx)=g\cdot j(x)$. Joint continuity follows from the estimate
$$|f'(g'^{-1}y)-f(g^{-1}y)|\le d(g'^{-1}y,g^{-1}y)+|f'(g^{-1}y)-f(g^{-1}y)|.$$
Lean checks the topological group laws, continuity of the sphere action, and all compactification conditions in `strong_group`, `sphere_action_continuous` and `profile_compactification`.

A maximal compactification must admit a continuous factor map into this one that agrees with $j$ on the sphere. Composing such a map from the weak ball with evaluation at $a$ would extend $u$, a contradiction. Thus even a continuous factor without equivariance is impossible. The theorems `no_profile_factor` and `question2_5_infinite_no_equivalence` establish the obstruction independently of the abstract construction by RUC functions.

### Finite-dimensional obstruction

Already for $V=\mathbb R$ the two-point sphere cannot map densely by inclusion into the weak unit ball $[-1,1]$. A homeomorphism carries a dense image to a dense image. The theorem `question2_5_no_equivalence` excludes every such homeomorphism using the weakly continuous identity functional.

For a stronger published obstruction in which inclusion **is** an embedding see [Tomás Ibarlucía and Michael Megrelishvili, Theorem 4.12](https://u.cs.biu.ac.il/~megereli/21Ibarl_Megrel_Advances.pdf), *Advances in Mathematics* 380 (2021), 107599. They treat $L^p[0,1]$ for $1<p<\infty$, $p\ne2$.

## Other literature answers

| Question | Conclusion and justification |
|---|---|
| 2.2 (987) | **An example exists.** [Vladimir Pestov](https://www.sciencedirect.com/science/article/pii/S0001870816301293) constructs a transformation group without nontrivial equivariant compactifications. |
| 6.3, 6.4 (1006–1007) | **Yes, then no.** The additive group of $c_0$ is abelian and fails reflexive representability, as shown by [Stefano Ferri and Jorge Galindo](https://www.impan.pl/shop/publication/transaction/download/product/89779), *Studia Mathematica* 193 (2009). |
| 6.5 (1008) | **No.** [N. J. Kalton](https://doi.org/10.1093/qmath/ham018) proved that $c_0$ has no uniform embedding into a reflexive Banach space. Universality would supply one. |
| 6.7 (1009) | **Neither group is reflexively representable.** For $c_0$ use the result above. For $C[0,1]$ use its copy of $c_0$ obtained by assigning disjoint triangular bumps of height $a_n$ on successive dyadic intervals to a null sequence $(a_n)$. This is an isometric linear embedding, and a proper representation would restrict to the subgroup. |
| 6.12 (1013) | **No.** Apply the Gao–Pestov quotient theorem recalled on p. 432 to the abelian Polish group $c_0$. The source is Hilbert representable and hence reflexively representable, whereas the quotient fails that property. |
| 7.5 (1020) | **No**, already for a trivial group. [Antonio Avilés and Piotr Koszmider](https://doi.org/10.1215/00127094-2348447), *Duke Mathematical Journal* 162 (2013), 2285–2299, give a continuous image of an RN compactum which fails to be RN. The map is equivariant for trivial actions. |
| 7.7 (1022) | **Yes.** [Glasner, Megrelishvili and Uspenskij, Theorem 1.2 and pp. 324–326](https://u.cs.biu.ac.il/~megereli/MetrEnvel_GMUsp08.pdf), *Israel Journal of Mathematics* 164 (2008), 317–332, prove metrizability for compact metric RN systems. |

## Other numbered questions

The following groups remain unresolved in this contribution. No general open-status claim is intended.

| Questions | Subject |
|---|---|
| 2.3–2.4 (988–990) | V-groups under local precompactness or local pseudocompactness, including the rational and p-adic examples |
| 2.6, 2.7, 2.9, 2.10 (992–995) | Transitivity, dimension, orbit-space compactifications and completions |
| 3.3, 3.5 (996–997) | Weak equivariant normality and the specified normed-space actions |
| 4.2, 4.5–4.7, 4.9 (998–1003) | Universal actions and groups, homogenizability |
| 5.2–5.3 (1004–1005) | Free topological G-groups |
| 6.9–6.11 (1010–1012) | Uniform embeddings, free groups and universal reflexively representable groups |
| 6.13–6.17 (1014–1018) | Polish quotients, trivial representations, the Hilbert cube group and Asplund versus reflexive representability |
| 7.4, 7.6, 7.8 (1019, 1021, 1023) | Eberlein and Hilbert factors, and the RUC–Asplund equality |

Run `lean Chapter43.lean` in the configured Mathlib environment. All 33 axiom checks in `TopologyII.Chapter43` report only standard Lean principles.
