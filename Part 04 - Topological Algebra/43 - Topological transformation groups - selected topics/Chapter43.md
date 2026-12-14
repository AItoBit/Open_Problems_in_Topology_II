# Chapter 43 · Topological transformation groups, selected topics

Michael Megrelishvili, *Open Problems in Topology II* (2007), pp. 423–434 and references. The accompanying [Lean development](Chapter43.lean) addresses Question 2.5. Other answers below use published results and are not represented as machine-checked proofs.

## Question 2.5 (991) · The weak ball need not be maximal

**No.** There are two separate obstructions.

### Failure of density

Already $V=\mathbb R$ is a separable reflexive Banach space. Its unit sphere consists of two points and cannot map densely by inclusion into the weak unit ball $[-1,1]$. A homeomorphism carries a dense image to a dense image. Consequently the proposed equivalence fails even without equivariance. The Lean theorem `question2_5_no_equivalence` excludes every such homeomorphism, using the weakly continuous identity functional. This argument uses the dense-image convention for compactifications, including improper ones.

### Failure in infinite dimension

Let $W$ be any infinite-dimensional real normed space. Give $V=\mathbb R\times W$ the maximum norm, and set $p=(1,0)$. For the question one may choose the separable Hilbert space $W=\ell^2$. The finite direct sum is then separable, complete and reflexive. Indeed the maximum norm is equivalent to the Hilbert sum norm and reflexivity is invariant under Banach space isomorphism.

1. For a finite set $F$ of continuous linear functionals on $V$, the linear map $w\mapsto(\phi(0,w))_{\phi\in F}$ has a nonzero kernel because its target is finite dimensional. Choose a unit vector $w_F$ in that kernel.
2. The points $z_F=(1,w_F)$ belong to the unit sphere. Directed by inclusion of finite sets, this net converges weakly to $p$, since each functional eventually agrees exactly with its value at $p$. Yet $d(z_F,p)=1$ always.
3. Consequently inclusion of the norm sphere into the weak ball is not an embedding. The bounded continuous function $u(x)=d(x,p)$ has no continuous extension to the weak ball.
4. For every isometric action, $|u(gx)-u(x)|\le d(gp,p)$. For the strong operator topology the orbit of $p$ is continuous, so $u$ is right uniformly continuous for the action. The maximal equivariant compactification must extend $u$ by the chapter's RUC characterization on p. 424.

The Lean proofs `annihilator`, `flat_net`, `question2_5_not_embedding`, `question2_5_distance`, and `question2_5_not_maximal` check this obstruction with Mathlib's `WeakSpace`. The last theorem disproves even the extension property restricted to functions bounded by two. The Hilbert choice of $W$, its reflexivity and the abstract identification of the maximal compactification with the RUC construction are textbook inputs outside that theorem.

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

Run `lean Chapter43.lean` in the configured Mathlib environment. Five axiom checks in `TopologyII.Chapter43` report only standard Lean principles.
