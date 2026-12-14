# Chapter 24 · Čech–Stone remainders of discrete spaces

Peter Nyikos, *Open Problems in Topology II* (2007), pp. 207–216. The numbers below are local to the chapter. The margin numbers are included for cross-reference.

## A restriction in Problem 5

**Yes, as worded.** If $\Omega$ holds, then $\operatorname{cf}(\mathfrak c)>\aleph_1$. This excludes singular continua of cofinality exactly $\aleph_1$, even far above $\aleph_1$. This observation is an immediate application of König's theorem to a power equality already recorded in §1 of the chapter. It leaves open any request for restrictions *beyond* that equality.

Here is the proof verified by `omega_cofinality` in [CechStone.lean](CechStone.lean). Write $D^*$ for the space of free ultrafilters on a discrete set $D$, and $A^*$ for the part of it supported on $A$. The Lean hypothesis is an actual homeomorphism $h:\omega^*\to D^*$ with $|D|=\aleph_1$.

1. The sets $A^*$ form a clopen base. Compactness of $D^*$ gives a finite subcover of each clopen by such sets. Finite unions give a single representative. Also $A^*\subseteq B^*$ exactly when $A\setminus B$ is finite, since every infinite set supports a free ultrafilter. These are `represent` and `basic_subset_iff`.
2. Partition $D$ into infinite rows $R_i$ indexed by $D$. Take $A_i\subseteq\omega$ representing $h^{-1}[R_i^*]$. The $A_i$ are infinite and pairwise almost disjoint. Given arbitrary $f_i\subseteq\omega$, represent $h[f_i^*]$ by $B_i\subseteq D$. Form $T=\bigcup_i(R_i\cap B_i)$, and choose $g$ representing $h^{-1}[T^*]$. Then $(g\cap A_i)^*=(f_i\cap A_i)^*$ for all $i$. Thus $g$ agrees with every binary coloring off a finite error on its row. This is the strong Q-sequence of Theorem 3.2, verified in `omega_strongQ`.
3. With each row colored constantly according to $i\in S$, the resulting $g$ recovers $S\subseteq D$ by $i\in S\iff |A_i\cap g|=\aleph_0$. This gives $2^{\aleph_1}\le\mathfrak c$. Monotonicity gives equality. Now $\aleph_1<\operatorname{cf}(2^{\aleph_1})$ by König's theorem.

For comparison, over a model of GCH take $\lambda=\aleph_{\omega_1}$. Every sequence of length $\omega$ in $\lambda$ is bounded, and $\mu^\omega\le 2^\mu<\lambda$ for infinite $\mu<\lambda$, so $\lambda^\omega=\lambda$. The [Cohen–Solovay theorem, as stated by Honzík, Theorem 1.1](https://karolinum.cz/data/clanek/5185/PheH_1_2015_04_Honzik.pdf#page=2) gives a cofinality-preserving extension with $\mathfrak c=\lambda$. This illustrates why uncountable cofinality and failure of CH alone leave room for the excluded case. The forcing comparison is external to Lean.

## Two meanings of Problem 4

The printed definition on p. 213 excludes induction by a **total injection** from $\omega$ to itself. For this wording `problem4_total` works without $\Omega$. The predecessor map induces an autohomeomorphism on free ultrafilters inverse to the successor shift. Were it induced by an injection $g$, the injection $f(n)=g(n+1)$ would act as the identity on the remainder. But $g(0)$ is omitted by $f$, so its forward orbit has distinct terms. A free ultrafilter supported on the even terms is moved to one supported on the odd terms, a contradiction.

The usual definition also permits bijections between cofinite sets. The predecessor map **is trivial** in that convention. The stronger intended conclusion follows from [Chodounský, Dow, Hart and de Vries (2016), *The Katowice problem and autohomeomorphisms of* $\omega_0^*$](https://doi.org/10.1016/j.topol.2016.08.006), [full text](https://webpages.charlotte.edu/adow/katowiceproblem.pdf). The stronger theorem has not been formalized here.

## Question ledger

| Local | Margin | Question and result |
|---|---|---|
| 1 and 1′ | 438 | Is $\Omega$ consistent, equivalently can the two quotient Boolean algebras modulo finite sets be isomorphic in ZFC models? Necessary conditions above only. No consistency or impossibility proof here. |
| 2 | 439 | Uniform ultrafilter spaces of distinct infinite cardinals. The chapter's Theorem 2.1 excludes unequal cofinalities. No general answer here. |
| 3 | 440 | A strong Q-sequence together with $\mathfrak d=\aleph_1$ and the specified dense oval. **Yes in the literature.** See §3, consequences (2)–(4) and the model attributed to Chodounský, and §4 of the [2016 paper](https://webpages.charlotte.edu/adow/katowiceproblem.pdf). Lean proves the strong Q consequence of $\Omega$, without the consistency argument. |
| 4 | 441 | Nontrivial autohomeomorphisms. Both readings are addressed above. |
| 5 | 442 | Additional restriction on the continuum. Verified cofinality bound above. |
| 6 | 443 | Existence or nonexistence of P-points under $\Omega$. Lean rules out uniform P-points of the full $\omega_1^*$ via `large_not_PPoint`. The subuniform case remains. |
| 7 | 444–447 | Further implications for $\mathfrak a,\mathfrak i,\mathfrak r,\mathfrak u$. Undecided here. |
| 8 | 448–449 | Failure of club and stick. Lean proves the implication from the family in Problem 9, without deriving that family from $\Omega$. |
| 9 | 450 | More than $\aleph_1$ disjoint clopens each meeting the uniform ultrafilters. The existence implication is unresolved here. |
| 10 | 451 | Cichoń cardinals outside the part below $\mathfrak d$. No further implication established. |
| 11 | 452 | Exclusion of $\omega_2$-ovals. Unresolved here. |
| 12 | 453 | An $\omega_1$-oval whose exterior is also such an oval. Unresolved here. |

Two auxiliary arguments are worth recording. For Problem 6, inject the base into $\mathcal P(\omega)$ and let each bit partition the base. An ultrafilter decides each bit. A basic P-point neighborhood inside all these decisions would be supported on a set with at most finitely many errors per bit. Outside the countable union of errors only one code is possible. This contradicts uniformity. For Problems 8–9, represent the clopens by uncountable sets meeting pairwise in finite sets. A stick family would assign each representative a contained infinite member, which cannot be reused. This injects the clopen family into $\omega_1$, a contradiction (`clopens_refute_stick`).

The file uses Mathlib's ultrafilter topology. Its principal axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
