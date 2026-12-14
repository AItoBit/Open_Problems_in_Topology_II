# Sequential order

[Lean source](SequentialOrder.lean) · Alan Dow, Chapter 12, pp. 125–127 · Namespace `DowSequential`

The file implements transfinite sequential closure and two reductions for the compact-space questions. It also constructs witnesses for Questions 5 and 6 at orders zero and one. The general existence and consistency questions are outside these verified results.

## What the proof establishes

For a subset $A$, `stage A a` is the chapter's $A^{(a)}$. Stage zero is $A$, successor stages use Mathlib's `seqClosure`, and nonzero limit stages take unions. `setOrder` takes the least ordinal giving a sequentially closed stage. `spaceOrder` takes the supremum of those ordinals. Small ordinals suffice for the resulting ranks even when the space lies in a higher type universe.

* **Stabilization.** A sequence in stage $\omega_1$ has all its terms in stages below $\omega_1$. Their countable supremum is still below $\omega_1$, as is its successor. The limit therefore belongs to stage $\omega_1$. All stages lie in that stage, and for sequential spaces it equals the closure.
* **Countable witnesses.** Membership at any fixed stage is witnessed by a countable subset of the original set at the same stage. At successors take the union of the witnesses for the terms of a converging sequence. At a limit use a single earlier stage.
* **Reduction to separable compacta.** For any ordinal $a$, a Hausdorff compact sequential space of order greater than $a$ exists exactly when some such space has a countable dense subset $D$ with $D^{(a)}$ smaller than the space. Start with a countable witness for a jump at $a+1$, pass to its closure and use the forward preservation of stages by continuous maps. See `compact_reduction`. This equivalence works separately for each proposed bound. It does not construct a single witness attaining a limit from a family of different spaces.
* **Sequential compactness.** If a sequence in a compact sequential T₁ space has no convergent subsequence, every tail image is sequentially closed. Otherwise a sequence converging outside that tail avoids every finite initial segment of the tail, allowing extraction with strictly increasing indices. The tail images are therefore closed. Compactness gives a point in every tail, yielding a constant subsequence and a contradiction.

## Question ledger

| Question | Margin | Result and remaining issue |
| --- | --- | --- |
| 1 | 330 | `q1_countable_reduction` and `q1_dense_reduction` are equivalences for the actual Hausdorff compact existence question. No unconditional example above two or impossibility proof is produced. |
| 2 | 331 | `compact_reduction` applies to every candidate finite bound. It does not decide the PFA assertion. Dow and Tokgöz give a restricted bound of $\omega$ under PFA for compact scattered sequential spaces of scattering height at most $\omega_1$. |
| 3 | 332 | **Affirmative in the literature.** Dow reports order $\omega_1$ in the Cohen model in §5 of the survey linked below. The consistency construction is not formalized. |
| 4 | 333 | Unresolved here for each of $\mathfrak b=\mathfrak c>\omega_1$ and $\mathfrak s=\mathfrak c>\omega_1$. Dow’s Theorem 2.2 uses five levels numbered **0 through 4**. Its level count alone gives no example above order four. |
| 5 | 334 | `q5_zero` and `q5_one` prove the stronger scattered-and-aligned conclusion directly at both orders. The witnesses are a singleton and the convergent sequence $\omega+1$. The general transfer to scattered spaces is unproved here. |
| 6 | 335 | `q6_zero`, `q6_one`, and `q6_upper` verify two realizations and the ordinal bound. `q1_implies_q6_above_two` transfers any affirmative Q1 witness. The general ZFC spectrum is not determined. Shakhmatov and Shibakov give relative results for countably compact groups under diamond. |

The noncompact countable-space construction on p. 126 is not formalized. The file assumes no forcing principles. The ledger reports the scope of these proofs, without inferring present-day open status from a missing argument.

## Sources and checks

* [A. Dow, Set-Theoretic Update on Topology, §5, p. 350](https://webpages.charlotte.edu/adow/dow.pdf#page=16) and [Gaspar-Arreola, Hernández-Hernández and Hrušák, Scattered spaces from weak diamonds](https://produccion.siia.unam.mx/Publicaciones/ProdCientif/PublicacionFrw.aspx?id=489626&scopus=0).
* [A. Dow, Sequential order under MA, Theorem 2.2](https://webpages.charlotte.edu/adow/seql5.pdf#page=3).
* [A. Dow and S. Tokgöz, More on sequential order of compact scattered spaces (2018)](https://journals.tubitak.gov.tr/math/vol42/iss3/38/).
* [D. Shakhmatov and A. Shibakov, Countably compact groups and sequential order](https://arxiv.org/abs/1903.08041).

Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked the source with the 40 theorem audits appended. Only the standard dependencies `propext`, `Classical.choice`, and `Quot.sound` appeared. To recheck the file in a matching project, run `lake env lean SequentialOrder.lean`.
