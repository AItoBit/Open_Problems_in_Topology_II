import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extension over countable products

Ohta and Yamazaki, Chapter 5, Questions 8–10 (margins 119–121).
The coordinate maps need not be inclusions, and no closedness is required.
-/
noncomputable section
namespace TopologyII.Extensions
open Set Filter Real
open scoped Topology

variable {A : Type*} {X : Type*} [TopologicalSpace A] [TopologicalSpace X]

def CEmbedded (i : A → X) : Prop :=
  ∀ f : A → ℝ, Continuous f → ∃ g : X → ℝ, Continuous g ∧ ∀ a, g (i a) = f a

def CStarEmbedded (i : A → X) : Prop :=
  ∀ f : A → ℝ, Continuous f → (∃ r, ∀ a, |f a| ≤ r) →
    ∃ g : X → ℝ, Continuous g ∧ ∀ a, g (i a) = f a

def UOmegaEmbedded (i : A → X) : Prop :=
  ∀ f : A → ℝ, Continuous f → ∃ g : X → ℝ, Continuous g ∧ ∀ a, f a ≤ g (i a)

/-- Chapter 5, page 37. -/
theorem c_iff (i : A → X) (hi : Continuous i) :
    CEmbedded i ↔ CStarEmbedded i ∧ UOmegaEmbedded i := by
  constructor
  · intro h
    refine ⟨fun f hf _ => h f hf, fun f hf => ?_⟩
    obtain ⟨g, hg, hgf⟩ := h f hf
    exact ⟨g, hg, fun a => (hgf a).ge⟩
  rintro ⟨hs, hu⟩ f hf
  obtain ⟨b, hb, hba⟩ := hu _ hf.abs
  let d := fun x => 1 + |b x|
  have hd : Continuous d := continuous_const.add hb.abs
  have hp (x) : 0 < d x := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
  obtain ⟨g, hg, hgf⟩ := hs (fun a => f a / d (i a))
    (hf.div (hd.comp hi) (fun a => (hp (i a)).ne')) ⟨1, fun a => by
      rw [abs_div, abs_of_pos (hp _), div_le_one (hp _)]
      exact (hba a).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩
  refine ⟨fun x => g x * d x, hg.mul hd, fun a => ?_⟩
  change g (i a) * d (i a) = f a
  rw [hgf, div_mul_cancel₀ _ (hp _).ne']

section Truncate
variable {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]

/-- Keep exactly the first n coordinates. -/
def cut (z : ∀ i, Y i) (n : ℕ) (a : ∀ i, Y i) : ∀ i, Y i :=
  fun i => if i < n then a i else z i

theorem cut_continuous (z : ∀ i, Y i) (n : ℕ) : Continuous (cut z n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simpa only [cut, if_pos h] using (continuous_apply i : Continuous (fun a : ∀ i, Y i => a i))
  · simpa only [cut, if_neg h] using (continuous_const : Continuous (fun _ : ∀ i, Y i => z i))

theorem cut_near {f : (∀ i, Y i) → ℝ} (hf : Continuous f) (z x : ∀ i, Y i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, |f (cut z n y) - f x| < ε := by
  have hc : Tendsto (fun p : ℕ × (∀ i, Y i) => cut z p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply ((continuous_apply i).continuousAt.tendsto.comp tendsto_snd).congr'
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop i)] with p hp
    exact (if_pos hp).symm
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp ((hf.tendsto x).comp hc) ε hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  exact ⟨N, hb.mono fun y hy n hn => by
    simpa only [Function.comp_apply, Real.dist_eq] using h (hN n hn) hy⟩

/-- Credit at most one unit per step, using only the preceding coordinates. -/
def level (f : (∀ i, Y i) → ℝ) (z a : ∀ i, Y i) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (level f z a n) (min (level f z a n + 1) (f (cut z n a)))

variable (f : (∀ i, Y i) → ℝ) (z a : ∀ i, Y i)

omit [∀ n, TopologicalSpace (Y n)] in
lemma level_step (n : ℕ) :
    level f z a n ≤ level f z a (n+1) ∧ level f z a (n+1) ≤ level f z a n + 1 := by
  rw [level]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [∀ n, TopologicalSpace (Y n)] in
lemma level_mono : Monotone (level f z a) := monotone_nat_of_le_succ (fun n => (level_step f z a n).1)

omit [∀ n, TopologicalSpace (Y n)] in
lemma level_bound (n : ℕ) : level f z a n ≤ n := by
  induction n with
  | zero => simp [level]
  | succ n ih => rw [Nat.cast_succ]; exact (level_step f z a n).2.trans (by linarith)

lemma level_cont (hf : Continuous f) (n : ℕ) : Continuous (fun x => level f z x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [level]
    exact ih.max ((ih.add continuous_const).min (hf.comp (cut_continuous z n)))

lemma level_reaches (hf : Continuous f) {r : ℝ} (hr : r < f a) : ∃ n, r < level f z a n := by
  obtain ⟨N, hN⟩ := cut_near hf z a (sub_pos.mpr hr)
  have hlo (n : ℕ) (hn : N ≤ n) : r < f (cut z n a) := by
    linarith [(abs_lt.mp (hN.self_of_nhds n hn)).1]
  by_contra! h
  have grow (k : ℕ) : level f z a N + k ≤ level f z a (N+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := h (N+k+1)
      rw [level] at hi
      have hh := (min_le_iff.mp (max_le_iff.mp hi).2).resolve_right (not_le.mpr (hlo _ (by omega)))
      rw [Nat.cast_succ, ← Nat.add_assoc, level, min_eq_left (hh.trans (hlo _ (by omega)).le)]
      exact le_max_of_le_right (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (r - level f z a N)
  linarith [grow k, h (N+k)]

/-- Later increments are uniformly small in total near each point. -/
lemma level_tail (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ b in 𝓝 a, ∀ n ≥ N, level f z b n ≤ level f z b N + ε := by
  obtain ⟨M, hM⟩ := cut_near hf z a (show 0 < ε / 2 by linarith)
  obtain ⟨K, hK⟩ := level_reaches f z a hf (show f a - ε / 2 < f a by linarith)
  let N := max M K
  have hN := hK.trans_le (level_mono f z a (show K ≤ N from le_max_right _ _))
  refine ⟨N, ?_⟩
  filter_upwards [hM, (level_cont f z hf N).continuousAt.eventually (lt_mem_nhds hN)]
    with b hb hnb
  intro n hn
  change f a - ε / 2 < level f z b N at hnb
  induction n, hn using Nat.le_induction with
  | base => linarith
  | succ n hn ih =>
    rw [level]
    exact max_le ih (min_le_of_right_le (by
      linarith [(abs_lt.mp (hb n ((le_max_left M K).trans hn))).2]))

/-- The portion of the level contributed by a coordinate weight. -/
def share (e : ∀ i, Y i → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => share e n + (level f z a (n+1) - level f z a n) * e n (a n)

variable (e : ∀ i, Y i → ℝ)
  (he : ∀ i t, e i t ∈ Icc (0 : ℝ) 1) (ce : ∀ i, Continuous (e i))

omit [∀ n, TopologicalSpace (Y n)] in
include he in
lemma share_diff {m n : ℕ} (hmn : m ≤ n) :
    share f z a e m ≤ share f z a e n ∧
    share f z a e n - share f z a e m ≤ level f z a n - level f z a m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [share]
    have hn := sub_nonneg.mpr (level_step f z a n).1
    have hr := he n (a n)
    constructor
    · exact ih.1.trans (le_add_of_nonneg_right (mul_nonneg hn hr.1))
    · linarith [ih.2, mul_le_of_le_one_right hn hr.2]

include ce in
lemma share_cont (hf : Continuous f) (n : ℕ) :
    Continuous (fun x => share f z x e n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [share]
    exact ih.add (((level_cont f z hf _).sub (level_cont f z hf _)).mul
      ((ce n).comp (continuous_apply n)))

def total (b : ∀ i, Y i) := ⨆ n, share f z b e n

omit [∀ n, TopologicalSpace (Y n)] in
include he in
lemma share_bound {b : ∀ i, Y i} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ n ≥ N, level f z b n ≤ level f z b N + ε) :
    share f z b e N ≤ total f z e b ∧ total f z e b ≤ share f z b e N + ε := by
  have hh (n : ℕ) : share f z b e n ≤ share f z b e N + ε := by
    rcases le_total n N with hn | hn
    · exact (share_diff f z b e he hn).1.trans (le_add_of_nonneg_right hε)
    · linarith [(share_diff f z b e he hn).2, h n hn]
  exact ⟨le_ciSup (show BddAbove (range (share f z b e)) from
    ⟨_, forall_mem_range.mpr hh⟩) N, ciSup_le hh⟩

include he ce in
theorem total_cont (hf : Continuous f) : Continuous (total f z e) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := level_tail f z x hf h2
  obtain ⟨l, r⟩ := share_bound f z e he h2.le hN.self_of_nhds
  filter_upwards [hN, Metric.tendsto_nhds.mp ((share_cont f z e ce hf N).tendsto x) _ h2]
    with y hy hxy
  obtain ⟨l', r'⟩ := share_bound f z e he h2.le hy
  rw [Real.dist_eq, abs_lt] at hxy ⊢
  constructor <;> linarith [hxy.1, hxy.2]

omit [∀ n, TopologicalSpace (Y n)] in
lemma share_pair (n : ℕ) :
    share f z a e n + share f z a (fun i t => 1 - e i t) n = level f z a n := by
  induction n with
  | zero => simp [share, level]
  | succ n ih =>
    rw [share, share]
    linarith

omit [∀ n, TopologicalSpace (Y n)] in
lemma level_prefix {N n : ℕ} (b : ∀ i, Y i) (hn : n ≤ N) :
    level f z (cut b N a) n = level f z a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : cut z n (cut b N a) = cut z n a := by
      funext i
      by_cases hi : i < n
      · simp [cut, hi, show i < N by omega]
      · simp [cut, hi]
    rw [level, level, ih (by omega), hh]

omit [∀ n, TopologicalSpace (Y n)] in
lemma share_prefix {N n : ℕ} (b : ∀ i, Y i) (hn : n ≤ N) :
    share f z (cut b N a) e n = share f z a e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [share, share, ih (by omega), level_prefix f z a b hn,
      level_prefix f z a b (show n ≤ N by omega)]
    simp only [cut, if_pos (show n < N by omega)]

/- A zero-weight tail allows exact recovery of each partial sum. -/
omit [∀ n, TopologicalSpace (Y n)] in
include he in
theorem total_cut (b : ∀ i, Y i) (hb : ∀ i, e i (b i) = 0) (N : ℕ) :
    total f z e (cut b N a) = share f z a e N := by
  have h (n : ℕ) (hn : N ≤ n) : share f z (cut b N a) e n = share f z a e N := by
    induction n, hn using Nat.le_induction with
    | base => exact share_prefix f z a e b le_rfl
    | succ n hn ih =>
      rw [share, ih]
      simp only [cut, if_neg (not_lt.mpr hn), hb, mul_zero, add_zero]
  have hu (n : ℕ) : share f z (cut b N a) e n ≤ share f z a e N := by
    rcases le_total N n with hn | hn
    · exact (h n hn).le
    · rw [share_prefix f z a e b hn]
      exact (share_diff f z a e he hn).1
  apply le_antisymm (ciSup_le hu)
  exact (h N le_rfl).ge.trans (le_ciSup ⟨_, forall_mem_range.mpr hu⟩ N)

end Truncate

section Detector
variable {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]

/-- A pointwise supremum is continuous if its nonnegative terms vanish
locally beyond a finite index. -/
theorem continuous_maximum (p : ℕ → X → ℝ) (hp : ∀ n, Continuous (p n))
    (hpos : ∀ n x, 0 ≤ p n x)
    (ht : ∀ x, ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, p n y = 0) :
    Continuous (fun x => ⨆ n, p n x) ∧ ∀ x n, p n x ≤ ⨆ k, p k x := by
  have hh (x : X) : ∃ q : X → ℝ, Continuous q ∧
      ∀ᶠ y in 𝓝 x, (q y = ⨆ n, p n y) ∧ ∀ n, p n y ≤ q y := by
    obtain ⟨N, hN⟩ := ht x
    let s := Finset.range (N+1)
    have h0 : 0 ∈ s := Finset.mem_range.mpr (by omega)
    have hs : s.Nonempty := ⟨0,h0⟩
    refine ⟨s.sup' hs p, Continuous.finset_sup' hs (fun i _ => hp i), ?_⟩
    filter_upwards [hN] with y hy
    have hu (n : ℕ) : p n y ≤ s.sup' hs p y := by
      by_cases hn : n < N+1
      · exact Finset.le_sup' p (show n ∈ s from Finset.mem_range.mpr hn) y
      · rw [hy n (by omega)]
        exact (hpos 0 y).trans (Finset.le_sup' p h0 y)
    refine ⟨le_antisymm ?_ (ciSup_le hu), hu⟩
    have hB : BddAbove (range fun n => p n y) := ⟨_, forall_mem_range.mpr hu⟩
    rw [Finset.sup'_apply]
    exact Finset.sup'_le hs _ (fun n _ => le_ciSup hB n)
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨q, hq, h⟩ := hh x
    exact hq.continuousAt.congr (h.mono fun _ hy => hy.1)
  · intro x n
    obtain ⟨q, _, h⟩ := hh x
    exact (h.self_of_nhds.2 n).trans h.self_of_nhds.1.le

def energy (s c : (∀ i, Y i) → ℝ) (x y : ∀ i, Y i) : ℝ :=
  (s x - s y)^2 + (c x - c y)^2

/-- A continuous real-valued bound on all indices where the truncated
image still differs substantially from the image of the whole point. -/
theorem detector (s c : (∀ i, Y i) → ℝ) (hs : Continuous s) (hc : Continuous c)
    (z : ∀ i, Y i) :
    ∃ B : (∀ i, Y i) → ℝ, Continuous B ∧ ∀ x, 0 ≤ B x ∧
      ∀ n : ℕ, 1/2 ≤ energy s c (cut z n x) x → (n : ℝ) ≤ B x := by
  let p := fun (n : ℕ) (x : ∀ i, Y i) =>
    (n : ℝ) * max 0 (4 * energy s c (cut z n x) x - 1)
  have hc' (n : ℕ) : Continuous (p n) := by
    have ht := cut_continuous z n
    have hh : Continuous (fun x => energy s c (cut z n x) x) :=
      (((hs.comp ht).sub hs).pow 2).add (((hc.comp ht).sub hc).pow 2)
    exact continuous_const.mul (continuous_const.max ((continuous_const.mul hh).sub continuous_const))
  have hp (n x) : 0 ≤ p n x := mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have hv (x : ∀ i, Y i) : ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, p n y = 0 := by
    obtain ⟨M, hM⟩ := cut_near hs z x (show (0 : ℝ) < 1 / 8 by norm_num)
    obtain ⟨N, hN⟩ := cut_near hc z x (show (0 : ℝ) < 1 / 8 by norm_num)
    refine ⟨max M N, ?_⟩
    filter_upwards [hM, hN,
      Metric.tendsto_nhds.mp (hs.tendsto x) (1/8) (by norm_num),
      Metric.tendsto_nhds.mp (hc.tendsto x) (1/8) (by norm_num)] with y h1 h2 h3 h4
    intro n hn
    rw [Real.dist_eq, abs_lt] at h3 h4
    have small {a b d : ℝ} (h : |a - d| < 1/8) (h' : -(1/8) < b-d ∧ b-d < 1/8) :
        (a-b)^2 ≤ 1/16 := by
      obtain ⟨l,r⟩ := abs_lt.mp h
      nlinarith [mul_nonneg (show 0 ≤ 1/4 - (a-b) by linarith)
        (show 0 ≤ 1/4 + (a-b) by linarith)]
    have hh : 4 * energy s c (cut z n y) y - 1 ≤ 0 := by
      unfold energy
      linarith [small (h1 n (max_le_iff.mp hn).1) h3, small (h2 n (max_le_iff.mp hn).2) h4]
    simp only [p, max_eq_left hh, mul_zero]
  obtain ⟨hcont, hu⟩ := continuous_maximum p hc' hp hv
  refine ⟨_, hcont, fun x => ⟨(hp 0 x).trans (hu x 0), fun n hn => ?_⟩⟩
  apply le_trans _ (hu x n)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_of_le_right (by linarith))

end Detector

/-- Two phases differing by a quarter to half a turn cannot both lie
strictly within squared distance 1/2 of one common point. -/
theorem phase_gap {u v s c : ℝ} (h1 : 1 ≤ u - v) (h2 : u - v ≤ 2)
    (hu : (sin (π/2*u) - s)^2 + (cos (π/2*u) - c)^2 < 1/2)
    (hv : (sin (π/2*v) - s)^2 + (cos (π/2*v) - c)^2 < 1/2) : False := by
  have hc : cos (π/2*u - π/2*v) ≤ 0 := by
    rw [← Real.cos_pi_div_two]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · linarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]
    · linarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
  rw [Real.cos_sub] at hc
  generalize π/2*u = a at hu hc
  generalize π/2*v = b at hv hc
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
    sq_nonneg (sin a + sin b - 2*s), sq_nonneg (cos a + cos b - 2*c)]

section Product
variable {Y : ℕ → Type*} {Z : ℕ → Type*}
  [∀ n, TopologicalSpace (Y n)] [∀ n, TopologicalSpace (Z n)]

def productMap (i : ∀ n, Y n → Z n) (a : ∀ n, Y n) : ∀ n, Z n := fun n => i n (a n)

omit [∀ n, TopologicalSpace (Y n)] [∀ n, TopologicalSpace (Z n)] in
lemma cut_productMap (i : ∀ n, Y n → Z n) (a b : ∀ n, Y n) (n : ℕ) :
    cut (productMap i b) n (productMap i a) = productMap i (cut b n a) := by
  funext k
  by_cases hk : k < n <;> simp [productMap, cut, hk]

/-- A single weight needs only two bounded extensions. Beyond a continuously
controlled index its total remaining contribution is at most one. -/
theorem share_control (i : ∀ n, Y n → Z n) (hs : CStarEmbedded (productMap i))
    (f : (∀ n, Y n) → ℝ) (hf : Continuous f) (z : ∀ n, Y n)
    (e : ∀ n, Y n → ℝ) (he : ∀ n t, e n t ∈ Icc (0 : ℝ) 1) (ce : ∀ n, Continuous (e n))
    (b : ∀ n, Y n) (hb : ∀ n, e n (b n) = 0) :
    ∃ B : (∀ n, Z n) → ℝ, Continuous B ∧ (∀ x, 0 ≤ B x) ∧
      ∀ a (m : ℕ), B (productMap i a) < m → ∀ n ≥ m,
        share f z a e n ≤ share f z a e m + 1 := by
  let t (a : ∀ n, Y n) := π / 2 * total f z e a
  have ht : Continuous t := continuous_const.mul (total_cont f z e he ce hf)
  obtain ⟨s, cs, es⟩ := hs (fun a => sin (t a)) (Real.continuous_sin.comp ht)
    ⟨1, fun a => abs_sin_le_one _⟩
  obtain ⟨c, cc, ec⟩ := hs (fun a => cos (t a)) (Real.continuous_cos.comp ht)
    ⟨1, fun a => abs_cos_le_one _⟩
  obtain ⟨B, cB, hB⟩ := detector s c cs cc (productMap i b)
  refine ⟨B, cB, fun x => (hB x).1, ?_⟩
  intro a m hm
  have close (k : ℕ) (hk : m ≤ k) :
      (sin (π/2 * share f z a e k) - s (productMap i a))^2 +
      (cos (π/2 * share f z a e k) - c (productMap i a))^2 < 1/2 := by
    have h : energy s c (cut (productMap i b) k (productMap i a)) (productMap i a) < 1/2 :=
      lt_of_not_ge (fun hh => (not_le.mpr (hm.trans_le (Nat.cast_le.mpr hk))) ((hB _).2 k hh))
    rw [cut_productMap, energy, es, ec] at h
    simpa only [t, total_cut f z a e he b hb k] using h
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => linarith
  | succ n hn ih =>
    by_contra! h
    have h1 := (share_diff f z a e he (Nat.le_succ n)).2
    exact phase_gap (by linarith) (by linarith [(level_step f z a n).2])
      (close (n+1) (by omega)) (close m le_rfl)

/-- Countable product extension theorem. A continuous weight attaining
both endpoints in each factor suffices. -/
theorem product_extension (i : ∀ n, Y n → Z n) (hi : ∀ n, Continuous (i n))
    (e : ∀ n, Y n → ℝ) (he : ∀ n t, e n t ∈ Icc (0 : ℝ) 1) (ce : ∀ n, Continuous (e n))
    (z o : ∀ n, Y n) (hz : ∀ n, e n (z n) = 0) (ho : ∀ n, e n (o n) = 1)
    (hs : CStarEmbedded (productMap i)) : CEmbedded (productMap i) := by
  have hpi : Continuous (productMap i) := continuous_pi fun n => (hi n).comp (continuous_apply n)
  refine (c_iff _ hpi).mpr ⟨hs, ?_⟩
  intro f hf
  obtain ⟨B, cB, pB, hB⟩ := share_control i hs f hf z e he ce z hz
  let d := fun (n : ℕ) (x : Y n) => 1 - e n x
  have hd (n t) : d n t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (he n t).2, sub_le_self _ (he n t).1⟩
  have cd (n) : Continuous (d n) := continuous_const.sub (ce n)
  obtain ⟨D, cD, pD, hD⟩ := share_control i hs f hf z d hd cd o (by simp [d, ho])
  refine ⟨fun x => B x + D x + 3, (cB.add cD).add continuous_const, ?_⟩
  intro a
  let x := productMap i a
  let m := ⌊B x + D x⌋₊ + 1
  have hm : B x + D x < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (B x + D x)
  have hm' : (m : ℝ) ≤ B x + D x + 1 := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (add_nonneg (pB x) (pD x))) _
  change f a ≤ B x + D x + 3
  by_contra! h
  obtain ⟨n, hn⟩ := level_reaches f z a hf h
  have hmn : m ≤ n := by
    have hcast : (m : ℝ) ≤ n := by linarith [level_bound f z a n]
    exact Nat.cast_le.mp hcast
  have h0 := hB a m (show B x < m by linarith [pD x]) n hmn
  have h1 := hD a m (show D x < m by linarith [pB x]) n hmn
  unfold d at h1
  linarith [share_pair f z a e n, share_pair f z a e m, level_bound f z a m]

/-- The factor maps can be arbitrary continuous maps from nontrivial
Tychonoff spaces. -/
theorem product_extension_tychonoff [∀ n, T35Space (Y n)] [∀ n, Nontrivial (Y n)]
    (i : ∀ n, Y n → Z n) (hi : ∀ n, Continuous (i n))
    (hs : CStarEmbedded (productMap i)) : CEmbedded (productMap i) := by
  choose z o hne using fun n => exists_pair_ne (Y n)
  choose e ce hz ho using fun n =>
    CompletelyRegularSpace.completely_regular (z n) {o n} isClosed_singleton
      (show z n ∉ ({o n} : Set (Y n)) from hne n)
  apply product_extension i hi (fun n t => (e n t : ℝ)) (fun n t => (e n t).property)
    (fun n => continuous_subtype_val.comp (ce n)) z o _ _ hs
  · intro n
    change (e n (z n) : ℝ) = 0
    rw [hz n]
    rfl
  · intro n
    change (e n (o n) : ℝ) = 1
    rw [show e n (o n) = 1 from ho n (mem_singleton _)]
    rfl

/-- Chapter 5, Question 8. The domain is the product of the subtypes and the
map is the coordinatewise inclusion. Closedness is not needed. -/
theorem question8 [∀ n, T35Space (Z n)] (S : ∀ n, Set (Z n)) [∀ n, Nontrivial (S n)]
    (hs : CStarEmbedded (productMap (fun n => (Subtype.val : S n → Z n)))) :
    CEmbedded (productMap (fun n => (Subtype.val : S n → Z n))) :=
  product_extension_tychonoff _ (fun _ => continuous_subtype_val) hs

end Product
/-! ## Question 9. Control of convergence rates and uniform approximation -/

omit [TopologicalSpace A] in
theorem extend_of_approx (i : A → X) (f : A → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℝ, Continuous g ∧ ∀ a, |g (i a) - f a| ≤ ε) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ a, g (i a) = f a := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  choose g cg hg using fun n => h (r n) (by unfold r; positivity)
  let d (n : ℕ) (x : X) := max (-(2 * r n)) (min (2 * r n) (g (n+1) x - g n x))
  have hd (n x) : ‖d n x‖ ≤ 2 * r n := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by unfold r; linarith [show 0 ≤ (1/2 : ℝ)^n by positivity])
      (min_le_left _ _)⟩
  have he (n a) : d n (i a) = g (n+1) (i a) - g n (i a) := by
    have hh := abs_sub_le (g (n+1) (i a)) (f a) (g n (i a))
    rw [abs_sub_comm (f a)] at hh
    have h' : r (n+1) ≤ r n := by
      unfold r
      rw [pow_succ]
      linarith [show 0 ≤ (1/2 : ℝ)^n by positivity]
    have hle : |g (n+1) (i a) - g n (i a)| ≤ 2 * r n := by
      linarith [hg (n+1) a, hg n a]
    unfold d
    rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
  have cd (n) : Continuous (d n) :=
    continuous_const.max (continuous_const.min ((cg _).sub (cg _)))
  have hb : Summable (fun n => 2 * r n) := summable_geometric_two.mul_left 2
  refine ⟨fun x => (∑' n, d n x) + g 0 x, (continuous_tsum cd hb hd).add (cg _), ?_⟩
  intro a
  have ha : Tendsto (fun n => g n (i a)) atTop (𝓝 (f a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]; exact hg n a)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hsum : HasSum (fun n => d n (i a)) (f a - g 0 (i a)) := by
    have hn : Summable (fun n => ‖d n (i a)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hd n _) hb
    apply (hasSum_iff_tendsto_nat_of_summable_norm hn).mpr
    simp only [he]
    simp_rw [Finset.sum_range_sub (fun n => g n (i a))]
    exact ha.sub_const _
  change (∑' n, d n (i a)) + g 0 (i a) = f a
  rw [hsum.tsum_eq, sub_add_cancel]

section Approx
variable {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]

/-- Turn extensions of the finite truncations into a uniform approximation
by a continuous function, using only the majorant property. -/
theorem approximate (i : (∀ n, Y n) → X) (hu : UOmegaEmbedded i)
    (z : ∀ n, Y n) (f : (∀ n, Y n) → ℝ) (hf : Continuous f) (hp : ∀ a, 0 ≤ f a)
    (h : ∀ n : ℕ, ∃ g : X → ℝ, Continuous g ∧ ∀ a, g (i a) = f (cut z (n+1) a))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ a, |g (i a) - f a| ≤ ε := by
  let p := fun (n : ℕ) (a : ∀ n, Y n) =>
    (n : ℝ) * max 0 (2 * |f (cut z (n+1) a) - f a| / ε - 1)
  have cp (n : ℕ) : Continuous (p n) := continuous_const.mul (continuous_const.max
    (((continuous_const.mul ((hf.comp (cut_continuous z (n+1))).sub hf).abs).div_const ε).sub
      continuous_const))
  have pp (n a) : 0 ≤ p n a := mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have vp (x : ∀ n, Y n) : ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, p n y = 0 := by
    obtain ⟨N, hN⟩ := cut_near hf z x (show 0 < ε / 4 by linarith)
    refine ⟨N, ?_⟩
    filter_upwards [hN, Metric.tendsto_nhds.mp (hf.tendsto x) (ε/4) (by linarith)]
      with y h1 h2
    intro n hn
    rw [Real.dist_eq, abs_sub_comm] at h2
    have hh : 2 * |f (cut z (n+1) y) - f y| / ε - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hε]
      linarith [h1 (n+1) (by omega), abs_sub_le (f (cut z (n+1) y)) (f x) (f y)]
    simp only [p, max_eq_left hh, mul_zero]
  obtain ⟨cP, hP⟩ := continuous_maximum p cp pp vp
  obtain ⟨B, cB, hB⟩ := hu _ cP
  choose g cg hg using h
  let w := fun (n : ℕ) (x : X) =>
    max 0 (min 1 (min ((n : ℝ) - B x) (B x + 4 - n)))
  let q := fun n x => w n x * max 0 (g n x)
  have cq (n) : Continuous (q n) := (continuous_const.max (continuous_const.min
    ((continuous_const.sub cB).min ((cB.add continuous_const).sub continuous_const)))).mul
      (continuous_const.max (cg n))
  have pq (n x) : 0 ≤ q n x := mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have vq (x : X) : ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, q n y = 0 := by
    obtain ⟨N,hN⟩ := exists_nat_gt (B x + 4)
    refine ⟨N, ?_⟩
    filter_upwards [((cB.add continuous_const).tendsto x).eventually (gt_mem_nhds hN)]
      with y hy
    intro n hn
    have hz : B y + 4 - n ≤ 0 := sub_nonpos.mpr
      (le_trans (show B y + 4 < N from hy).le (Nat.cast_le.mpr hn))
    have hw : w n y = 0 := max_eq_left (min_le_of_right_le (min_le_of_right_le hz))
    simp only [q, hw, zero_mul]
  obtain ⟨cQ, hQ⟩ := continuous_maximum q cq pq vq
  refine ⟨_, cQ, fun a => ?_⟩
  have good (n : ℕ) (hn : B (i a) < n) : |g n (i a) - f a| ≤ ε := by
    rw [hg]
    by_contra! hbad
    have hle : (n : ℝ) ≤ p n a := by
      apply le_mul_of_one_le_right (Nat.cast_nonneg _)
      apply le_max_of_le_right
      rw [le_sub_iff_add_le, le_div_iff₀ hε]
      linarith
    exact (not_le.mpr hn) (hle.trans ((hP a n).trans (hB a)))
  rw [abs_le]
  constructor
  · have hb := (pp 0 a).trans ((hP a 0).trans (hB a))
    let m := ⌊B (i a)⌋₊ + 2
    have hl : B (i a) + 1 ≤ m := by
      simp only [m, Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.lt_floor_add_one (B (i a))]
    have hr : (m : ℝ) ≤ B (i a) + 2 := by
      simp only [m, Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.floor_le hb]
    have hw : w m (i a) = 1 := by
      unfold w
      rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
    have hq := hQ (i a) m
    unfold q at hq
    rw [hw, one_mul] at hq
    linarith [(abs_le.mp (good m (by linarith))).1, (le_max_right 0 (g m (i a))).trans hq]
  · apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro n
    by_cases hn : B (i a) < n
    · have hw : w n (i a) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      exact (mul_le_of_le_one_left (le_max_left 0 (g n (i a))) hw).trans
        (max_le (by linarith [hp a]) (by linarith [(abs_le.mp (good n hn)).2]))
    · have hw : w n (i a) = 0 := max_eq_left
        (min_le_of_right_le (min_le_of_left_le (sub_nonpos.mpr (not_lt.mp hn))))
      unfold q
      rw [hw, zero_mul]
      linarith [hp a]

variable {Z : ℕ → Type*} [∀ n, TopologicalSpace (Z n)]

def initialMap (i : ∀ n, Y n → Z n) (n : ℕ) (a : ∀ k : Fin (n+1), Y k) :
    ∀ k : Fin (n+1), Z k := fun k => i k (a k)

theorem finite_extension (i : ∀ n, Y n → Z n)
    (hfin : ∀ n, CEmbedded (initialMap i n)) (z : ∀ n, Y n)
    (f : (∀ n, Y n) → ℝ) (hf : Continuous f) (n : ℕ) :
    ∃ g : (∀ n, Z n) → ℝ, Continuous g ∧
      ∀ a, g (productMap i a) = f (cut z (n+1) a) := by
  let fill : (∀ k : Fin (n+1), Y k) → (∀ k, Y k) :=
    fun a k => if h : k < n+1 then a ⟨k,h⟩ else z k
  have cf : Continuous fill := by
    refine continuous_pi fun k => ?_
    by_cases h : k < n+1
    · simp only [fill, dif_pos h]
      exact continuous_apply _
    · simp only [fill, dif_neg h]
      exact continuous_const
  let proj : (∀ k, Z k) → (∀ k : Fin (n+1), Z k) := fun x k => x k
  have cp : Continuous proj := continuous_pi fun k => continuous_apply k.val
  obtain ⟨g, cg, hg⟩ := hfin n (f ∘ fill) (hf.comp cf)
  refine ⟨g ∘ proj, cg.comp cp, fun a => ?_⟩
  let y : ∀ k : Fin (n+1), Y k := fun k => a k
  have hy : fill y = cut z (n+1) a := by
    funext k
    by_cases h : k < n+1 <;> simp [fill,y,cut,h]
  change g (initialMap i n y) = _
  rw [hg, Function.comp_apply, hy]

theorem finite_to_countable (i : ∀ n, Y n → Z n)
    (hfin : ∀ n, CEmbedded (initialMap i n)) (z : ∀ n, Y n)
    (hu : UOmegaEmbedded (productMap i)) : CEmbedded (productMap i) := by
  have positive (f : (∀ n, Y n) → ℝ) (hf : Continuous f) (hp : ∀ a, 0 ≤ f a) :
      ∃ g : (∀ n, Z n) → ℝ, Continuous g ∧ ∀ a, g (productMap i a) = f a :=
    extend_of_approx _ _ (approximate _ hu z f hf hp (finite_extension i hfin z f hf))
  intro f hf
  obtain ⟨g, cg, hg⟩ := positive (fun a => f a + |f a|) (hf.add hf.abs) (fun a =>
    by linarith [neg_le_abs (f a)])
  obtain ⟨d, cd, hd⟩ := positive _ hf.abs (fun _ => abs_nonneg _)
  refine ⟨fun x => g x - d x, cg.sub cd, fun a => ?_⟩
  simp only [hg, hd, add_sub_cancel_right]

/-- Chapter 5, Question 9. The proof only requires nonempty factors. -/
theorem question9 (S : ∀ n, Set (Z n)) [∀ n, Nonempty (S n)]
    (hu : UOmegaEmbedded (productMap (fun n => (Subtype.val : S n → Z n))))
    (hfin : ∀ m : ℕ, CEmbedded (initialMap (fun n => (Subtype.val : S n → Z n)) m)) :
    CEmbedded (productMap (fun n => (Subtype.val : S n → Z n))) :=
  finite_to_countable _ hfin (fun n => Classical.arbitrary (S n)) hu

end Approx

/-! ## Question 10. Normal covers in their locally finite cozero formulation -/
section Covers
open scoped Classical
variable {J : Type*}

/-- Locally finite nonnegative continuous functions with a positive value at
each point. Their positive sets are a locally finite cozero cover. -/
structure Weights (w : J → X → ℝ) : Prop where
  cont : ∀ i, Continuous (w i)
  nn : ∀ i x, 0 ≤ w i x
  finite : ∀ x, ∃ S : Finset J, ∀ᶠ y in 𝓝 x, ∀ i ∉ S, w i y = 0
  covers : ∀ x, ∃ i, 0 < w i x

/-- A normal cover has a subordinate locally finite cozero cover.
The indices can be matched by grouping the refining sets. -/
def NormalCover (U : J → Set X) : Prop :=
  ∃ w : J → X → ℝ, Weights w ∧ ∀ i x, 0 < w i x → x ∈ U i

/-- Trace refinement for covers indexed by J. Repetitions and empty
members are allowed, so an infinite J tests all sizes up to its cardinal. -/
def PEmbedded (J : Type*) (e : A → X) : Prop :=
  ∀ U : J → Set A, NormalCover U →
    ∃ V : J → Set X, NormalCover V ∧ ∀ i a, e a ∈ V i → a ∈ U i

theorem finite_max [Nonempty J] (w : J → X → ℝ) (hc : ∀ i, Continuous (w i))
    (hn : ∀ i x, 0 ≤ w i x)
    (hl : ∀ x, ∃ S : Finset J, ∀ᶠ y in 𝓝 x, ∀ i ∉ S, w i y = 0) :
    Continuous (fun x => ⨆ i, w i x) ∧ ∀ x i, w i x ≤ ⨆ k, w k x := by
  have hh (x : X) : ∃ q : X → ℝ, Continuous q ∧
      ∀ᶠ y in 𝓝 x, (q y = ⨆ i, w i y) ∧ ∀ i, w i y ≤ q y := by
    obtain ⟨S,hS⟩ := hl x
    let j := Classical.arbitrary J
    let s := insert j S
    have hj : j ∈ s := Finset.mem_insert_self _ _
    have hs : s.Nonempty := ⟨j,hj⟩
    refine ⟨s.sup' hs w, Continuous.finset_sup' hs (fun i _ => hc i), ?_⟩
    filter_upwards [hS] with y hy
    have hu (i : J) : w i y ≤ s.sup' hs w y := by
      by_cases h : i ∈ S
      · exact Finset.le_sup' w (Finset.mem_insert_of_mem h : i ∈ s) y
      · rw [hy i h]
        exact (hn j y).trans (Finset.le_sup' w hj y)
    refine ⟨le_antisymm ?_ (ciSup_le hu), hu⟩
    have hB : BddAbove (range fun i => w i y) := ⟨_, forall_mem_range.mpr hu⟩
    rw [Finset.sup'_apply]
    exact Finset.sup'_le hs _ (fun i _ => le_ciSup hB i)
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨q,hq,h⟩ := hh x
    exact hq.continuousAt.congr (h.mono fun _ hy => hy.1)
  · intro x i
    obtain ⟨q,_,h⟩ := hh x
    exact (h.self_of_nhds.2 i).trans h.self_of_nhds.1.le

theorem Weights.pull {w : J → X → ℝ} (h : Weights w) {f : A → X}
    (hf : Continuous f) : Weights (fun i => w i ∘ f) := by
  refine ⟨fun i => (h.cont i).comp hf,fun i a => h.nn i (f a),?_,fun a => h.covers (f a)⟩
  intro a
  obtain ⟨S,hS⟩ := h.finite (f a)
  exact ⟨S,(hf.tendsto a).eventually hS⟩

theorem Weights.shrink [Nonempty J] {w : J → X → ℝ} (h : Weights w) :
    ∃ u : J → X → ℝ, Weights u ∧ ∀ i x, 0 < u i x → (⨆ k, w k x) < 2 * w i x := by
  obtain ⟨cm,hm⟩ := finite_max w h.cont h.nn h.finite
  let u := fun i x => max 0 (2 * w i x - ⨆ k, w k x)
  refine ⟨u,⟨fun i => continuous_const.max ((continuous_const.mul (h.cont i)).sub cm),
    fun _ _ => le_max_left _ _,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨S,hS⟩ := h.finite x
    refine ⟨S,?_⟩
    filter_upwards [hS] with y hy
    intro i hi
    exact max_eq_left (by linarith [hy i hi,hm y i])
  · intro x
    obtain ⟨i,hi⟩ := h.covers x
    by_contra! he
    have le : (⨆ k, w k x) ≤ (⨆ k, w k x) / 2 := by
      apply ciSup_le
      intro k
      have hh := (le_max_right _ _).trans (he k)
      linarith
    linarith [hm x i]
  · intro i x hx
    exact sub_pos.mp ((lt_max_iff.mp hx).resolve_left (lt_irrefl _))

theorem Weights.gap [Nonempty J] {w : J → X → ℝ} (h : Weights w) :
    ∃ d : X × X → ℝ, Continuous d ∧ (∀ x, d (x,x) = 0) ∧
      ∀ x y i, (⨆ k, w k x) < 2 * w i x → d (x,y) < 1 → 0 < w i y := by
  let v (i : J) (p : X × X) := |w i p.1 - w i p.2|
  have cv (i : J) : Continuous (v i) :=
    (((h.cont i).comp continuous_fst).sub ((h.cont i).comp continuous_snd)).abs
  have lv (x : X × X) : ∃ S : Finset J, ∀ᶠ y in 𝓝 x, ∀ i ∉ S, v i y = 0 := by
    obtain ⟨S,hS⟩ := h.finite x.1
    obtain ⟨T,hT⟩ := h.finite x.2
    refine ⟨S ∪ T,?_⟩
    filter_upwards [(continuous_fst.tendsto x).eventually hS,
      (continuous_snd.tendsto x).eventually hT] with y hy hz
    intro i hi
    rw [Finset.mem_union,not_or] at hi
    simp [v,hy i hi.1,hz i hi.2]
  obtain ⟨cd,hd⟩ := finite_max v cv (fun _ _ => abs_nonneg _) lv
  obtain ⟨cm,hm⟩ := finite_max w h.cont h.nn h.finite
  have pos (x : X) : 0 < ⨆ i, w i x := by
    obtain ⟨i,hi⟩ := h.covers x
    exact hi.trans_le (hm x i)
  refine ⟨fun p => 2 * (⨆ k, v k p) / (⨆ k, w k p.1),
    (continuous_const.mul cd).div (cm.comp continuous_fst) (fun x => (pos x.1).ne'),?_,?_⟩
  · intro x
    simp [v]
  · intro x y i hi he
    have hh' := (div_lt_iff₀ (pos x)).mp he
    have hv : w i x - w i y ≤ ⨆ k, v k (x,y) := (le_abs_self _).trans (hd (x,y) i)
    linarith

/-- The window has locally finite support in n, misses all n ≤ B x,
and is positive somewhere at every x. -/
theorem window_merge (B : X → ℝ) (cB : Continuous B) (pB : ∀ x, 0 ≤ B x)
    (u : ℕ → J → X → ℝ) (hu : ∀ n, Weights (u n)) :
    ∃ w : J → X → ℝ, Weights w ∧
      ∀ i x, 0 < w i x → ∃ n : ℕ, B x < n ∧ 0 < u n i x := by
  let t (n : ℕ) (x : X) := max 0 (min ((n : ℝ) - B x) (B x + 3 - n))
  let v (i : J) (n : ℕ) (x : X) := t n x * u n i x
  have cv (i n) : Continuous (v i n) := (continuous_const.max
    ((continuous_const.sub cB).min ((cB.add continuous_const).sub continuous_const))).mul
      ((hu n).cont i)
  have pv (i n x) : 0 ≤ v i n x := mul_nonneg (le_max_left _ _) ((hu n).nn i x)
  have tail' (x : X) : ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, t n y = 0 := by
    obtain ⟨N,hN⟩ := exists_nat_gt (B x + 3)
    refine ⟨N,?_⟩
    filter_upwards [((cB.add continuous_const).tendsto x).eventually (gt_mem_nhds hN)]
      with y hy
    intro n hn
    have hz : B y + 3 - n ≤ 0 := sub_nonpos.mpr
      (le_trans (show B y + 3 < N from hy).le (Nat.cast_le.mpr hn))
    exact max_eq_left (min_le_of_right_le hz)
  have bound (i : J) := continuous_maximum (v i) (cv i) (pv i) (by
    intro x
    obtain ⟨N,hN⟩ := tail' x
    refine ⟨N,?_⟩
    filter_upwards [hN] with y hy
    intro n hn
    simp [v,hy n hn])
  refine ⟨fun i x => ⨆ n, v i n x,⟨fun i => (bound i).1,
    fun i x => (pv i 0 x).trans ((bound i).2 x 0),?_,?_⟩,?_⟩
  · intro x
    obtain ⟨N,hN⟩ := tail' x
    choose S hs using fun n => (hu n).finite x
    refine ⟨(Finset.range N).biUnion S,?_⟩
    filter_upwards [hN,(eventually_all_finset (Finset.range N)).mpr fun n _ => hs n]
      with y hy hz
    intro i hi
    have hzero (n : ℕ) : v i n y = 0 := by
      by_cases hn : n < N
      · have hm := Finset.mem_range.mpr hn
        have hn' : i ∉ S n := fun h => hi (Finset.mem_biUnion.mpr ⟨n,hm,h⟩)
        simp [v,hz n hm i hn']
      · simp [v,hy n (le_of_not_gt hn)]
    simp [hzero]
  · intro x
    let m := ⌊B x⌋₊ + 1
    have hl : B x < m := by simpa [m] using Nat.lt_floor_add_one (B x)
    have hr : (m : ℝ) < B x + 3 := by
      simp only [m,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (pB x)]
    have ht : 0 < t m x :=
      lt_max_of_lt_right (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr))
    obtain ⟨i,hi⟩ := (hu m).covers x
    exact ⟨i,(mul_pos ht hi).trans_le ((bound i).2 x m)⟩
  · intro i x hx
    by_contra! h
    apply (not_le_of_gt hx)
    apply ciSup_le
    intro n
    by_cases hn : B x < n
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (h n hn)
    · have ht : t n x = 0 := max_eq_left (min_le_of_left_le (sub_nonpos.mpr (not_lt.mp hn)))
      simp [v,ht]

variable {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
variable {Z : ℕ → Type*} [∀ n, TopologicalSpace (Z n)]

/-- A continuous ambient bound for the truncation depth at which the
discrepancy drops below one. No boundedness of the discrepancy is needed. -/
theorem depth_bound (i : (∀ n, Y n) → X) (hu : UOmegaEmbedded i)
    (z : ∀ n, Y n) (d : (∀ n, Y n) × (∀ n, Y n) → ℝ) (cd : Continuous d)
    (hd : ∀ x, d (x,x) = 0) :
    ∃ B : X → ℝ, Continuous B ∧ (∀ x, 0 ≤ B x) ∧
      ∀ a (n : ℕ), B (i a) < n → d (cut z (n+1) a,a) < 1 := by
  let p (n : ℕ) (a : ∀ k, Y k) := (n : ℝ) * max 0 (2 * d (cut z (n+1) a,a) - 1)
  have cp (n : ℕ) : Continuous (p n) :=
    continuous_const.mul (continuous_const.max ((continuous_const.mul
      (cd.comp ((cut_continuous z (n+1)).prodMk continuous_id))).sub continuous_const))
  have pp (n a) : 0 ≤ p n a := mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have vp (x : ∀ n, Y n) : ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, p n y = 0 := by
    have hc : Tendsto (fun p : ℕ × (∀ i, Y i) => cut z p.1 p.2)
        (atTop ×ˢ 𝓝 x) (𝓝 x) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      apply ((continuous_apply k).continuousAt.tendsto.comp tendsto_snd).congr'
      filter_upwards [tendsto_fst.eventually (eventually_gt_atTop k)] with t ht
      exact (if_pos ht).symm
    have ht := (cd.tendsto (x,x)).comp (hc.prodMk_nhds tendsto_snd)
    rw [hd] at ht
    obtain ⟨pa,ha,pb,hb,h⟩ := eventually_prod_iff.mp
      (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
    obtain ⟨N,hN⟩ := eventually_atTop.mp ha
    refine ⟨N,?_⟩
    filter_upwards [hb] with y hy
    intro n hn
    have he : d (cut z (n+1) y,y) < 1/2 := h (hN (n+1) (by omega)) hy
    have hz : 2 * d (cut z (n+1) y,y) - 1 ≤ 0 := by linarith
    simp [p,max_eq_left hz]
  obtain ⟨cP,hP⟩ := continuous_maximum p cp pp vp
  obtain ⟨B,cB,hB⟩ := hu _ cP
  refine ⟨fun x => max 0 (B x),continuous_const.max cB,fun _ => le_max_left _ _,?_⟩
  intro a n hn
  by_contra! hbad
  have hle : (n : ℝ) ≤ p n a := by
    apply le_mul_of_one_le_right (Nat.cast_nonneg _)
    apply le_max_of_le_right
    linarith
  exact (not_le.mpr hn) (hle.trans ((hP a n).trans ((hB a).trans (le_max_right _ _))))

theorem initial_weights (i : ∀ n, Y n → Z n)
    (hfin : ∀ n, PEmbedded J (initialMap i n)) (z : ∀ n, Y n)
    {u : J → (∀ n, Y n) → ℝ} (hu : Weights u) (n : ℕ) :
    ∃ v : J → (∀ n, Z n) → ℝ, Weights v ∧
      ∀ j a, 0 < v j (productMap i a) → 0 < u j (cut z (n+1) a) := by
  let fill : (∀ k : Fin (n+1), Y k) → (∀ k, Y k) :=
    fun a k => if h : k < n+1 then a ⟨k,h⟩ else z k
  have cf : Continuous fill := by
    refine continuous_pi fun k => ?_
    by_cases h : k < n+1
    · simp only [fill,dif_pos h]
      exact continuous_apply _
    · simp only [fill,dif_neg h]
      exact continuous_const
  let proj : (∀ k, Z k) → (∀ k : Fin (n+1), Z k) := fun x k => x k
  have cp : Continuous proj := continuous_pi fun k => continuous_apply k.val
  obtain ⟨V,⟨v,hv,sub⟩,tr⟩ := hfin n (fun j => {y | 0 < u j (fill y)})
    ⟨_,hu.pull cf,fun _ _ h => h⟩
  refine ⟨_,hv.pull cp,?_⟩
  intro j a h
  let y : ∀ k : Fin (n+1), Y k := fun k => a k
  have hy : fill y = cut z (n+1) a := by
    funext k
    by_cases h : k < n+1 <;> simp [fill,y,cut,h]
  rw [← hy]
  exact tr j y (sub j _ h)

/-- The majorant property alone suffices to pass from the finite traces
to the whole countable product, independently of the size of the cover. -/
theorem p_finite_to_countable [Nonempty J] (i : ∀ n, Y n → Z n)
    (hfin : ∀ n, PEmbedded J (initialMap i n)) (z : ∀ n, Y n)
    (hu : UOmegaEmbedded (productMap i)) : PEmbedded J (productMap i) := by
  rintro U ⟨w,hw,sub⟩
  obtain ⟨u,hu',hs⟩ := hw.shrink
  obtain ⟨d,cd,hd,hgap⟩ := hw.gap
  obtain ⟨B,cB,pB,good⟩ := depth_bound _ hu z d cd hd
  choose v hv trace using initial_weights i hfin z hu'
  obtain ⟨q,hq,hpos⟩ := window_merge B cB pB v hv
  refine ⟨fun j => {x | 0 < q j x},⟨q,hq,fun _ _ h => h⟩,?_⟩
  intro j a ha
  obtain ⟨n,hn,hv'⟩ := hpos j _ ha
  exact sub j a (hgap _ _ j (hs j _ (trace n j a hv')) (good a n hn))

/-- Chapter 5, Question 10 (121). J can have any infinite cardinality.
The theorem also works for a fixed nonempty finite label set. -/
theorem question10_indexed (J : Type*) [Nonempty J] [∀ n, T35Space (Z n)]
    (S : ∀ n, Set (Z n)) [∀ n, Nontrivial (S n)]
    (hs : CStarEmbedded (productMap (fun n => (Subtype.val : S n → Z n))))
    (hfin : ∀ m : ℕ, PEmbedded J (initialMap (fun n => (Subtype.val : S n → Z n)) m)) :
    PEmbedded J (productMap (fun n => (Subtype.val : S n → Z n))) := by
  have hu : UOmegaEmbedded (productMap (fun n => (Subtype.val : S n → Z n))) := by
    intro f hf
    obtain ⟨g,cg,hg⟩ := question8 S hs f hf
    exact ⟨g,cg,fun a => (hg a).ge⟩
  exact p_finite_to_countable _ hfin (fun n => Classical.arbitrary (S n)) hu

/-- Group a locally finite cozero refinement by any assignment of its
members to labels. The positive sets of the new functions are the unions. -/
theorem Weights.regroup {I : Type*} [Nonempty I] {w : I → X → ℝ}
    (hw : Weights w) (r : I → J) :
    ∃ q : J → X → ℝ, Weights q ∧ ∀ j x, 0 < q j x → ∃ i, r i = j ∧ 0 < w i x := by
  let v (j : J) (i : I) := if r i = j then w i else fun _ => (0 : ℝ)
  have hc (j i) : Continuous (v j i) := by
    unfold v
    split
    · exact hw.cont i
    · exact continuous_const
  have hn (j i x) : 0 ≤ v j i x := by
    unfold v
    split
    · exact hw.nn i x
    · exact le_rfl
  have bm (j) := finite_max (v j) (hc j) (hn j) (by
    intro x
    obtain ⟨S,hS⟩ := hw.finite x
    refine ⟨S,?_⟩
    filter_upwards [hS] with y hy
    intro i hi
    by_cases h : r i = j <;> simp [v,h,hy i hi])
  refine ⟨fun j x => ⨆ i, v j i x,⟨fun j => (bm j).1,?_,?_,?_⟩,?_⟩
  · intro j x
    let i := Classical.arbitrary I
    exact (hn j i x).trans ((bm j).2 x i)
  · intro x
    obtain ⟨S,hS⟩ := hw.finite x
    refine ⟨S.image r,?_⟩
    filter_upwards [hS] with y hy
    intro j hj
    have hz (i : I) : v j i y = 0 := by
      by_cases h : r i = j
      · have hi : i ∉ S := fun hi => hj (Finset.mem_image.mpr ⟨i,hi,h⟩)
        simp [v,h,hy i hi]
      · simp [v,h]
    simp [hz]
  · intro x
    obtain ⟨i,hi⟩ := hw.covers x
    exact ⟨r i,lt_of_lt_of_le (by simpa [v] using hi : 0 < v (r i) i x) ((bm (r i)).2 x i)⟩
  · intro j x hx
    by_contra! h
    apply (not_le_of_gt hx)
    apply ciSup_le
    intro i
    by_cases he : r i = j
    · simpa [v,he] using h i he
    · simp [v,he]

universe v

/-- The trace definition for cardinal bound |Γ|. The ambient refinement
can use a different label set I of any cardinality in the universe. -/
def PBound (Γ : Type v) (e : A → X) : Prop :=
  ∀ (L : Type v) [Nonempty L], Nonempty (L ↪ Γ) →
    ∀ U : L → Set A, (∀ l, IsOpen (U l)) → NormalCover U →
      ∃ (I : Type v) (_ : Nonempty I) (V : I → Set X), (∀ i, IsOpen (V i)) ∧
        NormalCover V ∧ ∀ i, ∃ l, ∀ a, e a ∈ V i → a ∈ U l

theorem pBound_iff (Γ : Type v) (e : A → X) :
    PBound Γ e ↔ ∀ (L : Type v) [Nonempty L], Nonempty (L ↪ Γ) → PEmbedded L e := by
  constructor
  · intro h L _ hL U hu
    obtain ⟨w,hw,sub⟩ := hu
    let W (l : L) := {a | 0 < w l a}
    have ho (l : L) : IsOpen (W l) := isOpen_lt continuous_const (hw.cont l)
    obtain ⟨I,hI,V,_,⟨v,hv,sv⟩,trace⟩ := h L hL W ho ⟨w,hw,fun _ _ h => h⟩
    choose r hr using trace
    obtain ⟨q,hq,hpos⟩ := hv.regroup r
    refine ⟨fun l => {x | 0 < q l x},⟨q,hq,fun _ _ h => h⟩,?_⟩
    intro l a ha
    obtain ⟨i,rfl,hi⟩ := hpos l _ ha
    exact sub _ _ (hr i a (sv i _ hi))
  · intro h L hL hsize U _ hu
    obtain ⟨V,⟨v,hv,sv⟩,trace⟩ := h L hsize U hu
    exact ⟨L,hL,fun i => {x | 0 < v i x},fun i => isOpen_lt continuous_const (hv.cont i),
      ⟨v,hv,fun _ _ h => h⟩,fun i => ⟨i,fun a ha => trace i a (sv i _ ha)⟩⟩

/-- Question 10 with a cardinal bound on the source cover only. -/
theorem question10 (Γ : Type v) [∀ n, T35Space (Z n)]
    (S : ∀ n, Set (Z n)) [∀ n, Nontrivial (S n)]
    (hs : CStarEmbedded (productMap (fun n => (Subtype.val : S n → Z n))))
    (hfin : ∀ m : ℕ, PBound Γ (initialMap (fun n => (Subtype.val : S n → Z n)) m)) :
    PBound Γ (productMap (fun n => (Subtype.val : S n → Z n))) := by
  rw [pBound_iff]
  intro L _ hl
  exact question10_indexed L S hs (fun m => (pBound_iff _ _).mp (hfin m) L hl)
end Covers
end TopologyII.Extensions

#print axioms TopologyII.Extensions.c_iff
#print axioms TopologyII.Extensions.product_extension
#print axioms TopologyII.Extensions.product_extension_tychonoff
#print axioms TopologyII.Extensions.question8
#print axioms TopologyII.Extensions.question9
#print axioms TopologyII.Extensions.p_finite_to_countable
#print axioms TopologyII.Extensions.pBound_iff
#print axioms TopologyII.Extensions.question10
