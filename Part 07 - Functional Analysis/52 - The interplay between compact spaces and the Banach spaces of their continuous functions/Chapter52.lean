import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Sequences

/-!
# Chapter 52 — compacta and the Banach spaces of their continuous functions
-/

open Set Topology Filter

noncomputable section
namespace KoszmiderSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def Tests (m : ℕ → Dual E) (l : Dual E) : Prop :=
  ∀ x : E, Tendsto (fun n => m n x) atTop (𝓝 (l x))

def Grothendieck (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (m : ℕ → Dual E) (l : Dual E), Tests m l →
    ∀ F : Dual (Dual E), Tendsto (fun n => F (m n)) atTop (𝓝 (F l))

/-- The test involves closed convex sets of measures instead of bidual vectors. -/
def ClosedConvexTest (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (S : Set (Dual E)), Convex ℝ S → IsClosed S →
    ∀ (m : ℕ → Dual E) (l : Dual E), (∀ n, m n ∈ S) → Tests m l → l ∈ S

theorem grothendieck_iff : Grothendieck E ↔ ClosedConvexTest E := by
  constructor
  · intro h S hv hc m l hm hl
    by_contra hn
    obtain ⟨F, b, hs, hb⟩ := geometric_hahn_banach_closed_point hv hc hn
    obtain ⟨n, hn⟩ := ((tendsto_order.mp (h m l hl F)).1 b hb).exists
    exact (hs _ (hm n)).not_ge hn.le
  intro h m l hl F
  have reindex : ∀ a : ℕ → ℕ, (∀ n, n ≤ a n) → Tests (m ∘ a) l := by
    intro a ha x
    exact (hl x).comp (tendsto_atTop_mono ha tendsto_id)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_contra hn
    choose a ha he using frequently_atTop.mp (not_eventually.mp hn)
    have hm : ∀ n, (m ∘ a) n ∈ {x | F x ≤ b} := fun n => le_of_not_gt (he n)
    exact hb.not_ge (h _ (convex_halfSpace_le F.isLinear b)
      (isClosed_le F.continuous continuous_const) _ _ hm (reindex a ha))
  · intro b hb
    by_contra hn
    choose a ha he using frequently_atTop.mp (not_eventually.mp hn)
    have hm : ∀ n, (m ∘ a) n ∈ {x | b ≤ F x} := fun n => le_of_not_gt (he n)
    exact hb.not_ge (h _ (convex_halfSpace_ge F.isLinear b)
      (isClosed_le continuous_const F.continuous) _ _ hm (reindex a ha))

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  [CompactSpace K] [CompactSpace L]

def point (x : K) : Dual C(K,ℝ) := ContinuousMap.evalCLM ℝ x

theorem test_point {x : K} {s : ℕ → K} (hs : Tendsto s atTop (𝓝 x)) :
    Tests (fun n => point (s n)) (point x) :=
  fun f => (f.continuous.tendsto x).comp hs

/-- Functionals that vanish on functions supported in some neighbourhood of x. -/
def away (x : K) : Set (Dual C(K,ℝ)) :=
  {m | ∃ U : Set K, IsOpen U ∧ x ∈ U ∧
    ∀ f : C(K,ℝ), (∀ y ∉ U, f y = 0) → m f = 0}

theorem convex_away (x : K) : Convex ℝ (away x) := by
  rintro m ⟨U, hu, hx, hm⟩ l ⟨V, hv, hy, hl⟩ a b _ _ _
  refine ⟨U ∩ V, hu.inter hv, ⟨hx,hy⟩, ?_⟩
  intro f hf
  have h1 := hm f (fun y h => hf y (fun ht => h ht.1))
  have h2 := hl f (fun y h => hf y (fun ht => h ht.2))
  simp [h1, h2]

theorem point_away [T2Space K] {x y : K} (h : x ≠ y) : point y ∈ away x :=
  ⟨{y}ᶜ, isOpen_compl_singleton, h, fun _ hf => hf y (fun h => h rfl)⟩

theorem point_gap [T2Space K] {x : K} {m : Dual C(K,ℝ)} (h : m ∈ away x) :
    1 ≤ ‖point x - m‖ := by
  obtain ⟨U, hu, hx, hm⟩ := h
  obtain ⟨f, h0, h1, hb⟩ := exists_continuous_zero_one_of_isClosed
    hu.isClosed_compl (isClosed_singleton (X := K) (x := x))
    (disjoint_singleton_right.mpr (fun h => h hx))
  have hn : ‖f‖ ≤ 1 := (f.norm_le zero_le_one).mpr fun y => by
    rw [Real.norm_of_nonneg (hb y).1]
    exact (hb y).2
  have he : (point x - m) f = 1 := by
    change f x - m f = 1
    rw [hm f (fun y hy => h0 hy), sub_zero]
    exact h1 (mem_singleton x)
  have hi := (point x - m).le_opNorm f
  rw [he, norm_one] at hi
  exact hi.trans (mul_le_of_le_one_right (norm_nonneg _) hn)

/-- The closed convex measure test rules out every sequence of points
converging to a point outside the range. -/
theorem no_convergent_sequence [T2Space K] (h : Grothendieck C(K,ℝ))
    {x : K} {s : ℕ → K} (hs : Tendsto s atTop (𝓝 x)) (hn : ∀ n, x ≠ s n) : False := by
  have hm := grothendieck_iff.mp h _ (convex_away x).closure isClosed_closure
    _ _ (fun n => subset_closure (point_away (hn n))) (test_point hs)
  have hc : IsClosed {m : Dual C(K,ℝ) | 1 ≤ ‖point x - m‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have hbad : 1 ≤ ‖point x - point x‖ :=
    closure_minimal (fun _ hm => point_gap hm) hc hm
  rw [sub_self, norm_zero] at hbad
  exact one_pos.not_ge hbad

/-- The Nikodým obstruction uses scaled differences of point evaluations. -/
def difference (s : ℕ → K) (x : K) (n : ℕ) : Dual C(K,ℝ) :=
  (n:ℝ) • (point x - point (s n))

theorem difference_grows [T2Space K] {s : ℕ → K} {x : K} (hn : ∀ n, x ≠ s n)
    (n : ℕ) : (n : ℝ) ≤ ‖difference s x n‖ := by
  rw [difference, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (point_gap (point_away (hn n)))

theorem difference_eventually_zero {s : ℕ → K} {x : K} (hs : Tendsto s atTop (𝓝 x))
    {U : Set K} (hu : IsClopen U) :
    ∀ᶠ n in atTop, difference s x n
      (⟨U.indicator (fun _ => 1), hu.continuous_indicator continuous_const⟩ : C(K,ℝ)) = 0 := by
  have he : ∀ᶠ n in atTop, s n ∈ U ↔ x ∈ U := by
    by_cases h : x ∈ U
    · exact (show ∀ᶠ n in atTop, s n ∈ U from hs (hu.isOpen.mem_nhds h)).mono
        fun _ hm => iff_of_true hm h
    · exact (show ∀ᶠ n in atTop, s n ∉ U from hs (hu.isClosed.isOpen_compl.mem_nhds h)).mono
        fun _ hm => iff_of_false hm h
  filter_upwards [he] with n hn
  change (n:ℝ) * (U.indicator (fun _ => (1:ℝ)) x - U.indicator (fun _ => (1:ℝ)) (s n)) = 0
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem (hn.mpr hx), sub_self, mul_zero]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt hn.mp hx), sub_self, mul_zero]

/-- Pullback along a continuous map, with its sup norm estimate. -/
def pull (q : C(K,L)) : C(L,ℝ) →L[ℝ] C(K,ℝ) :=
  LinearMap.mkContinuous
    (⟨⟨fun f => f.comp q, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : C(L,ℝ) →ₗ[ℝ] C(K,ℝ))
    1 (fun f => by
      rw [one_mul]
      exact ((f.comp q).norm_le (norm_nonneg _)).mpr fun x => f.norm_coe_le_norm (q x))

theorem pull_isometry {q : C(K,L)} (h : Function.Surjective q) (f : C(L,ℝ)) :
    ‖pull q f‖ = ‖f‖ := by
  apply le_antisymm
  · exact ((pull q f).norm_le (norm_nonneg _)).mpr fun x => f.norm_coe_le_norm (q x)
  apply (f.norm_le (norm_nonneg _)).mpr
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact (pull q f).norm_coe_le_norm x

theorem pull_right_inverse {q : C(K,L)} {i : C(L,K)}
    (hi : Function.RightInverse i q) (f : C(L,ℝ)) : pull i (pull q f) = f := by
  ext x
  exact congrArg f (hi x)

/-- A retraction gives a bounded projection whose range is the pullback copy. -/
theorem pull_projection {q : C(K,L)} {i : C(L,K)} (h : Function.RightInverse i q) :
    ∃ P : C(K,ℝ) →L[ℝ] C(K,ℝ), (∀ f, P (P f) = P f) ∧
      range P = range (pull q) ∧ IsClosed (range P) := by
  let P := (pull q).comp (pull i)
  have hid : ∀ f, P (P f) = P f :=
    fun f => congrArg (pull q) (pull_right_inverse h (pull i f))
  refine ⟨P, hid, ?_, ?_⟩
  · exact Subset.antisymm (by rintro _ ⟨f,rfl⟩; exact ⟨pull i f, rfl⟩)
      (by rintro _ ⟨f,rfl⟩; exact ⟨pull q f, congrArg (pull q) (pull_right_inverse h f)⟩)
  · have he : range P = {f | P f = f} := by
      ext f
      exact ⟨by rintro ⟨x,rfl⟩; exact hid x, fun hh => ⟨f, hh⟩⟩
    rw [he]
    exact isClosed_eq P.continuous continuous_id

omit [CompactSpace K] in
/-- For Questions 20–21 use a closed cover meeting at one point.
The resulting projections and subspaces are internal to C(K). -/
theorem pinch {A B : Set K} {p : K} (ha : IsClosed A) (hb : IsClosed B)
    (hu : A ∪ B = univ) (hi : A ∩ B = {p}) :
    ∃ r : C(K,K), (∀ x ∈ A, r x = x) ∧ (∀ x ∈ B, r x = p) := by
  classical
  let r := fun x => if x ∈ A then x else p
  have hr : ∀ x ∈ A, r x = x := fun x hx => if_pos hx
  have hs : ∀ x ∈ B, r x = p := by
    intro x hx
    by_cases h : x ∈ A
    · exact (hr x h).trans (mem_singleton_iff.mp
        (show x ∈ ({p} : Set K) by rw [← hi]; exact ⟨h,hx⟩))
    · exact if_neg h
  have hra : ContinuousOn r A := continuous_id.continuousOn.congr (fun x hx => hr x hx)
  have hrb : ContinuousOn r B := continuous_const.continuousOn.congr (fun x hx => hs x hx)
  exact ⟨⟨r, continuousOn_univ.mp (hu ▸ hra.union_of_isClosed hrb ha hb)⟩, hr, hs⟩

/-- Range consists of functions constant on B and kernel consists of
functions vanishing on A. -/
theorem wedge_projection {A B : Set K} {p : K} (ha : IsClosed A) (hb : IsClosed B)
    (hu : A ∪ B = univ) (hi : A ∩ B = {p}) :
    ∃ P : C(K,ℝ) →L[ℝ] C(K,ℝ),
      (∀ f, P (P f) = P f) ∧
      (∀ f, P f = f ↔ ∀ x ∈ B, f x = f p) ∧
      (∀ f, P f = 0 ↔ ∀ x ∈ A, f x = 0) := by
  obtain ⟨r, hr, hs⟩ := pinch ha hb hu hi
  have hp : p ∈ A := (show p ∈ A ∩ B by rw [hi]; exact rfl).1
  have hc : ∀ x, x ∈ A ∨ x ∈ B := fun x =>
    (show x ∈ A ∪ B by rw [hu]; trivial)
  refine ⟨pull r, ?_, ?_, ?_⟩
  · intro f
    ext x
    change f (r (r x)) = f (r x)
    rcases hc x with h | h
    · rw [hr x h, hr x h]
    · rw [hs x h, hr p hp]
  · intro f
    constructor
    · intro he x hx
      exact (DFunLike.congr_fun he x).symm.trans (congrArg f (hs x hx))
    · intro h
      ext x
      change f (r x) = f x
      rcases hc x with hx | hx
      · rw [hr x hx]
      · rw [hs x hx, h x hx]
  · intro f
    constructor
    · intro he x hx
      exact (congrArg f (hr x hx)).symm.trans (DFunLike.congr_fun he x)
    · intro h
      ext x
      change f (r x) = 0
      rcases hc x with hx | hx
      · rw [hr x hx, h x hx]
      · rw [hs x hx, h p hp]

/-- Q15 as literally phrased admits a norm-bounded rank-one projection in
every nonzero normed space. The intended question excludes finite dimensions. -/
theorem rank_one (x : E) (hx : x ≠ 0) :
    ∃ P : E →L[ℝ] E, P x = x ∧ (∀ z, P (P z) = P z) ∧
      range P = range (fun a : ℝ => a • x) := by
  obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ x hx
  let g : E →L[ℝ] ℝ := ‖x‖⁻¹ • f
  have hg : g x = 1 := by
    change ‖x‖⁻¹ * f x = 1
    rw [hf]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  let P := g.smulRight x
  have hid : ∀ a : ℝ, P (a • x) = a • x := by
    intro a
    change g (a • x) • x = _
    rw [map_smul, hg, smul_eq_mul, mul_one]
  refine ⟨P, by simpa using hid 1, fun z => hid (g z), ?_⟩
  ext y
  exact ⟨by rintro ⟨z,rfl⟩; exact ⟨g z,rfl⟩, by rintro ⟨a,rfl⟩; exact ⟨_, hid a⟩⟩

/-- For first-countable compact Hausdorff spaces, Grothendieck forces
the topology to be discrete, hence the space to be finite. -/
theorem first_countable_discrete [FirstCountableTopology K] [T2Space K]
    (h : Grothendieck C(K,ℝ)) : DiscreteTopology K := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rw [← isClosed_compl_iff]
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hy
  intro he
  have he' : y = x := he
  subst y
  exact no_convergent_sequence h ht (fun n e => hs n e.symm)

end KoszmiderSpaces
