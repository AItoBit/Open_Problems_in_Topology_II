import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Dendrite mappings and dynamics on arcs

Problem 9 uses the interval as target and the square as source.

Problems 11 and 13 of Chapter 35, with the equality Ω(f) = P(f)
literally as printed on p. 322. No closure is inserted on the right.
-/

open Filter Topology Set Function

namespace TopologyII.Chapter35

abbrev Segment := ↥(Set.Icc (0 : ℝ) 1)

variable {X : Type*} [TopologicalSpace X]

def periodic (f : X → X) : Set X := {x | ∃ n : ℕ, 0 < n ∧ f^[n] x = x}

def nonwandering (f : X → X) : Set X :=
  {x | ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, ∃ n : ℕ, 0 < n ∧ f^[n] y ∈ U}

def OmegaP (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → X, Continuous f → nonwandering f = periodic f

/-- The full tent map, with slopes 2 and −2. -/
def tent (x : Segment) : Segment :=
  ⟨min (2 * x.val) (2 - 2 * x.val), by
    obtain ⟨h0, h1⟩ := x.property
    constructor
    · exact le_min (by linarith) (by linarith)
    · rcases le_total (2 * x.val) 1 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)⟩

theorem continuous_tent : Continuous tent := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_subtype_val).min
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))

theorem tent_left (x : Segment) (h : 2 * x.val ≤ 1) : (tent x).val = 2 * x.val :=
  min_eq_left (by linarith)

theorem tent_right (x : Segment) (h : 1 ≤ 2 * x.val) : (tent x).val = 2 - 2 * x.val :=
  min_eq_right (by linarith)

/-- Invert the branch through x. The distance shrinks by a factor of two. -/
theorem inverse_branch (x z : Segment) :
    ∃ y : Segment, tent y = z ∧ dist y x ≤ dist z (tent x) / 2 := by
  obtain ⟨hz0, hz1⟩ := z.property
  rcases le_total (2 * x.val) 1 with h | h
  · let y : Segment := ⟨z.val / 2, by constructor <;> linarith⟩
    refine ⟨y, Subtype.ext ?_, ?_⟩
    · rw [tent_left y (by dsimp [y]; linarith)]
      dsimp [y]
      ring
    · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, tent_left x h]
      have h1 := le_abs_self (z.val - 2*x.val)
      have h2 := neg_le_abs (z.val - 2*x.val)
      apply abs_le.mpr
      dsimp [y]
      constructor <;> linarith
  · let y : Segment := ⟨1 - z.val / 2, by constructor <;> linarith⟩
    refine ⟨y, Subtype.ext ?_, ?_⟩
    · rw [tent_right y (by dsimp [y]; linarith)]
      dsimp [y]
      ring
    · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, tent_right x h]
      have h1 := le_abs_self (z.val - (2-2*x.val))
      have h2 := neg_le_abs (z.val - (2-2*x.val))
      apply abs_le.mpr
      dsimp [y]
      constructor <;> linarith

theorem preimage_near (n : ℕ) (x z : Segment) :
    ∃ y, tent^[n] y = z ∧ dist y x ≤ (1/2 : ℝ)^n := by
  induction n generalizing x with
  | zero =>
    refine ⟨z, rfl, ?_⟩
    obtain ⟨hx0, hx1⟩ := x.property
    obtain ⟨hz0, hz1⟩ := z.property
    rw [pow_zero, Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨w, hw, hd⟩ := ih (tent x)
    obtain ⟨y, hy, hdy⟩ := inverse_branch x w
    refine ⟨y, by rw [iterate_succ_apply, hy, hw], hdy.trans ?_⟩
    rw [pow_succ]
    linarith

theorem tent_nonwandering (x : Segment) : x ∈ nonwandering tent := by
  intro U hu hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  obtain ⟨n, hn, hn'⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  obtain ⟨y, hy, hd⟩ := preimage_near n x x
  exact ⟨y, hb (Metric.mem_ball.mpr (hd.trans_lt hn)), n, hn', hy.symm ▸ hx⟩

/-- On each branch a positive iterate has an integral affine expression
with absolute slope at least two. The expression can depend on x. -/
theorem affine_iterate (x : Segment) (n : ℕ) :
    ∃ a b : ℤ, ((b : ℝ) ≤ -2 ∨ 2 ≤ (b : ℝ)) ∧
      (tent^[n+1] x).val = (a : ℝ) + (b : ℝ) * x.val := by
  induction n with
  | zero =>
    rcases le_total (2 * x.val) 1 with h | h
    · exact ⟨0, 2, Or.inr (by norm_num), by simpa using tent_left x h⟩
    · refine ⟨2, -2, Or.inl (by norm_num), ?_⟩
      change (tent x).val = (↑(2:ℤ) : ℝ) + (↑(-2:ℤ) : ℝ) * x.val
      rw [tent_right x h]
      push_cast
      ring
  | succ n ih =>
    obtain ⟨a, b, hb, he⟩ := ih
    rcases le_total (2 * (tent^[n+1] x).val) 1 with h | h
    · refine ⟨2*a, 2*b, ?_, ?_⟩
      · push_cast
        rcases hb with hb | hb
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · rw [iterate_succ_apply', tent_left _ h, he]
        push_cast
        ring
    · refine ⟨2 - 2*a, -2*b, ?_, ?_⟩
      · push_cast
        rcases hb with hb | hb
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rw [iterate_succ_apply', tent_right _ h, he]
        push_cast
        ring

theorem tent_periodic_countable : (periodic tent).Countable := by
  let code (p : ℤ × ℤ) := (p.1 : ℝ) / (1 - (p.2 : ℝ))
  apply ((countable_range code).preimage (Subtype.val_injective (p := fun x => x ∈ Icc (0:ℝ) 1))).mono
  rintro x ⟨n, hn, he⟩
  obtain _ | n := n
  · exact False.elim (Nat.lt_irrefl _ hn)
  obtain ⟨a, b, hb, ha⟩ := affine_iterate x n
  rw [he] at ha
  have hn' : 1 - (b : ℝ) ≠ 0 := by rcases hb with h | h <;> linarith
  exact ⟨(a,b), ((eq_div_iff hn').mpr (by linarith)).symm⟩

theorem segment_uncountable : ¬ Countable Segment := by
  intro h
  have hc : (Icc (0:ℝ) 1).Countable := countable_coe_iff.mp h
  exact one_pos.not_ge (Cardinal.Real.Icc_countable_iff.mp hc)

/-- The nonwandering set of the tent map is uncountable. -/
theorem tent_nonwandering_uncountable : ¬ (nonwandering tent).Countable := by
  intro hc
  have he : nonwandering tent = univ := eq_univ_of_forall tent_nonwandering
  rw [he] at hc
  exact segment_uncountable (Set.countable_univ_iff.mp hc)

/-- Problem 13 (margin 714). The one-edge tree is already a counterexample. -/
theorem interval_counterexample :
    ∃ f : Segment → Segment, Continuous f ∧ (periodic f).Countable ∧
      ¬ (nonwandering f).Countable :=
  ⟨tent, continuous_tent, tent_periodic_countable, tent_nonwandering_uncountable⟩

/-- An embedded arc in a normal Hausdorff space admits a retraction in
arc coordinates by the interval form of Tietze extension. -/
theorem arc_retraction [NormalSpace X] [T2Space X] {e : Segment → X} (he : IsEmbedding e) :
    ∃ r : X → Segment, Continuous r ∧ LeftInverse r e := by
  let f : C(Segment, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g, hg, hg'⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding
    (t := Icc (0:ℝ) 1) (fun x => x.property) ⟨0, le_rfl, zero_le_one⟩
    (he.continuous.isClosedEmbedding he.injective)
  exact ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _, fun x => Subtype.ext (congrFun hg' x)⟩

/-- Lift the interval example to any space containing an arc. Periodic
points automatically lie in the range because the period is positive. -/
theorem arc_counterexample [NormalSpace X] [T2Space X] {e : Segment → X} (he : IsEmbedding e) :
    ∃ f : X → X, Continuous f ∧ (periodic f).Countable ∧ ¬ (nonwandering f).Countable := by
  obtain ⟨r, hr, he'⟩ := arc_retraction he
  let F := e ∘ tent ∘ r
  have hc : Semiconj e tent F := fun x => by simp [F, he' x]
  refine ⟨F, he.continuous.comp (continuous_tent.comp hr), ?_, ?_⟩
  · apply (tent_periodic_countable.image e).mono
    rintro x ⟨n, hn, hx⟩
    have hm : x ∈ range e := by
      obtain _ | m := n
      · exact False.elim (Nat.lt_irrefl _ hn)
      rw [iterate_succ_apply'] at hx
      exact ⟨tent (r (F^[m] x)), hx⟩
    obtain ⟨t, rfl⟩ := hm
    exact ⟨t, ⟨n, hn, he.injective ((hc.iterate_right n t).trans hx)⟩, rfl⟩
  · intro h
    apply tent_nonwandering_uncountable
    apply (h.preimage he.injective).mono
    intro x hx U ho hxu
    obtain ⟨y, hy, n, hn, hny⟩ := hx _ (ho.preimage he.continuous) hxu
    exact ⟨e y, hy, n, hn, (hc.iterate_right n y) ▸ (show e (tent^[n] y) ∈ U from hny)⟩

/-- The exact arcwise connectedness hypothesis needed for a dendrite.
It is vacuous for a one-point space. -/
def Arcwise (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ e : Segment → X, IsEmbedding e ∧
    e ⟨0, le_rfl, zero_le_one⟩ = x ∧ e ⟨1, zero_le_one, le_rfl⟩ = y

/-- Problem 11 (margin 712), for the printed definition. -/
theorem omegaP_iff_subsingleton [NormalSpace X] [T2Space X] (ha : Arcwise X) :
    OmegaP X ↔ Subsingleton X := by
  constructor
  · intro h
    constructor
    intro x y
    by_contra hn
    obtain ⟨_, he, _, _⟩ := ha x y hn
    obtain ⟨f, hf, hp, hw⟩ := arc_counterexample he
    exact hw ((h f hf).symm ▸ hp)
  · intro h f _
    ext x
    have hp : x ∈ periodic f := ⟨1, Nat.zero_lt_one, h.elim _ _⟩
    have hw : x ∈ nonwandering f := fun U _ hx =>
      ⟨x, hx, 1, Nat.zero_lt_one, (h.elim x (f^[1] x)) ▸ hx⟩
    exact iff_of_true hw hp

section Chains
variable {Y : Type*} [MetricSpace Y]

/-- Chain recurrence in the metric, using finite positive-length ε-chains. -/
def chainRecurrent (f : Y → Y) : Set Y := {x | ∀ ε : ℝ, 0 < ε →
  ∃ (n : ℕ) (u : ℕ → Y), 0 < n ∧ u 0 = x ∧ u n = x ∧
    ∀ i < n, dist (f (u i)) (u (i+1)) < ε}

theorem nonwandering_chain {f : Y → Y} (hf : Continuous f) :
    nonwandering f ⊆ chainRecurrent f := by
  intro x hx ε hε
  let U := Metric.ball x (ε/2) ∩ f ⁻¹' Metric.ball (f x) (ε/2)
  have ho : IsOpen U := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hf)
  have hxu : x ∈ U := ⟨Metric.mem_ball_self (half_pos hε), Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨y, hy, n, hn, hny⟩ := hx U ho hxu
  let u (i : ℕ) := if i = 0 ∨ i = n then x else f^[i] y
  refine ⟨n, u, hn, by simp [u], by simp [u], ?_⟩
  intro i hi
  have ha : dist (f (u i)) (f (f^[i] y)) < ε/2 := by
    by_cases h : i = 0
    · subst i
      simpa [u, dist_comm] using (show dist (f y) (f x) < ε/2 from hy.2)
    · simp [u, h, hi.ne, half_pos hε]
  have hb : dist (f (f^[i] y)) (u (i+1)) < ε/2 := by
    rw [← iterate_succ_apply' f i y]
    by_cases h : i+1 = n
    · rw [show u (i+1) = x by simp [u, h], show i.succ = n from h]
      exact hny.1
    · simp [u, h, half_pos hε]
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Problem 12. The tree-specific closed-periodic-set theorem is an
explicit input. Everything from that theorem to finiteness is checked. -/
theorem finite_nonwandering {f : Y → Y} (hf : Continuous f)
    (ht : IsClosed (periodic f) → chainRecurrent f ⊆ periodic f)
    (hp : (periodic f).Finite) : (nonwandering f).Finite :=
  hp.subset ((nonwandering_chain hf).trans (ht hp.isClosed))

end Chains

section Sections
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Lifting a specified point over the embedded test space e(X). -/
def Lifts (f : Y → Z) (e : X → Z) : Prop :=
  ∀ x y, f y = e x → ∃ s : X → Y, Continuous s ∧ f ∘ s = e ∧ s x = y

omit [TopologicalSpace Z] in
/-- Necessity in the maximal-class test for Problems 5 and 6. -/
theorem open_trace {f : Y → Z} {e : X → Z} (h : Lifts f e)
    {U : Set Y} (hu : IsOpen U) : IsOpen (e ⁻¹' (f '' U)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y, hy, he⟩
  obtain ⟨s, hs, he', hy'⟩ := h x y he
  refine mem_of_superset ((hu.preimage hs).mem_nhds (show s x ∈ U from hy'.symm ▸ hy)) ?_
  exact fun z hz => ⟨s z, hz, congrFun he' z⟩

/-- For a test subspace D, the trace criterion is precisely openness of
the restriction to the full inverse image of D. -/
def restricted (f : Y → Z) (D : Set Z) (y : ↥(f ⁻¹' D)) : D :=
  ⟨f y, y.property⟩

theorem restricted_open_iff (f : Y → Z) (D : Set Z) :
    IsOpenMap (restricted f D) ↔
      ∀ U : Set Y, IsOpen U → IsOpen ((Subtype.val : D → Z) ⁻¹' (f '' U)) := by
  have he (U : Set Y) :
      restricted f D '' ((Subtype.val : ↥(f ⁻¹' D) → Y) ⁻¹' U) =
      (Subtype.val : D → Z) ⁻¹' (f '' U) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, rfl⟩
    · rintro ⟨y, hy, heq⟩
      have hyD : f y ∈ D := heq.symm ▸ z.property
      exact ⟨⟨y, hyD⟩, hy, Subtype.ext heq⟩
  constructor
  · intro h U hu
    rw [← he]
    exact h _ (hu.preimage continuous_subtype_val)
  · intro h V hv
    obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp hv
    rw [he]
    exact h U hu

end Sections

section Square

/-- Chapter 35 uses compact connected metric spaces as continua. -/
def Continuum (M : Type*) [MetricSpace M] : Prop := CompactSpace M ∧ ConnectedSpace M

/-- Every pair of subcontinua has connected or empty intersection. -/
def HereditarilyUnicoherent (M : Type*) [MetricSpace M] : Prop :=
  ∀ C D : Set M, IsCompact C → IsConnected C → IsCompact D → IsConnected D →
    IsPreconnected (C ∩ D)

def Dendrite (M : Type*) [MetricSpace M] : Prop :=
  Continuum M ∧ Arcwise M ∧ HereditarilyUnicoherent M ∧ LocallyConnectedSpace M

/-- Count components after deleting a point, allowing infinitely many. -/
noncomputable def pointOrder {M : Type*} [MetricSpace M] (x : M) : ENat :=
  (connectedComponentIn ({x}ᶜ : Set M) '' ({x}ᶜ : Set M)).encard

def branches (M : Type*) [MetricSpace M] : Set M := {x : M | 3 ≤ pointOrder x}

def Theorem31Target (M : Type*) [MetricSpace M] : Prop :=
  Dendrite M ∧ (∀ x ∈ branches M, pointOrder x = 3) ∧ DiscreteTopology (branches M)

def MonotoneOnto {A B : Type*} [MetricSpace A] [MetricSpace B] (f : A → B) : Prop :=
  Continuous f ∧ Surjective f ∧ ∀ b, IsConnected (f ⁻¹' {b})

theorem segment_arcwise : Arcwise Segment := by
  intro x y hxy
  let e (t : Segment) : Segment :=
    ⟨(1-t.val) * x.val + t.val * y.val, by
      exact convex_iff_add_mem.mp (convex_Icc (𝕜 := ℝ) 0 1) x.property y.property
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩
  have hc : Continuous e := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hi : Injective e := by
    intro u v huv
    have eq := congrArg Subtype.val huv
    change (1-u.val) * x.val + u.val * y.val = (1-v.val) * x.val + v.val * y.val at eq
    have hn : x.val - y.val ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
    exact Subtype.ext (mul_right_cancel₀ hn (by linarith : u.val * (x.val - y.val) = v.val * (x.val - y.val)))
  exact ⟨e,(hc.isClosedEmbedding hi).isEmbedding,Subtype.ext (by simp [e]),
    Subtype.ext (by simp [e])⟩

theorem segment_locally_connected : LocallyConnectedSpace Segment := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hu
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨_,Metric.ball_mem_nhds x hr,isPreconnected_iff_ordConnected.mpr ⟨?_⟩,hsub⟩
  intro a ha b hb z hz
  have haz : a.val ≤ z.val := hz.1
  have hzb : z.val ≤ b.val := hz.2
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt] at ha hb ⊢
  constructor <;> linarith

theorem segment_order_le_two (x : Segment) : pointOrder x ≤ 2 := by
  let S : Set Segment := {x}ᶜ
  let c := connectedComponentIn S
  have sub : c '' S ⊆ {c 0,c 1} := by
    rintro _ ⟨t,ht,rfl⟩
    change t ≠ x at ht
    rcases lt_or_gt_of_ne ht with h|h
    · have h0 : (0 : Segment) < x := lt_of_le_of_lt (show (0 : ℝ) ≤ t.val from t.property.1) h
      exact Or.inl (connectedComponentIn_eq (isPreconnected_Iio.subset_connectedComponentIn
        (show t ∈ Iio x from h) (show Iio x ⊆ S from fun _ hz => ne_of_lt hz) h0))
    · have h1 : x < (1 : Segment) := lt_of_lt_of_le h (show t.val ≤ (1 : ℝ) from t.property.2)
      exact Or.inr (connectedComponentIn_eq (isPreconnected_Ioi.subset_connectedComponentIn
        (show t ∈ Ioi x from h) (show Ioi x ⊆ S from fun _ hz => ne_of_gt hz) h1))
  refine (encard_mono sub).trans ((encard_insert_le _ _).trans ?_)
  rw [encard_singleton]
  norm_num

theorem segment_target : Theorem31Target Segment := by
  have h : branches Segment = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (by norm_num : ¬ (3 : ENat) ≤ 2) (le_trans hx (segment_order_le_two x))
  refine ⟨⟨⟨inferInstance,inferInstance⟩,segment_arcwise,?_,segment_locally_connected⟩,?_,?_⟩
  · intro C D _ hc _ hd
    exact isPreconnected_iff_ordConnected.mpr
      (hc.isPreconnected.ordConnected.inter hd.isPreconnected.ordConnected)
  · rw [h]
    simp
  · rw [h]
    infer_instance

theorem square_locally_connected : LocallyConnectedSpace (Segment × Segment) := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  rintro ⟨x,y⟩ W hw
  obtain ⟨U,hu,V,hv,hsub⟩ := mem_nhds_prod_iff.mp hw
  have h := locallyConnectedSpace_iff_connected_subsets.mp segment_locally_connected
  obtain ⟨S,hs,hsc,hsu⟩ := h x U hu
  obtain ⟨T,ht,htc,htv⟩ := h y V hv
  exact ⟨S ×ˢ T,prod_mem_nhds hs ht,hsc.prod htc,(prod_mono hsu htv).trans hsub⟩

/-- The lower edge and the other three edges are two subcontinua meeting
only at the two bottom corners. -/
theorem square_not_unicoherent : ¬ HereditarilyUnicoherent (Segment × Segment) := by
  let hor (y : Segment) := (univ : Set Segment) ×ˢ {y}
  let ver (x : Segment) := ({x} : Set Segment) ×ˢ (univ : Set Segment)
  have hc (y) : IsConnected (hor y) := isConnected_univ.prod isConnected_singleton
  have vc (x) : IsConnected (ver x) := isConnected_singleton.prod isConnected_univ
  have hk (y) : IsCompact (hor y) := isCompact_univ.prod isCompact_singleton
  have vk (x) : IsCompact (ver x) := isCompact_singleton.prod isCompact_univ
  let D := (hor 1 ∪ ver 0) ∪ ver 1
  have h0 : (hor 1 ∩ ver 0).Nonempty := ⟨(0,1),⟨trivial,rfl⟩,⟨rfl,trivial⟩⟩
  have h1 : ((hor 1 ∪ ver 0) ∩ ver 1).Nonempty :=
    ⟨(1,1),Or.inl ⟨trivial,rfl⟩,⟨rfl,trivial⟩⟩
  have dc : IsConnected D := ((hc 1).union h0 (vc 0)).union h1 (vc 1)
  have dk : IsCompact D := ((hk 1).union (vk 0)).union (vk 1)
  have ne : (0 : Segment) ≠ 1 := by
    intro he
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val he)
  let U := {p : Segment × Segment | p.1 ≠ 1}
  let V := {p : Segment × Segment | p.1 ≠ 0}
  have cover : hor 0 ∩ D ⊆ U ∪ V := by
    intro p _
    by_cases hp : p.1 = 0
    · exact Or.inl (show p.1 ≠ 1 by rw [hp]; exact ne)
    · exact Or.inr hp
  intro h
  have hs := h (hor 0) D (hk 0) (hc 0) dk dc
  obtain ⟨p,⟨hp,hd⟩,hu,hv⟩ := hs U V (isOpen_ne_fun continuous_fst continuous_const)
    (isOpen_ne_fun continuous_fst continuous_const) cover
    ⟨(0,0),⟨⟨trivial,rfl⟩,Or.inl (Or.inr ⟨rfl,trivial⟩)⟩,ne⟩
    ⟨(1,0),⟨⟨trivial,rfl⟩,Or.inr ⟨rfl,trivial⟩⟩,ne.symm⟩
  rcases hd with (ht|hl)|hr
  · exact ne (Eq.trans (show p.2 = 0 from hp.2).symm ht.2)
  · exact hv hl.1
  · exact hu hr.1

theorem square_projection : MonotoneOnto (Prod.fst : Segment × Segment → Segment) := by
  refine ⟨continuous_fst,fun x => ⟨(x,0),rfl⟩,?_⟩
  intro x
  have eq : (Prod.fst : Segment × Segment → Segment) ⁻¹' {x} =
      ({x} : Set Segment) ×ˢ (univ : Set Segment) := by
    ext p
    simp
  rw [eq]
  exact isConnected_singleton.prod isConnected_univ

theorem square_edge : IsEmbedding (fun x : Segment => (x,(0 : Segment))) :=
  ((continuous_id.prodMk continuous_const).isClosedEmbedding
    (fun _ _ h => congrArg Prod.fst h)).isEmbedding

/-- Problem 9, margin 710. The implication is genuinely applicable to the
square. Its projection is even open, and the domain is locally connected. -/
theorem problem9_counterexample :
    ∃ (A B : Type) (_ : MetricSpace A) (_ : MetricSpace B),
      Continuum A ∧ LocallyConnectedSpace A ∧ Theorem31Target B ∧
      (∃ f : A → B, MonotoneOnto f ∧ IsOpenMap f) ∧
      ((∃ f : A → B, MonotoneOnto f) → ∃ e : B → A, IsEmbedding e) ∧ ¬ Dendrite A := by
  exact ⟨Segment × Segment,Segment,inferInstance,inferInstance,
    ⟨inferInstance,inferInstance⟩,square_locally_connected,segment_target,
    ⟨Prod.fst,square_projection,isOpenMap_fst⟩,fun _ => ⟨_,square_edge⟩,
    fun h => square_not_unicoherent h.2.2.1⟩

/-- A sufficient extra condition in Problem 9. A light monotone surjection
has singleton fibers. Transport the arc, intersection and local conditions
along the resulting homeomorphism. -/
theorem problem9_of_light {A B : Type*} [MetricSpace A] [MetricSpace B]
    (ha : Continuum A) (hb : Dendrite B) (f : A → B) (hf : MonotoneOnto f)
    (hl : ∀ b, IsTotallyDisconnected (f ⁻¹' {b})) : Dendrite A := by
  haveI : CompactSpace A := ha.1
  haveI : LocallyConnectedSpace B := hb.2.2.2
  have hi : Injective f := by
    intro x y he
    exact hl (f y) _ (Subset.refl _) (hf.2.2 (f y)).isPreconnected he rfl
  let e : A ≃ B := Equiv.ofBijective f ⟨hi,hf.2.1⟩
  let h : A ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := e) hf.1
  refine ⟨ha,?_,?_,h.locallyConnectedSpace⟩
  · intro x y hxy
    obtain ⟨g,hg,hx,hy⟩ := hb.2.1 (h x) (h y) (h.injective.ne hxy)
    exact ⟨h.symm ∘ g,h.symm.isEmbedding.comp hg,
      (congrArg h.symm hx).trans (h.symm_apply_apply _),
      (congrArg h.symm hy).trans (h.symm_apply_apply _)⟩
  · intro C D hc hcc hd hdc
    apply h.isEmbedding.isInducing.isPreconnected_image.mp
    rw [Set.image_inter h.injective]
    exact hb.2.2.1 _ _ (hc.image h.continuous) (hcc.image h h.continuous.continuousOn)
      (hd.image h.continuous) (hdc.image h h.continuous.continuousOn)

end Square

#print axioms segment_target
#print axioms problem9_counterexample
#print axioms problem9_of_light
#print axioms open_trace
#print axioms restricted_open_iff
#print axioms finite_nonwandering
#print axioms interval_counterexample
#print axioms arc_counterexample
#print axioms omegaP_iff_subsingleton

end TopologyII.Chapter35
