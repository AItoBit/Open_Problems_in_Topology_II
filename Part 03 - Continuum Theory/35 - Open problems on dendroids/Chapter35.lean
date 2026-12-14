import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Dynamics on arcs and spaces containing arcs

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

#print axioms open_trace
#print axioms restricted_open_iff
#print axioms finite_nonwandering
#print axioms interval_counterexample
#print axioms arc_counterexample
#print axioms omegaP_iff_subsingleton

end TopologyII.Chapter35
