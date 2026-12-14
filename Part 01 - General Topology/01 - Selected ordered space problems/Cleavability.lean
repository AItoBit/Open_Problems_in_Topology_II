import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Chapter 1, Questions 3–5 — order tests for cleavability and divisibility

The combinatorial predicates below read only the linear order and the two sets of
points at which an inclusive ray is open. The countable data may depend on the
subset being separated. These are intrinsic tests, not structural classifications
by familiar classes of ordered spaces.
-/

open Set TopologicalSpace Topology Filter

namespace OrderedCleavage

universe u v

variable {X : Type u}

/-- The target may depend on the cut. Small targets suffice by
`cleavesSeparable_of_any_targets` below. -/
def CleavesSeparable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MetrizableSpace Y)
      (_ : SeparableSpace Y) (f : X → Y),
    Continuous f ∧ ∀ x ∈ A, ∀ y ∉ A, f x ≠ f y

def CleavesReal (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ∃ f : X → ℝ, Continuous f ∧ ∀ x ∈ A, ∀ y ∉ A, f x ≠ f y

def OpenDivisible (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ∃ C : Set (Set X), C.Countable ∧ (∀ U ∈ C, IsOpen U) ∧
    ∀ x ∈ A, ∀ y ∉ A, ∃ U ∈ C, x ∈ U ∧ y ∉ U

variable [LinearOrder X]

/-- At marked points no interval on the corresponding side is required. -/
def Guard (L R : Set X) (x : X) (S : Set X) : Prop :=
  x ∈ S ∧ (x ∈ L ∨ ∃ a < x, Ioo a x ⊆ S) ∧ (x ∈ R ∨ ∃ b > x, Ioo x b ⊆ S)

/-- The bits are unconstrained subsets of X. A bit must be stable from
each unmarked side at the first point and absent at the other point. -/
def BitTest (L R : Set X) : Prop :=
  ∀ A : Set X, ∃ B : ℕ → Set X,
    ∀ x ∈ A, ∀ y ∉ A, ∃ n, Guard L R x (B n) ∧ y ∉ B n

/-- Rational layers need not be open or closed. A gap between indices
allows local variation without destroying a comparison. -/
structure Scale (L R : Set X) where
  layer : ℚ → Set X
  above : ∀ x, ∃ q, x ∈ layer q
  below : ∀ x, ∃ q, x ∉ layer q
  up : ∀ {p q : ℚ}, p < q → ∀ {x}, x ∈ layer p → Guard L R x (layer q)
  down : ∀ {p q : ℚ}, p < q → ∀ {x}, x ∉ layer q → Guard L R x (layer p)ᶜ

variable {L R : Set X}

/-- A positive gap, independent of any convention for equality at a cut. -/
def Scale.Gap (s : Scale L R) (x y : X) : Prop :=
  ∃ p q, p < q ∧ x ∈ s.layer p ∧ y ∉ s.layer q

def ScaleTest (ι : Type) (L R : Set X) : Prop :=
  ∀ A : Set X, ∃ s : ι → Scale L R,
    ∀ x ∈ A, ∀ y ∉ A, ∃ i, (s i).Gap x y ∨ (s i).Gap y x

variable [TopologicalSpace X]

def leftMarks (X : Type u) [LinearOrder X] [TopologicalSpace X] : Set X :=
  {x | IsOpen (Ici x)}

def rightMarks (X : Type u) [LinearOrder X] [TopologicalSpace X] : Set X :=
  {x | IsOpen (Iic x)}

/-- Used with the Hausdorff assumption throughout the ordered part. -/
def ConvexBase (X : Type u) [LinearOrder X] [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ S ∈ 𝓝 x, ∃ V ⊆ S, IsOpen V ∧ x ∈ V ∧ V.OrdConnected

variable [T2Space X]

theorem rays_open (hb : ConvexBase X) (a : X) : IsOpen (Ioi a) ∧ IsOpen (Iio a) := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x (hx : a < x)
    obtain ⟨V, hV, ho, hxV, hc⟩ :=
      hb x {a}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hx.ne')
    refine mem_of_superset (ho.mem_nhds hxV) ?_
    intro z hz
    exact lt_of_not_ge fun h => hV (hc.out hz hxV ⟨h, hx.le⟩) rfl
  · apply isOpen_iff_mem_nhds.mpr
    intro x (hx : x < a)
    obtain ⟨V, hV, ho, hxV, hc⟩ :=
      hb x {a}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hx.ne)
    refine mem_of_superset (ho.mem_nhds hxV) ?_
    intro z hz
    exact lt_of_not_ge fun h => hV (hc.out hxV hz ⟨hx.le, h⟩) rfl

theorem guard_iff (hb : ConvexBase X) {x : X} {S : Set X} :
    Guard (leftMarks X) (rightMarks X) x S ↔ S ∈ 𝓝 x := by
  constructor
  · rintro ⟨hx, hL, hR⟩
    have hl : {z | z < x → z ∈ S} ∈ 𝓝 x := by
      rcases hL with h | ⟨a, ha, hs⟩
      · exact mem_of_superset (IsOpen.mem_nhds (show IsOpen (Ici x) from h) le_rfl)
          fun _ hz hlt => False.elim (not_lt.mpr hz hlt)
      · exact mem_of_superset ((rays_open hb a).1.mem_nhds ha) fun _ hz hlt => hs ⟨hz,hlt⟩
    have hr : {z | x < z → z ∈ S} ∈ 𝓝 x := by
      rcases hR with h | ⟨b, hb', hs⟩
      · exact mem_of_superset (IsOpen.mem_nhds (show IsOpen (Iic x) from h) le_rfl)
          fun _ hz hlt => False.elim (not_lt.mpr hz hlt)
      · exact mem_of_superset ((rays_open hb b).2.mem_nhds hb') fun _ hz hlt => hs ⟨hlt,hz⟩
    refine mem_of_superset (inter_mem hl hr) ?_
    intro z hz
    rcases lt_trichotomy z x with h | rfl | h
    · exact hz.1 h
    · exact hx
    · exact hz.2 h
  · intro h
    obtain ⟨V, hV, ho, hx, hc⟩ := hb x S h
    refine ⟨hV hx, ?_, ?_⟩
    · by_cases H : ∃ a ∈ V, a < x
      · obtain ⟨a, ha, hax⟩ := H
        exact Or.inr ⟨a, hax, fun _ hz => hV (hc.out ha hx ⟨hz.1.le, hz.2.le⟩)⟩
      · left
        have E : Ici x = V ∪ Ioi x := by
          ext z
          constructor
          · intro hz
            exact (eq_or_lt_of_le hz).elim (fun e => Or.inl (e ▸ hx)) Or.inr
          · rintro (hz | hz)
            · exact le_of_not_gt fun hlt => H ⟨z, hz, hlt⟩
            · exact le_of_lt hz
        change IsOpen (Ici x)
        rw [E]
        exact ho.union (rays_open hb x).1
    · by_cases H : ∃ b ∈ V, x < b
      · obtain ⟨b, hb', hxb⟩ := H
        exact Or.inr ⟨b, hxb, fun _ hz => hV (hc.out hx hb' ⟨hz.1.le, hz.2.le⟩)⟩
      · left
        have E : Iic x = V ∪ Iio x := by
          ext z
          constructor
          · intro hz
            exact (eq_or_lt_of_le hz).elim (fun e => Or.inl (e.symm ▸ hx)) Or.inr
          · rintro (hz | hz)
            · exact le_of_not_gt fun hlt => H ⟨z, hz, hlt⟩
            · exact le_of_lt hz
        change IsOpen (Iic x)
        rw [E]
        exact ho.union (rays_open hb x).2

/-- Chapter 1, Question 4, margin 5. -/
theorem openDivisible_iff_bits (hb : ConvexBase X) :
    OpenDivisible X ↔ BitTest (leftMarks X) (rightMarks X) := by
  constructor
  · intro h A
    obtain ⟨C, hC, ho, hc⟩ := h A
    obtain ⟨B, hB⟩ := (hC.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
    refine ⟨B, ?_⟩
    intro x hx y hy
    obtain ⟨U, hU, hUx, hUy⟩ := hc x hx y hy
    have : U ∈ range B := hB ▸ mem_insert_of_mem _ hU
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, (guard_iff hb).mpr ((ho _ hU).mem_nhds hUx), hUy⟩
  · intro h A
    obtain ⟨B, hB⟩ := h A
    refine ⟨range (fun n => interior (B n)), countable_range _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact isOpen_interior
    · intro x hx y hy
      obtain ⟨n, hn, hny⟩ := hB x hx y hy
      exact ⟨_, ⟨n, rfl⟩, mem_interior_iff_mem_nhds.mpr ((guard_iff hb).mp hn),
        fun h => hny (interior_subset h)⟩

section Decode
omit [TopologicalSpace X] [T2Space X]

variable (s : Scale L R)

def Scale.heights (x : X) : Set ℝ :=
  {t | ∃ q : ℚ, x ∈ s.layer q ∧ (q : ℝ) = t}

noncomputable def Scale.read (x : X) : ℝ :=
  sInf (s.heights x)

theorem Scale.nonempty (x : X) : (s.heights x).Nonempty := by
  obtain ⟨q, hq⟩ := s.above x
  exact ⟨_, q, hq, rfl⟩

theorem Scale.lower {x : X} {p : ℚ} (h : x ∉ s.layer p) :
    ∀ t ∈ s.heights x, (p : ℝ) ≤ t := by
  rintro _ ⟨q, hq, rfl⟩
  exact Rat.cast_le.mpr (le_of_not_gt fun hqp => h (s.up hqp hq).1)

theorem Scale.read_le {x : X} {p : ℚ} (h : x ∈ s.layer p) : s.read x ≤ p := by
  obtain ⟨q, hq⟩ := s.below x
  exact csInf_le ⟨(q : ℝ), fun _ ht => s.lower hq _ ht⟩ ⟨p, h, rfl⟩

theorem Scale.le_read {x : X} {p : ℚ} (h : x ∉ s.layer p) : (p : ℝ) ≤ s.read x :=
  le_csInf (s.nonempty x) (s.lower h)

theorem Scale.read_lt {x y : X} (h : s.Gap x y) : s.read x < s.read y := by
  obtain ⟨p, q, hpq, hx, hy⟩ := h
  exact lt_of_le_of_lt (s.read_le hx) (lt_of_lt_of_le (Rat.cast_lt.mpr hpq) (s.le_read hy))

end Decode

theorem Scale.continuous_read (hb : ConvexBase X) (s : Scale (leftMarks X) (rightMarks X)) :
    Continuous s.read := by
  apply OrderTopology.continuous_iff.mpr
  intro r
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x (hx : r < s.read x)
    obtain ⟨p, hrp, hpx⟩ := exists_rat_btwn hx
    obtain ⟨q, hpq, hqx⟩ := exists_rat_btwn hpx
    have hq : x ∉ s.layer q := fun H => not_lt.mpr (s.read_le H) hqx
    have hn := (guard_iff hb).mp (s.down (Rat.cast_lt.mp hpq) hq)
    exact mem_of_superset hn fun _ hy => lt_of_lt_of_le hrp (s.le_read hy)
  · apply isOpen_iff_mem_nhds.mpr
    intro x (hx : s.read x < r)
    obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn hx
    obtain ⟨p, hxp, hpq⟩ := exists_rat_btwn hxq
    have hp : x ∈ s.layer p := by
      by_contra H
      exact not_lt.mpr (s.le_read H) hxp
    have hn := (guard_iff hb).mp (s.up (Rat.cast_lt.mp hpq) hp)
    exact mem_of_superset hn fun _ hy => lt_of_le_of_lt (s.read_le hy) hqr

def encode (hb : ConvexBase X) (f : X → ℝ) (hf : Continuous f) :
    Scale (leftMarks X) (rightMarks X) where
  layer q := {x | f x < q}
  above x := exists_rat_gt (f x)
  below x := by
    obtain ⟨q, hq⟩ := exists_rat_lt (f x)
    exact ⟨q, not_lt.mpr hq.le⟩
  up := by
    intro p q hpq x hx
    apply (guard_iff hb).mpr
    exact (isOpen_lt hf continuous_const).mem_nhds (lt_trans (show f x < (p : ℝ) from hx) (Rat.cast_lt.mpr hpq))
  down := by
    intro p q hpq x hx
    apply (guard_iff hb).mpr
    have hpx : (p : ℝ) < f x := lt_of_lt_of_le (Rat.cast_lt.mpr hpq) (le_of_not_gt hx)
    exact mem_of_superset ((isOpen_lt continuous_const hf).mem_nhds hpx)
      fun y hy => not_lt.mpr (show (p : ℝ) < f y from hy).le

theorem encode_gap (hb : ConvexBase X) {f : X → ℝ} (hf : Continuous f) {x y : X}
    (h : f x < f y) : (encode hb f hf).Gap x y := by
  obtain ⟨p, hp, hpy⟩ := exists_rat_btwn h
  obtain ⟨q, hpq, hq⟩ := exists_rat_btwn hpy
  exact ⟨p, q, Rat.cast_lt.mp hpq, hp, not_lt.mpr hq.le⟩

/-- Chapter 1, Question 5, margin 6. Only a single rational scale is used. -/
theorem cleavesReal_iff_one_scale (hb : ConvexBase X) :
    CleavesReal X ↔ ScaleTest Unit (leftMarks X) (rightMarks X) := by
  constructor
  · intro h A
    obtain ⟨f, hf, hsep⟩ := h A
    refine ⟨fun _ => encode hb f hf, ?_⟩
    intro x hx y hy
    exact ⟨(), (lt_or_gt_of_ne (hsep x hx y hy)).imp (encode_gap hb hf) (encode_gap hb hf)⟩
  · intro h A
    obtain ⟨s, hs⟩ := h A
    refine ⟨(s ()).read, (s ()).continuous_read hb, ?_⟩
    intro x hx y hy
    obtain ⟨⟨⟩, hxy | hyx⟩ := hs x hx y hy
    · exact ((s ()).read_lt hxy).ne
    · exact ((s ()).read_lt hyx).ne'

section Targets

omit [LinearOrder X] [T2Space X]

/-- Distance profiles give a countable separating family, even if the original
codomain lives in a larger universe. The empty case uses constant coordinates. -/
theorem distance_profiles {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    [SeparableSpace Y] {f : X → Y} (hf : Continuous f) :
    ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧
      ∀ x y, f x ≠ f y → ∃ n, g n x ≠ g n y := by
  letI : MetricSpace Y := metrizableSpaceMetric Y
  by_cases hn : Nonempty Y
  · obtain ⟨d, hd⟩ := exists_dense_seq Y
    refine ⟨fun n x => dist (f x) (d n), fun _ => hf.dist continuous_const, ?_⟩
    intro x y hxy
    by_contra H
    have H' : (fun z => dist (f x) z) ∘ d = (fun z => dist (f y) z) ∘ d := by
      funext n
      exact not_not.mp fun h => H ⟨n, h⟩
    have he := hd.equalizer (continuous_const.dist continuous_id)
      (continuous_const.dist continuous_id) H'
    exact hxy (dist_eq_zero.mp ((congrFun he (f y)).trans (dist_self _)))
  · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun x => False.elim (hn ⟨f x⟩)⟩

/-- Reducing the universe of the codomain does not impose a cardinal bound on X. -/
theorem cleavesSeparable_of_any_targets
    (h : ∀ A : Set X, ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : MetrizableSpace Y)
      (_ : SeparableSpace Y) (f : X → Y),
      Continuous f ∧ ∀ x ∈ A, ∀ y ∉ A, f x ≠ f y) :
    CleavesSeparable X := by
  intro A
  obtain ⟨Y, t, hm, hs, f, hf, hsep⟩ := h A
  obtain ⟨g, hg, hdist⟩ := distance_profiles hf
  refine ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, fun x n => g n x,
    continuous_pi hg, ?_⟩
  intro x hx y hy he
  obtain ⟨n, hn⟩ := hdist x y (hsep x hx y hy)
  exact hn (congrFun he n)

end Targets

/-- Chapter 1, Question 3, margin 4. No bound on cellularity is assumed. -/
theorem cleavesSeparable_iff_countably_many_scales (hb : ConvexBase X) :
    CleavesSeparable X ↔ ScaleTest ℕ (leftMarks X) (rightMarks X) := by
  constructor
  · intro h A
    obtain ⟨Y, t, hm, hs, f, hf, hsep⟩ := h A
    obtain ⟨g, hg, hdist⟩ := distance_profiles hf
    refine ⟨fun n => encode hb (g n) (hg n), ?_⟩
    intro x hx y hy
    obtain ⟨n, hn⟩ := hdist x y (hsep x hx y hy)
    exact ⟨n, (lt_or_gt_of_ne hn).imp (encode_gap hb (hg n)) (encode_gap hb (hg n))⟩
  · intro h A
    obtain ⟨s, hs⟩ := h A
    refine ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, fun x n => (s n).read x,
      continuous_pi fun n => (s n).continuous_read hb, ?_⟩
    intro x hx y hy he
    obtain ⟨n, hxy | hyx⟩ := hs x hx y hy
    · exact ((s n).read_lt hxy).ne (congrFun he n)
    · exact ((s n).read_lt hyx).ne' (congrFun he n)

/-! ## A criterion using only subsets of an arbitrary dense suborder

For a fixed dense D, the comparison data are now restricted to D. Neither
nesting nor regularity of the sets of labels is assumed. The gap tests
below at all cuts, including points outside D, suffice.
-/

/-- On a sufficiently short interval on every unmarked side, all points of D
lie in S. At x itself the condition applies only if x belongs to D. -/
def TraceAt (L R D : Set X) (x : X) (S : Set X) : Prop :=
  Guard L R x {z | z ∈ D → z ∈ S}

structure TraceCode (L R D : Set X) where
  bits : ℚ → Set X
  sub : ∀ q, bits q ⊆ D
  upper : ∀ x, ∃ q, TraceAt L R D x (bits q)
  lower : ∀ x, ∃ q, TraceAt L R D x (bits q)ᶜ
  decideGap : ∀ x, ∀ p q : ℚ, p < q →
    TraceAt L R D x (bits q) ∨ TraceAt L R D x (bits p)ᶜ

variable {D : Set X}

def TraceCode.Gap (c : TraceCode L R D) (x y : X) : Prop :=
  ∃ p q, p < q ∧ TraceAt L R D x (c.bits p) ∧ TraceAt L R D y (c.bits q)ᶜ

def TraceTest (ι : Type) (L R D : Set X) : Prop :=
  ∀ A : Set X, ∃ c : ι → TraceCode L R D,
    ∀ x ∈ A, ∀ y ∉ A, ∃ i, (c i).Gap x y ∨ (c i).Gap y x

omit [TopologicalSpace X] [T2Space X] in
theorem Guard.mono {x : X} {S T : Set X} (h : Guard L R x S) (hst : S ⊆ T) :
    Guard L R x T := by
  refine ⟨hst h.1, h.2.1.imp_right ?_, h.2.2.imp_right ?_⟩
  · rintro ⟨a, ha, h'⟩
    exact ⟨a, ha, h'.trans hst⟩
  · rintro ⟨b, hb, h'⟩
    exact ⟨b, hb, h'.trans hst⟩

def Scale.restrictTo (s : Scale L R) (D : Set X) : TraceCode L R D where
  bits q := D ∩ s.layer q
  sub _ := inter_subset_left
  upper x := by
    obtain ⟨p, hp⟩ := s.above x
    obtain ⟨q, hq⟩ := exists_gt p
    exact ⟨q, (s.up hq hp).mono (fun _ hz hd => ⟨hd, hz⟩)⟩
  lower x := by
    obtain ⟨q, hq⟩ := s.below x
    obtain ⟨p, hp⟩ := exists_lt q
    exact ⟨p, (s.down hp hq).mono (fun _ hz _ he => hz he.2)⟩
  decideGap x p q hpq := by
    obtain ⟨r, hr, hr'⟩ := exists_between hpq
    by_cases h : x ∈ s.layer r
    · exact Or.inl ((s.up hr' h).mono (fun _ hz hd => ⟨hd, hz⟩))
    · exact Or.inr ((s.down hr h).mono (fun _ hz _ he => hz he.2))

omit [TopologicalSpace X] [T2Space X] in
theorem Scale.restrict_gap (s : Scale L R) {x y : X} (h : s.Gap x y) :
    (s.restrictTo D).Gap x y := by
  obtain ⟨p, q, hpq, hx, hy⟩ := h
  obtain ⟨a, hpa, haq⟩ := exists_between hpq
  obtain ⟨b, hab, hbq⟩ := exists_between haq
  exact ⟨a, b, hab, (s.up hpa hx).mono (fun _ hz hd => ⟨hd, hz⟩),
    (s.down hbq hy).mono (fun _ hz _ he => hz he.2)⟩

theorem trace_exclusive (hb : ConvexBase X) (hd : Dense D) {x : X} {S : Set X}
    (h : TraceAt (leftMarks X) (rightMarks X) D x Sᶜ) :
    ¬ TraceAt (leftMarks X) (rightMarks X) D x S := by
  intro h'
  obtain ⟨_, hz, hn, hp⟩ := hd.inter_nhds_nonempty
    (inter_mem ((guard_iff hb).mp h) ((guard_iff hb).mp h'))
  exact hn hz (hp hz)

theorem trace_local (hb : ConvexBase X) {x : X} {S : Set X}
    (h : TraceAt (leftMarks X) (rightMarks X) D x S) :
    Guard (leftMarks X) (rightMarks X) x
      {z | TraceAt (leftMarks X) (rightMarks X) D z S} := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp ((guard_iff hb).mp h)
  exact (guard_iff hb).mpr (mem_of_superset (ho.mem_nhds hx) fun _ hz =>
    (guard_iff hb).mpr (mem_of_superset (ho.mem_nhds hz) hV))

def TraceCode.extend (hb : ConvexBase X) (hd : Dense D)
    (c : TraceCode (leftMarks X) (rightMarks X) D) :
    Scale (leftMarks X) (rightMarks X) where
  layer q := {x | TraceAt (leftMarks X) (rightMarks X) D x (c.bits q)}
  above := c.upper
  below x := by
    obtain ⟨p, hp⟩ := c.lower x
    exact ⟨p, trace_exclusive hb hd hp⟩
  up := by
    intro p q hpq x hx
    exact trace_local hb ((c.decideGap x p q hpq).resolve_right
      (fun h => trace_exclusive hb hd h hx))
  down := by
    intro p q hpq x hx
    have H := (c.decideGap x p q hpq).resolve_left hx
    exact (trace_local hb H).mono (fun _ hz => trace_exclusive hb hd hz)

theorem TraceCode.extend_gap (hb : ConvexBase X) (hd : Dense D)
    (c : TraceCode (leftMarks X) (rightMarks X) D) {x y : X} (h : c.Gap x y) :
    (c.extend hb hd).Gap x y := by
  obtain ⟨p, q, hpq, hx, hy⟩ := h
  exact ⟨p, q, hpq, hx, trace_exclusive hb hd hy⟩

theorem scaleTest_iff_traceTest (ι : Type) (hb : ConvexBase X) (hd : Dense D) :
    ScaleTest ι (leftMarks X) (rightMarks X) ↔ TraceTest ι (leftMarks X) (rightMarks X) D := by
  constructor
  · intro h A
    obtain ⟨s, hs⟩ := h A
    refine ⟨fun i => (s i).restrictTo D, ?_⟩
    intro x hx y hy
    obtain ⟨i, hi⟩ := hs x hx y hy
    exact ⟨i, hi.imp (s i).restrict_gap (s i).restrict_gap⟩
  · intro h A
    obtain ⟨c, hc⟩ := h A
    refine ⟨fun i => (c i).extend hb hd, ?_⟩
    intro x hx y hy
    obtain ⟨i, hi⟩ := hc x hx y hy
    exact ⟨i, hi.imp ((c i).extend_gap hb hd) ((c i).extend_gap hb hd)⟩

/-- Q3 with comparison labels restricted to the given dense suborder. -/
theorem cleavesSeparable_iff_dense_test (hb : ConvexBase X) (hd : Dense D) :
    CleavesSeparable X ↔ TraceTest ℕ (leftMarks X) (rightMarks X) D :=
  (cleavesSeparable_iff_countably_many_scales hb).trans (scaleTest_iff_traceTest ℕ hb hd)

/-- Q5 with comparison labels restricted to the given dense suborder. -/
theorem cleavesReal_iff_dense_test (hb : ConvexBase X) (hd : Dense D) :
    CleavesReal X ↔ TraceTest Unit (leftMarks X) (rightMarks X) D :=
  (cleavesReal_iff_one_scale hb).trans (scaleTest_iff_traceTest Unit hb hd)

/-- Q4 in terms of two one-sided order tests on arbitrary suborders.
The left and right witnesses may be different members of the countable
family. No member of that family has to be open or closed. -/
def OneSidedTest (L R : Set X) : Prop :=
  ∀ B : Set X, ∃ C : ℕ → Set X, (∀ n, C n ⊆ B) ∧
    ∀ x ∉ B, ∀ y ∈ B,
      (∃ n, y ∈ C n ∧ (x ∈ L ∨ ∃ a < x, Ioo a x ⊆ (C n)ᶜ)) ∧
      (∃ m, y ∈ C m ∧ (x ∈ R ∨ ∃ b > x, Ioo x b ⊆ (C m)ᶜ))

theorem openDivisible_iff_one_sided (hb : ConvexBase X) :
    OpenDivisible X ↔ OneSidedTest (leftMarks X) (rightMarks X) := by
  constructor
  · intro h B
    obtain ⟨U, hU⟩ := (openDivisible_iff_bits hb).mp h Bᶜ
    refine ⟨fun n => B \ U n, fun _ => diff_subset, ?_⟩
    intro x hx y hy
    obtain ⟨n, hn, hny⟩ := hU x hx y (fun h => h hy)
    have h' : U n ⊆ (B \ U n)ᶜ := fun _ hz h => h.2 hz
    exact ⟨⟨n, ⟨hy, hny⟩, (hn.mono h').2.1⟩, ⟨n, ⟨hy, hny⟩, (hn.mono h').2.2⟩⟩
  · intro h A
    obtain ⟨C, hC, hc⟩ := h Aᶜ
    let V : ℕ × ℕ → Set X := fun k => interior (C k.1 ∩ C k.2)ᶜ
    refine ⟨range V, countable_range _, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact isOpen_interior
    · intro x hx y hy
      obtain ⟨⟨n, hn, hl⟩, ⟨m, hm, hr⟩⟩ := hc x (fun H => H hx) y hy
      refine ⟨V (n, m), ⟨(n, m), rfl⟩, ?_, fun h => interior_subset h ⟨hn, hm⟩⟩
      apply mem_interior_iff_mem_nhds.mpr
      apply (guard_iff hb).mp
      refine ⟨fun H => hC n H.1 hx, hl.imp_right ?_, hr.imp_right ?_⟩
      · rintro ⟨a, ha, hgap⟩
        exact ⟨a, ha, fun _ hz H => hgap hz H.1⟩
      · rintro ⟨b, hb', hgap⟩
        exact ⟨b, hb', fun _ hz H => hgap hz H.2⟩

end OrderedCleavage
