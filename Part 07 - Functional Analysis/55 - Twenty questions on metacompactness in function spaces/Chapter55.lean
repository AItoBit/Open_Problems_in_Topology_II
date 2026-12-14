import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Chapter 55, Problem 19. Finite sums of indicators of closed initial segments
form a dense metacompact subspace in the pointwise topology. -/
noncomputable section
namespace TopologyII.Chapter55
open Set Order Topology

def Metacompact (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ U : Set (Set Y), (∀ u ∈ U, IsOpen u) → (∀ y, ∃ u ∈ U, y ∈ u) →
    ∃ V : Set (Set Y), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧
      (∀ y, ∃ v ∈ V, y ∈ v) ∧ ∀ y, {v ∈ V | y ∈ v}.Finite

theorem compact_pieces {Y ι : Type*} [TopologicalSpace Y]
    (K W : ι → Set Y) (hk : ∀ i, IsCompact (K i)) (hw : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ K i ∩ W i) (hpf : ∀ y, {i | y ∈ W i}.Finite) :
    Metacompact Y := by
  classical
  intro U hopen hcover
  have aux (i : ι) := (hk i).elim_finite_subcover_image (c := id) hopen
    (by intro y _; obtain ⟨u, hu, hy⟩ := hcover y; exact mem_iUnion₂.mpr ⟨u, hu, hy⟩)
  choose T hsub hfin hT using aux
  let V := ⋃ i, (fun u => u ∩ W i) '' T i
  refine ⟨V, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := hi
    exact ⟨(hopen u (hsub i hu)).inter (hw i), u, hsub i hu, inter_subset_left⟩
  · intro y
    obtain ⟨i, hy, hw'⟩ := hcov y
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp (hT i hy)
    exact ⟨u ∩ W i, mem_iUnion.mpr ⟨i, u, hu, rfl⟩, hyu, hw'⟩
  · intro y
    refine ((hpf y).biUnion (t := fun i => (fun u => u ∩ W i) '' T i)
      (fun i _ => (hfin i).image _)).subset ?_
    rintro v ⟨hv, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := hi
    exact mem_iUnion₂.mpr ⟨i, hy.2, u, hu, rfl⟩

abbrev Cp (X : Type*) [TopologicalSpace X] := {f : X → ℝ // Continuous f}
variable {X : Type*} [LinearOrder X]

def series (s : Finset X) (a : X → ℝ) (x : X) : ℝ :=
  ∑ i ∈ s, if x ≤ i then a i else 0

theorem interpolate (f : X → ℝ) (s : Finset X) :
    ∃ a : X → ℝ, ∀ x ∈ s, series s a x = f x := by
  induction s using Finset.induction_on_min with
  | h0 => exact ⟨fun _ => 0, by simp⟩
  | step i s hi ih =>
    obtain ⟨a, ha⟩ := ih
    let b := Function.update a i (f i - series s a i)
    have hbi : series s b = series s a := by
      ext x
      exact Finset.sum_congr rfl fun j hj => by
        simp [b, Function.update_of_ne (hi j hj).ne']
    refine ⟨b, fun x hx => ?_⟩
    have his : i ∉ s := fun h => (hi i h).false
    have h : series (insert i s) b x = (if x ≤ i then b i else 0) + series s b x :=
      Finset.sum_insert his
    rw [h, hbi]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [b]
    · simp [not_le.mpr (hi x hx), ha x hx]

def jump [OrderTop X] [SuccOrder X] (f : X → ℝ) (i : X) : ℝ :=
  if i = ⊤ then f i else f i - f (succ i)

theorem jump_series [OrderTop X] [SuccOrder X] (s : Finset X) (a : X → ℝ) (i : X) :
    jump (series s a) i = if i ∈ s then a i else 0 := by
  unfold jump series
  split
  next h =>
    subst i
    simp
  next h =>
    rw [← Finset.sum_sub_distrib, ← Finset.sum_ite_eq' s i a]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he := succ_le_iff_of_not_isMax (b := j) (mt isMax_iff_eq_top.mp h)
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [he, hij, hij.le, hij.ne']
    · subst j; simp [h]
    · simp [he, hij.ne, hij.not_ge, hij.not_gt]

variable [TopologicalSpace X] [OrderTopology X] [OrderTop X] [SuccOrder X]

theorem series_continuous (s : Finset X) (a : X → ℝ) :
    Continuous (series s a) := by
  apply continuous_finset_sum
  intro i _
  have hop : IsOpen (Iic i) := by
    by_cases h : i = ⊤
    · simp [h]
    · rw [← Iio_succ_eq_Iic_of_not_isMax (mt isMax_iff_eq_top.mp h)]
      exact isOpen_Iio
  have hc : IsClopen (Iic i) := ⟨isClosed_Iic, hop⟩
  exact Continuous.piecewise (s := Iic i) (f := fun _ => a i) (g := fun _ => 0)
    (by simp [hc.frontier_eq]) continuous_const continuous_const

def steps (X : Type*) [LinearOrder X] [TopologicalSpace X] : Set (Cp X) :=
  {f | ∃ s a, f.val = series s a}

theorem dense_steps : Dense (steps X) := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨f, hf⟩
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hu
  have hV := hv.mem_nhds (show f.val ∈ V from hf)
  rw [nhds_pi] at hV
  obtain ⟨s, hs, t, ht, hsub⟩ := Filter.mem_pi.mp hV
  obtain ⟨a, ha⟩ := interpolate f.val hs.toFinset
  refine ⟨⟨series hs.toFinset a, series_continuous _ _⟩, hsub ?_, _, a, rfl⟩
  intro x hx
  change series hs.toFinset a x ∈ t x
  rw [ha x (hs.mem_toFinset.mpr hx)]
  exact mem_of_mem_nhds (ht x)

abbrev coeff (f : steps X) (i : X) := jump f.val.val i

def cube (s : Finset X) (m : ℕ) (a : X → Icc (-(m : ℝ)) m) : steps X :=
  ⟨⟨series s (fun i => (a i).val), series_continuous _ _⟩, s, _, rfl⟩

theorem cube_continuous (s : Finset X) (m : ℕ) : Continuous (cube s m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  apply continuous_finset_sum
  intro i _
  by_cases h : x ≤ i
  · simp only [if_pos h]
    exact continuous_subtype_val.comp (continuous_apply i)
  · simp only [if_neg h]
    exact continuous_const

omit [OrderTopology X] in
theorem coeff_continuous (i : X) : Continuous (fun f : steps X => coeff f i) := by
  have h (x : X) : Continuous (fun f : steps X => f.val.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_subtype_val)
  by_cases hi : i = ⊤
  · simpa only [coeff, jump, if_pos hi] using h i
  · simpa only [coeff, jump, if_neg hi] using (h i).sub (h (succ i))

omit [OrderTopology X] in
theorem support (f : steps X) :
    ∃ s : Finset X, (∀ i, i ∈ s ↔ coeff f i ≠ 0) ∧ series s (coeff f) = f.val.val := by
  obtain ⟨s,a,ha⟩ := f.property
  have hc (i : X) : coeff f i = if i ∈ s then a i else 0 := by
    unfold coeff
    rw [ha, jump_series]
  refine ⟨s.filter (fun i => coeff f i ≠ 0), ?_, ?_⟩
  · intro i
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hi => ⟨by by_contra hn; exact hi ((hc i).trans (if_neg hn)), hi⟩⟩
  · ext x
    unfold series
    rw [Finset.sum_filter, ha]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hc i, if_pos hi]
    by_cases hz : a i = 0 <;> simp [hz]

omit [OrderTopology X] in
theorem bounded (f : steps X) : ∃ m : ℕ, ∀ i, |coeff f i| ≤ (m : ℝ) := by
  obtain ⟨s, hs, _⟩ := support f
  obtain ⟨b,hb⟩ := (s.finite_toSet.image (fun i => |coeff f i|)).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt b
  refine ⟨m, fun i => ?_⟩
  by_cases hz : coeff f i = 0
  · simp [hz]
  · exact (hb (mem_image_of_mem _ ((hs i).mpr hz))).trans hm.le

def guardSet (p : Finset X × ℕ) : Set (steps X) :=
  (⋂ i ∈ p.1, {f | coeff f i ≠ 0}) ∩
  (⋃ i, {f | (p.2 : ℝ) - 1 < |coeff f i|})

omit [OrderTopology X] in
theorem guard_open (p : Finset X × ℕ) : IsOpen (guardSet p) := by
  apply IsOpen.inter
  · exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (coeff_continuous i) continuous_const
  · exact isOpen_iUnion fun i => isOpen_lt continuous_const (coeff_continuous i).abs

omit [OrderTopology X] in
theorem guard_finite (f : steps X) : {p | f ∈ guardSet p}.Finite := by
  obtain ⟨s, hs, _⟩ := support f
  obtain ⟨m, hm⟩ := bounded f
  apply (s.powerset.finite_toSet.prod (Finset.range (m+1)).finite_toSet).subset
  rintro ⟨t,n⟩ ⟨ht,hn⟩
  constructor
  · exact Finset.mem_powerset.mpr fun i hi => (hs i).mpr (mem_iInter₂.mp ht i hi)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    change (n : ℝ) - 1 < |coeff f i| at hi
    apply Finset.mem_range.mpr
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_one]
    linarith [hm i]

theorem steps_metacompact : Metacompact (steps X) := by
  classical
  refine compact_pieces (fun p => range (cube p.1 p.2)) guardSet
    (fun p => isCompact_range (cube_continuous _ _)) guard_open ?_ guard_finite
  intro f
  obtain ⟨s,hs,hr⟩ := support f
  let m := Nat.find (bounded f)
  have hm : ∀ i, |coeff f i| ≤ (m : ℝ) := Nat.find_spec (bounded f)
  let a : X → Icc (-(m : ℝ)) m := fun i => ⟨coeff f i, abs_le.mp (hm i)⟩
  refine ⟨(s,m), ⟨a, Subtype.ext (Subtype.ext hr)⟩, ?_, ?_⟩
  · exact mem_iInter₂.mpr fun i hi => (hs i).mp hi
  · apply mem_iUnion.mpr
    change ∃ i, (m : ℝ) - 1 < |coeff f i|
    by_cases h : m = 0
    · exact ⟨⊤, by rw [h, Nat.cast_zero]; linarith [abs_nonneg (coeff f ⊤)]⟩
    · by_contra! hle
      apply Nat.find_min (bounded f) (m := m-1) (show m-1 < m by omega)
      intro i
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      exact hle i

theorem problem19_general : ∃ D : Set (Cp X), Dense D ∧ Metacompact D :=
  ⟨steps X, dense_steps, steps_metacompact⟩

open scoped Ordinal
theorem problem19 : ∃ D : Set (Cp (Iic ω₁)), Dense D ∧ Metacompact D :=
  problem19_general

#print axioms problem19_general
#print axioms problem19
end TopologyII.Chapter55
