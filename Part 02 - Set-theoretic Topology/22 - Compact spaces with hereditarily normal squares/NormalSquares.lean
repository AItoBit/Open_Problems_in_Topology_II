import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Separation.Regular
import Mathlib.Data.Set.Card

/-!
# Chapter 22 — compact spaces with hereditarily normal squares

We prove the reduction from Question 2 to Question 1, in fact for every
finite-to-one continuous map to a metrizable space. The normality hypothesis
is retained throughout the reduction.
-/

open Set Filter Topology TopologicalSpace

namespace NormalSquares

universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Every open subset is a countable union of closed sets. -/
def PerfectSpaceProperty (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, IsClosed C → ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧ Cᶜ = ⋃ n, K n

/-- Katětov's product argument. The countable set need not contain a
sequence converging to the given point. -/
theorem katetov [T1Space Y] [CompletelyNormalSpace (X × Y)]
    {A : Set Y} (hc : A.Countable) {p : Y} (hp : p ∈ closure A) (hn : p ∉ A) :
    PerfectSpaceProperty X := by
  obtain ⟨a, ha⟩ := hc.exists_eq_range ((mem_closure_iff.mp hp univ isOpen_univ
    (mem_univ _)).mono inter_subset_right)
  intro C hC
  have sep : SeparatedNhds (C ×ˢ A) (Cᶜ ×ˢ {p}) := by
    apply separatedNhds_iff_disjoint.mpr
    apply completely_normal
    · rw [closure_prod_eq, hC.closure_eq]
      exact disjoint_left.mpr fun _ h h' => h'.1 h.1
    · rw [closure_prod_eq, isClosed_singleton.closure_eq]
      exact disjoint_left.mpr fun _ h h' => hn ((mem_singleton_iff.mp h'.2) ▸ h.2)
  obtain ⟨U, V, hu, hv, hU, hV, hd⟩ := sep
  let K := fun n => (fun x => (x, a n)) ⁻¹' Uᶜ
  refine ⟨K, fun n => hu.isClosed_compl.preimage (Continuous.prodMk_left _), ?_⟩
  ext x
  constructor
  · intro hx
    have hvx := hv.preimage (Continuous.prodMk_right x)
    obtain ⟨z, hz, hzA⟩ := mem_closure_iff.mp hp _ hvx (hV ⟨hx, rfl⟩)
    rw [ha] at hzA
    obtain ⟨n, rfl⟩ := hzA
    exact mem_iUnion.mpr ⟨n, fun h => disjoint_left.mp hd h hz⟩
  · intro hx h
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact hn (hU ⟨h, ha.symm ▸ mem_range_self n⟩)

/-- An infinite compact space has a countable subset with an exterior
adherent point. We use a cluster point, not sequential compactness. -/
theorem countable_nonclosed (Y : Type v) [TopologicalSpace Y] [Infinite Y] [CompactSpace Y] :
    ∃ (A : Set Y) (p : Y), A.Countable ∧ p ∈ closure A ∧ p ∉ A := by
  let a := Infinite.natEmbedding Y
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (map a atTop)
  refine ⟨range a \ {p}, p, (countable_range a).mono diff_subset, ?_, fun h => h.2 rfl⟩
  apply (clusterPt_iff_forall_mem_closure.mp hp)
  apply mem_map.mpr
  by_cases h : p ∈ range a
  · obtain ⟨k, rfl⟩ := h
    exact (eventually_gt_atTop k).mono (fun n hn =>
      ⟨mem_range_self n, fun he => hn.ne' (a.injective he)⟩)
  · exact Eventually.of_forall fun n => ⟨mem_range_self n, fun he => h ⟨n, he⟩⟩

theorem perfect_of_normal_square (X : Type u) [TopologicalSpace X] [T1Space X]
    [CompactSpace X] [CompletelyNormalSpace (X × X)] : PerfectSpaceProperty X := by
  cases finite_or_infinite X with
  | inl h =>
    intro C _
    exact ⟨fun _ => Cᶜ, fun _ => (Set.toFinite _).isClosed, (iUnion_const _).symm⟩
  | inr h =>
    obtain ⟨_, _, hc, hp, hn⟩ := countable_nonclosed X
    exact katetov hc hp hn

/-- A compact set has a separable closed subset meeting every fibre over its image. -/
theorem core [T2Space X] [MetrizableSpace Y] {f : X → Y} (hf : Continuous f)
    {K : Set X} (hk : IsCompact K) : ∃ C ⊆ K, IsClosed C ∧ IsSeparable C ∧ f '' K ⊆ f '' C := by
  let Z := f '' K
  haveI : CompactSpace Z := isCompact_iff_compactSpace.mp (hk.image hf)
  obtain ⟨D, hD, hd⟩ := exists_countable_dense Z
  choose g hg he using fun z : Z => (show ∃ x ∈ K, f x = z.val from z.property)
  let C := closure (g '' D)
  have hc : C ⊆ K := closure_minimal (image_subset_iff.mpr fun z _ => hg z) hk.isClosed
  have hclosed : IsClosed (f '' C) := ((hk.of_isClosed_subset isClosed_closure hc).image hf).isClosed
  have hr : D ⊆ Subtype.val ⁻¹' (f '' C) :=
    fun z hz => ⟨g z, subset_closure (mem_image_of_mem g hz), he z⟩
  refine ⟨C, hc, isClosed_closure, (hD.image g).isSeparable.closure, ?_⟩
  intro y hy
  exact closure_minimal hr (hclosed.preimage continuous_subtype_val) (hd ⟨y, hy⟩)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Removing one representative from every fibre lowers the finite bound. -/
theorem degree_drop {f : X → Y} {C K S : Set X} {n : ℕ} {y : Y} (h : (K ∩ f ⁻¹' {y}).encard ≤ ↑(n+1))
    (hC : C ⊆ K) (hr : f '' K ⊆ f '' C) (hs : S ⊆ Cᶜ) :
    ((K ∩ S) ∩ f ⁻¹' {y}).encard ≤ n := by
  by_cases hy : y ∈ f '' K
  · obtain ⟨x, hx, hxy⟩ := hr hy
    have hnot : x ∉ (K ∩ S) ∩ f ⁻¹' {y} := fun h => hs h.1.2 hx
    have hsub : insert x ((K ∩ S) ∩ f ⁻¹' {y}) ⊆ K ∩ f ⁻¹' {y} := by
      rintro z (rfl | hz)
      · exact ⟨hC hx, hxy⟩
      · exact ⟨hz.1.1, hz.2⟩
    have hm := (encard_mono hsub).trans h
    rw [encard_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one] at hm
    exact (WithTop.add_le_add_iff_right ENat.one_ne_top).mp hm
  · have he : (K ∩ S) ∩ f ⁻¹' {y} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hy ⟨x, hx.1.1, hx.2⟩
    simp [he]

/-- Induction takes place on compact subspaces, with the original ambient
normality argument used only to decompose complements of closed cores. -/
theorem finite_layers [T2Space X] [MetrizableSpace Y]
    (hp : PerfectSpaceProperty X) {f : X → Y} (hf : Continuous f)
    {K : Set X} (hk : IsCompact K) (n : ℕ) :
    ∃ D : Set X, IsSeparable D ∧
      ∀ x ∈ K, (K ∩ f ⁻¹' {f x}).encard ≤ n → x ∈ D := by
  induction n generalizing K with
  | zero =>
    refine ⟨∅, countable_empty.isSeparable, ?_⟩
    intro x hx hl
    rw [Nat.cast_zero] at hl
    exact (not_lt.mpr hl (encard_pos.mpr ⟨x, hx, rfl⟩)).elim
  | succ n ih =>
    obtain ⟨C, hc, hcl, hsep, him⟩ := core hf hk
    obtain ⟨S, hS, he⟩ := hp C hcl
    have hsm : ∀ i, S i ⊆ Cᶜ := fun i => he.symm ▸ subset_iUnion S i
    choose D hd hi using fun i => ih (hk.inter_right (hS i))
    refine ⟨C ∪ ⋃ i, D i, hsep.union (IsSeparable.iUnion hd), ?_⟩
    intro x hx hl
    by_cases hxc : x ∈ C
    · exact Or.inl hxc
    · obtain ⟨i, hi'⟩ := mem_iUnion.mp (show x ∈ ⋃ i, S i by rw [← he]; exact hxc)
      exact Or.inr (mem_iUnion.mpr ⟨i, hi i x ⟨hx, hi'⟩ (degree_drop hl hc him (hsm i))⟩)

theorem finite_fibres_separable [T2Space X] [MetrizableSpace Y]
    (hp : PerfectSpaceProperty X) {f : X → Y} (hf : Continuous f)
    {K : Set X} (hk : IsCompact K) (h : ∀ y, (K ∩ f ⁻¹' {y}).Finite) :
    IsSeparable K := by
  choose D hd hi using fun n => finite_layers hp hf hk n
  apply (IsSeparable.iUnion hd).mono
  intro x hx
  obtain ⟨n, hn⟩ := (h (f x)).exists_encard_eq_coe
  exact mem_iUnion.mpr ⟨n, hi n x hx hn.le⟩

/-- The chapter's degree condition with an arbitrary target universe. -/
def Premetric (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : MetrizableSpace Y) (f : X → Y),
    Continuous f ∧ ∀ y, (f ⁻¹' {y}).encard ≤ n

theorem finite_degree_normal_square [CompactSpace X] [T2Space X]
    [CompletelyNormalSpace (X × X)] {n : ℕ} (h : Premetric.{u,v} X n) :
    SeparableSpace X := by
  obtain ⟨Y, _, _, f, hf, hh⟩ := h
  apply isSeparable_univ_iff.mp
  apply finite_fibres_separable (perfect_of_normal_square X) hf isCompact_univ
  intro y
  rw [univ_inter]
  exact finite_of_encard_le_coe (hh y)

/-- Chapter 22, Question 2 implies Question 1 for the same compactum. -/
theorem q2_implies_q1 [CompactSpace X] [T2Space X] [CompletelyNormalSpace (X × X)]
    (h : Premetric.{u,v} X 2) : SeparableSpace X :=
  finite_degree_normal_square h

theorem metric_implies_premetric (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    Premetric.{u,u} X 2 := by
  refine ⟨X, inferInstance, inferInstance, id, continuous_id, ?_⟩
  intro y
  simp

/-- If Q1 fails, every continuous map to a metrizable space has an infinite fibre. -/
theorem infinite_fibre [CompactSpace X] [T2Space X] [CompletelyNormalSpace (X × X)]
    (h : ¬ SeparableSpace X) [MetrizableSpace Y] {f : X → Y} (hf : Continuous f) :
    ∃ y, (f ⁻¹' {y}).Infinite := by
  by_contra hn
  apply h
  apply isSeparable_univ_iff.mp
  apply finite_fibres_separable (perfect_of_normal_square X) hf isCompact_univ
  intro y
  rw [univ_inter]
  exact by_contra fun hy => hn ⟨y, hy⟩

theorem hereditarily_lindelof [CompactSpace X] [T1Space X]
    [CompletelyNormalSpace (X × X)] : HereditarilyLindelofSpace X := by
  constructor
  intro t _
  apply isLindelof_of_countable_subcover
  intro ι U hopen hcov
  obtain ⟨S, hS, he⟩ := perfect_of_normal_square X _
    (isOpen_iUnion hopen).isClosed_compl
  rw [compl_compl] at he
  have hl : IsLindelof (⋃ i, U i) := he.symm ▸ isLindelof_iUnion (fun i => (hS i).isCompact.isLindelof)
  obtain ⟨c, hc, hu⟩ := isLindelof_iff_countable_subcover.mp hl U hopen Subset.rfl
  exact ⟨c, hc, hcov.trans hu⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The chapter's Δf minus Δ. -/
def doublePairs (f : X → Y) : Set (X × X) :=
  {z | f z.1 = f z.2 ∧ z.1 ≠ z.2}

/-- A metrizability criterion for the off-diagonal relation in Question 3. -/
theorem metric_iff_lindelof_pairs [CompactSpace X] [T2Space X] [MetrizableSpace Y]
    {f : X → Y} (hf : Continuous f) : MetrizableSpace X ↔ IsLindelof (doublePairs f) := by
  constructor
  · intro hm
    exact HereditarilyLindelof_LindelofSets _
  intro hl
  let U := fun g : ContinuousMap X ℝ => {z : X × X | g z.1 ≠ g z.2}
  have hopen : ∀ g, IsOpen (U g) := fun g =>
    (isClosed_eq (g.continuous.comp continuous_fst) (g.continuous.comp continuous_snd)).isOpen_compl
  have hcov : doublePairs f ⊆ ⋃ g, U g := by
    rintro ⟨x, y⟩ ⟨_, hxy⟩
    obtain ⟨g, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr (show x ≠ y from hxy))
    apply mem_iUnion.mpr
    refine ⟨g, ?_⟩
    change g x ≠ g y
    rw [h0 (mem_singleton x), h1 (mem_singleton y)]
    exact zero_ne_one
  obtain ⟨D, hc, hd⟩ := hl.elim_countable_subcover U hopen hcov
  haveI : Countable D := hc.to_subtype
  let F : X → Y × (D → ℝ) := fun x => (f x, fun g => g.val x)
  have hF : Continuous F := hf.prodMk (continuous_pi fun g => g.val.continuous)
  have hi : Function.Injective F := by
    intro x y he
    by_contra hxy
    obtain ⟨g, hg, hne⟩ := mem_iUnion₂.mp (hd (show (x,y) ∈ doublePairs f from
      ⟨congrArg Prod.fst he, hxy⟩))
    exact hne (congrFun (congrArg Prod.snd he) ⟨g, hg⟩)
  exact (hF.isClosedEmbedding hi).isEmbedding.metrizableSpace

/-- For finite-to-one maps the set of values carrying at least two
preimages must be uncountable in the nonmetrizable case. -/
theorem uncountable_double_values [CompactSpace X] [T2Space X] [MetrizableSpace Y]
    {f : X → Y} (hf : Continuous f) (hn : ¬ MetrizableSpace X)
    (h : ∀ y, (f ⁻¹' {y}).Finite) :
    ¬ ({y | ∃ x z, f x = y ∧ f z = y ∧ x ≠ z} : Set Y).Countable := by
  intro hc
  apply hn
  apply (metric_iff_lindelof_pairs hf).mpr
  apply Set.Countable.isLindelof
  apply (hc.biUnion (t := fun y _ => (f ⁻¹' {y}) ×ˢ (f ⁻¹' {y}))
    (fun y _ => ((h y).prod (h y)).countable)).mono
  rintro ⟨x, z⟩ ⟨h1, h2⟩
  exact mem_iUnion₂.mpr ⟨f x, ⟨x, z, rfl, h1.symm, h2⟩, rfl, h1.symm⟩

end NormalSquares
