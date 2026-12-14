import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Sequences

/-!
# Some problems on generalized metrizable spaces (Shou Lin, Chapter 68)

Question 3 is proved as a special case of a test for any covering family
of compact subspaces. Sequence-covering means compact lifting of the set
formed by all sequence terms and their limit, as on page 731.
-/

open Filter Topology Set

namespace TopologyII.SequenceCover

universe u v
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def BiQuotient (f : X → Y) : Prop :=
  ∀ y : Y, ∀ U : Set (Set X), (∀ V ∈ U, IsOpen V) → f ⁻¹' {y} ⊆ ⋃₀ U →
    ∃ F ⊆ U, F.Finite ∧ f '' (⋃₀ F) ∈ 𝓝 y

def Lifts (f : X → Y) (A : Set (Set Y)) : Prop :=
  ∀ S ∈ A, ∃ K : Set X, IsCompact K ∧ f '' K = S

def LocalFiniteUnion (A : Set (Set Y)) : Prop :=
  ∀ y : Y, ∃ F ⊆ A, F.Finite ∧ ⋃₀ F ∈ 𝓝 y

omit [TopologicalSpace Y] in
theorem finite_lift {f : X → Y} {A : Set (Set Y)} (h : Lifts f A)
    {F : Set (Set Y)} (fin : F.Finite) (sub : F ⊆ A) :
    ∃ K : Set X, IsCompact K ∧ f '' K = ⋃₀ F := by
  induction F,fin using Set.Finite.induction_on with
  | empty => exact ⟨∅,isCompact_empty,by simp⟩
  | @insert S F _ _ ih =>
    obtain ⟨K,hK,ek⟩ := h S (sub (mem_insert _ _))
    obtain ⟨L,hL,el⟩ := ih ((subset_insert _ _).trans sub)
    exact ⟨K ∪ L,hK.union hL,by rw [image_union,ek,el,sUnion_insert]⟩

/-- A compact lift of a neighborhood suffices at the given point. -/
theorem local_biquotient [T2Space Y] {f : X → Y} (hf : Continuous f) {y : Y}
    {K : Set X} (hK : IsCompact K) (near : f '' K ∈ 𝓝 y)
    (U : Set (Set X)) (op : ∀ V ∈ U, IsOpen V) (cov : f ⁻¹' {y} ⊆ ⋃₀ U) :
    ∃ F ⊆ U, F.Finite ∧ f '' (⋃₀ F) ∈ 𝓝 y := by
  have cmp := hK.inter_right ((isClosed_singleton (X := Y) (x := y)).preimage hf)
  have c : K ∩ f ⁻¹' {y} ⊆ ⋃ V ∈ U, V := by
    rw [← sUnion_eq_biUnion]
    exact inter_subset_right.trans cov
  obtain ⟨F,sub,fin,full⟩ := cmp.elim_finite_subcover_image (c := id) op c
  change K ∩ f ⁻¹' {y} ⊆ ⋃ V ∈ F, V at full
  rw [← sUnion_eq_biUnion] at full
  have closed := ((hK.diff (isOpen_sUnion (fun V hv => op V (sub hv)))).image hf).isClosed
  have away : y ∉ f '' (K \ ⋃₀ F) := by
    rintro ⟨x,⟨hx,miss⟩,eq⟩
    exact miss (full ⟨hx,eq⟩)
  refine ⟨F,sub,fin,mem_of_superset (inter_mem near (closed.isOpen_compl.mem_nhds away)) ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,out⟩
  exact ⟨x,by by_contra hn; exact out ⟨x,⟨hx,hn⟩,rfl⟩,rfl⟩

theorem LocalFiniteUnion.biquotient [T2Space Y] {A : Set (Set Y)} (h : LocalFiniteUnion A)
    {f : X → Y} (hf : Continuous f) (lift : Lifts f A) : BiQuotient f := by
  intro y
  obtain ⟨F,sub,fin,near⟩ := h y
  obtain ⟨K,hK,eq⟩ := finite_lift lift fin sub
  exact local_biquotient hf hK (eq.symm ▸ near)

/-- The topological sum has one summand for each member of A. -/
abbrev Probe (A : Set (Set Y)) := Σ S : A, S.val

def project (A : Set (Set Y)) (x : Probe A) : Y := x.2.val

def part {A : Set (Set Y)} (S : A) : Set (Probe A) :=
  range (Sigma.mk (β := fun S : A => S.val) S)

theorem project_continuous (A : Set (Set Y)) : Continuous (project A) :=
  continuous_sigma_iff.mpr (fun _ => continuous_subtype_val)

omit [TopologicalSpace Y] in
theorem project_onto {A : Set (Set Y)} (cov : ∀ y : Y, ∃ S ∈ A, y ∈ S) :
    Function.Surjective (project A) := by
  intro y
  obtain ⟨S,hs,hy⟩ := cov y
  exact ⟨⟨⟨S,hs⟩,⟨y,hy⟩⟩,rfl⟩

omit [TopologicalSpace Y] in
theorem project_part {A : Set (Set Y)} (S : A) : project A '' part S = S.val := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact x.property
  · intro hy
    exact ⟨⟨S,⟨y,hy⟩⟩,mem_range_self _,rfl⟩

theorem project_lifts {A : Set (Set Y)} (cmp : ∀ S ∈ A, IsCompact S) :
    Lifts (project A) A := by
  intro S hs
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (cmp S hs)
  exact ⟨part ⟨S,hs⟩,isCompact_range continuous_sigmaMk,project_part _⟩

theorem project_necessary {A : Set (Set Y)} (bq : BiQuotient (project A)) :
    LocalFiniteUnion A := by
  intro y
  have op : ∀ V ∈ range (part (A := A)), IsOpen V := by
    rintro _ ⟨S,rfl⟩
    exact Topology.IsOpenEmbedding.sigmaMk.isOpen_range
  have cov : project A ⁻¹' {y} ⊆ ⋃₀ range (part (A := A)) := by
    rintro ⟨S,x⟩ _
    exact mem_sUnion.mpr ⟨part S,mem_range_self S,mem_range_self x⟩
  obtain ⟨F,sub,fin,near⟩ := bq y _ op cov
  rw [image_sUnion] at near
  refine ⟨image (project A) '' F,?_,fin.image _,near⟩
  rintro _ ⟨V,hV,rfl⟩
  obtain ⟨S,rfl⟩ := sub hV
  rw [project_part]
  exact S.property

/-- A single topological sum tests all maps. The forward proof uses only
domains in Y's universe, while the converse above permits any universe. -/
theorem family_test [T2Space Y] {A : Set (Set Y)}
    (cmp : ∀ S ∈ A, IsCompact S) (cov : ∀ y : Y, ∃ S ∈ A, y ∈ S) :
    (∀ (T : Type u) [TopologicalSpace T] [T2Space T], ∀ f : T → Y, Continuous f →
      Function.Surjective f → Lifts f A → BiQuotient f) ↔ LocalFiniteUnion A := by
  constructor
  · intro h
    exact project_necessary (h (Probe A) (project A) (project_continuous _)
      (project_onto cov) (project_lifts cmp))
  · intro T _ _ _ f hf _ lift
    exact T.biquotient hf lift

def Sequences (Y : Type u) [TopologicalSpace Y] : Set (Set Y) :=
  {S | ∃ (a : ℕ → Y) (y : Y), Tendsto a atTop (𝓝 y) ∧ S = insert y (range a)}

theorem sequence_compact : ∀ S ∈ Sequences Y, IsCompact S := by
  rintro _ ⟨a,y,h,rfl⟩
  exact h.isCompact_insert_range

theorem sequence_cover : ∀ y : Y, ∃ S ∈ Sequences Y, y ∈ S :=
  fun y => ⟨_,⟨fun _ => y,y,tendsto_const_nhds,rfl⟩,mem_insert _ _⟩

/-- Chapter 68, Question 3. -/
theorem sequence_characterization [T2Space Y] :
    (∀ (T : Type u) [TopologicalSpace T] [T2Space T], ∀ f : T → Y, Continuous f →
      Function.Surjective f → Lifts f (Sequences Y) → BiQuotient f) ↔
      LocalFiniteUnion (Sequences Y) :=
  family_test sequence_compact sequence_cover

/-- Comparison with the compact-covering criterion cited on page 732. -/
theorem compact_characterization [T2Space Y] :
    (∀ (T : Type u) [TopologicalSpace T] [T2Space T], ∀ f : T → Y, Continuous f →
      Function.Surjective f → Lifts f {S | IsCompact S} → BiQuotient f) ↔
      ∀ y : Y, ∃ K : Set Y, IsCompact K ∧ K ∈ 𝓝 y := by
  rw [family_test (A := {S : Set Y | IsCompact S}) (fun _ h => h) (fun y => ⟨{y},isCompact_singleton,mem_singleton y⟩)]
  constructor
  · intro h y
    obtain ⟨F,sub,fin,near⟩ := h y
    exact ⟨_,fin.isCompact_sUnion (fun _ h => sub h),near⟩
  · intro h y
    obtain ⟨K,hK,near⟩ := h y
    exact ⟨{K},singleton_subset_iff.mpr hK,finite_singleton _,by simpa⟩

/-- A connected paracompact locally compact space is σ-compact. At each
stage add the chosen compact neighborhoods of all refinement members
meeting the previous compact stage. -/
theorem compact_stages [ConnectedSpace X] [ParacompactSpace X]
    [WeaklyLocallyCompactSpace X] : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
      ∀ x, ∃ n, x ∈ K n := by
  choose C comp near using fun x : X => exists_compact_mem_nhds x
  obtain ⟨V,op,cov,lf,sub⟩ := precise_refinement (fun x => interior (C x))
    (fun _ => isOpen_interior) (iUnion_eq_univ_iff.mpr fun x =>
      ⟨x,mem_interior_iff_mem_nhds.mpr (near x)⟩)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let step := fun S : Set X => ⋃ i ∈ {i | (V i ∩ S).Nonempty}, C i
  let K : ℕ → Set X := Nat.rec {x₀} fun _ S => step S
  have cmp : ∀ n, IsCompact (K n) := by
    intro n
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih =>
      exact (lf.finite_nonempty_inter_compact ih).isCompact_biUnion (fun i _ => comp i)
  let S := ⋃ n, K n
  have full : ∀ i, (V i ∩ S).Nonempty → V i ⊆ S := by
    rintro i ⟨x,hx,h⟩ y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n+1,mem_iUnion₂.mpr
      ⟨i,⟨x,hx,hn⟩,interior_subset (sub i hy)⟩⟩
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp cov x
      exact ⟨V i,fun y hy hs => hx (full i ⟨y,hy,hs⟩ hi),op i,hi⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp cov x
      exact ⟨V i,full i ⟨x,hi,hx⟩,op i,hi⟩
  have all : S = univ := cl.eq_univ ⟨x₀,mem_iUnion.mpr ⟨0,mem_singleton x₀⟩⟩
  exact ⟨K,cmp,iUnion_eq_univ_iff.mp all⟩

/-- Diagonal escape from the images of countably many compact sets. -/
theorem no_surjection [ConnectedSpace X] [ParacompactSpace X]
    [WeaklyLocallyCompactSpace X] {f : X → ℕ → ℝ} (hf : Continuous f) :
    ¬ Function.Surjective f := by
  obtain ⟨K,cmp,cov⟩ := compact_stages (X := X)
  have bd : ∀ n, ∃ b : ℝ, ∀ x ∈ K n, f x n ≤ b := by
    intro n
    obtain ⟨b,hb⟩ := ((cmp n).image ((continuous_apply n).comp hf)).bddAbove
    exact ⟨b,fun x hx => hb (mem_image_of_mem _ hx)⟩
  choose b bound using bd
  intro onto
  obtain ⟨x,eq⟩ := onto (fun n => b n + 1)
  obtain ⟨n,hx⟩ := cov x
  have hn := bound n x hx
  rw [eq] at hn
  exact (lt_add_one (b n)).not_ge hn

/-- Chapter 68, Question 5. Countable real product is a connected Hausdorff
k-space but not such a quotient, in any universe of source spaces. -/
theorem question5 :
    T2Space (ℕ → ℝ) ∧ ConnectedSpace (ℕ → ℝ) ∧ CompactlyCoherentSpace (ℕ → ℝ) ∧
      ∀ (T : Type v) [TopologicalSpace T] [ConnectedSpace T] [ParacompactSpace T]
        [WeaklyLocallyCompactSpace T], ∀ f : T → ℕ → ℝ, ¬ Topology.IsQuotientMap f :=
  ⟨inferInstance,inferInstance,inferInstance,fun _ _ _ _ _ _ q =>
    no_surjection q.continuous q.surjective⟩

#print axioms finite_lift
#print axioms local_biquotient
#print axioms LocalFiniteUnion.biquotient
#print axioms project_continuous
#print axioms project_onto
#print axioms project_part
#print axioms project_lifts
#print axioms project_necessary
#print axioms family_test
#print axioms sequence_compact
#print axioms sequence_cover
#print axioms sequence_characterization
#print axioms compact_characterization
#print axioms compact_stages
#print axioms no_surjection
#print axioms question5

end TopologyII.SequenceCover
