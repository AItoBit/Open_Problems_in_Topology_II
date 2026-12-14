import Mathlib.Topology.Sequences
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Separation.Regular
import Mathlib.SetTheory.Cardinal.Continuum

/-! Chapter 21. Homogeneous compacta. -/
namespace HomogeneousCompacta
open Topology Set TopologicalSpace Cardinal Filter

def Homogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ e : X ≃ₜ X, e x = y

variable {X : Type*} [TopologicalSpace X]

/-- Countable pseudocharacter at a point, expressed without a separation axiom. -/
def GDeltaPoint (x : X) : Prop :=
  ∃ V : ℕ → Set X, (∀ n, V n ∈ 𝓝 x) ∧ ∀ y, (∀ n, y ∈ V n) → y = x

theorem single_point [CompactSpace X] [T2Space X] {x : X} (hx : GDeltaPoint x) :
    (𝓝 x).IsCountablyGenerated := by
  obtain ⟨V, hV, huniq⟩ := hx
  choose F hF hcl hsub using fun n => exists_mem_nhds_isClosed_subset (hV n)
  suffices (𝓝 x).HasBasis (fun _ : Finset ℕ => True) (fun u => ⋂ i ∈ u, F i) from
    this.isCountablyGenerated
  rw [hasBasis_iff]
  intro s
  constructor
  · intro hs
    obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp hs
    have hdis : tᶜ ∩ (⋂ n, F n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have hyx := huniq y (fun n => hsub n (mem_iInter.mp hy.2 n))
      exact hy.1 (hyx.symm ▸ hxt)
    obtain ⟨u, hu⟩ := ht.isClosed_compl.isCompact.elim_finite_subfamily_closed F hcl hdis
    refine ⟨u, trivial, fun y hy => hts ?_⟩
    by_contra hyt
    exact (show y ∈ tᶜ ∩ (⋂ i ∈ u, F i) from ⟨hyt, hy⟩) |> fun h => (hu ▸ h : y ∈ (∅ : Set X))
  · rintro ⟨u, -, hu⟩
    exact mem_of_superset ((biInter_mem u.finite_toSet).mpr (fun i _ => hF i)) hu

/-- Problem 3 reduces, in the nonempty case, to finding one Gδ point. -/
theorem first_countable_iff [CompactSpace X] [T2Space X] [Nonempty X]
    (h : Homogeneous X) : FirstCountableTopology X ↔ ∃ x : X, GDeltaPoint x := by
  constructor
  · intro hfc
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨V, hV⟩ := isCountablyGenerated_iff_exists_antitone_basis.mp
      (inferInstance : (𝓝 x).IsCountablyGenerated)
    refine ⟨x, V, fun n => hV.mem n, fun y hy => ?_⟩
    by_contra hyx
    obtain ⟨n, hn⟩ := hV.mem_iff.mp (isOpen_compl_singleton.mem_nhds (Ne.symm hyx))
    exact hn (hy n) rfl
  · rintro ⟨x, hx⟩
    haveI := single_point hx
    refine ⟨fun y => ?_⟩
    obtain ⟨e, he⟩ := h y x
    rw [e.nhds_eq_comap y, he]
    infer_instance

/-- Problem 1 with one Gδ point. The limit can be prescribed. -/
theorem convergence [CompactSpace X] [T2Space X] [Infinite X]
    (h : Homogeneous X) (hx : ∃ x : X, GDeltaPoint x) (y : X) :
    ∃ u : ℕ → X, Function.Injective u ∧ Tendsto u atTop (𝓝 y) := by
  haveI := (first_countable_iff h).mpr hx
  let i := Infinite.natEmbedding X
  obtain ⟨a, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq i
  obtain ⟨e, he⟩ := h a y
  refine ⟨e ∘ i ∘ φ, e.injective.comp (i.injective.comp hφ.injective), ?_⟩
  rw [← he]
  exact (e.continuous.tendsto a).comp ht

/-- A compact space with at most one true bit at each point. -/
def spikes (I : Type) : Set (I → Bool) :=
  {f | ∀ i j, f i = true → f j = true → i = j}

theorem spikes_closed (I : Type) : IsClosed (spikes I) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  change ¬∀ i j, f i = true → f j = true → i = j at hf
  push_neg at hf
  obtain ⟨i, j, hi, hj, hij⟩ := hf
  let O (k : I) := {g : I → Bool | g k = true}
  have ho (k : I) : IsOpen (O k) :=
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (A := fun _ : I => Bool) k)
  exact ⟨O i ∩ O j, fun g hg hgood => hij (hgood i j hg.1 hg.2),
    (ho i).inter (ho j), hi, hj⟩

def CellularFamily (I : Type) (X : Type) [TopologicalSpace X] : Prop :=
  ∃ U : I → Set X, (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧
    ∀ i j, i ≠ j → Disjoint (U i) (U j)

theorem spikes_cellular (I : Type) : CellularFamily I (spikes I) := by
  classical
  refine ⟨fun i => {g | g.val i = true}, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : I => Bool) i).comp continuous_subtype_val)
  · let f (k : I) := decide (k = i)
    have hf : f ∈ spikes I := by
      intro j k hj hk
      simp only [f, decide_eq_true_eq] at hj hk
      exact hj.trans hk.symm
    exact ⟨⟨f, hf⟩, show f i = true by simp [f]⟩
  · intro i j hij
    exact disjoint_left.mpr fun g hi hj => hij (g.property i j hi hj)

def HasHomogeneousSource (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧ Homogeneous Y ∧
    ∃ f : Y → X, Continuous f ∧ Function.Surjective f

def Problem4 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X], HasHomogeneousSource X

def Problem2 : Prop :=
  ∃ (I : Type) (_ : 𝔠 < #I) (Y : Type) (_ : TopologicalSpace Y),
    T2Space Y ∧ CompactSpace Y ∧ Homogeneous Y ∧ CellularFamily I Y

theorem unbounded_cellularity (h : Problem4) (I : Type) :
    ∃ (Y : Type) (_ : TopologicalSpace Y),
      T2Space Y ∧ CompactSpace Y ∧ Homogeneous Y ∧ CellularFamily I Y := by
  haveI : CompactSpace (spikes I) := isCompact_iff_compactSpace.mp (spikes_closed I).isCompact
  obtain ⟨Y, t, hT, hc, hh, f, hf, hs⟩ := h (spikes I)
  obtain ⟨U, hU, hd⟩ := spikes_cellular I
  exact ⟨Y, t, hT, hc, hh, fun i => f ⁻¹' U i, fun i =>
    ⟨(hU i).1.preimage hf, (hU i).2.preimage hs⟩, fun i j hij => (hd i j hij).preimage f⟩

theorem problem4_implies_problem2 (h : Problem4) : Problem2 := by
  refine ⟨Set (Set ℕ), ?_, unbounded_cellularity h _⟩
  rw [mk_set, mk_set, mk_nat, two_power_aleph0]
  exact cantor _

#print axioms first_countable_iff
#print axioms convergence
#print axioms unbounded_cellularity
#print axioms problem4_implies_problem2
/-- Every Cantor cube is homogeneous by independent coordinate switches. -/
theorem cube_homogeneous (I : Type) : Homogeneous (I → Bool) := by
  intro x y
  let T (f : I → Bool) (i : I) := if x i = y i then f i else !(f i)
  have hc : Continuous T := by
    refine continuous_pi fun i => ?_
    by_cases h : x i = y i
    · simpa only [T, if_pos h] using continuous_apply (A := fun _ : I => Bool) i
    · simpa only [T, if_neg h, Function.comp_def] using
        (continuous_of_discreteTopology (f := Bool.not)).comp
          (continuous_apply (A := fun _ : I => Bool) i)
  have ht : Function.Involutive T := by
    intro f
    ext i
    by_cases h : x i = y i <;> simp [T, h]
  refine ⟨⟨⟨T, T, ht, ht⟩, hc, hc⟩, ?_⟩
  change T x = y
  ext i
  simp only [T]
  cases x i <;> cases y i <;> decide

theorem dyadic_source {Z : Type} [TopologicalSpace Z] {I : Type} (f : (I → Bool) → Z)
    (hc : Continuous f) (hs : Function.Surjective f) : HasHomogeneousSource Z :=
  ⟨I → Bool, inferInstance, inferInstance, inferInstance, cube_homogeneous I, f, hc, hs⟩

/-- Finite-support points are dense in an arbitrary Cantor cube. -/
theorem dense_finite (I : Type) :
    DenseRange (fun u : {u : I → Bool // {i | u i = true}.Finite} => u.val) := by
  classical
  intro f
  apply mem_closure_iff.mpr
  intro U hU hf
  have hn := hU.mem_nhds hf
  rw [nhds_pi] at hn
  obtain ⟨s, hs, W, hW, hsub⟩ := Filter.mem_pi.mp hn
  let v (i : I) := if i ∈ s then f i else false
  have hv : {i | v i = true}.Finite := by
    refine hs.subset fun i hi => ?_
    by_contra hn
    simp [v, hn] at hi
  refine ⟨v, hsub ?_, ⟨⟨v, hv⟩, rfl⟩⟩
  intro i hi
  simpa only [v, if_pos hi] using mem_of_mem_nhds (hW i)

/-- Problem 1 for every infinite dyadic Hausdorff space, without homogeneity.
Choose infinitely many distinct images of finite-support points. Their lifts live
in a countable subcube, where sequential compactness applies. -/
theorem dyadic_convergence [Infinite X] [T2Space X] {I : Type} (f : (I → Bool) → X)
    (hc : Continuous f) (hs : Function.Surjective f) :
    ∃ (x : X) (u : ℕ → X), Function.Injective u ∧ Tendsto u atTop (𝓝 x) := by
  classical
  let D := {u : I → Bool // {i | u i = true}.Finite}
  let p : D → X := fun u => f u.val
  have hD : DenseRange p := hs.denseRange.comp (dense_finite I) hc
  have hi : (range p).Infinite := by
    intro hfin
    have hu := denseRange_iff_closure_range.mp hD
    rw [hfin.isClosed.closure_eq] at hu
    exact Set.infinite_univ (hu ▸ hfin)
  let a := Set.Infinite.natEmbedding (range p) hi
  choose v hv using fun n => (a n).property
  let S := ⋃ n : ℕ, {i | (v n).val i = true}
  haveI : Countable S := (Set.countable_iUnion fun n => (v n).property.countable).to_subtype
  let g (u : S → Bool) (i : I) := if h : i ∈ S then u ⟨i, h⟩ else false
  have hg : Continuous g := by
    refine continuous_pi fun i => ?_
    by_cases h : i ∈ S
    · simpa only [g, dif_pos h] using
        continuous_apply (A := fun _ : S => Bool) (⟨i, h⟩ : S)
    · simp only [g, dif_neg h]
      exact continuous_const
  let w (n : ℕ) (i : S) := (v n).val i.val
  have hgw (n : ℕ) : g (w n) = (v n).val := by
    ext i
    by_cases h : i ∈ S
    · simp [g, w, h]
    · have hnot : (v n).val i ≠ true := fun he => h (mem_iUnion.mpr ⟨n, he⟩)
      simp [g, h, Bool.eq_false_iff.mpr hnot]
  have hinj : Function.Injective ((f ∘ g) ∘ w) := by
    intro n m he
    change f (g (w n)) = f (g (w m)) at he
    rw [hgw, hgw] at he
    exact a.injective (Subtype.ext ((hv n).symm.trans (he.trans (hv m))))
  obtain ⟨z, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq w
  exact ⟨f (g z), ((f ∘ g) ∘ w) ∘ φ, hinj.comp hφ.injective,
    ((hc.comp hg).tendsto z).comp ht⟩

#print axioms dyadic_source
#print axioms dyadic_convergence
end HomogeneousCompacta
