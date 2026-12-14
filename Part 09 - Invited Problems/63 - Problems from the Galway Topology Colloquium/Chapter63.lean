import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.CompletelyRegular

/-! Chapter 63. A criterion for continuous function universals with a
specified dense indexing set. In particular this answers Question 1.3. -/
namespace Galway
open Set Topology TopologicalSpace Filter

variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Universal (F : X × Y → ℝ) : Prop :=
  Continuous F ∧ ∀ f : X → ℝ, Continuous f → ∃ y : Y, ∀ x, F (x,y) = f x

def IndexedUniversal (X I : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), T35Space Y ∧
    (∃ d : I → Y, DenseRange d) ∧ ∃ F : X × Y → ℝ, Universal F

def SeparableUniversal (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), T35Space Y ∧ SeparableSpace Y ∧
    ∃ F : X × Y → ℝ, Universal F

/-- Neighborhood control with a single ultrafilter for all points of X. -/
def Approaches (h : I → X → ℝ) (u : Ultrafilter I) (f : X → ℝ) : Prop :=
  ∀ (x : X) (V : Set ℝ), V ∈ 𝓝 (f x) →
    ∃ U ∈ 𝓝 x, {i | MapsTo (h i) U V} ∈ u

def Criterion (X I : Type) [TopologicalSpace X] : Prop :=
  ∃ h : I → X → ℝ, (∀ i, Continuous (h i)) ∧
    ∀ f : X → ℝ, Continuous f → ∃ u : Ultrafilter I, Approaches h u f

theorem pointwise {h : I → X → ℝ} {u : Ultrafilter I} {f : X → ℝ}
    (hu : Approaches h u f) (x : X) :
    Tendsto (fun i => h i x) (u : Filter I) (𝓝 (f x)) := by
  apply tendsto_def.mpr
  intro V hv
  obtain ⟨U,hu,hA⟩ := hu x V hv
  exact mem_of_superset hA (fun i hi => hi (mem_of_mem_nhds hu))

theorem necessity (H : IndexedUniversal X I) : Criterion X I := by
  obtain ⟨Y,t,_,⟨d,hd⟩,F,hc,hF⟩ := H
  let h (i : I) (x : X) := F (x,d i)
  refine ⟨h,fun i => hc.comp (continuous_id.prodMk continuous_const), ?_⟩
  intro f hf
  obtain ⟨y,hy⟩ := hF f hf
  have hn : (comap d (𝓝 y)).NeBot := by
    refine comap_neBot fun V hv => ?_
    obtain ⟨W,hw,ho,hy⟩ := mem_nhds_iff.mp hv
    obtain ⟨_,hw',⟨i,rfl⟩⟩ := mem_closure_iff.mp (hd y) W ho hy
    exact ⟨i, hw hw'⟩
  obtain ⟨u,hu⟩ := exists_ultrafilter_iff.mpr hn
  refine ⟨u,fun x V hv => ?_⟩
  rw [← hy x] at hv
  obtain ⟨U,hU,W,hW,hsub⟩ := mem_nhds_prod_iff.mp (hc.continuousAt.preimage_mem_nhds hv)
  refine ⟨U,hU,hu (mem_comap.mpr ⟨W,hW,?_⟩)⟩
  intro i hi z hz
  exact hsub (show (z,d i) ∈ U ×ˢ W from ⟨hz,hi⟩)

/-- The parameter subspace of the Stone space of I. -/
def Good (h : I → X → ℝ) : Set (Ultrafilter I) :=
  {u | ∃ f : X → ℝ, Continuous f ∧ Approaches h u f}

theorem principals_dense (h : I → X → ℝ) (hc : ∀ i, Continuous (h i)) :
    ∃ d : I → Good h, DenseRange d := by
  have hp (i : I) : (pure i : Ultrafilter I) ∈ Good h := by
    refine ⟨h i,hc i, fun x V hv => ?_⟩
    exact ⟨h i ⁻¹' V,(hc i).continuousAt.preimage_mem_nhds hv,
      Ultrafilter.mem_pure.mpr (fun _ hx => hx)⟩
  let d (i : I) : Good h := ⟨pure i,hp i⟩
  refine ⟨d, ?_⟩
  change Dense (range d)
  rw [Subtype.dense_iff, ← range_comp]
  exact fun u _ => denseRange_pure u

theorem realize (h : I → X → ℝ)
    (ht : ∀ f : X → ℝ, Continuous f → ∃ u : Ultrafilter I, Approaches h u f) :
    ∃ F : X × Good h → ℝ, Universal F := by
  choose L hL hA using fun u : Good h =>
    (show ∃ f : X → ℝ, Continuous f ∧ Approaches h u.val f from u.property)
  let F (p : X × Good h) := L p.2 p.1
  refine ⟨F, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨x,u⟩
    apply tendsto_def.mpr
    intro V hv
    obtain ⟨K,hK,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hv
    obtain ⟨U,hU,hA'⟩ := hA u x K hK
    let A := {i | MapsTo (h i) U K}
    let W := {v : Good h | A ∈ v.val}
    have hw : IsOpen W := (ultrafilter_isOpen_basic A).preimage continuous_subtype_val
    apply mem_nhds_prod_iff.mpr
    refine ⟨U,hU,W,hw.mem_nhds hA',?_⟩
    rintro ⟨z,v⟩ ⟨hz,hv'⟩
    apply hsub
    apply hcl.mem_of_tendsto (pointwise (hA v) z)
    exact mem_of_superset (show A ∈ (v.val : Filter I) from hv') (fun _ hi => hi hz)
  · intro f hf
    obtain ⟨u,hu⟩ := ht f hf
    let v : Good h := ⟨u,f,hf,hu⟩
    exact ⟨v,fun x => tendsto_nhds_unique (pointwise (hA v) x) (pointwise hu x)⟩

theorem indexed_iff : IndexedUniversal X I ↔ Criterion X I := by
  refine ⟨necessity, ?_⟩
  rintro ⟨h,hc,ht⟩
  exact ⟨Good h,inferInstance,inferInstance,principals_dense h hc,realize h ht⟩

theorem problem13 (X : Type) [TopologicalSpace X] : SeparableUniversal X ↔ Criterion X ℕ := by
  rw [← indexed_iff]
  constructor
  · rintro ⟨Y,t,hT,hs,F,hF⟩
    obtain ⟨y,-⟩ := hF.2 (fun _ => 0) continuous_const
    haveI : Nonempty Y := ⟨y⟩
    exact ⟨Y,t,hT,exists_dense_seq Y,F,hF⟩
  · rintro ⟨Y,t,hT,⟨d,hd⟩,F,hF⟩
    exact ⟨Y,t,hT,⟨range d,countable_range _,hd⟩,F,hF⟩

#print axioms necessity
#print axioms realize
#print axioms indexed_iff
#print axioms problem13

theorem dowker_square (X : Type) [TopologicalSpace X] [T4Space X]
    (h : ¬ NormalSpace (X × Icc (0:ℝ) 1)) (h2 : NormalSpace (X × X)) :
    NormalSpace (X × X) ∧ ¬ NormalSpace ((X × X) × Icc (0:ℝ) 1) := by
  refine ⟨h2, fun hn => h ?_⟩
  let e : X × Icc (0:ℝ) 1 → (X × X) × Icc (0:ℝ) 1 := fun p => ((p.1,p.1),p.2)
  let r : (X × X) × Icc (0:ℝ) 1 → X × Icc (0:ℝ) 1 := fun p => (p.1.1,p.2)
  have hr : Function.LeftInverse r e := fun _ => rfl
  exact (hr.isClosedEmbedding ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    ((continuous_fst.prodMk continuous_fst).prodMk continuous_snd)).normalSpace

open Cardinal

theorem size_bound (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [T0Space X] :
    #X ≤ 𝔠 := by
  let b := countableBasis X
  haveI : Countable b := countable_countableBasis X
  let c : X → Set b := fun x => {s | x ∈ s.val}
  have hc : Function.Injective c := by
    intro x y he
    apply Inseparable.eq
    apply (isBasis_countableBasis X).inseparable_iff.mpr
    intro s hs
    change (⟨s,hs⟩ : b) ∈ c x ↔ (⟨s,hs⟩ : b) ∈ c y
    rw [he]
  refine (mk_le_of_injective hc).trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left (by simp) mk_le_aleph0

/-- A countable family containing the identity and closed under composition. -/
theorem countable_action (X I : Type) [Countable I]
    (g : I → X → X) (e : I) (hid : ∀ x, g e x = x)
    (hcomp : ∀ i j, ∃ k, ∀ x, g i (g j x) = g k x) :
    (∃ _ : TopologicalSpace X, MetrizableSpace X ∧ SecondCountableTopology X ∧
      ∀ i, Continuous (g i)) ↔ #X ≤ 𝔠 := by
  constructor
  · rintro ⟨t,hm,hb,-⟩
    exact size_bound X
  · intro h
    rw [← mk_real, Cardinal.le_def] at h
    obtain ⟨a⟩ := h
    let f : X → I → ℝ := fun x i => a (g i x)
    letI : TopologicalSpace X := TopologicalSpace.induced f inferInstance
    have he : IsEmbedding f := by
      refine ⟨⟨rfl⟩,fun x y hxy => a.injective ?_⟩
      simpa only [f,hid] using congrFun hxy e
    refine ⟨_,he.metrizableSpace,he.secondCountableTopology, fun j =>
      he.continuous_iff.mpr (continuous_pi fun i => ?_)⟩
    obtain ⟨k,hk⟩ := hcomp i j
    simp only [Function.comp_def, f, hk]
    exact (continuous_apply k).comp he.continuous

theorem single_map (X : Type) (T : X → X) :
    (∃ _ : TopologicalSpace X, MetrizableSpace X ∧ SecondCountableTopology X ∧
      Continuous T) ↔ #X ≤ 𝔠 := by
  constructor
  · rintro ⟨t,hm,hb,-⟩
    exact size_bound X
  · intro h
    obtain ⟨t,hm,hb,hc⟩ := (countable_action X ℕ (fun i => T^[i]) 0 (fun _ => rfl)
      (fun i j => ⟨i + j,fun x => (Function.iterate_add_apply T i j x).symm⟩)).mpr h
    exact ⟨t,hm,hb,by simpa using hc 1⟩

#print axioms dowker_square
#print axioms countable_action
#print axioms single_map

def MCP (X : Type) [TopologicalSpace X] : Prop :=
  ∃ W : ℕ → Set X → Set X,
    (∀ n D, IsClosed D → IsOpen (W n D) ∧ D ⊆ W n D) ∧
    (∀ n E D, IsClosed E → IsClosed D → E ⊆ D → W n E ⊆ W n D) ∧
    ∀ D : ℕ → Set X, (∀ n, IsClosed (D n)) → Antitone D →
      (∀ x, ∃ n, x ∉ D n) → ∀ x, ∃ n, x ∉ closure (W n (D n))

def CoverShrink (X : Type) [TopologicalSpace X] : Prop :=
  ∃ S : ℕ → Set X → Set X,
    (∀ n U, IsOpen U → IsOpen (S n U) ∧ closure (S n U) ⊆ U) ∧
    (∀ n U V, IsOpen U → IsOpen V → U ⊆ V → S n U ⊆ S n V) ∧
    ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → Monotone U →
      (∀ x, ∃ n, x ∈ U n) → ∀ x, ∃ n, x ∈ S n (U n)

theorem problem33 (X : Type) [TopologicalSpace X] : MCP X ↔ CoverShrink X := by
  constructor
  · rintro ⟨W,hw,hm,hc⟩
    refine ⟨fun n U => (closure (W n Uᶜ))ᶜ,?_,?_,?_⟩
    · intro n U hu
      obtain ⟨ho,hs⟩ := hw n Uᶜ hu.isClosed_compl
      refine ⟨isClosed_closure.isOpen_compl,?_⟩
      exact (closure_minimal (compl_subset_compl.mpr subset_closure)
        ho.isClosed_compl).trans (compl_subset_comm.mp hs)
    · intro n U V hu hv hs
      exact compl_subset_compl.mpr (closure_mono (hm n _ _ hv.isClosed_compl
        hu.isClosed_compl (compl_subset_compl.mpr hs)))
    · intro U hu hm' h x
      exact hc (fun n => (U n)ᶜ) (fun n => (hu n).isClosed_compl)
        (fun _ _ hle => compl_subset_compl.mpr (hm' hle)) (by simpa using h) x
  · rintro ⟨S,hs,hm,hc⟩
    refine ⟨fun n D => (closure (S n Dᶜ))ᶜ,?_,?_,?_⟩
    · intro n D hd
      exact ⟨isClosed_closure.isOpen_compl, subset_compl_comm.mp
        (hs n Dᶜ hd.isOpen_compl).2⟩
    · intro n E D he hd h
      exact compl_subset_compl.mpr (closure_mono (hm n _ _ hd.isOpen_compl
        he.isOpen_compl (compl_subset_compl.mpr h)))
    · intro D hd hm' h x
      obtain ⟨n,hn⟩ := hc (fun n => (D n)ᶜ) (fun n => (hd n).isOpen_compl)
        (fun _ _ hle => compl_subset_compl.mpr (hm' hle)) h x
      exact ⟨n,fun hx => (closure_minimal (compl_subset_compl.mpr subset_closure)
        (hs n _ (hd n).isOpen_compl).1.isClosed_compl hx) hn⟩

#print axioms problem33
end Galway
