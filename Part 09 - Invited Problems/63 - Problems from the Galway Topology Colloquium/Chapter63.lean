import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.CompletelyRegular

/-! Chapter 63. A criterion for continuous function universals with a
specified dense indexing set (Question 1.3), a monotone covering criterion
and locally finite refinement (3.3), and separable metrizable topologies
for a single map and arbitrary group actions (4.1 and 4.3). -/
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

/-- The cardinal bound also follows directly from separable metrizability. -/
theorem separable_size_bound (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] : #X ≤ 𝔠 := by
  letI := metrizableSpaceMetric X
  exact size_bound X

/-- Question 4.1 with "nice" meaning separable metrizable. -/
theorem problem41 (X : Type) (T : X → X) :
    (∃ _ : TopologicalSpace X, MetrizableSpace X ∧ SeparableSpace X ∧
      Continuous T) ↔ #X ≤ 𝔠 := by
  constructor
  · rintro ⟨t,hm,hs,-⟩
    exact separable_size_bound X
  · intro h
    obtain ⟨t,hm,hb,hc⟩ := (single_map X T).mpr h
    exact ⟨t,hm,inferInstance,hc⟩

/-- Question 4.3 for a countable group. Only continuity of each individual
group element is required. -/
theorem problem43_countable (X G : Type) [Group G] [Countable G] [MulAction G X] :
    (∃ _ : TopologicalSpace X, MetrizableSpace X ∧ SeparableSpace X ∧
      ∀ g : G, Continuous (fun x : X => g • x)) ↔ #X ≤ 𝔠 := by
  constructor
  · rintro ⟨t,hm,hs,-⟩
    exact separable_size_bound X
  · intro h
    obtain ⟨t,hm,hb,hc⟩ := (countable_action X G (fun g x => g • x) 1 (one_smul G)
      (fun i j => ⟨i * j,fun x => (mul_smul i j x).symm⟩)).mpr h
    exact ⟨t,hm,inferInstance,hc⟩

/-- A condition involving only real coordinates and the given action. -/
def CoordinateTest (X G : Type) [Group G] [MulAction G X] : Prop :=
  ∃ a : X → ℕ → ℝ, Function.Injective a ∧
    ∀ (g : G) (x : X) (n : ℕ) (r : ℚ), 0 < (r : ℝ) →
      ∃ (m : ℕ) (s : ℚ), 0 < (s : ℝ) ∧ ∀ y : X,
        (∀ i ≤ m, |a y i - a x i| < (s : ℝ)) →
          |a (g • y) n - a (g • x) n| < (r : ℝ)

/-- Question 4.3 for arbitrary groups. The coordinate test does not
quantify over topologies, metrics or continuous maps. -/
theorem problem43 (X G : Type) [Group G] [MulAction G X] :
    (∃ _ : TopologicalSpace X, MetrizableSpace X ∧ SeparableSpace X ∧
      ∀ g : G, Continuous (fun x : X => g • x)) ↔ CoordinateTest X G := by
  constructor
  · rintro ⟨t,hm,hs,hc⟩
    letI := metrizableSpaceMetric X
    cases isEmpty_or_nonempty X with
    | inl he =>
      exact ⟨fun _ _ => 0,Function.injective_of_subsingleton _,fun _ x => isEmptyElim x⟩
    | inr he =>
      obtain ⟨d,hd⟩ := exists_dense_seq X
      let a (x : X) (i : ℕ) := dist x (d i)
      refine ⟨a,?_,?_⟩
      · intro x y heq
        have hdist : dist x = dist y := by
          refine hd.equalizer (continuous_const.dist continuous_id)
            (continuous_const.dist continuous_id) ?_
          exact funext (fun i => congrFun heq i)
        exact eq_of_dist_eq_zero ((congrFun hdist y).trans (dist_self y))
      · intro g x n r hr
        have h : Continuous (fun y : X => a (g • y) n) :=
          (hc g).dist continuous_const
        obtain ⟨δ,hδ,hdlt⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := x)) _ hr
        obtain ⟨m,hm⟩ := Metric.denseRange_iff.mp hd x _ (half_pos hδ)
        obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (sub_pos.mpr hm)
        refine ⟨m,s,hs,fun y hy => ?_⟩
        rw [← Real.dist_eq]
        apply hdlt
        have h1 : dist y (d m) < δ / 2 :=
          (sub_lt_sub_iff_right (dist x (d m))).mp ((lt_of_abs_lt (hy m le_rfl)).trans hs')
        have h2 : dist (d m) x < δ / 2 := by rw [dist_comm]; exact hm
        exact (dist_triangle y (d m) x).trans_lt
          ((add_lt_add h1 h2).trans_eq (add_halves δ))
  · rintro ⟨a,ha,h⟩
    letI : TopologicalSpace X := TopologicalSpace.induced a inferInstance
    have he : IsEmbedding a := ⟨⟨rfl⟩,ha⟩
    haveI : SecondCountableTopology X := he.secondCountableTopology
    refine ⟨_,he.metrizableSpace,inferInstance,fun g =>
      he.continuous_iff.mpr (continuous_pi fun n => continuous_iff_continuousAt.mpr ?_)⟩
    intro x
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hε
    obtain ⟨m,s,hs,hy⟩ := h g x n r hr
    have hn : (⋂ i ∈ Iic m, {y : X | |a y i - a x i| < (s : ℝ)}) ∈ 𝓝 x := by
      apply (Filter.biInter_mem (finite_Iic m)).mpr
      intro i _
      have hi := ((continuous_apply i).comp he.continuous).continuousAt (x := x)
      simpa only [Metric.ball,Real.dist_eq,Function.comp_apply,preimage_setOf_eq] using
        hi.preimage_mem_nhds (Metric.ball_mem_nhds _ hs)
    refine mem_of_superset hn fun y hxy => hu (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq]
    exact (hy y (fun i hi => mem_iInter₂.mp hxy i hi)).trans hr'

#print axioms size_bound
#print axioms separable_size_bound
#print axioms problem41
#print axioms problem43_countable
#print axioms problem43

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

/-- The monotone shrinking condition gives a locally finite open
refinement indexed by the original countable cover. -/
theorem CoverShrink.refine_open {ι : Type*} [Countable ι] (h : CoverShrink X)
    (O : ι → Set X) (ho : ∀ i, IsOpen (O i)) (hc : ∀ x, ∃ i, x ∈ O i) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i) ∧ V i ⊆ O i) ∧
      (∀ x, ∃ i, x ∈ V i) ∧ LocallyFinite V := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  obtain ⟨S,hs,_,hcover⟩ := h
  let U (n : ℕ) := ⋃ i : ι, ⋃ _ : e i ≤ n, O i
  have op (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i
  have mono : Monotone U := by
    intro n m hnm x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,le_trans hi hnm,hx⟩
  have cov (x : X) : ∃ n, x ∈ U n := by
    obtain ⟨i,hi⟩ := hc x
    exact ⟨e i,mem_iUnion₂.mpr ⟨i,le_rfl,hi⟩⟩
  let V (i : ι) := O i \ ⋃ k ∈ Finset.range (e i), closure (S k (U k))
  refine ⟨V,fun i => ⟨(ho i).sdiff (isClosed_biUnion_finset
    fun _ _ => isClosed_closure),fun _ h => h.1⟩,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (Nat.find_spec (cov x))
    refine ⟨i,hx,?_⟩
    intro hy
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp hy
    exact Nat.find_min (cov x) (lt_of_lt_of_le (Finset.mem_range.mp hk) hi)
      ((hs k _ (op k)).2 hk')
  · intro x
    obtain ⟨k,hk⟩ := hcover U op mono cov x
    refine ⟨S k (U k),(hs k _ (op k)).1.mem_nhds hk,
      ((finite_Iic k).preimage he.injOn).subset ?_⟩
    rintro i ⟨y,hy,hy'⟩
    exact le_of_not_gt fun hki => hy.2 (mem_iUnion₂.mpr
      ⟨k,Finset.mem_range.mpr hki,subset_closure hy'⟩)

#print axioms CoverShrink.refine_open
end Galway
