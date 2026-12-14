import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Chapter 43, Question 2.5. The weak ball and the maximal equivariant compactification
-/
noncomputable section
namespace TopologyII.Chapter43
open Set Topology Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := ↥{x : E | ‖x‖ = 1}

abbrev WeakBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥{x : WeakSpace ℝ E | ‖(toWeakSpace ℝ E).symm x‖ ≤ 1}

def includeSphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Sphere E → WeakBall E := fun x => ⟨toWeakSpace ℝ E x.val,le_of_eq x.property⟩

def measures (x : WeakSpace ℝ E) (f : E →L[ℝ] ℝ) : ℝ := f ((toWeakSpace ℝ E).symm x)

theorem measures_inducing : IsInducing (measures (E := E)) := ⟨rfl⟩

/-- The sphere in the real line misses a weak neighborhood of zero in the ball. -/
theorem question2_5_real : ¬ DenseRange (includeSphere ℝ) := by
  let e (x : WeakBall ℝ) := measures x.val (ContinuousLinearMap.id ℝ ℝ)
  have he : Continuous e :=
    (continuous_apply _).comp (measures_inducing.continuous.comp continuous_subtype_val)
  have hclosed : IsClosed {x | ‖e x‖ = 1} := isClosed_eq he.norm continuous_const
  have sub : range (includeSphere ℝ) ⊆ {x | ‖e x‖ = 1} := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let z : WeakBall ℝ := ⟨toWeakSpace ℝ ℝ 0, by simp⟩
  intro hd
  have hz : ‖(0 : ℝ)‖ = 1 := closure_minimal sub hclosed (hd z)
  simp at hz

/-- A compactification maps densely, even when it is allowed to be improper. -/
theorem question2_5_no_equivalence {K : Type*} [TopologicalSpace K]
    (j : Sphere ℝ → K) (dense : DenseRange j)
    (e : K ≃ₜ WeakBall ℝ) : e ∘ j ≠ includeSphere ℝ := by
  intro h
  apply question2_5_real
  rw [← h]
  exact e.surjective.denseRange.comp dense e.continuous

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every finite list of probes has a common direction of norm one. -/
theorem annihilator (hinf : ¬ FiniteDimensional ℝ W)
    (s : Finset ((ℝ × W) →L[ℝ] ℝ)) :
    ∃ w : W, ‖w‖ = 1 ∧ ∀ f ∈ s, f (1,w) = f (1,0) := by
  classical
  let A : W →ₗ[ℝ] (↥s → ℝ) :=
    LinearMap.pi fun f : s => f.val.toLinearMap.comp (LinearMap.inr ℝ ℝ W)
  have ne : LinearMap.ker A ≠ ⊥ :=
    fun h => hinf (FiniteDimensional.of_injective A (LinearMap.ker_eq_bot.mp h))
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let w := ‖v‖⁻¹ • v
  have unit : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  have hw : w ∈ LinearMap.ker A := (LinearMap.ker A).smul_mem _ hv
  refine ⟨w,unit,?_⟩
  intro f hf
  have zero : f (0,w) = 0 := congrFun (LinearMap.mem_ker.mp hw) ⟨f,hf⟩
  rw [show ((1,w) : ℝ × W) = (1,0) + (0,w) by simp,map_add,zero,add_zero]

def pole (W : Type*) [NormedAddCommGroup W] : Sphere (ℝ × W) :=
  ⟨(1,0), by simp [Prod.norm_def]⟩

/-- A net on the sphere, weakly convergent to the pole and everywhere
at distance one from it in the norm metric. -/
theorem flat_net (hinf : ¬ FiniteDimensional ℝ W) :
    ∃ z : Finset ((ℝ × W) →L[ℝ] ℝ) → Sphere (ℝ × W),
      Tendsto (includeSphere _ ∘ z) atTop (𝓝 (includeSphere _ (pole W))) ∧
      ∀ s, dist (z s) (pole W) = 1 := by
  classical
  choose w hw hz using annihilator hinf
  let z (s : Finset ((ℝ × W) →L[ℝ] ℝ)) : Sphere (ℝ × W) :=
    ⟨(1,w s),by simp [Prod.norm_def,hw s]⟩
  refine ⟨z,?_,?_⟩
  · apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    apply measures_inducing.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro f
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({f} : Finset ((ℝ × W) →L[ℝ] ℝ))] with s hs
    exact (hz s f (hs (Finset.mem_singleton_self f))).symm
  · intro s
    change dist ((1,w s) : ℝ × W) (1,0) = 1
    simp [Prod.dist_eq,hw s]

theorem question2_5_not_embedding (hinf : ¬ FiniteDimensional ℝ W) :
    ¬ IsEmbedding (includeSphere (ℝ × W)) := by
  obtain ⟨z,lim,hz⟩ := flat_net hinf
  intro emb
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (emb.tendsto_nhds_iff.mpr lim) 1 one_pos).exists
  exact (hz s).not_lt hs

theorem question2_5_distance (hinf : ¬ FiniteDimensional ℝ W) :
    ¬ ∃ g : WeakBall (ℝ × W) → ℝ, Continuous g ∧
      ∀ x, g (includeSphere _ x) = dist x (pole W) := by
  obtain ⟨z,lim,hz⟩ := flat_net hinf
  rintro ⟨g,hg,he⟩
  have ht := (hg.tendsto _).comp lim
  have cone : g ∘ (includeSphere _ ∘ z) = fun _ => 1 := by
    funext s
    exact (he _).trans (hz s)
  rw [cone,he,dist_self] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Uniform control over the entire space under an isometry close at the pole. -/
theorem distance_control {Y : Type*} [MetricSpace Y] {g : Y → Y}
    (iso : Isometry g) (p x : Y) :
    |dist (g x) p - dist x p| ≤ dist (g p) p := by
  rw [← iso.dist_eq x p,dist_comm (g p) p]
  rw [dist_comm (g x) p, dist_comm (g x) (g p)]
  exact abs_dist_sub_le p (g p) (g x)

/-- Uniform small motion of function values near the identity. -/
def RUC {G Y : Type*} [TopologicalSpace G] [One G] (act : G → Y → Y) (f : Y → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : G), ∀ y, |f (act g y) - f y| < ε

/-- The extension property of the maximal equivariant compactification. -/
def ExtendsRUC {G Y K : Type*} [TopologicalSpace G] [One G]
    [TopologicalSpace Y] [TopologicalSpace K] (act : G → Y → Y) (j : Y → K) :=
  ∀ f : Y → ℝ, Continuous f → (∀ y, |f y| ≤ 2) → RUC act f →
    ∃ g : K → ℝ, Continuous g ∧ ∀ y, g (j y) = f y

theorem question2_5_not_maximal {G : Type*} [TopologicalSpace G] [Group G]
    (hinf : ¬ FiniteDimensional ℝ W)
    (act : G → Sphere (ℝ × W) → Sphere (ℝ × W))
    (iso : ∀ g, Isometry (act g)) (identity : ∀ x, act 1 x = x)
    (orbit : Continuous (fun g => act g (pole W))) :
    ¬ ExtendsRUC act (includeSphere (ℝ × W)) := by
  intro ext
  let f (y : Sphere (ℝ × W)) := dist y (pole W)
  have bd (y) : |f y| ≤ 2 := by
    rw [show f y = dist y (pole W) from rfl,abs_of_nonneg dist_nonneg]
    change dist y.val (pole W).val ≤ 2
    have d := dist_le_norm_add_norm y.val (pole W).val
    rw [show ‖y.val‖ = 1 from y.property, show ‖(pole W).val‖ = 1 from (pole W).property,
        one_add_one_eq_two] at d
    exact d
  have ru : RUC act f := by
    intro ε hε
    have lim := orbit.tendsto 1
    rw [identity] at lim
    filter_upwards [Metric.tendsto_nhds.mp lim ε hε] with g hg
    intro y
    exact lt_of_le_of_lt (distance_control (iso g) (pole W) y) hg
  exact question2_5_distance hinf (ext f (continuous_id.dist continuous_const) bd ru)

/-- Reflexivity in the canonical sense, by the real Riesz representation theorem. -/
theorem hilbert_reflexive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let R := InnerProductSpace.toDual ℝ H
  let ψ : H →L[ℝ] ℝ :=
    { toFun := fun x => Φ (R x)
      map_add' := by intro x y; simp
      map_smul' := by intro a x; simp
      cont := Φ.continuous.comp R.continuous }
  obtain ⟨x,hx⟩ := R.surjective ψ
  refine ⟨x,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨y,rfl⟩ := R.surjective f
  change R y x = ψ y
  rw [← hx]
  exact real_inner_comm x y

/-- Reflexivity passes to the maximum-norm product with a real line.
Split each functional into its restrictions along the two coordinate axes. -/
theorem max_product_reflexive
    (hw : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ℝ × W)) := by
  intro Φ
  let p := ContinuousLinearMap.fst ℝ ℝ W
  let q := ContinuousLinearMap.snd ℝ ℝ W
  let i := ContinuousLinearMap.inr ℝ ℝ W
  let lift := (ContinuousLinearMap.compL ℝ (ℝ × W) W ℝ).flip q
  obtain ⟨w,hw⟩ := hw (Φ.comp lift)
  refine ⟨(Φ p,w),?_⟩
  apply ContinuousLinearMap.ext
  intro f
  let g := f.comp i
  have split (t : ℝ) (v : W) : f (t,v) = f (1,0) * t + g v := by
    rw [show (t,v) = t • ((1,0) : ℝ × W) + (0,v) by simp,map_add,map_smul,smul_eq_mul,mul_comm]
    rfl
  have eq : f = f (1,0) • p + lift g := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,v⟩
    exact split t v
  have gw : g w = Φ (lift g) := DFunLike.congr_fun hw g
  change f (Φ p,w) = Φ f
  calc
    _ = f (1,0) * Φ p + Φ (lift g) := by rw [split,gw]
    _ = Φ (f (1,0) • p + lift g) := by rw [map_add,map_smul,smul_eq_mul]
    _ = Φ f := congrArg Φ eq.symm

abbrev HilbertSeq := ℓ²(ℕ, ℝ)
abbrev ExampleSpace := ℝ × HilbertSeq

theorem hilbertSeq_separable : TopologicalSpace.SeparableSpace HilbertSeq := by
  let b : HilbertBasis ℕ ℝ HilbertSeq := default
  have h := ((countable_range b).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe,b.dense_span] at h
  exact TopologicalSpace.isSeparable_univ_iff.mp h

theorem hilbertSeq_infinite : ¬ FiniteDimensional ℝ HilbertSeq := by
  intro h
  let b : HilbertBasis ℕ ℝ HilbertSeq := default
  letI := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

theorem example_space :
    TopologicalSpace.SeparableSpace ExampleSpace ∧ CompleteSpace ExampleSpace ∧
    ¬ FiniteDimensional ℝ ExampleSpace ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ExampleSpace) := by
  letI := hilbertSeq_separable
  refine ⟨inferInstance,inferInstance,?_,max_product_reflexive hilbert_reflexive⟩
  intro _
  exact hilbertSeq_infinite (FiniteDimensional.of_injective (LinearMap.inr ℝ ℝ HilbertSeq)
    (fun _ _ h => congrArg Prod.snd h))

/-- The strong operator topology on the full group of surjective linear isometries. -/
def strongTopology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace (E ≃ₗᵢ[ℝ] E) :=
  TopologicalSpace.induced (fun g : E ≃ₗᵢ[ℝ] E => (g : E → E)) inferInstance

attribute [local instance] strongTopology

def onSphere (g : E ≃ₗᵢ[ℝ] E) (x : Sphere E) : Sphere E :=
  ⟨g x.val, (g.norm_map _).trans x.property⟩

theorem sphere_isometry (g : E ≃ₗᵢ[ℝ] E) : Isometry (onSphere g) := by
  intro x y
  exact g.isometry x.val y.val

theorem strong_evaluation (x : E) : Continuous (fun g : E ≃ₗᵢ[ℝ] E => g x) :=
  (continuous_apply x).comp (continuous_induced_dom (f := fun g : E ≃ₗᵢ[ℝ] E => (g : E → E)))

theorem sphere_orbit (x : Sphere E) : Continuous (fun g : E ≃ₗᵢ[ℝ] E => onSphere g x) :=
  (strong_evaluation x.val).subtype_mk _

theorem strong_not_maximal :
    ¬ ExtendsRUC (onSphere (E := ExampleSpace)) (includeSphere ExampleSpace) :=
  question2_5_not_maximal hilbertSeq_infinite _ sphere_isometry (fun _ => rfl) (sphere_orbit _)

/-- Pointwise continuous families of nonexpansive maps can be evaluated
at a moving argument. -/
theorem continuous_moving {A X Y : Type*} [TopologicalSpace A] [MetricSpace X] [MetricSpace Y]
    (F : A → X → Y) {v : A → X} (cv : Continuous v)
    (cf : ∀ x, Continuous (fun a => F a x))
    (lip : ∀ a x y, dist (F a x) (F a y) ≤ dist x y) :
    Continuous (fun a => F a (v a)) := by
  refine continuous_iff_continuousAt.mpr fun a => Metric.continuousAt_iff'.mpr fun ε ep => ?_
  filter_upwards [Metric.continuousAt_iff'.mp (cv.continuousAt (x := a)) _ (half_pos ep),
    Metric.continuousAt_iff'.mp ((cf (v a)).continuousAt (x := a)) _ (half_pos ep)] with b db df
  exact (dist_triangle _ (F b (v a)) _).trans_lt
    ((add_lt_add ((lip _ _ _).trans_lt db) df).trans_eq (add_halves ε))

theorem strong_group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTopologicalGroup (E ≃ₗᵢ[ℝ] E) := by
  have ind : IsInducing (fun g : E ≃ₗᵢ[ℝ] E => (g : E → E)) := ⟨rfl⟩
  refine { continuous_mul := ind.continuous_iff.mpr (continuous_pi fun x => ?_)
           continuous_inv := ind.continuous_iff.mpr (continuous_pi fun x => ?_) }
  · exact continuous_moving (fun p : (E ≃ₗᵢ[ℝ] E) × (E ≃ₗᵢ[ℝ] E) => (p.1 : E → E))
      ((strong_evaluation x).comp continuous_snd)
      (fun y => (strong_evaluation y).comp continuous_fst) (fun p y z => (p.1.isometry.dist_eq y z).le)
  · refine continuous_iff_continuousAt.mpr fun g => Metric.continuousAt_iff'.mpr fun ε ep => ?_
    filter_upwards [Metric.continuousAt_iff'.mp
      ((strong_evaluation (g.symm x)).continuousAt (x := g)) ε ep] with h hh
    change dist (h.symm x) (g.symm x) < ε
    rw [← h.isometry.dist_eq, h.apply_symm_apply, dist_comm]
    rwa [g.apply_symm_apply] at hh

theorem strong_hausdorff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    T2Space (E ≃ₗᵢ[ℝ] E) := by
  have emb : IsEmbedding (fun g : E ≃ₗᵢ[ℝ] E => (g : E → E)) :=
    ⟨⟨rfl⟩,fun _ _ h => DFunLike.coe_injective h⟩
  exact emb.t2Space

theorem sphere_identity (x : Sphere E) : onSphere 1 x = x := rfl

theorem sphere_mul (g h : E ≃ₗᵢ[ℝ] E) (x : Sphere E) :
    onSphere (g * h) x = onSphere g (onSphere h x) := rfl

theorem sphere_action_continuous :
    Continuous (fun p : (E ≃ₗᵢ[ℝ] E) × Sphere E => onSphere p.1 p.2) :=
  continuous_moving (fun p => onSphere p.1) continuous_snd
    (fun x => (sphere_orbit x).comp continuous_fst) (fun p x y => ((sphere_isometry p.1).dist_eq x y).le)

def profile (x : Sphere E) : Sphere E → ℝ := fun y => dist x y

abbrev ProfileSpace (E : Type*) [NormedAddCommGroup E] :=
  ↥(closure (range (profile (E := E))))

def profileMap (x : Sphere E) : ProfileSpace E :=
  ⟨profile x,subset_closure (mem_range_self _)⟩

theorem profiles_compact (E : Type*) [NormedAddCommGroup E] :
    CompactSpace (ProfileSpace E) := by
  let B := (univ : Set (Sphere E)).pi (fun _ => Icc (0 : ℝ) 2)
  have cb : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  apply isCompact_iff_compactSpace.mp
  refine cb.of_isClosed_subset isClosed_closure (closure_minimal ?_ cb.isClosed)
  rintro _ ⟨x,rfl⟩ y _
  refine ⟨dist_nonneg,?_⟩
  have d := dist_le_norm_add_norm x.val y.val
  rw [show ‖x.val‖ = 1 from x.property,show ‖y.val‖ = 1 from y.property,one_add_one_eq_two] at d
  exact d

omit [NormedSpace ℝ E] in
theorem profile_dense : DenseRange (profileMap (E := E)) := by
  intro f
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  exact closure_mono (show range (profile (E := E)) ⊆ Subtype.val '' range profileMap from by
    rintro _ ⟨x,rfl⟩
    exact ⟨profileMap x,mem_range_self _,rfl⟩) f.property

omit [NormedSpace ℝ E] in
theorem profile_lip (f : ProfileSpace E) (x y : Sphere E) :
    dist (f.val x) (f.val y) ≤ dist x y := by
  have closed : IsClosed {g : Sphere E → ℝ | dist (g x) (g y) ≤ dist x y} :=
    isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const
  refine closure_minimal ?_ closed f.property
  rintro _ ⟨z,rfl⟩
  change dist (dist z x) (dist z y) ≤ dist x y
  rw [Real.dist_eq,dist_comm z x,dist_comm z y]
  exact abs_dist_sub_le x y z

def move (g : E ≃ₗᵢ[ℝ] E) (f : Sphere E → ℝ) (x : Sphere E) :=
  f (onSphere g⁻¹ x)

theorem move_profile (g : E ≃ₗᵢ[ℝ] E) (x : Sphere E) :
    move g (profile x) = profile (onSphere g x) := by
  funext y
  change dist x (onSphere g⁻¹ y) = dist (onSphere g x) y
  rw [← (sphere_isometry g).dist_eq x (onSphere g⁻¹ y)]
  have e : onSphere g (onSphere g⁻¹ y) = y := Subtype.ext (g.apply_symm_apply y.val)
  rw [e]

def profileAction (g : E ≃ₗᵢ[ℝ] E) (f : ProfileSpace E) : ProfileSpace E := by
  have m : MapsTo (move g) (range profile) (range profile) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(move_profile g x).symm⟩
  exact ⟨move g f.val,m.closure (continuous_pi fun _ => continuous_apply _) f.property⟩

theorem profile_action_continuous :
    Continuous (fun p : (E ≃ₗᵢ[ℝ] E) × ProfileSpace E => profileAction p.1 p.2) := by
  letI := strong_group E
  refine IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi fun x => ?_)
  exact continuous_moving (fun p : (E ≃ₗᵢ[ℝ] E) × ProfileSpace E => p.2.val)
    ((sphere_orbit x).comp (continuous_fst.inv))
    (fun y => (continuous_apply y).comp (continuous_subtype_val.comp continuous_snd))
    (fun p => profile_lip p.2)

/-- A compact Hausdorff G-space and a continuous equivariant map with dense
image from the sphere, as in the definition on p. 423. -/
structure SphereCompactification {K : Type*} [TopologicalSpace K]
    (ρ : (E ≃ₗᵢ[ℝ] E) → K → K) (j : Sphere E → K) : Prop where
  compact : CompactSpace K
  hausdorff : T2Space K
  identity : ∀ x, ρ 1 x = x
  mul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x)
  joint : Continuous (fun p : (E ≃ₗᵢ[ℝ] E) × K => ρ p.1 p.2)
  continuous : Continuous j
  dense : DenseRange j
  equivariant : ∀ g x, j (onSphere g x) = ρ g (j x)

/-- Distance profiles give a compactification for the full isometry group. -/
theorem profile_compactification (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SphereCompactification (profileAction (E := E)) profileMap where
  compact := profiles_compact E
  hausdorff := inferInstance
  identity := fun _ => rfl
  mul := by
    intro g h f
    apply Subtype.ext
    funext x
    change f.val (onSphere (g * h)⁻¹ x) = f.val (onSphere h⁻¹ (onSphere g⁻¹ x))
    rw [mul_inv_rev]
    rfl
  joint := profile_action_continuous
  continuous := (continuous_pi (fun _ => continuous_id.dist continuous_const)).subtype_mk _
  dense := profile_dense
  equivariant := fun g x => Subtype.ext (move_profile g x).symm

/-- Even a nonequivariant continuous factor map into this compactification
would extend distance to the pole. -/
theorem no_profile_factor (hinf : ¬ FiniteDimensional ℝ W) :
    ¬ ∃ q : WeakBall (ℝ × W) → ProfileSpace (ℝ × W), Continuous q ∧
      ∀ x, q (includeSphere _ x) = profileMap x := by
  rintro ⟨q,c,h⟩
  apply question2_5_distance hinf
  refine ⟨fun z => (q z).val (pole W),
    (continuous_apply _).comp (continuous_subtype_val.comp c),fun x => ?_⟩
  change (q (includeSphere _ x)).val (pole W) = dist x (pole W)
  rw [h]
  rfl

/-- A necessary universal property of a maximal equivariant compactification.
Only targets in the first universe and continuous factor maps are tested. -/
def FactorsCompactifications {K : Type*} [TopologicalSpace K] (j : Sphere E → K) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (ρ : (E ≃ₗᵢ[ℝ] E) → T → T) (k : Sphere E → T),
    SphereCompactification ρ k → ∃ q : K → T, Continuous q ∧ ∀ x, q (j x) = k x

/-- Negative answer to Question 2.5 for a concrete separable, infinite-dimensional
reflexive real Banach space. The obstruction uses the universal property directly. -/
theorem question2_5 :
    TopologicalSpace.SeparableSpace ExampleSpace ∧ CompleteSpace ExampleSpace ∧
    ¬ FiniteDimensional ℝ ExampleSpace ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ExampleSpace) ∧
    IsTopologicalGroup (ExampleSpace ≃ₗᵢ[ℝ] ExampleSpace) ∧
    T2Space (ExampleSpace ≃ₗᵢ[ℝ] ExampleSpace) ∧
    Continuous (fun p : (ExampleSpace ≃ₗᵢ[ℝ] ExampleSpace) × Sphere ExampleSpace =>
      onSphere p.1 p.2) ∧
    ¬ FactorsCompactifications (includeSphere ExampleSpace) := by
  obtain ⟨s,c,i,r⟩ := example_space
  exact ⟨s,c,i,r,strong_group _,strong_hausdorff _,sphere_action_continuous,
    fun h => no_profile_factor hilbertSeq_infinite
      (h _ _ _ (profile_compactification ExampleSpace))⟩

/-- No homeomorphism identifying a maximal compactification map with the
natural inclusion exists, even after forgetting equivariance. -/
theorem question2_5_infinite_no_equivalence {K : Type*} [TopologicalSpace K]
    (j : Sphere ExampleSpace → K) (maximal : FactorsCompactifications j)
    (e : K ≃ₜ WeakBall ExampleSpace) : e ∘ j ≠ includeSphere ExampleSpace := by
  intro eq
  obtain ⟨q,c,h⟩ := maximal _ _ _ (profile_compactification ExampleSpace)
  refine no_profile_factor hilbertSeq_infinite ⟨q ∘ e.symm,c.comp e.symm.continuous,fun x => ?_⟩
  rw [← eq,Function.comp_apply,Function.comp_apply,e.symm_apply_apply,h]

end TopologyII.Chapter43

#print axioms TopologyII.Chapter43.measures_inducing
#print axioms TopologyII.Chapter43.question2_5_real
#print axioms TopologyII.Chapter43.question2_5_no_equivalence
#print axioms TopologyII.Chapter43.annihilator
#print axioms TopologyII.Chapter43.flat_net
#print axioms TopologyII.Chapter43.question2_5_not_embedding
#print axioms TopologyII.Chapter43.question2_5_distance
#print axioms TopologyII.Chapter43.distance_control
#print axioms TopologyII.Chapter43.question2_5_not_maximal
#print axioms TopologyII.Chapter43.hilbert_reflexive
#print axioms TopologyII.Chapter43.max_product_reflexive
#print axioms TopologyII.Chapter43.hilbertSeq_separable
#print axioms TopologyII.Chapter43.hilbertSeq_infinite
#print axioms TopologyII.Chapter43.example_space
#print axioms TopologyII.Chapter43.sphere_isometry
#print axioms TopologyII.Chapter43.strong_evaluation
#print axioms TopologyII.Chapter43.sphere_orbit
#print axioms TopologyII.Chapter43.strong_not_maximal
#print axioms TopologyII.Chapter43.continuous_moving
#print axioms TopologyII.Chapter43.strong_group
#print axioms TopologyII.Chapter43.strong_hausdorff
#print axioms TopologyII.Chapter43.sphere_identity
#print axioms TopologyII.Chapter43.sphere_mul
#print axioms TopologyII.Chapter43.sphere_action_continuous
#print axioms TopologyII.Chapter43.profiles_compact
#print axioms TopologyII.Chapter43.profile_dense
#print axioms TopologyII.Chapter43.profile_lip
#print axioms TopologyII.Chapter43.move_profile
#print axioms TopologyII.Chapter43.profile_action_continuous
#print axioms TopologyII.Chapter43.profile_compactification
#print axioms TopologyII.Chapter43.no_profile_factor
#print axioms TopologyII.Chapter43.question2_5
#print axioms TopologyII.Chapter43.question2_5_infinite_no_equivalence
