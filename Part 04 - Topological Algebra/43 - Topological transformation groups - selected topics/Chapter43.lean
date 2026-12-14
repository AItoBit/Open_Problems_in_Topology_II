import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Chapter 43, Question 2.5. Two obstructions to the proposed compactification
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

end TopologyII.Chapter43
#print axioms TopologyII.Chapter43.question2_5_no_equivalence
#print axioms TopologyII.Chapter43.question2_5_not_embedding
#print axioms TopologyII.Chapter43.question2_5_distance
#print axioms TopologyII.Chapter43.distance_control
#print axioms TopologyII.Chapter43.question2_5_not_maximal
