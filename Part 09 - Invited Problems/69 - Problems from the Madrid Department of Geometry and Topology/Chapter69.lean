import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Order.Zorn

/-! Chapter 69. A Hausdorff counterexample to Problem 12.
We use multiplicative notation for the abelian group. Mathlib orders
topologies by reverse inclusion, so ν < τ means that ν is strictly finer. -/
namespace Madrid
open Set Topology Filter TopologicalSpace
noncomputable section

variable {G : Type} [Group G]

def chars (t : GroupTopology G) : Set (G →* Circle) :=
  {χ | @Continuous G Circle t.toTopologicalSpace _ χ}

theorem chars_mono {t v : GroupTopology G} (h : v ≤ t) : chars t ⊆ chars v :=
  fun _ hc => continuous_le_dom (GroupTopology.toTopologicalSpace_le.mpr h) hc

/-- A binary character is continuous iff its kernel is a neighborhood of one. -/
theorem binary_test (χ : G →* Circle)
    (hb : ∀ x, (χ x : ℂ) = 1 ∨ (χ x : ℂ) = -1) (t : GroupTopology G) :
    χ ∈ chars t ↔ {x | χ x = 1} ∈ @nhds G t.toTopologicalSpace 1 := by
  letI : TopologicalSpace G := t.toTopologicalSpace
  letI : IsTopologicalGroup G := t.toIsTopologicalGroup
  change Continuous χ ↔ {x | χ x = 1} ∈ 𝓝 (1 : G)
  constructor
  · intro hc
    have hc' : Continuous (fun x => (χ x : ℂ)) := continuous_subtype_val.comp hc
    have hu : ({-1} : Set ℂ)ᶜ ∈ 𝓝 ((χ 1 : Circle) : ℂ) :=
      isOpen_compl_singleton.mem_nhds (by simp; norm_num)
    exact mem_of_superset (hc'.continuousAt.preimage_mem_nhds hu) fun x hx =>
      Circle.coe_eq_one.mp ((hb x).resolve_right hx)
  · intro hk
    apply continuous_of_continuousAt_one χ
    exact tendsto_def.mpr fun s hs => mem_of_superset hk fun x hx =>
      show χ x ∈ s by rw [show χ x = 1 from hx, ← χ.map_one]; exact mem_of_mem_nhds hs

/-- Every Hausdorff group with a discontinuous binary character has a
Hausdorff nondiscrete group refinement forcing that particular character
to become continuous at every further strict refinement. -/
theorem maximal_avoiding (t : GroupTopology G)
    (ht : @T2Space G t.toTopologicalSpace) (χ : G →* Circle)
    (hb : ∀ x, (χ x : ℂ) = 1 ∨ (χ x : ℂ) = -1) (hd : χ ∉ chars t) :
    ∃ v : GroupTopology G, v ≤ t ∧ @T2Space G v.toTopologicalSpace ∧
      ¬ @DiscreteTopology G v.toTopologicalSpace ∧ χ ∉ chars v ∧
      ∀ w : GroupTopology G, w < v → χ ∈ chars w := by
  let S := {v : (GroupTopology G)ᵒᵈ | χ ∉ chars v.ofDual}
  have bound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ b ∈ S, ∀ z ∈ c, z ≤ b := by
    intro c hc hch y hy
    haveI : Nonempty c := ⟨⟨y,hy⟩⟩
    let T : c → GroupTopology G := fun i => i.val.ofDual
    let b := ⨅ i, T i
    refine ⟨OrderDual.toDual b, ?_, fun z hz => iInf_le T (⟨z,hz⟩ : c)⟩
    change χ ∉ chars b
    rw [binary_test χ hb, show b = _ from (rfl : b = ⨅ i, T i),
      GroupTopology.toTopologicalSpace_iInf, nhds_iInf]
    have hdir : Directed (· ≥ ·) (fun i => @nhds G (T i).toTopologicalSpace 1) := by
      intro i j
      rcases hch.total i.property j.property with hij|hji
      · exact ⟨j, _root_.nhds_mono (GroupTopology.toTopologicalSpace_le.mpr hij), le_rfl⟩
      · exact ⟨i, le_rfl, _root_.nhds_mono (GroupTopology.toTopologicalSpace_le.mpr hji)⟩
    intro h
    obtain ⟨i,hi⟩ := (mem_iInf_of_directed hdir _).mp h
    exact hc i.property ((binary_test χ hb (T i)).mpr hi)
  obtain ⟨m,hm,hmS,hmax⟩ := zorn_le_nonempty₀ S bound (OrderDual.toDual t) hd
  refine ⟨m.ofDual,hm,t2Space_antitone (GroupTopology.toTopologicalSpace_le.mpr hm) ht,
    ?_,hmS,?_⟩
  · intro h
    letI : TopologicalSpace G := m.ofDual.toTopologicalSpace
    exact hmS (continuous_of_discreteTopology : Continuous χ)
  · intro w hw
    by_contra hn
    exact hw.not_ge (hmax (y := OrderDual.toDual w) hn hw.le)

#print axioms maximal_avoiding

/-- The order-two subgroup of the actual unit complex circle. -/
def signs : Subgroup Circle where
  carrier := {z | z ^ 2 = 1}
  one_mem' := one_pow _
  mul_mem' := fun {x y} hx hy => by
    change x ^ 2 = 1 at hx
    change y ^ 2 = 1 at hy
    change (x * y) ^ 2 = 1
    rw [mul_pow,hx,hy,one_mul]
  inv_mem' := fun {x} hx => by
    change x ^ 2 = 1 at hx
    change x⁻¹ ^ 2 = 1
    rw [inv_pow,hx,inv_one]

def minus : signs := by
  let z : Circle := ⟨-1, by simp [Submonoid.unitSphere]⟩
  refine ⟨z, show z ^ 2 = 1 from Circle.ext ?_⟩
  rw [sq,Circle.coe_mul,Circle.coe_one]
  change (-1 : ℂ) * -1 = 1
  simp

theorem minus_ne : minus.val ≠ 1 := by
  intro h
  have he := congrArg (fun z : Circle => (z : ℂ)) h
  change (-1 : ℂ) = 1 at he
  norm_num at he

abbrev X := ℕ → signs

theorem size : Infinite X := by
  let e (i : ℕ) : X := fun j => if i = j then minus else 1
  apply Infinite.of_injective e
  intro i j h
  by_contra hij
  have hs : minus = (1 : signs) := by simpa [e,Ne.symm hij] using congrFun h i
  exact minus_ne (congrArg Subtype.val hs)

def u : Ultrafilter ℕ := Ultrafilter.of atTop

def l (x : X) : Circle := (u.map fun i => (x i).val).lim

theorem convergence (x : X) :
    Tendsto (fun i => (x i).val) (u : Filter ℕ) (𝓝 (l x)) := by
  unfold Tendsto
  rw [← Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

/-- The ultrafilter character of the product of countably many two-point groups. -/
def evalU : X →* Circle where
  toFun := l
  map_one' := tendsto_nhds_unique (convergence 1) tendsto_const_nhds
  map_mul' x y := tendsto_nhds_unique (convergence (x * y)) ((convergence x).mul (convergence y))

theorem binary (x : X) : (evalU x : ℂ) = 1 ∨ (evalU x : ℂ) = -1 := by
  apply sq_eq_one_iff.mp
  have hx : x * x = 1 := by
    funext i
    apply Subtype.ext
    exact (sq (x i).val).symm.trans (x i).property
  rw [sq,← Circle.coe_mul,← map_mul,hx,map_one,Circle.coe_one]

def prodT : GroupTopology X := ⟨inferInstance,inferInstance⟩

theorem discontinuous : evalU ∉ chars prodT := by
  intro h
  change Continuous evalU at h
  let v : ℕ → X := fun n i => if n < i then minus else 1
  have hv : Tendsto v atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop i).mono fun n hn => by simp [v,not_lt.mpr hn]
  have hc : Tendsto (fun n => evalU (v n)) atTop (𝓝 (1 : Circle)) := by
    simpa [Function.comp_def] using (h.tendsto 1).comp hv
  have hf (n : ℕ) : evalU (v n) = minus.val := by
    apply tendsto_nhds_unique (convergence (v n))
    apply tendsto_const_nhds.congr'
    apply (eventually_gt_atTop n).filter_mono (Ultrafilter.of_le atTop) |>.mono
    intro i hi
    simp [v,hi]
  exact minus_ne (tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun n => (hf n).symm))) hc)

/-- Problem 12 is false, even for an infinite Hausdorff abelian group of exponent two. -/
theorem problem12 :
    ∃ (A : Type) (_ : CommGroup A) (_ : Infinite A) (τ : GroupTopology A),
      @T2Space A τ.toTopologicalSpace ∧ ¬ @DiscreteTopology A τ.toTopologicalSpace ∧
        ∀ ν : GroupTopology A, ν < τ → chars τ ⊂ chars ν := by
  obtain ⟨τ,-,ht,hn,hm,hf⟩ :=
    maximal_avoiding prodT (inferInstance : T2Space X) evalU binary discontinuous
  exact ⟨X,inferInstance,size,τ,ht,hn,fun ν hν =>
    ⟨chars_mono hν.le,fun h => hm (h (hf ν hν))⟩⟩

#print axioms discontinuous
#print axioms problem12

section BallCover
open Metric

/-- Existence of a locally finite covering by open balls. -/
def HasBallCover.{v} (E : Type v) [MetricSpace E] : Prop :=
  ∃ (I : Type v) (c : I → E) (r : I → ℝ), (∀ i, 0 < r i) ∧
    (∀ x, ∃ i, x ∈ ball (c i) (r i)) ∧ LocallyFinite (fun i => ball (c i) (r i))

/-- An intrinsic test on one real function using finite sets of points.
The first inequality is the one-sided form of the 1-Lipschitz condition. -/
def HeightTest (E : Type*) [MetricSpace E] : Prop :=
  ∃ h : E → ℝ, (∀ x, 0 < h x) ∧ (∀ x y, h y ≤ h x + dist x y) ∧
    ∀ x, ∃ ε : ℝ, 0 < ε ∧ ∃ F : Set E, F.Finite ∧
      ∀ y, dist x y < h y + ε → ∃ z ∈ F, h z = h y + dist y z

def EndPoint {E : Type*} [MetricSpace E] (h : E → ℝ) (x : E) : Prop :=
  ∀ y, h y = h x + dist x y → y = x

universe uE
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem height_of_balls (H : HasBallCover E) : HeightTest E := by
  obtain ⟨I,c,r,hr,hc,hl⟩ := H
  have max_at (x : E) : ∃ i, 0 < r i - dist x (c i) ∧
      ∀ j, r j - dist x (c j) ≤ r i - dist x (c i) := by
    obtain ⟨i,hi,hm⟩ := Set.exists_max_image _ (fun j => r j - dist x (c j))
      (hl.point_finite x) (hc x)
    have hp := sub_pos.mpr (mem_ball.mp hi)
    refine ⟨i,hp,fun j => ?_⟩
    by_cases hj : dist x (c j) < r j
    · exact hm j (mem_ball.mpr hj)
    · exact (sub_nonpos.mpr (le_of_not_gt hj)).trans hp.le
  choose a hp hm using max_at
  let h (x : E) := r (a x) - dist x (c (a x))
  have bound (x : E) (i : I) : r i - dist x (c i) ≤ h x := hm x i
  have hval (x : E) : h x = r (a x) - dist x (c (a x)) := rfl
  have lip (x y : E) : h y ≤ h x + dist x y := by
    linarith [bound x (a y), hval y, dist_triangle x y (c (a y))]
  refine ⟨h,hp,lip,fun x => ?_⟩
  obtain ⟨U,hu,hfin⟩ := hl x
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ε,hε,_,hfin.image c,fun y hy => ⟨c (a y), ?_, ?_⟩⟩
  · have hd : dist x (c (a y)) < r (a y) + ε := by
      linarith [dist_triangle x y (c (a y)),hval y]
    obtain ⟨z,hzx,hzc⟩ := exists_dist_lt_lt hε (hr (a y)) hd
    exact ⟨a y, ⟨z,mem_ball.mpr hzc, hs (mem_ball.mpr (by rwa [dist_comm]))⟩, rfl⟩
  · have hh := bound (c (a y)) (a y)
    rw [dist_self,sub_zero] at hh
    exact le_antisymm (lip _ _) (by linarith [hval y])

omit [NormedSpace ℝ E] in
theorem balls_of_height (H : HeightTest E) : HasBallCover E := by
  obtain ⟨h,hp,hl,ht⟩ := H
  let A := {a | EndPoint h a}
  refine ⟨A,Subtype.val,fun a => h a.val,fun a => hp _,?_,?_⟩
  · intro x
    obtain ⟨ε,hε,F,hf,hF⟩ := ht x
    let B := {z ∈ F | h z = h x + dist x z}
    have hb : B.Finite := hf.subset (fun _ hz => hz.1)
    have hn : B.Nonempty := by
      obtain ⟨y,hy,he⟩ := hF x (by rw [dist_self]; exact add_pos (hp _) hε)
      exact ⟨y,hy,he⟩
    obtain ⟨z,hz,hm⟩ := Set.exists_max_image _ h hb hn
    have he : h z = h x + dist x z := hz.2
    have hend : EndPoint h z := by
      intro y hy
      have he' : h y = h x + dist x y := by
        linarith [hl x y,dist_triangle x z y]
      obtain ⟨w,hw,hew⟩ := hF y (by linarith [hp x])
      have hw' : w ∈ B := ⟨hw, by linarith [hl x w,dist_triangle x y w]⟩
      by_contra hn
      linarith [hm w hw',dist_pos.mpr (Ne.symm hn),dist_nonneg (x := y) (y := w)]
    exact ⟨⟨z,hend⟩,mem_ball.mpr (by change dist x z < h z; linarith [hp x])⟩
  · intro x
    obtain ⟨ε,hε,F,hf,hF⟩ := ht x
    refine ⟨ball x ε,ball_mem_nhds x hε,
      (hf.preimage (f := (Subtype.val : A → E)) Subtype.val_injective.injOn).subset ?_⟩
    rintro a ⟨y,hay,hy⟩
    obtain ⟨z,hz,he⟩ := hF a.val (by
      have hyx := mem_ball.mp hy
      rw [dist_comm] at hyx
      linarith [dist_triangle x y a.val,mem_ball.mp hay])
    change a.val ∈ F
    exact (a.property z he) ▸ hz

theorem problem13 (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (¬ HasBallCover E) ↔ ¬ HeightTest E :=
  not_congr ⟨height_of_balls,balls_of_height⟩

#print axioms problem13
end BallCover

section Plane

def expanding (z : ℂ) : ℂ := 2 * z ^ 2 / (‖z‖ : ℂ)

theorem expanding_norm (z : ℂ) : ‖expanding z‖ = 2 * ‖z‖ := by
  by_cases hz : z = 0
  · simp [expanding,hz]
  simp only [expanding,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg
    (norm_nonneg z)]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  field_simp [norm_ne_zero_iff.mpr hz]

theorem expanding_continuous : Continuous expanding := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have h0 : expanding 0 = 0 := by simp [expanding]
    rw [ContinuousAt,h0,tendsto_zero_iff_norm_tendsto_zero]
    simp only [expanding_norm]
    simpa using (continuous_const.mul continuous_norm :
      Continuous (fun z : ℂ => (2 : ℝ) * ‖z‖)).tendsto 0
  · unfold expanding
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hz])

theorem expanding_iterate_norm (n : ℕ) (z : ℂ) :
    ‖expanding^[n] z‖ = 2 ^ n * ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',expanding_norm,ih,pow_succ]
    ring

/-- Only the origin can have its whole forward orbit in the closed unit disk. -/
theorem expanding_isolation (z : ℂ) :
    (∀ n : ℕ, ‖expanding^[n] z‖ ≤ 1) ↔ z = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨n,hg⟩ := pow_unbounded_of_one_lt (1 / ‖z‖) (by norm_num : (1:ℝ) < 2)
    apply not_lt.mpr (h n)
    rw [expanding_iterate_norm]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hg
  · rintro rfl n
    simp [expanding_iterate_norm]

/-- On the boundary the n-th image winds with angular exponent 2^n. -/
theorem expanding_boundary (n : ℕ) (z : Circle) :
    expanding^[n] (z : ℂ) = (2 : ℂ)^n * (z : ℂ) ^ (2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [expanding,expanding_iterate_norm, Circle.norm_coe,mul_one,Complex.ofReal_pow,
      Complex.ofReal_ofNat,ih,Nat.pow_succ,pow_mul,pow_succ]
    field_simp
    ring

theorem exponents_not_periodic (p : ℕ) (hp : 0 < p) :
    ¬ ∀ n : ℕ, 0 < n → (2 : ℕ)^(n+p) = 2^n := by
  intro h
  exact (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (Nat.lt_add_of_pos_right hp :
    1 < 1 + p)).ne (h 1 Nat.one_pos).symm

#print axioms expanding_continuous
#print axioms expanding_isolation
#print axioms expanding_boundary
#print axioms exponents_not_periodic
end Plane
end
end Madrid
