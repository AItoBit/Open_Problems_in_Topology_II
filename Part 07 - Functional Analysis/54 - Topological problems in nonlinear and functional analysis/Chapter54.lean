import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Topology.Semicontinuous
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Chapter 54. Connected incidence spaces, selection and critical points. -/
noncomputable section
namespace Ricceri
open Set Topology Filter
open scoped RealInnerProductSpace

section Hyperplane
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The portion of an affine hyperplane in a closed ball, with the weak topology. -/
def weakSlice (T : X →L[ℝ] ℝ) (r R : ℝ) : Set (WeakSpace ℝ X) :=
  {u | T ((toWeakSpace ℝ X).symm u) = r ∧ ‖(toWeakSpace ℝ X).symm u‖ ≤ R}

theorem compact_lsc_minimum {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] (F : Y → ℝ) (hf : LowerSemicontinuous F) :
    ∃ x, ∀ y, F x ≤ F y := by
  let t (y : Y) := F ⁻¹' Iic (F y)
  have h : (⋂ y, t y).Nonempty := by
    apply CompactSpace.iInter_nonempty (fun y => hf.isClosed_preimage (F y))
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨x,_,hx⟩ := s.exists_min_image F hs
      exact ⟨x,mem_iInter₂.mpr hx⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨x,hx⟩ := h
  exact ⟨x,mem_iInter.mp hx⟩

/-- Problem 1. Weak compactness of the slice, weak lower semicontinuity on it,
and a strict boundary gap suffice even without the global growth assumptions. -/
theorem problem1 (J : X → ℝ) (T : X →L[ℝ] ℝ) (hT : T ≠ 0) (r R : ℝ)
    (hc : IsCompact (weakSlice T r R))
    (hl : LowerSemicontinuous (fun u : weakSlice T r R => J ((toWeakSpace ℝ X).symm u.val)))
    (a : X) (ha : T a = r) (haR : ‖a‖ < R)
    (hb : ∀ x : X, T x = r → ‖x‖ = R → J a < J x) :
    ∃ V : Set X, IsClosed V ∧ (∃ L : X →L[ℝ] ℝ, L ≠ 0 ∧ ∃ c, V = {x | L x = c}) ∧
      ∃ x ∈ V, IsLocalMinOn J V x := by
  let a' : weakSlice T r R := ⟨toWeakSpace ℝ X a,ha,haR.le⟩
  letI : Nonempty (weakSlice T r R) := ⟨a'⟩
  letI : CompactSpace (weakSlice T r R) := isCompact_iff_compactSpace.mp hc
  obtain ⟨u,hu⟩ := compact_lsc_minimum _ hl
  let x := (toWeakSpace ℝ X).symm u.val
  have hx : T x = r := u.property.1
  have hlt : ‖x‖ < R := lt_of_le_of_ne u.property.2 (fun he => (hb x hx he).not_ge (hu a'))
  refine ⟨{x | T x = r},isClosed_eq T.continuous continuous_const,⟨T,hT,r,rfl⟩,x,hx,?_⟩
  have hn : {y : X | ‖y‖ < R} ∈ 𝓝 x :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn] with y hy hyR
  exact hu ⟨toWeakSpace ℝ X y,hy,le_of_lt hyR⟩
end Hyperplane

section FixedPointIncidence
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Problem2 (X : Set H) (f : X → X) : Prop :=
  ∃ α : X → ℝ, Continuous α ∧
    ¬ IsPreconnected {p : X × H | ⟪(f p.1 : H) - p.1.val,p.2⟫ = α p.1}

/-- Problem 2 as printed includes a singleton. Its incidence set for the
identity is either the whole product or empty, for every choice of α. -/
theorem problem2_false :
    ¬ ∀ (n : ℕ), 2 ≤ n →
      ∀ X : Set (EuclideanSpace ℝ (Fin n)), X.Nonempty → IsCompact X → Convex ℝ X →
      ∀ f : X → X, Continuous f → Problem2 X f := by
  intro h
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  let x : X := ⟨0,rfl⟩
  have hc : Convex ℝ X := convex_singleton _
  obtain ⟨α,_,hn⟩ := h 2 le_rfl X ⟨0,rfl⟩ isCompact_singleton hc id continuous_id
  haveI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  haveI : PreconnectedSpace (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  have ha (y : X) : α y = α x := congrArg α (Subtype.ext y.property)
  apply hn
  by_cases he : 0 = α x
  · simpa [ha,← he] using (isPreconnected_univ (α := X × EuclideanSpace ℝ (Fin 2)))
  · simpa [ha,he] using (isPreconnected_empty (α := X × EuclideanSpace ℝ (Fin 2)))

/-- The non-singleton construction for Problem 2, given a fixed point. -/
theorem problem2_of_fixed_point {X : Set H} [Nontrivial X] (f : X → X) (hf : Continuous f)
    (a : X) (ha : f a = a) : Problem2 X f := by
  by_cases he : ∀ x, f x = x
  · obtain ⟨u,v,hn⟩ := exists_pair_ne X
    let α (x : X) := dist x u * dist x v
    refine ⟨α,by unfold α; fun_prop,?_⟩
    intro hs
    let U := {p : X × H | p.1 ≠ v}
    let V := {p : X × H | p.1 ≠ u}
    have cover (p : X × H) : p ∈ U ∪ V := by
      by_cases hp : p.1 = v
      · exact Or.inr (show p.1 ≠ u by rw [hp]; exact hn.symm)
      · exact Or.inl hp
    obtain ⟨p,hp,hU,hV⟩ := hs U V (isOpen_ne_fun continuous_fst continuous_const)
      (isOpen_ne_fun continuous_fst continuous_const) (fun p _ => cover p)
      ⟨(u,0),by simp [α],hn⟩ ⟨(v,0),by simp [α],hn.symm⟩
    change ⟪(f p.1 : H) - p.1.val,p.2⟫ = dist p.1 u * dist p.1 v at hp
    rw [he,sub_self,inner_zero_left] at hp
    exact (mul_ne_zero (dist_ne_zero.mpr hV) (dist_ne_zero.mpr hU)) hp.symm
  push_neg at he
  obtain ⟨b,hb⟩ := he
  let d (x : X) := (f x : H) - x.val
  let α (x : X) := Real.sqrt ‖d x‖
  have hα : Continuous α := by unfold α d; fun_prop
  have ha0 : α a = 0 := by simp [α,d,ha]
  have hb0 : d b ≠ 0 := sub_ne_zero.mpr (fun he => hb (Subtype.ext he))
  have hbpos : 0 < α b := Real.sqrt_pos.mpr (norm_pos_iff.mpr hb0)
  let y := (α b / ⟪d b,d b⟫) • d b
  have hy : ⟪d b,y⟫ = α b := by
    rw [show y = _ from rfl,inner_smul_right,div_mul_cancel₀ _ (real_inner_self_pos.mpr hb0).ne']
  refine ⟨α,hα,?_⟩
  intro hs
  let U := {p : X × H | α p.1 * ‖p.2‖ < 1}
  let V := {p : X × H | 0 < α p.1}
  have cover (p : X × H) : p ∈ U ∪ V := by
    rcases (Real.sqrt_nonneg ‖d p.1‖).eq_or_lt with hp|hp
    · change 0 = α p.1 at hp
      exact Or.inl (show α p.1 * ‖p.2‖ < 1 by rw [← hp,zero_mul]; norm_num)
    · exact Or.inr hp
  obtain ⟨p,hp,hU,hV⟩ := hs U V
    (isOpen_lt ((hα.comp continuous_fst).mul continuous_snd.norm) continuous_const)
    (isOpen_lt continuous_const (hα.comp continuous_fst)) (fun p _ => cover p)
    ⟨(a,0),by simp [ha0],by simp [U]⟩ ⟨(b,y),hy,hbpos⟩
  change ⟪d p.1,p.2⟫ = α p.1 at hp
  have hle := real_inner_le_norm (d p.1) p.2
  rw [hp,← Real.sq_sqrt (norm_nonneg (d p.1))] at hle
  change α p.1 ≤ α p.1 ^ 2 * ‖p.2‖ at hle
  change α p.1 * ‖p.2‖ < 1 at hU
  change 0 < α p.1 at hV
  linarith [mul_lt_mul_of_pos_left hU hV]

/-- On a non-singleton convex domain the construction is equivalent to fixed
point existence. If the displacement never vanishes, orthogonal correction
retracts the entire product onto the incidence set. -/
theorem problem2_iff_fixed_point {X : Set H} [Nontrivial X] (hX : Convex ℝ X)
    (f : X → X) (hf : Continuous f) : Problem2 X f ↔ ∃ x, f x = x := by
  refine ⟨?_,fun ⟨x,hx⟩ => problem2_of_fixed_point f hf x hx⟩
  rintro ⟨α,hα,hdis⟩
  by_contra hn
  let d (x : X) := (f x : H) - x.val
  have hd : Continuous d := by unfold d; fun_prop
  have hne (x : X) : ⟪d x,d x⟫ ≠ 0 :=
    (real_inner_self_pos.mpr (sub_ne_zero.mpr (fun he => hn ⟨x,Subtype.ext he⟩) :
      d x ≠ 0)).ne'
  let P (p : X × H) : X × H :=
    (p.1,p.2 + ((α p.1 - ⟪d p.1,p.2⟫) / ⟪d p.1,d p.1⟫) • d p.1)
  have hc : Continuous P := by
    unfold P
    fun_prop (disch := exact fun p => hne p.1)
  have him : {p : X × H | ⟪d p.1,p.2⟫ = α p.1} = range P := by
    ext p
    constructor
    · intro hp
      change ⟪d p.1,p.2⟫ = α p.1 at hp
      exact ⟨p,by simp [P,hp]⟩
    · rintro ⟨q,rfl⟩
      simp only [mem_setOf_eq,P,inner_add_right,inner_smul_right,div_mul_cancel₀ _ (hne _)]
      ring
  haveI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX.isPreconnected
  haveI : PreconnectedSpace H := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  apply hdis
  change IsPreconnected {p : X × H | ⟪d p.1,p.2⟫ = α p.1}
  rw [him]
  exact isPreconnected_range hc
end FixedPointIncidence

section Critical
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At points outside C keep the usual neighborhoods. Make C discrete and open. -/
def isolate (C : Set X) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, x ∉ C → U ∈ 𝓝 x
  isOpen_univ := fun _ _ _ => univ_mem
  isOpen_inter := fun _ _ h k x hx hc => inter_mem (h x hx.1 hc) (k x hx.2 hc)
  isOpen_sUnion := by
    intro S h x hx hc
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp hx
    exact mem_of_superset (h U hu x hx hc) (subset_sUnion_of_mem hu)

def Gateaux (J : X → ℝ) (D : X → X →L[ℝ] ℝ) : Prop :=
  ∀ x y, Tendsto (fun t : ℝ => (J (x + t • y) - J x) / t) (𝓝[>] 0) (𝓝 (D x y))

theorem problem5 {J : X → ℝ} {D : X → X →L[ℝ] ℝ} (hd : Gateaux J D) :
    ∃ τ : TopologicalSpace X, ∀ x, @IsLocalMin X ℝ τ _ J x ↔ D x = 0 := by
  let C := {x | D x = 0}
  refine ⟨isolate C,fun x => ⟨?_,?_⟩⟩
  · intro hm
    by_contra hn
    obtain ⟨U,hU,ho,hx⟩ := @mem_nhds_iff X (isolate C) x {y | J x ≤ J y} |>.mp hm
    have hu : U ∈ 𝓝 x := ho x hx hn
    have pos (y : X) : 0 ≤ D x y := by
      apply ge_of_tendsto (hd x y)
      have ht : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ => x + t • y) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      filter_upwards [ht hu,self_mem_nhdsWithin] with t htu hp
      exact div_nonneg (sub_nonneg.mpr (hU htu)) (le_of_lt hp)
    apply hn
    ext y
    have hh := pos (-y)
    rw [map_neg] at hh
    exact le_antisymm (neg_nonneg.mp hh) (pos y)
  · intro hx
    have ho : @IsOpen X (isolate C) {x} := by
      intro y hy hn
      rw [mem_singleton_iff] at hy
      exact (hn (hy.symm ▸ hx)).elim
    exact mem_of_superset (@IsOpen.mem_nhds _ (isolate C) _ _ ho (mem_singleton x))
      (fun y hy => by rw [mem_singleton_iff] at hy; subst y; exact (le_rfl : J x ≤ J x))
end Critical

section Selection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def score {T : Type} (A : T → H) (r : ℝ) (x : H) (t : T) : ℝ :=
  ⟪A t,x⟫ - r * ‖A t‖ * ‖x‖

/-- A continuous selector must point along some arbitrarily large positive
multiple of the chosen vector. -/
theorem selector_unbounded (A : ℝ → H) (ha : Continuous A)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, 1/2 ≤ ‖A t‖ ^ 2)
    (r : ℝ) (hr : r < 1) (g : H → ℝ) (hg : Continuous g)
    (hi : ∀ x, g x ∈ Icc (0 : ℝ) 1) (M : ℝ) :
    ∃ x, M < score A r x (g x) := by
  let c := (1-r)/2
  have hc : 0 < c := by unfold c; linarith
  let R := (|M|+1)/c
  have hrp : 0 < R := by unfold R; positivity
  let f (t : ℝ) := g (R • A t) - t
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : 0 ≤ f 0 := by simpa [f] using (hi (R • A 0)).1
  have h1 : f 1 ≤ 0 := sub_nonpos.mpr (hi _).2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn ⟨h1,h0⟩
  have hgt : g (R • A t) = t := sub_eq_zero.mp he
  refine ⟨R • A t,?_⟩
  rw [hgt,score,inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,abs_of_pos hrp]
  have hlt : M < R*c := by
    rw [show R = (|M|+1)/c from rfl,div_mul_cancel₀ _ hc.ne']
    linarith [le_abs_self M]
  have hm := mul_le_mul_of_nonneg_left (hl t ht) (show 0 ≤ R*(1-r) by
    exact mul_nonneg hrp.le (sub_nonneg.mpr hr.le))
  unfold c at hlt
  linarith

/-- Counterexample to Conjecture 3 from any two orthonormal vectors. -/
theorem conjecture3_false (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0) :
    ∃ A : ℝ → H, Continuous A ∧
      (∀ x, ∃ t ∈ Icc (0 : ℝ) 1, score A (1/2) x t ≤ 0) ∧
      ∀ r : ℝ, r < 1 → ∀ g : H → ℝ, Continuous g →
        (∀ x, g x ∈ Icc (0 : ℝ) 1) → ∀ M, ∃ x, M < score A r x (g x) := by
  let A (t : ℝ) := (1-2*t) • u + (1-|1-2*t|) • v
  have ha : Continuous A := by unfold A; fun_prop
  have hl (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : 1/2 ≤ ‖A t‖^2 := by
    let a := 1-2*t
    change 1/2 ≤ ‖a • u + (1-|a|) • v‖^2
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,inner_smul_right,inner_smul_left,
      real_inner_self_eq_norm_sq,hu,hv,ho,real_inner_comm u v,starRingEnd_apply,
      star_trivial]
    nlinarith [sq_abs a,sq_nonneg (|a| - 1/2)]
  refine ⟨A,ha,?_,fun r hr g hg hi M => selector_unbounded A ha hl r hr g hg hi M⟩
  intro x
  have h0 : A 0 = u := by simp [A]
  have h1 : A 1 = -u := by norm_num [A]
  by_cases hx : ⟪u,x⟫ ≤ 0
  · refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    rw [score,h0,hu]
    linarith [norm_nonneg x]
  · refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
    rw [score,h1,inner_neg_left,norm_neg,hu]
    linarith [norm_nonneg x]

/-- The assertion of Conjecture 3 for a fixed space. Finiteness of the two
suprema means boundedness above of the corresponding sets of real numbers. -/
def Conjecture3 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ A : unitInterval → H, Continuous A →
    (∃ r ∈ Ioo (0 : ℝ) 1, BddAbove (range fun x => ⨅ t, score A r x t)) →
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ g : H → unitInterval, Continuous g ∧
      BddAbove (range fun x => score A r x (g x))

/-- The conjecture fails in every infinite-dimensional real Hilbert space. -/
theorem conjecture3_fails_in [CompleteSpace H] (hd : ¬ FiniteDimensional ℝ H) :
    ¬ Conjecture3 H := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℝ H
  haveI : Nontrivial w := by
    by_contra hn
    letI := not_nontrivial_iff_subsingleton.mp hn
    letI := Fintype.ofFinite w
    exact hd (FiniteDimensional.of_fintype_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨i,j,hij⟩ := exists_pair_ne w
  obtain ⟨A,hA,hsmall,hlarge⟩ := conjecture3_false (b i) (b j)
    (b.orthonormal.norm_eq_one i) (b.orthonormal.norm_eq_one j)
    (b.orthonormal.inner_eq_zero hij)
  let B : unitInterval → H := fun t => A t
  have hB : Continuous B := hA.comp continuous_subtype_val
  have hbound : BddAbove (range fun x => ⨅ t, score B (1/2) x t) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,ht,htx⟩ := hsmall x
    have hc : Continuous (score B (1/2) x) := by
      unfold score
      fun_prop
    exact (ciInf_le (isCompact_range hc).bddBelow ⟨t,ht⟩).trans htx
  intro h
  obtain ⟨r,hr,g,hg,M,hM⟩ := h B hB ⟨1/2, by norm_num, hbound⟩
  obtain ⟨x,hx⟩ := hlarge r hr.2 (fun x => g x) (continuous_subtype_val.comp hg)
    (fun x => (g x).property) M
  exact hx.not_ge (hM (mem_range_self x))

/-- An unconditional refutation at the chapter's exact quantifiers, witnessed
by the real square-summable sequences. -/
theorem conjecture3_counterexample :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
      ¬ FiniteDimensional ℝ H → Conjecture3 H := by
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hd : ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) := by
    intro h
    exact Infinite.not_finite b.orthonormal.linearIndependent.finite
  exact fun h => conjecture3_fails_in hd (h ℓ²(ℕ, ℝ) hd)
end Selection

section Incidence
variable {X E : Type} [TopologicalSpace X] [PreconnectedSpace X]
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- A connected base of equations with a continuous section of constants.
No continuity of the evaluation map is required. -/
theorem conjecture2_incidence (S : Set E) (r : X → ℝ) (hr : Continuous r)
    (ev : X → E →ₗ[ℝ] ℝ) (c : ℝ → E) (hc : Continuous c)
    (he : ∀ x a, ev x (c a) = a) (hs : ∀ a, c a ∈ S)
    (hseg : ∀ f ∈ S, ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, (1-t) • f + t • c a ∈ S) :
    IsPreconnected {p : E × X | p.1 ∈ S ∧ ev p.2 p.1 = r p.2} := by
  let T := {p : E × X | p.1 ∈ S ∧ ev p.2 p.1 = r p.2}
  let graph (x : X) := (c (r x),x)
  have hg : IsPreconnected (range graph) :=
    isPreconnected_range ((hc.comp hr).prodMk continuous_id)
  have sub : range graph ⊆ T := by
    rintro _ ⟨x,rfl⟩
    exact ⟨hs _,he _ _⟩
  have link (p : E × X) (hp : p ∈ T) :
      ∃ U ⊆ T, p ∈ U ∧ graph p.2 ∈ U ∧ IsPreconnected U := by
    let l (t : ℝ) := ((1-t) • p.1 + t • c (r p.2), p.2)
    have h : Continuous l := by unfold l; fun_prop
    refine ⟨l '' Icc (0 : ℝ) 1,?_,⟨0,left_mem_Icc.mpr zero_le_one,by simp [l]⟩,
      ⟨1,right_mem_Icc.mpr zero_le_one,by simp [l,graph]⟩,
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image l h.continuousOn⟩
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hseg _ hp.1 _ _ ht,?_⟩
    change ev p.2 ((1-t) • p.1 + t • c (r p.2)) = r p.2
    rw [map_add,map_smul,map_smul,hp.2,he,smul_eq_mul,smul_eq_mul]
    ring
  apply isPreconnected_of_forall_pair
  intro p hp q hq
  obtain ⟨U,hu,hp',hpu,huc⟩ := link p hp
  obtain ⟨V,hv,hq',hqv,hvc⟩ := link q hq
  exact ⟨(range graph ∪ U) ∪ V,union_subset (union_subset sub hu) hv,
    Or.inl (Or.inr hp'),Or.inr hq',
    (hg.union _ (mem_range_self p.2) hpu huc).union _ (Or.inl (mem_range_self q.2)) hqv hvc⟩
end Incidence

section LipschitzIncidence
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The chapter's Λε. The metric inequality is the Lipschitz bound in the
second argument, with the same bound for every first argument. -/
def Lambda (X : Set H) (ε : ℝ) : Set (X × H → ℝ) :=
  {φ | Continuous φ ∧ ∀ (x : X) (y z : H), dist (φ (x,y)) (φ (x,z)) ≤ ε * dist y z}

/-- Preconnectedness in the product of the relative strongest vector
topology on Λε and the ordinary topology on X × H. -/
def IncidencePreconnected (X : Set H) (f : X → X) (ε : ℝ) : Prop :=
  letI : TopologicalSpace (X × H → ℝ) := moduleTopology ℝ _
  IsPreconnected {p : Lambda X ε × (X × H) |
    ⟪(f p.2.1 : H) - p.2.1.val,p.2.2⟫ = p.1.val p.2}

/-- Conjecture 2 has the opposite answer for every nonnegative tolerance.
Compactness and the dimension restriction are unnecessary. -/
theorem conjecture2_preconnected (X : Set H) (hX : Convex ℝ X)
    (f : X → X) (hf : Continuous f) (ε : ℝ) (hε : 0 ≤ ε) :
    IncidencePreconnected X f ε := by
  letI : PreconnectedSpace H := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  letI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX.isPreconnected
  letI : TopologicalSpace (X × H → ℝ) := moduleTopology ℝ _
  letI : ContinuousAdd (X × H → ℝ) := ModuleTopology.continuousAdd ℝ _
  letI : ContinuousSMul ℝ (X × H → ℝ) := ModuleTopology.continuousSMul ℝ _
  let r (b : X × H) := ⟪(f b.1 : H) - b.1.val,b.2⟫
  have hr : Continuous r := by unfold r; fun_prop
  let ev (b : X × H) : (X × H → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj b
  let c (a : ℝ) : X × H → ℝ := fun _ => a
  have hc : Continuous c := by
    have eq : c = fun a : ℝ => a • c 1 := by
      funext a b
      change a = a * 1
      exact (mul_one a).symm
    rw [eq]
    exact continuous_id.smul continuous_const
  have hs (a : ℝ) : c a ∈ Lambda X ε := by
    refine ⟨continuous_const,?_⟩
    intro x y z
    rw [show c a (x,y) = c a (x,z) from rfl,dist_self]
    exact mul_nonneg hε dist_nonneg
  have seg (φ : X × H → ℝ) (hφ : φ ∈ Lambda X ε) (a t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1-t) • φ + t • c a ∈ Lambda X ε := by
    refine ⟨?_,?_⟩
    · change Continuous (fun b => (1-t) * φ b + t * a)
      exact (continuous_const.mul hφ.1).add continuous_const
    intro x y z
    change dist ((1-t) * φ (x,y) + t * a) ((1-t) * φ (x,z) + t * a) ≤ _
    rw [dist_add_right,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),
      ← Real.dist_eq]
    exact (mul_le_of_le_one_left dist_nonneg (sub_le_self 1 ht.1)).trans (hφ.2 x y z)
  let emb : Lambda X ε × (X × H) → (X × H → ℝ) × (X × H) := Prod.map Subtype.val id
  have hemb : IsInducing emb := IsInducing.subtypeVal.prodMap IsInducing.id
  have himage : emb '' {p | r p.2 = p.1.val p.2} =
      {p | p.1 ∈ Lambda X ε ∧ ev p.2 p.1 = r p.2} := by
    ext p
    constructor
    · rintro ⟨⟨φ,b⟩,hp,rfl⟩
      exact ⟨φ.property,Eq.symm hp⟩
    · rintro ⟨hp,he⟩
      exact ⟨(⟨p.1,hp⟩,p.2),Eq.symm he,rfl⟩
  change IsPreconnected {p : Lambda X ε × (X × H) | r p.2 = p.1.val p.2}
  apply hemb.isPreconnected_image.mp
  rw [himage]
  exact conjecture2_incidence _ r hr ev c hc (fun _ _ => rfl) hs seg

/-- In particular, the disconnectedness assertion cannot hold for all
sufficiently small positive tolerances, even on the closed unit disk. -/
theorem conjecture2_false :
    ¬ ∀ (n : ℕ), 2 ≤ n →
      ∀ X : Set (EuclideanSpace ℝ (Fin n)), X.Nonempty → IsCompact X → Convex ℝ X →
      ∀ f : X → X, Continuous f → ∃ δ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) δ,
        ¬ IncidencePreconnected X f ε := by
  intro h
  let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hx : X.Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have hc : Convex ℝ X := convex_closedBall _ _
  obtain ⟨δ,hδ,he⟩ := h 2 le_rfl X hx (isCompact_closedBall _ _) hc id continuous_id
  exact he (δ/2) ⟨by linarith,by linarith⟩
    (conjecture2_preconnected X hc id continuous_id _ (by linarith))
end LipschitzIncidence

section Fibers
variable {X Y : Type} [TopologicalSpace X] [T1Space X]

def SmallFiber (f : X → Y) (A : Set X) (y : Y) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, f a = y → f b = y → f c = y → a = b ∨ a = c ∨ b = c

theorem fiber_piece (f : X → Y) (y : Y)
    (h : ∀ a, ∃ U, IsOpen U ∧ a ∈ U ∧ SmallFiber f U y)
    (S : Set X) (hs : IsPreconnected S) (hf : ∀ x ∈ S, f x = y) : S.Subsingleton := by
  intro a ha b hb
  by_contra hn
  obtain ⟨U,hu,hau,hl⟩ := h a
  have hex : ∃ V, IsOpen V ∧ a ∈ V ∧ ∀ c ∈ S, c ∈ V → a = c := by
    by_cases he : ∃ d ∈ S, d ∈ U ∧ d ≠ a
    · obtain ⟨d,hd,hdu,hda⟩ := he
      refine ⟨U \ {d},hu.sdiff isClosed_singleton,⟨hau,hda.symm⟩,?_⟩
      intro c hc hcv
      rcases hl a hau d hdu c hcv.1 (hf a ha) (hf d hd) (hf c hc) with hh|hh|hh
      · exact (hda hh.symm).elim
      · exact hh
      · exact (hcv.2 hh.symm).elim
    · exact ⟨U,hu,hau,fun c hc hcu => by_contra fun hh => he ⟨c,hc,hcu,Ne.symm hh⟩⟩
  obtain ⟨V,hv,hav,ho⟩ := hex
  have cover : S ⊆ V ∪ {a}ᶜ := by
    intro x _
    by_cases hx : x = a
    · exact Or.inl (hx.symm ▸ hav)
    · exact Or.inr hx
  obtain ⟨x,hx,hxv,hxa⟩ := hs V {a}ᶜ hv isClosed_singleton.isOpen_compl cover
    ⟨a,ha,hav⟩ ⟨b,hb,Ne.symm hn⟩
  exact hxa (ho _ hx hxv).symm

/-- Two preconnected pieces per fiber suffice in any T1 domain. -/
theorem problem6 (f : X → Y) (y : Y)
    (h : ∀ a, ∃ U, IsOpen U ∧ a ∈ U ∧ SmallFiber f U y)
    (S T : Set X) (hs : IsPreconnected S) (ht : IsPreconnected T)
    (he : {x | f x = y} = S ∪ T) : SmallFiber f univ y := by
  have u := fiber_piece f y h S hs (fun x hx =>
    show x ∈ {x | f x = y} by rw [he]; exact Or.inl hx)
  have v := fiber_piece f y h T ht (fun x hx =>
    show x ∈ {x | f x = y} by rw [he]; exact Or.inr hx)
  have cover (x : X) (hx : f x = y) : x ∈ S ∨ x ∈ T := by
    change x ∈ S ∪ T
    rw [← he]
    exact hx
  intro a _ b _ c _ ha hb hc
  rcases cover _ ha with ha|ha <;> rcases cover _ hb with hb|hb <;>
    rcases cover _ hc with hc|hc <;>
    first | exact Or.inl (u ha hb) | exact Or.inl (v ha hb)
          | exact Or.inr (Or.inl (u ha hc)) | exact Or.inr (Or.inl (v ha hc))
          | exact Or.inr (Or.inr (u hb hc)) | exact Or.inr (Or.inr (v hb hc))
end Fibers

#print axioms problem1
#print axioms problem2_false
#print axioms problem2_of_fixed_point
#print axioms problem2_iff_fixed_point
#print axioms conjecture3_false
#print axioms conjecture3_fails_in
#print axioms conjecture3_counterexample
#print axioms conjecture2_incidence
#print axioms conjecture2_preconnected
#print axioms conjecture2_false
#print axioms problem5
#print axioms problem6

section Detour
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]

/-- Problem 8. The noncritical set is preconnected in any topology admitting
the affine lines, provided arbitrarily small translations clear each segment. -/
theorem problem8_detour (D : X → X →L[ℝ] ℝ) (hd : Continuous D)
    (j : X → Y) (hj : ∀ a b : X, Continuous fun t : ℝ => j (a + t • b))
    (clear : ∀ a b : X, ∀ δ : ℝ, 0 < δ → ∃ z : X, ‖z‖ < δ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < D ((a + z) + t • (b - a)) z) :
    IsPreconnected (j '' {x | D x ≠ 0}) := by
  let S := {x | D x ≠ 0}
  have op : IsOpen S := isOpen_ne_fun hd continuous_const
  let seg (a z : X) := (fun t : ℝ => j (a + t • z)) '' Icc (0 : ℝ) 1
  have seg_pre (a z : X) : IsPreconnected (seg a z) :=
    isPreconnected_Icc.image _ (hj a z).continuousOn
  have start (a z : X) : j a ∈ seg a z :=
    ⟨0,left_mem_Icc.mpr zero_le_one,by simp⟩
  have finish (a z : X) : j (a+z) ∈ seg a z :=
    ⟨1,right_mem_Icc.mpr zero_le_one,by simp⟩
  have leg (a z : X) (r : ℝ) (hr : ‖z‖ < r) (ha : Metric.ball a r ⊆ S) :
      seg a z ⊆ j '' S := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨_,ha ?_,rfl⟩
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hr
  apply isPreconnected_of_forall_pair
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  obtain ⟨r,hr,hra⟩ := Metric.isOpen_iff.mp op a ha
  obtain ⟨s,hs,hsb⟩ := Metric.isOpen_iff.mp op b hb
  obtain ⟨z,hz,hD⟩ := clear a b _ (lt_min hr hs)
  have mid : seg (a+z) (b-a) ⊆ j '' S := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,fun he => (hD t ht).ne (by rw [he]; rfl),rfl⟩
  have end_mid : j (b+z) ∈ seg (a+z) (b-a) := by
    convert finish (a+z) (b-a) using 2
    abel
  refine ⟨(seg a z ∪ seg (a+z) (b-a)) ∪ seg b z,
    union_subset (union_subset (leg a z r (lt_min_iff.mp hz).1 hra) mid)
      (leg b z s (lt_min_iff.mp hz).2 hsb),
    Or.inl (Or.inl (start a z)),Or.inr (start b z),?_⟩
  exact ((seg_pre a z).union _ (finish a z) (start (a+z) _) (seg_pre _ _)).union _
    (Or.inr end_mid) (finish b z) (seg_pre _ _)

end Detour
#print axioms problem8_detour
end Ricceri
