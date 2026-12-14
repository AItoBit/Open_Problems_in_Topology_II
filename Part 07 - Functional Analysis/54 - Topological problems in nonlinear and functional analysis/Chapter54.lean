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

def score (A : ℝ → H) (r : ℝ) (x : H) (t : ℝ) : ℝ :=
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

#print axioms conjecture3_false
#print axioms conjecture2_incidence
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
