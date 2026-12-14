import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Dimension in Gromov–Hausdorff space, Chapter 56, Question 9.3

Finite open refinements of multiplicity at most n+1 are used for Lebesgue
covering dimension. At a fixed mesh we use covers with a uniform positive
Lebesgue number. Their sets may be arbitrary because interiors still cover.
-/

open Set Metric GromovHausdorff

namespace TopologyII.BoundedDimension

universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- At most n+1 different indices occur over any point. -/
def LowOrder {T : Type*} {I : Type} (V : I → Set T) (n : ℕ) : Prop :=
  ∀ x : T, ∀ e : Fin (n+2) → I, Function.Injective e → ¬ ∀ i, x ∈ V (e i)

/-- Covering dimension at most n on a compact space. We allow all open
covers in the premise since every cover has a finite subcover. -/
def DimLE (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ U : Set (Set X), (∀ A ∈ U, IsOpen A) → univ ⊆ ⋃₀ U →
    ∃ (I : Type) (_ : Finite I) (V : I → Set X),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧ LowOrder V n ∧
        ∀ i, ∃ A ∈ U, V i ⊆ A

/-- A finite cover with uniform slack in both radius bounds. -/
def Mesh (X : Type*) [MetricSpace X] (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (V : I → Set X) (r b : ℝ),
    0 < r ∧ b < ε ∧ (∀ x, ∃ i, ball x r ⊆ V i) ∧ LowOrder V n ∧
      ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist x y ≤ b

theorem DimLE.mesh [CompactSpace X] {n} (h : DimLE X n) {ε : ℝ} (ep : 0 < ε) :
    Mesh X n ε := by
  let U := range (fun x : X => ball x (ε/3))
  have op : ∀ A ∈ U, IsOpen A := by rintro _ ⟨x,rfl⟩; exact isOpen_ball
  have cov : univ ⊆ ⋃₀ U := fun x _ =>
    mem_sUnion.mpr ⟨_,mem_range_self x,mem_ball_self (by linarith)⟩
  obtain ⟨I,fin,V,ov,cv,low,sub⟩ := h U op cov
  obtain ⟨r,rp,L⟩ := lebesgue_number_lemma_of_metric isCompact_univ ov
    (fun x _ => mem_iUnion.mpr (cv x))
  refine ⟨I,fin,V,r,2*(ε/3),rp,by linarith,fun x => L x trivial,low,?_⟩
  intro i x hx y hy
  obtain ⟨_,⟨c,rfl⟩,s⟩ := sub i
  have l := mem_ball.mp (s hx)
  have m := mem_ball.mp (s hy)
  linarith [dist_triangle_right x y c]

theorem dim_iff_mesh [CompactSpace X] [Nonempty X] (n : ℕ) :
    DimLE X n ↔ ∀ k : ℕ, Mesh X n (1 / (k + 1 : ℝ)) := by
  constructor
  · intro h k
    exact h.mesh (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos))
  intro h U op cov
  obtain ⟨δ,dp,L⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ op cov
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt dp
  obtain ⟨I,fin,V,r,b,rp,bp,B,low,diam⟩ := h k
  refine ⟨I,fin,fun i => interior (V i),fun _ => isOpen_interior,?_,?_,?_⟩
  · intro x
    obtain ⟨i,sub⟩ := B x
    exact ⟨i,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds x rp) sub)⟩
  · intro x e inj bad
    exact low x e inj fun i => interior_subset (bad i)
  · intro i
    by_cases ne : (V i).Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨A,a,sub⟩ := L x trivial
      exact ⟨A,a,fun y hy => sub (mem_ball.mpr
        ((diam i y (interior_subset hy) x hx).trans_lt (bp.trans hk)))⟩
    · obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨A,a,_⟩ := L x trivial
      exact ⟨A,a,fun y hy => (ne ⟨y,interior_subset hy⟩).elim⟩

/-- No continuity of the approximate isometry is needed. -/
theorem Mesh.transfer {n : ℕ} {ε : ℝ} (h : Mesh X n ε) :
    ∃ δ > 0, ∀ (T : Type v) [MetricSpace T] (f : T → X),
      (∀ a b, dist (f a) (f b) ≤ dist a b + δ) →
      (∀ a b, dist a b ≤ dist (f a) (f b) + δ) → Mesh T n ε := by
  obtain ⟨I,fin,V,r,b,rp,bp,B,low,diam⟩ := h
  let δ := min (r/2) ((ε-b)/2)
  have dp : 0 < δ := lt_min (half_pos rp) (half_pos (sub_pos.mpr bp))
  have small : δ ≤ r/2 := min_le_left _ _
  have gap : δ ≤ (ε-b)/2 := min_le_right _ _
  refine ⟨δ,dp,?_⟩
  intro T _ f upper lower
  refine ⟨I,fin,fun i => f ⁻¹' V i,r/2,b+δ,half_pos rp,by linarith,?_,?_,?_⟩
  · intro x
    obtain ⟨i,sub⟩ := B (f x)
    refine ⟨i,fun y hy => sub (mem_ball.mpr ?_)⟩
    linarith [mem_ball.mp hy,upper y x]
  · exact fun x e inj bad => low (f x) e inj bad
  · exact fun i x hx y hy => (lower x y).trans
      (add_le_add_right (diam i (f x) hx (f y) hy) δ)

/-- A directed approximate isometry obtained from a common Hausdorff realization. -/
theorem approximate (p q : GHSpace) {δ : ℝ} (close : dist q p < δ/2) :
    ∃ f : q.Rep → p.Rep, (∀ a b, dist (f a) (f b) ≤ dist a b + δ) ∧
       ∀ a b, dist a b ≤ dist (f a) (f b) + δ := by
  obtain ⟨u,v,iu,iv,eq⟩ := ghDist_eq_hausdorffDist q.Rep p.Rep
  rw [dist_ghDist,eq] at close
  have pair : ∀ a, ∃ b, dist (u a) (v b) < δ/2 := by
    intro a
    obtain ⟨_,⟨b,rfl⟩,bound⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self a)
      close (hausdorffEdist_ne_top_of_nonempty_of_bounded (range_nonempty u)
        (range_nonempty v) (isCompact_range iu.continuous).isBounded
        (isCompact_range iv.continuous).isBounded)
    exact ⟨b,bound⟩
  choose f hf using pair
  refine ⟨f,?_,?_⟩
  · intro a b
    rw [← iv.dist_eq,← iu.dist_eq a b]
    have left := dist_triangle (v (f a)) (u a) (v (f b))
    rw [dist_comm (v (f a)) (u a)] at left
    linarith [hf a,hf b,dist_triangle (u a) (u b) (v (f b))]
  · intro a b
    rw [← iu.dist_eq,← iv.dist_eq (f a) (f b)]
    have right := dist_triangle (v (f a)) (v (f b)) (u b)
    rw [dist_comm (v (f b)) (u b)] at right
    linarith [hf a,hf b,dist_triangle (u a) (v (f a)) (u b)]

theorem mesh_open (n : ℕ) (ε : ℝ) :
    IsOpen {p : GHSpace | Mesh p.Rep n ε} := by
  refine Metric.isOpen_iff.mpr fun p hp => ?_
  obtain ⟨δ,dp,trans⟩ := Mesh.transfer (show Mesh p.Rep n ε from hp)
  refine ⟨δ/2,half_pos dp,fun q hq => ?_⟩
  obtain ⟨f,up,lo⟩ := approximate p q (mem_ball.mp hq)
  exact trans q.Rep f up lo

/-- Chapter 56, Question 9.3. The indicated subspace is Gδ. -/
theorem dimension_sublevel (n : ℕ) : IsGδ {p : GHSpace | DimLE p.Rep n} := by
  have eq : {p : GHSpace | DimLE p.Rep n} =
      ⋂ k : ℕ, {p : GHSpace | Mesh p.Rep n (1 / (k + 1 : ℝ))} := by
    ext p
    rw [mem_iInter]
    exact dim_iff_mesh n
  rw [eq]
  exact IsGδ.iInter (fun k => (mesh_open _ _).isGδ)

section AlmostConvex

/-- Global definition on p. 621. -/
def AlmostConvex (A : Type*) [MetricSpace A] : Prop :=
  ∀ x y : A, ∀ s t : ℝ, 0 < s → 0 < t → dist x y < s + t →
    ∃ z, dist x z < s ∧ dist z y < t

/-- Retraction onto the embedded copy from an open neighborhood, expressed
in coordinates of the original space A. -/
def MetricANR (A : Type*) [TopologicalSpace A] : Prop :=
  ∀ (T : Type v) [MetricSpace T] (e : A → T), Topology.IsEmbedding e →
    ∃ U : Set T, IsOpen U ∧ range e ⊆ U ∧
      ∃ r : U → A, Continuous r ∧ ∀ a, ∀ h : e a ∈ U, r ⟨e a,h⟩ = a

theorem finite_anr (A : Type*) [TopologicalSpace A] [Finite A] : MetricANR.{v} A := by
  intro T _ e he
  let V := fun a => {x : T | ∀ b : A, b ≠ a → dist x (e a) < dist x (e b)}
  have op : ∀ a, IsOpen (V a) := by
    intro a
    simp only [V,setOf_forall]
    exact isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have own : ∀ a, e a ∈ V a := by
    intro a b ne
    rw [dist_self]
    exact dist_pos.mpr (he.injective.ne ne.symm)
  have unique : ∀ x a b, x ∈ V a → x ∈ V b → a = b := by
    intro x a b ha hb
    by_contra h
    exact (ha b (Ne.symm h)).not_ge (hb a h).le
  let U := ⋃ a, V a
  have sub : range e ⊆ U := by
    rintro _ ⟨a,rfl⟩
    exact mem_iUnion.mpr ⟨a,own a⟩
  choose r hr using fun x : U => mem_iUnion.mp x.property
  refine ⟨U,isOpen_iUnion op,sub,r,?_,fun a h => unique _ _ _ (hr ⟨e a,h⟩) (own a)⟩
  apply continuous_def.mpr
  intro S _
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨_,?_,(op (r x)).preimage continuous_subtype_val,hr x⟩
  intro y hy
  change r y ∈ S
  rw [unique y.val (r y) (r x) (hr y) hy]
  exact hx

/-- Two points in the real line. -/
abbrev Two := ({0,1} : Set ℝ)

theorem obstruction (x y : X) (ne : x ≠ y) (cases : ∀ z, z = x ∨ z = y) :
    ¬ AlmostConvex X := by
  have dp := dist_pos.mpr ne
  intro h
  obtain ⟨z,l,r⟩ := h x y (3 * dist x y / 4) (3 * dist x y / 4)
    (by linarith) (by linarith) (by linarith)
  rcases cases z with a|b
  · rw [a] at r; linarith
  · rw [b] at l; linarith

theorem no_metric (m : MetricSpace Two) : ¬ @AlmostConvex Two m := by
  let x : Two := ⟨0,Or.inl rfl⟩
  let y : Two := ⟨1,Or.inr rfl⟩
  have ne : x ≠ y := fun h => zero_ne_one (congrArg Subtype.val h)
  refine @obstruction Two m x y ne ?_
  intro z
  rcases z.property with a|b
  · exact Or.inl (Subtype.ext a)
  · exact Or.inr (Subtype.ext b)

/-- Question 9.14 with no connectedness or small-distance restriction.
On a finite space all nonempty closed bounded sets are compact. -/
theorem two_point_example :
    MetricANR.{v} (TopologicalSpace.NonemptyCompacts Two) ∧
    ∀ m : MetricSpace Two, ¬ @AlmostConvex Two m := by
  classical
  haveI : Finite Two := (finite_singleton (1 : ℝ)).insert 0
  haveI : Finite (TopologicalSpace.NonemptyCompacts Two) :=
    Finite.of_injective (fun s : TopologicalSpace.NonemptyCompacts Two => (s : Set Two))
      SetLike.coe_injective
  exact ⟨finite_anr _,no_metric⟩

end AlmostConvex

#print axioms DimLE.mesh
#print axioms dim_iff_mesh
#print axioms Mesh.transfer
#print axioms approximate
#print axioms mesh_open
#print axioms dimension_sublevel
#print axioms finite_anr
#print axioms obstruction
#print axioms no_metric
#print axioms two_point_example

end TopologyII.BoundedDimension
