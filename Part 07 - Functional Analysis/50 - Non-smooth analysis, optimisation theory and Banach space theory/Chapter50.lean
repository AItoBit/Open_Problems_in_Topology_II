import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Namioka and co-Namioka spaces (Borwein and Moors, Chapter 50)

Function-space tests for Questions 8.2 and 8.3. We use only the product
topology on spaces of scalar functions and uniform oscillation estimates.
-/

open Filter Topology Set

namespace TopologyII.Namioka

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def Separate (f : X × Y → ℝ) : Prop :=
  (∀ y, Continuous (fun x => f (x,y))) ∧ (∀ x, Continuous (fun y => f (x,y)))

def Fibres (f : X × Y → ℝ) : Prop :=
  ∃ D : Set X, Dense D ∧ IsGδ D ∧ ∀ x ∈ D, ∀ y, ContinuousAt f (x,y)

/-- Uniform oscillation within an open set, simultaneously for all parameters. -/
def SmallOn (f : X × Y → ℝ) (U : Set X) (ε : ℝ) : Prop :=
  ∀ s ∈ U, ∀ t ∈ U, ∀ y, dist (f (s,y)) (f (t,y)) < ε

def Good (f : X × Y → ℝ) (ε : ℝ) : Set X :=
  {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SmallOn f U ε}

def LocalSmall (f : X × Y → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ SmallOn f V ε

omit [TopologicalSpace Y] in
theorem good_open (f : X × Y → ℝ) (ε : ℝ) : IsOpen (Good f ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,op,hx,b⟩
  exact mem_of_superset (op.mem_nhds hx) fun y hy => ⟨U,op,hy,b⟩

omit [TopologicalSpace Y] in
theorem good_dense {f : X × Y → ℝ} (h : LocalSmall f) {ε : ℝ} (ep : 0 < ε) :
    Dense (Good f ε) := by
  refine dense_iff_inter_open.mpr fun U ou ne => ?_
  obtain ⟨V,ov,⟨x,hx⟩,sub,b⟩ := h ε ep U ou ne
  exact ⟨x,sub hx,V,ov,hx,b⟩

/-- A compact fibre consisting of joint continuity points gives a uniform
estimate on one entire neighborhood in X. -/
theorem fibre_small [CompactSpace Y] {f : X × Y → ℝ} (sep : Separate f) {x : X}
    (h : ∀ y, ContinuousAt f (x,y)) {ε : ℝ} (ep : 0 < ε) : x ∈ Good f ε := by
  let T := {p : X × Y | dist (f p) (f (x,p.2)) < ε/2}
  have sub : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ interior T := by
    rintro ⟨s,y⟩ ⟨hs,_⟩
    change s = x at hs
    subst s
    apply mem_interior_iff_mem_nhds.mpr
    have e := half_pos (half_pos ep)
    have c : ContinuousAt (fun p : X × Y => f (x,p.2)) (x,y) :=
      ((sep.2 x).comp continuous_snd).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp (h y) _ e,Metric.tendsto_nhds.mp c _ e]
      with p b b'
    exact (dist_triangle (f p) (f (x,y)) (f (x,p.2))).trans_lt
      ((add_lt_add b (by rw [dist_comm]; exact b')).trans_eq (add_halves _))
  obtain ⟨U,V,ou,_,hx,all,tube⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior sub
  refine ⟨U,ou,hx (mem_singleton x),fun s hs t ht y => ?_⟩
  have b : ∀ a ∈ U, dist (f (a,y)) (f (x,y)) < ε/2 :=
    fun a ha => show (a,y) ∈ T from interior_subset (tube (show (a,y) ∈ U ×ˢ V from ⟨ha,all trivial⟩))
  exact (dist_triangle (f (s,y)) (f (x,y)) (f (t,y))).trans_lt
    ((add_lt_add (b s hs) (by rw [dist_comm]; exact b t ht)).trans_eq (add_halves _))

theorem fibres_local [CompactSpace Y] {f : X × Y → ℝ} (sep : Separate f)
    (h : Fibres f) : LocalSmall f := by
  obtain ⟨D,dense,_,joint⟩ := h
  intro ε ep U ou ne
  obtain ⟨x,hx,dx⟩ := dense.inter_open_nonempty U ou ne
  obtain ⟨V,ov,xv,b⟩ := fibre_small sep (joint x dx) ep
  exact ⟨U ∩ V,ou.inter ov,⟨x,hx,xv⟩,inter_subset_left,fun s hs t ht => b s hs.2 t ht.2⟩

noncomputable def scale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem scale_pos (n : ℕ) : 0 < scale n := one_div_pos.mpr
  (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)

/-- Recovery of joint continuity from small oscillation at countably many scales. -/
theorem joint_of_good {f : X × Y → ℝ} (sep : Separate f) {x : X}
    (h : x ∈ ⋂ n, Good f (scale n)) (y : Y) : ContinuousAt f (x,y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos ep)
  obtain ⟨U,ou,hx,b⟩ := mem_iInter.mp h n
  have c : ContinuousAt (fun p : X × Y => f (x,p.2)) (x,y) :=
    ((sep.2 x).comp continuous_snd).continuousAt
  have u : ∀ᶠ p : X × Y in 𝓝 (x,y), p.1 ∈ U := continuous_fst.continuousAt (ou.mem_nhds hx)
  filter_upwards [u,Metric.tendsto_nhds.mp c _ (half_pos ep)] with p hp d
  exact (dist_triangle (f p) (f (x,p.2)) (f (x,y))).trans_lt
    ((add_lt_add ((b p.1 hp x hx p.2).trans hn) d).trans_eq (add_halves _))

theorem fibres_iff_local [BaireSpace X] [CompactSpace Y] {f : X × Y → ℝ}
    (sep : Separate f) : Fibres f ↔ LocalSmall f := by
  refine ⟨fibres_local sep,fun h => ?_⟩
  exact ⟨⋂ n, Good f (scale n),dense_iInter_of_isOpen_nat (fun _ => good_open _ _)
    (fun n => good_dense h (scale_pos n)),IsGδ.iInter (fun _ => (good_open _ _).isGδ),
    fun _ hx => joint_of_good sep hx⟩

/-- X is tested only against pointwise compact families of its own continuous
scalar functions. -/
def CompactFamilyTest (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ K : Set (X → ℝ), IsCompact K → (∀ g ∈ K, Continuous g) →
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ g ∈ K, ∀ s ∈ V, ∀ t ∈ V, dist (g s) (g t) < ε

/-- Question 8.2, necessity. Only test spaces of the same universe as X are needed. -/
theorem compact_family_necessary
    (namioka : ∀ (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T],
      ∀ f : X × T → ℝ, Separate f → Fibres f) : CompactFamilyTest X := by
  intro K ck cont ε ep U ou ne
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let eval : X × K → ℝ := fun p => p.2.val p.1
  have sep : Separate eval := ⟨fun g => cont g.val g.property,
    fun x => (continuous_apply x).comp continuous_subtype_val⟩
  obtain ⟨V,ov,vn,sub,b⟩ := fibres_local sep (namioka K eval sep) ε ep U ou ne
  exact ⟨V,ov,vn,sub,fun g hg s hs t ht => b s hs t ht ⟨g,hg⟩⟩

/-- Question 8.2, sufficiency for every compact parameter space, in any universe. -/
theorem CompactFamilyTest.fibres [BaireSpace X] (h : CompactFamilyTest X)
    [CompactSpace Y] {f : X × Y → ℝ} (sep : Separate f) : Fibres f := by
  apply (fibres_iff_local sep).mpr
  let e : Y → X → ℝ := fun y x => f (x,y)
  have c : Continuous e := continuous_pi fun x => sep.2 x
  have cc : ∀ g ∈ range e, Continuous g := by
    rintro _ ⟨y,rfl⟩
    exact sep.1 y
  intro ε ep U ou ne
  obtain ⟨V,ov,vn,sub,b⟩ := h _ (isCompact_range c) cc ε ep U ou ne
  exact ⟨V,ov,vn,sub,fun s hs t ht y => b _ (mem_range_self y) s hs t ht⟩

/-- Pointwise continuous functions on Y, given the subspace topology of ℝ^Y. -/
abbrev Cp (Y : Type v) [TopologicalSpace Y] := {g : Y → ℝ // Continuous g}

/-- Question 8.3. The criterion requires only finding one small uniform
image in each open set, for continuous maps into the pointwise function space. -/
theorem coNamioka_iff [CompactSpace Y] :
    (∀ (T : Type u) [TopologicalSpace T] [BaireSpace T], ∀ f : T × Y → ℝ,
        Separate f → Fibres f) ↔
    (∀ (T : Type u) [TopologicalSpace T] [BaireSpace T], ∀ g : T → Cp Y,
      Continuous g → ∀ ε : ℝ, 0 < ε → ∀ U : Set T, IsOpen U → U.Nonempty →
        ∃ V : Set T, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
          ∀ s ∈ V, ∀ t ∈ V, ∀ y, dist ((g s).val y) ((g t).val y) < ε) := by
  constructor
  · intro hn T _ _ g cg
    let f := fun p : T × Y => (g p.1).val p.2
    have sep : Separate f := ⟨fun y =>
      (continuous_apply y).comp (continuous_subtype_val.comp cg),fun x => (g x).property⟩
    exact fibres_local sep (hn T f sep)
  · intro h T _ _ f sep
    let g : T → Cp Y := fun x => ⟨fun y => f (x,y),sep.2 x⟩
    have cg : Continuous g := (continuous_pi fun y => sep.1 y).subtype_mk _
    exact (fibres_iff_local sep).mpr (h T g cg)

/-- Application. Every compact metric parameter space is co-Namioka. -/
theorem compact_metric [BaireSpace X] {K : Type v} [MetricSpace K] [CompactSpace K]
    {f : X × K → ℝ} (sep : Separate f) : Fibres f := by
  apply (fibres_iff_local sep).mpr
  intro ε ep U ou ne
  let δ := ε / 5
  have dp : 0 < δ := by dsimp [δ]; linarith
  let A := fun n : ℕ => {x : X | ∀ y z : K, dist y z < scale n → dist (f (x,y)) (f (x,z)) ≤ δ}
  have closed : ∀ n, IsClosed (A n) := by
    intro n
    simp only [A,setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le ((sep.1 y).dist (sep.1 z)) continuous_const
  have cover : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨r,rp,small⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (sep.2 x)) δ dp
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt rp
    exact mem_iUnion.mpr ⟨n,fun _ _ d => (small (d.trans hn)).le⟩
  obtain ⟨x,hx,mem⟩ := (dense_iUnion_interior_of_closed closed cover).inter_open_nonempty U ou ne
  obtain ⟨n,hxn⟩ := mem_iUnion.mp mem
  obtain ⟨F,net⟩ := (isCompact_univ (X := K)).elim_finite_subcover
    (fun z => Metric.ball z (scale n)) (fun _ => Metric.isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,Metric.mem_ball_self (scale_pos _)⟩)
  have close : ∀ᶠ t in 𝓝 x, ∀ z ∈ (F : Set K), dist (f (t,z)) (f (x,z)) < δ :=
    (eventually_all_finite F.finite_toSet).mpr fun z _ =>
      Metric.tendsto_nhds.mp (sep.1 z).continuousAt δ dp
  obtain ⟨W,sub,ow,xw⟩ := mem_nhds_iff.mp close
  let V := (U ∩ interior (A n)) ∩ W
  refine ⟨V,(ou.inter isOpen_interior).inter ow,⟨x,⟨hx,hxn⟩,xw⟩,
    fun _ h => h.1.1,fun s hs t ht y => ?_⟩
  obtain ⟨z,hz,d⟩ := mem_iUnion₂.mp (net (mem_univ y))
  have b : ∀ a ∈ V, dist (f (a,y)) (f (x,z)) < δ+δ := by
    intro a ha
    have e : a ∈ A n := interior_subset ha.1.2
    exact (dist_triangle _ (f (a,z)) _).trans_lt
      (add_lt_add_of_le_of_lt (e y z d) (sub ha.2 z hz))
  have q := (dist_triangle (f (s,y)) (f (x,z)) (f (t,y))).trans_lt
    (add_lt_add (b s hs) (by rw [dist_comm]; exact b t ht))
  exact q.trans (by dsimp [δ]; linarith)

#print axioms good_open
#print axioms good_dense
#print axioms fibre_small
#print axioms fibres_local
#print axioms scale_pos
#print axioms joint_of_good
#print axioms fibres_iff_local
#print axioms compact_family_necessary
#print axioms CompactFamilyTest.fibres
#print axioms coNamioka_iff
#print axioms compact_metric

end TopologyII.Namioka
