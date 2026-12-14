import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Internal tests for pointwise function spaces

Chapter 53, Problems 6–8. We check the evaluation test and the finite
fiber compact decomposition for every admissible test. The cardinal
and sequential consequences are explained in the accompanying note.
-/

open Filter Topology Set Function

namespace TopologyII.Chapter53

universe u

/-- Continuous real functions, with the subspace topology from the
pointwise product. No norm or compact-open topology is used. -/
abbrev Cp (X : Type*) [TopologicalSpace X] := {f : X → ℝ // Continuous f}

variable {E K X : Type*} [TopologicalSpace E] [TopologicalSpace K] [TopologicalSpace X]

/-- A test is defined from E alone. Its members depend continuously on
the index pointwise and only finitely many stay small on any neighborhood. -/
structure Test (a : E) (F : K → E → ℝ) : Prop where
  rows : ∀ k, Continuous (F k)
  columns : ∀ v, Continuous (fun k => F k v)
  vanishes : ∀ k, F k a = 0
  finite : ∀ U ∈ 𝓝 a, {k | ∀ v ∈ U, |F k v| ≤ 1}.Finite

/-- The test condition pulls back along an open continuous map. -/
theorem Test.pull {Y : Type*} [TopologicalSpace Y] {a : E} {F : K → E → ℝ}
    (h : Test a F) {p : Y → E} (hp : Continuous p) (ho : IsOpenMap p)
    {b : Y} (hb : p b = a) : Test b (fun k y => F k (p y)) := by
  refine ⟨fun k => (h.rows k).comp hp, fun y => h.columns (p y), ?_, ?_⟩
  · intro k
    rw [hb, h.vanishes]
  · intro U hu
    obtain ⟨W, hw, hwo, hbw⟩ := mem_nhds_iff.mp hu
    have ha : a ∈ p '' W := ⟨b, hbw, hb⟩
    apply (h.finite _ ((ho W hwo).mem_nhds ha)).subset
    rintro k hk _ ⟨y, hy, rfl⟩
    exact hk y (hw hy)

def zero (X : Type*) [TopologicalSpace X] : Cp X := ⟨fun _ => 0, continuous_const⟩

def evaluation (x : X) (v : Cp X) : ℝ := v.val x

theorem continuous_evaluation (x : X) : Continuous (evaluation x) :=
  (continuous_apply x).comp continuous_subtype_val

/-- Every neighborhood of a point in Cp(X) admits a finite-coordinate
description after shrinking. -/
theorem basic {a : Cp X} {U : Set (Cp X)} (hu : U ∈ 𝓝 a) :
    ∃ (I : Set X), I.Finite ∧ ∃ t : X → Set ℝ, (∀ x, t x ∈ 𝓝 (a.val x)) ∧
      ∀ v : Cp X, (∀ x ∈ I, v.val x ∈ t x) → v ∈ U := by
  obtain ⟨V, hv, hV⟩ := mem_nhds_subtype {f : X → ℝ | Continuous f} a U |>.mp hu
  rw [nhds_pi] at hv
  obtain ⟨I, hi, t, ht, h⟩ := Filter.mem_pi.mp hv
  exact ⟨I, hi, t, ht, fun v h' => hV (h h')⟩

theorem evaluation_test [NormalSpace X] [T1Space X] :
    Test (zero X) (evaluation (X := X)) := by
  refine ⟨continuous_evaluation, fun v => v.property, fun _ => rfl, ?_⟩
  intro U hu
  obtain ⟨I, hi, t, ht, h⟩ := basic hu
  apply hi.subset
  intro x hx
  by_contra hn
  obtain ⟨g, hg, hg', _⟩ := exists_continuous_zero_one_of_isClosed hi.isClosed
    isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
  let v : Cp X := ⟨fun z => 2 * g z, continuous_const.mul g.continuous⟩
  have hv : v ∈ U := by
    refine h v (fun z hz => ?_)
    have he : g z = 0 := hg hz
    simpa [v, he, zero] using mem_of_mem_nhds (ht z)
  have he : g x = 1 := hg' (mem_singleton x)
  have h' := hx v hv
  norm_num [evaluation, v, he] at h'

noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def cylinder {m : ℕ} (a : Cp X) (n : ℕ) (q : Fin m → X) : Set (Cp X) :=
  {v | ∀ i, dist (v.val (q i)) (a.val (q i)) < radius n}

theorem cylinder_nhds {m : ℕ} (a : Cp X) (n : ℕ) (q : Fin m → X) :
    cylinder a n q ∈ 𝓝 a := by
  have ho : IsOpen (cylinder a n q) := by
    unfold cylinder
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      ((continuous_evaluation (q i)).dist continuous_const) continuous_const
  exact ho.mem_nhds fun i => by rw [dist_self]; unfold radius; positivity

theorem refine_cylinder {a : Cp X} {U : Set (Cp X)} (hu : U ∈ 𝓝 a) :
    ∃ (m n : ℕ) (q : Fin m → X), cylinder a n q ⊆ U := by
  obtain ⟨I, hi, t, ht, h⟩ := basic hu
  haveI : Finite I := hi
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have ex (x : I) : ∃ n : ℕ, Metric.ball (a.val x) (radius n) ⊆ t x := by
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (ht x)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, (Metric.ball_subset_ball hn.le).trans hs⟩
  choose j hj using ex
  obtain ⟨n, hn⟩ := (Set.finite_range j).bddAbove
  refine ⟨m, n, fun i => (e.symm i).val, fun v hv => h v ?_⟩
  intro x hx
  let y : I := ⟨x, hx⟩
  apply hj y
  have hd := hv (e y)
  dsimp only at hd
  rw [e.symm_apply_apply] at hd
  exact hd.trans_le (one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (Nat.cast_le.mpr (hn (mem_range_self y))) _))

/-- The graph is closed even though joint evaluation need not be continuous.
Only separate continuity is used. -/
def graph {m : ℕ} (j : E → Cp X) (a : E) (F : K → E → ℝ) (n : ℕ) :
    Set ((Fin m → X) × K) :=
  {p | ∀ v ∈ j ⁻¹' cylinder (j a) n p.1, |F p.2 v| ≤ 1}

theorem graph_closed {m : ℕ} (j : E → Cp X) {a : E} {F : K → E → ℝ} (h : Test a F) (n : ℕ) :
    IsClosed (graph (m := m) j a F n) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hh : ∃ v ∈ j ⁻¹' cylinder (j a) n p.1, 1 < |F p.2 v| := by
    by_contra! hb
    exact hp hb
  obtain ⟨v, hv, hF⟩ := hh
  have ho : IsOpen {z : (Fin m → X) × K | j v ∈ cylinder (j a) n z.1} := by
    change IsOpen {z : (Fin m → X) × K |
      ∀ i, dist ((j v).val (z.1 i)) ((j a).val (z.1 i)) < radius n}
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (((j v).property.comp ((continuous_apply i).comp continuous_fst)).dist
        ((j a).property.comp ((continuous_apply i).comp continuous_fst))) continuous_const
  have ho' : IsOpen {z : (Fin m → X) × K | 1 < |F z.2 v|} :=
    isOpen_lt continuous_const ((h.columns v).comp continuous_snd).abs
  exact mem_of_superset ((ho.inter ho').mem_nhds (show p ∈ _ from ⟨hv, hF⟩))
    fun _ hz h' => not_le.mpr hz.2 (h' v hz.1)

theorem graph_finite {m : ℕ} {j : E → Cp X} (hj : Continuous j) {a : E} {F : K → E → ℝ}
    (h : Test a F) (n : ℕ) (q : Fin m → X) :
    {k | (q,k) ∈ graph j a F n}.Finite :=
  h.finite _ (hj.continuousAt (cylinder_nhds (j a) n q))

theorem graph_cover {j : E → Cp X} (hj : IsInducing j) {a : E} {F : K → E → ℝ} (h : Test a F) (k : K) :
    ∃ (m n : ℕ) (q : Fin m → X), (q,k) ∈ graph j a F n := by
  have hu : {v | |F k v| < 1} ∈ 𝓝 a :=
    (isOpen_lt (h.rows k).abs continuous_const).mem_nhds
      (show |F k a| < 1 by rw [h.vanishes, abs_zero]; exact zero_lt_one)
  rw [hj.nhds_eq_comap a] at hu
  obtain ⟨V, hV, hs'⟩ := Filter.mem_comap.mp hu
  obtain ⟨m, n, q, hs⟩ := refine_cylinder hV
  exact ⟨m, n, q, fun _ hv => (show _ < _ from hs' (hs hv)).le⟩

theorem graph_compact [CompactSpace X] [CompactSpace K] {m : ℕ}
    (j : E → Cp X) {a : E} {F : K → E → ℝ} (h : Test a F) (n : ℕ) :
    IsCompact (graph (m := m) j a F n) :=
  (graph_closed j h n).isCompact

/-- The decomposition conclusion has no remaining function-space data.
It is the hypothesis needed for the cardinal and sequential transfers. -/
def FiniteRelationCover (X K : Type*) [TopologicalSpace X] [TopologicalSpace K] : Prop :=
  ∃ R : ∀ m : ℕ, ℕ → Set ((Fin m → X) × K),
    (∀ m n, IsCompact (R m n)) ∧ (∀ m n q, {k | (q,k) ∈ R m n}.Finite) ∧
    ∀ k, ∃ m n q, (q,k) ∈ R m n

theorem finite_relation_cover [CompactSpace X] [CompactSpace K] {j : E → Cp X}
    (hj : IsInducing j) {a : E} {F : K → E → ℝ} (h : Test a F) :
    FiniteRelationCover X K :=
  ⟨fun _ n => graph j a F n, fun _ n => graph_compact j h n,
    fun _ n q => graph_finite hj.continuous h n q, graph_cover hj h⟩

/-- Across any compacta property stable under the indicated relation
covers, testing all subspaces of Cp(X) exactly recovers the property on X. -/
theorem recovery {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (P : ∀ (T : Type u), TopologicalSpace T → Prop)
    (transfer : ∀ (T : Type u) [t : TopologicalSpace T] [CompactSpace T] [T2Space T],
      P X inferInstance → FiniteRelationCover X T → P T t) :
    P X inferInstance ↔
      ∀ (T : Type u) [t : TopologicalSpace T] [CompactSpace T] [T2Space T]
        (A : Set (Cp X)) (a : A) (F : T → A → ℝ), Test a F → P T t := by
  constructor
  · intro hp T t _ _ A a F hf
    exact transfer T hp (finite_relation_cover (IsInducing.subtypeVal (t := A)) hf)
  · intro h
    let a : ↥(univ : Set (Cp X)) := ⟨zero X, mem_univ _⟩
    have ho : IsOpenMap (Subtype.val : ↥(univ : Set (Cp X)) → Cp X) :=
      isOpen_univ.isOpenMap_subtype_val
    exact h X univ a (fun x v => evaluation x v.val)
      (evaluation_test.pull continuous_subtype_val ho rfl)

def CountablyTight (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ (s : Set T) x, x ∈ closure s → ∃ t ⊆ s, t.Countable ∧ x ∈ closure t

/-- A compact subspace of a pointwise function space on a separable
domain is first countable, by restriction to a countable dense subset. -/
theorem first_countable_of_compact_embedding [CompactSpace K]
    [TopologicalSpace.SeparableSpace E] {f : K → Cp E} (hf : IsEmbedding f) :
    FirstCountableTopology K := by
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense E
  haveI : Countable D := hc
  let g (k : K) (x : D) : ℝ := (f k).val x.val
  have hg : Continuous g := continuous_pi fun x =>
    (continuous_evaluation x.val).comp hf.continuous
  have hi : Injective g := by
    intro k l he
    apply hf.injective
    apply Subtype.ext
    funext x
    have hs : D ⊆ {y | (f k).val y = (f l).val y} :=
      fun z hz => congrFun he ⟨z, hz⟩
    exact closure_minimal hs (isClosed_eq (f k).property (f l).property) (hd x)
  exact (hg.isClosedEmbedding hi).isEmbedding.firstCountableTopology

/-- Problem 9 under the additional assumption that Cp(X) is separable. -/
theorem double_cp_tight [CompactSpace K] [TopologicalSpace.SeparableSpace (Cp X)]
    {f : K → Cp (Cp X)} (hf : IsEmbedding f) : CountablyTight K := by
  haveI := first_countable_of_compact_embedding hf
  intro s x hx
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp hx
  exact ⟨range u, range_subset_iff.mpr hu, countable_range u,
    mem_closure_of_tendsto hl (Eventually.of_forall mem_range_self)⟩

#print axioms double_cp_tight
#print axioms recovery
#print axioms finite_relation_cover
#print axioms Test.pull
#print axioms evaluation_test
#print axioms graph_closed
#print axioms graph_finite
#print axioms graph_cover
#print axioms graph_compact

end TopologyII.Chapter53
