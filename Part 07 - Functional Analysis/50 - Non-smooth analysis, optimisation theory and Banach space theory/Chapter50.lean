import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Namioka and co-Namioka spaces (Borwein and Moors, Chapter 50)

Function-space tests for Questions 8.2 and 8.3, the role of complete regularity
in the Baire implication, and applications to metric and separable spaces.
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

/-- A continuous truncation. For a fixed positive height at most finitely many
truncations are nonzero, but some truncation reaches 1. -/
noncomputable def peak (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min (k * t) (3 - k * t)))

theorem peak_zero (k : ℕ) : peak k 0 = 0 := by
  simp [peak]

theorem peak_one {t : ℝ} (ht : 0 < t) (le : t ≤ 1) : ∃ k, peak k t = 1 := by
  classical
  have hex := exists_nat_gt (1 / t)
  have hlo := (div_lt_iff₀ ht).mp (Nat.find_spec hex)
  have hhi : (Nat.find hex : ℝ) * t ≤ 2 := by
    cases e : Nat.find hex with
    | zero => simp
    | succ k =>
      have h := (le_div_iff₀ ht).mp (not_lt.mp (Nat.find_min hex (show k < Nat.find hex by
        rw [e]; exact Nat.lt_succ_self _)))
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  refine ⟨Nat.find hex, ?_⟩
  unfold peak
  rw [min_eq_left (le_min hlo.le (by linarith)), max_eq_right zero_le_one]

theorem peak_finite {t : ℝ} (ht : 0 < t) : {k : ℕ | peak k t ≠ 0}.Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3 / t)
  refine (finite_Iio m).subset fun k hk => ?_
  by_contra hn
  have b : 3 < (k : ℝ) * t := (div_lt_iff₀ ht).mp
    (hm.trans_le (Nat.cast_le.mpr (not_lt.mp hn)))
  exact hk (max_eq_left ((min_le_right _ _).trans
    ((min_le_right _ _).trans (sub_nonpos.mpr b.le))))

/-- In an open set choose disjoint cozero sets with dense union. -/
theorem disjoint_bumps [CompletelyRegularSpace X] (W : Set X) :
    ∃ F : Set (X → ℝ),
      (∀ f ∈ F, Continuous f ∧ ∀ x, f x ≠ 0 → x ∈ W ∧ 0 < f x ∧ f x ≤ 1) ∧
      (∀ x, {f ∈ F | f x ≠ 0}.Subsingleton) ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ W → ∃ f ∈ F, ∃ x ∈ V, f x ≠ 0 := by
  let P := fun (f : X → ℝ) => Continuous f ∧ ∀ x, f x ≠ 0 → x ∈ W ∧ 0 < f x ∧ f x ≤ 1
  let R := fun (f g : X → ℝ) => ∀ x, f x ≠ 0 → g x ≠ 0 → False
  let S := {F : Set (X → ℝ) | (∀ f ∈ F, P f) ∧ F.Pairwise R}
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c sub hc
    refine ⟨⋃₀ c, ⟨?_, (pairwise_sUnion hc.directedOn).mpr (fun s hs => (sub hs).2)⟩,
      fun _ hs => subset_sUnion_of_mem hs⟩
    intro f hf
    obtain ⟨s,hs,fs⟩ := mem_sUnion.mp hf
    exact (sub hs).1 _ fs
  obtain ⟨F,m⟩ := zorn_subset S chain
  obtain ⟨pf,pr⟩ := m.prop
  refine ⟨F,pf,?_,?_⟩
  · intro x f hf g hg
    by_contra ne
    exact pr hf.1 hg.1 ne x hf.2 hg.2
  intro V ov ne sub
  by_contra h
  obtain ⟨x,hx⟩ := ne
  obtain ⟨a,ca,ax,ac⟩ := CompletelyRegularSpace.completely_regular_isOpen x V ov hx
  let f := fun y => 1 - (a y : ℝ)
  have fx : f x ≠ 0 := by simp [f,ax]
  have fv : ∀ y, f y ≠ 0 → y ∈ V := by
    intro y hy
    by_contra e
    have eq : a y = 1 := ac e
    exact hy (by simp [f,eq])
  have fp : P f := by
    refine ⟨continuous_const.sub (continuous_subtype_val.comp ca),fun y hy => ⟨sub (fv y hy),?_,?_⟩⟩
    · exact lt_of_le_of_ne (sub_nonneg.mpr (a y).property.2) (Ne.symm hy)
    · exact sub_le_self _ (a y).property.1
  have nf : f ∉ F := fun hf => h ⟨f,hf,x,hx,fx⟩
  have fi : insert f F ∈ S := by
    refine ⟨forall_mem_insert.mpr ⟨fp,pf⟩, pr.insert_of_notMem nf ?_⟩
    intro g hg
    exact ⟨fun y fy gy => h ⟨g,hg,y,fv y fy,gy⟩,fun y gy fy => h ⟨g,hg,y,fv y fy,gy⟩⟩
  exact nf (m.le_of_ge fi (subset_insert _ _) (mem_insert _ _))

/-- For each open subset of W a function in this point-finite family
attains 1 somewhere in that subset. Every function vanishes off W. -/
theorem point_finite_peaks [CompletelyRegularSpace X] (W : Set X) :
    ∃ G : Set (X → ℝ),
      (∀ g ∈ G, Continuous g ∧ ∀ x, g x ≠ 0 → x ∈ W) ∧
      (∀ x, {g ∈ G | g x ≠ 0}.Finite) ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ W → ∃ g ∈ G, ∃ x ∈ V, g x = 1 := by
  obtain ⟨F,pf,subsing,hits⟩ := disjoint_bumps W
  let G := {g : X → ℝ | ∃ f ∈ F, ∃ k : ℕ, peak k ∘ f = g}
  refine ⟨G,?_,?_,?_⟩
  · rintro _ ⟨f,hf,k,rfl⟩
    have c := (pf _ hf).1
    have cm : Continuous (fun x => (k : ℝ) * f x) := continuous_const.mul c
    refine ⟨continuous_const.max (continuous_const.min (cm.min (continuous_const.sub cm))),
      fun x hx => ((pf _ hf).2 _ ?_).1⟩
    exact fun e => hx (by simp [e,peak_zero])
  · intro x
    have hh : ∀ f ∈ {f ∈ F | f x ≠ 0}, ((fun k => peak k ∘ f) '' {k | peak k (f x) ≠ 0}).Finite :=
      fun f hf => (peak_finite ((pf _ hf.1).2 x hf.2).2.1).image _
    refine ((subsing x).finite.biUnion hh).subset ?_
    rintro g ⟨⟨f,hf,k,rfl⟩,hne⟩
    refine mem_iUnion₂.mpr ⟨f,⟨hf,?_⟩,k,hne,rfl⟩
    exact fun e => hne (by simp [e,peak_zero])
  · intro V ov ne sub
    obtain ⟨f,hf,x,hx,nz⟩ := hits V ov ne sub
    obtain ⟨_,pos,le⟩ := (pf _ hf).2 _ nz
    obtain ⟨k,hk⟩ := peak_one pos le
    exact ⟨_,⟨f,hf,k,rfl⟩,x,hx,hk⟩

omit [TopologicalSpace X] in
theorem compact_of_point_finite {F : Set (X → ℝ)} (h : ∀ x, {g ∈ F | g x ≠ 0}.Finite) :
    IsCompact (insert (0 : X → ℝ) F) := by
  have t : Tendsto (Subtype.val : F → (X → ℝ)) cofinite (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ?_
    have a : ∀ᶠ g : F in cofinite, g.val x = 0 := by
      rw [eventually_cofinite]
      exact ((h x).preimage Subtype.val_injective.injOn).subset
        fun g hg => ⟨g.property,hg⟩
    exact a.mono fun _ eq => eq.symm
  simpa only [Subtype.range_val] using t.isCompact_insert_range_of_cofinite

/-- In a completely regular space the compact-family test itself implies
Baireness. At level n put peaks inside the first n+1 open dense sets.
Over an open set missing the intersection all levels together are point-finite. -/
theorem CompactFamilyTest.baire [CompletelyRegularSpace X] (h : CompactFamilyTest X) :
    BaireSpace X := by
  classical
  constructor
  intro D op dense
  refine dense_iff_inter_open.mpr fun U ou ne => ?_
  by_contra miss
  let E := fun n : ℕ => {x | ∀ m ≤ n, x ∈ D m}
  have de : ∀ n, IsOpen (E n) ∧ Dense (E n) := by
    intro n
    induction n with
    | zero =>
      have eq : E 0 = D 0 := by ext x; simp [E]
      rw [eq]
      exact ⟨op _,dense _⟩
    | succ n ih =>
      have eq : E (n+1) = E n ∩ D (n+1) := by
        ext x
        exact ⟨fun hx => ⟨fun m hm => hx m (hm.trans (Nat.le_succ n)),hx _ le_rfl⟩,
          fun hx m hm => (Nat.eq_or_lt_of_le hm).elim (fun e => e.symm ▸ hx.2)
            (fun l => hx.1 m (Nat.le_of_lt_succ l))⟩
      rw [eq]
      exact ⟨ih.1.inter (op _),ih.2.inter_of_isOpen_left (dense _) ih.1⟩
  choose G pg fin hits using fun n => point_finite_peaks (U ∩ E n)
  let F := ⋃ n, G n
  have pf : ∀ x, {g ∈ F | g x ≠ 0}.Finite := by
    intro x
    have aux : ∃ m, ∀ n ≥ m, x ∉ U ∩ E n := by
      by_cases hx : x ∈ U
      · have out : ¬ ∀ m, x ∈ D m := fun e => miss ⟨x,hx,mem_iInter.mpr e⟩
        obtain ⟨m,hm⟩ := not_forall.mp out
        exact ⟨m,fun n le a => hm (a.2 _ le)⟩
      · exact ⟨0,fun _ _ a => hx a.1⟩
    obtain ⟨m,hm⟩ := aux
    refine ((finite_Iio m).biUnion (t := fun n => {g ∈ G n | g x ≠ 0}) (fun n _ => fin n x)).subset ?_
    rintro g ⟨hg,nz⟩
    obtain ⟨n,gn⟩ := mem_iUnion.mp hg
    exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun ge => hm n ge ((pg n g gn).2 x nz)),gn,nz⟩
  have c : ∀ g ∈ insert (0 : X → ℝ) F, Continuous g := by
    intro g hg
    rcases mem_insert_iff.mp hg with rfl | hg
    · exact continuous_const
    · obtain ⟨n,gn⟩ := mem_iUnion.mp hg
      exact (pg n g gn).1
  obtain ⟨V,ov,vn,sub,b⟩ := h _ (compact_of_point_finite pf) c 1 one_pos U ou ne
  obtain ⟨x,hx⟩ := vn
  have out : ¬ ∀ n, x ∈ D n := fun e => miss ⟨x,sub hx,mem_iInter.mpr e⟩
  obtain ⟨n,hn⟩ := not_forall.mp out
  obtain ⟨g,hg,y,hy,gy⟩ := hits n (V ∩ E n) (ov.inter (de n).1)
    ((de n).2.inter_open_nonempty _ ov ⟨x,hx⟩) (fun _ a => ⟨sub a.1,a.2⟩)
  have gx : g x = 0 := by
    by_contra nz
    exact hn (((pg n g hg).2 x nz).2 n le_rfl)
  have e := b g (mem_insert_of_mem _ (mem_iUnion.mpr ⟨n,hg⟩)) y hy.1 x hx
  simp [gx,gy] at e

/-- The local compact-family characterization, with no Baire assumption. -/
theorem namioka_iff_compact_family [CompletelyRegularSpace X] :
    (∀ (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T],
      ∀ f : X × T → ℝ, Separate f → Fibres f) ↔ CompactFamilyTest X := by
  refine ⟨compact_family_necessary,fun h T _ _ _ _ sep => ?_⟩
  letI : BaireSpace X := h.baire
  exact h.fibres sep

/-- For arbitrary X, require dense points of equicontinuity for every
pointwise compact family of continuous real-valued functions. -/
def DenseEquicontinuityTest (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ K : Set (X → ℝ), IsCompact K → (∀ g ∈ K, Continuous g) →
    Dense {x | EquicontinuousAt (Subtype.val : K → X → ℝ) x}

/-- No Baire or separation assumption is needed to pass from dense points
of equicontinuity to a dense Gδ set of fibres. -/
theorem DenseEquicontinuityTest.fibres (h : DenseEquicontinuityTest X)
    [CompactSpace Y] {f : X × Y → ℝ} (sep : Separate f) : Fibres f := by
  let e : Y → X → ℝ := fun y x => f (x,y)
  have c : Continuous e := continuous_pi fun x => sep.2 x
  have cc : ∀ g ∈ range e, Continuous g := by
    rintro _ ⟨y,rfl⟩
    exact sep.1 y
  refine ⟨⋂ n, Good f (scale n), (h _ (isCompact_range c) cc).mono ?_,
    IsGδ.iInter (fun _ => (good_open _ _).isGδ), fun _ hx => joint_of_good sep hx⟩
  intro x hx
  refine mem_iInter.mpr fun n => ?_
  obtain ⟨U,hu,b⟩ := Metric.equicontinuousAt_iff_pair.mp hx _ (scale_pos n)
  obtain ⟨V,sub,ov,xv⟩ := mem_nhds_iff.mp hu
  exact ⟨V,ov,xv,fun s hs t ht y => b s (sub hs) t (sub ht) ⟨e y,mem_range_self _⟩⟩

/-- Characterization at the full generality of the definition on pp. 555–556. -/
theorem namioka_iff_dense_equicontinuity :
    (∀ (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T],
      ∀ f : X × T → ℝ, Separate f → Fibres f) ↔ DenseEquicontinuityTest X := by
  refine ⟨fun h K ck cont => ?_,fun h T _ _ _ _ sep => h.fibres sep⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let eval : X × K → ℝ := fun p => p.2.val p.1
  have sep : Separate eval := ⟨fun g => cont g.val g.property,
    fun x => (continuous_apply x).comp continuous_subtype_val⟩
  obtain ⟨D,dense,_,joint⟩ := h K eval sep
  refine dense.mono fun x hx => Metric.equicontinuousAt_iff_pair.mpr ?_
  intro ε ep
  obtain ⟨U,ou,xu,b⟩ := fibre_small sep (joint x hx) ep
  exact ⟨U,ou.mem_nhds xu,b⟩

/-- A T₁ counterexample to the unrestricted assertion that every Namioka
space is Baire. Real-valued continuous maps on the cofinite naturals are constant. -/
theorem cofinite_naturals :
    (∀ (T : Type v) [TopologicalSpace T] [T2Space T] [CompactSpace T],
      ∀ f : CofiniteTopology ℕ × T → ℝ, Separate f → Fibres f) ∧
    ¬ BaireSpace (CofiniteTopology ℕ) := by
  constructor
  · intro T _ _ _ f sep
    let x₀ := @CofiniteTopology.of ℕ 0
    have eq : f = (fun p => f (x₀,p.2)) := by
      funext p
      let g := fun x => f (x,p.2)
      have ss := (PreirreducibleSpace.isPreirreducible_univ.image g
        (sep.1 p.2).continuousOn).subsingleton
      exact ss ⟨p.1,mem_univ _,rfl⟩ ⟨x₀,mem_univ _,rfl⟩
    have c : Continuous f := eq.symm ▸ ((sep.2 x₀).comp continuous_snd)
    exact ⟨univ,dense_univ,isOpen_univ.isGδ,fun _ _ _ => c.continuousAt⟩
  · intro h
    let D : ℕ → Set (CofiniteTopology ℕ) := fun n => {CofiniteTopology.of n}ᶜ
    have op : ∀ n, IsOpen (D n) := fun n => isClosed_singleton.isOpen_compl
    have dense : ∀ n, Dense (D n) := fun n => (op n).dense
      ⟨CofiniteTopology.of (n+1),fun e => Nat.succ_ne_self _ (CofiniteTopology.of.injective e)⟩
    obtain ⟨x,hx⟩ := (h.baire_property D op dense).nonempty
    obtain ⟨n,rfl⟩ := CofiniteTopology.of.surjective x
    exact mem_iInter.mp hx n rfl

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

/-- On a separable domain, restriction to a countable dense subset embeds
each pointwise compact family of continuous functions in a metrizable product. -/
theorem compact_family_metrizable [TopologicalSpace.SeparableSpace X]
    {K : Set (X → ℝ)} (ck : IsCompact K) (cont : ∀ g ∈ K, Continuous g) :
    TopologicalSpace.MetrizableSpace K := by
  obtain ⟨D,count,dense⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable D := count.to_subtype
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let r : K → D → ℝ := fun g x => g.val x.val
  have cr : Continuous r := continuous_pi fun x =>
    (continuous_apply x.val).comp continuous_subtype_val
  have inj : Function.Injective r := by
    intro g h e
    exact Subtype.ext (Continuous.ext_on dense (cont _ g.property) (cont _ h.property)
      (fun x hx => congrFun e ⟨x,hx⟩))
  exact (cr.isClosedEmbedding inj).isEmbedding.metrizableSpace

/-- Application of the local test in the first variable. Every separable
Baire space is Namioka. -/
theorem separable_baire [TopologicalSpace.SeparableSpace X] [BaireSpace X]
    [CompactSpace Y] {f : X × Y → ℝ} (sep : Separate f) : Fibres f := by
  suffices h : CompactFamilyTest X from h.fibres sep
  intro K ck cont ε ep U ou ne
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  letI := compact_family_metrizable ck cont
  letI := TopologicalSpace.metrizableSpaceMetric K
  let eval : X × K → ℝ := fun p => p.2.val p.1
  have se : Separate eval := ⟨fun g => cont g.val g.property,
    fun x => (continuous_apply x).comp continuous_subtype_val⟩
  obtain ⟨V,ov,vn,sub,b⟩ := fibres_local se (compact_metric se) ε ep U ou ne
  exact ⟨V,ov,vn,sub,fun g hg s hs t ht => b s hs t ht ⟨g,hg⟩⟩

#print axioms good_open
#print axioms good_dense
#print axioms fibre_small
#print axioms fibres_local
#print axioms scale_pos
#print axioms joint_of_good
#print axioms fibres_iff_local
#print axioms compact_family_necessary
#print axioms CompactFamilyTest.fibres
#print axioms peak_zero
#print axioms peak_one
#print axioms peak_finite
#print axioms disjoint_bumps
#print axioms point_finite_peaks
#print axioms compact_of_point_finite
#print axioms CompactFamilyTest.baire
#print axioms namioka_iff_compact_family
#print axioms DenseEquicontinuityTest.fibres
#print axioms namioka_iff_dense_equicontinuity
#print axioms cofinite_naturals
#print axioms coNamioka_iff
#print axioms compact_metric
#print axioms compact_family_metrizable
#print axioms separable_baire

end TopologyII.Namioka
