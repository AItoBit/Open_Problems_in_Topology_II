import Mathlib.Topology.Baire.CompleteMetrizable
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

/-! ## Exact Borel level via density on both sides -/

/-- Restrict covers of arbitrarily small mesh to an isometrically embedded compactum. -/
theorem DimLE.of_isometry [CompactSpace X] [Nonempty X] [CompactSpace Y]
    {n : ℕ} (h : DimLE Y n) {f : X → Y} (hf : Isometry f) : DimLE X n := by
  apply (dim_iff_mesh n).mpr
  intro k
  obtain ⟨δ,hδ,transfer⟩ := Mesh.transfer.{v,u}
    (h.mesh (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos)))
  exact transfer X f (fun a b => by rw [hf.dist_eq]; exact le_add_of_nonneg_right hδ.le)
    (fun a b => by rw [hf.dist_eq]; exact le_add_of_nonneg_right hδ.le)

theorem dim_rep_iff (T : Type) [MetricSpace T] [Nonempty T] [CompactSpace T] (n : ℕ) :
    DimLE (toGHSpace T).Rep n ↔ DimLE T n := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (toGHSpace T).toGHSpace_rep
  exact ⟨fun h => h.of_isometry e.symm.isometry, fun h => h.of_isometry e.isometry⟩

theorem finite_dim (T : Type) [MetricSpace T] [Finite T] (n : ℕ) : DimLE T n := by
  intro U _ cov
  refine ⟨T, inferInstance,fun t => {t},fun _ => isOpen_discrete _,fun x => ⟨x,rfl⟩,?_,?_⟩
  · intro x e inj h
    have eq : ∀ i, x = e i := h
    exact Fin.zero_ne_one (inj ((eq 0).symm.trans (eq 1)))
  · intro x
    obtain ⟨A,hA,hx⟩ := mem_sUnion.mp (cov (mem_univ x))
    exact ⟨A,hA,singleton_subset_iff.mpr hx⟩

/-- Finite nets witness density of every sublevel. -/
theorem dimension_dense (n : ℕ) : Dense {p : GHSpace | DimLE p.Rep n} := by
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,_,hs,hcov⟩ := finite_cover_balls_of_compact (X := p.Rep)
    isCompact_univ (half_pos hε)
  have net : ∀ x : p.Rep, ∃ y ∈ s, dist x y < ε/2 := by
    intro x
    simpa only [mem_iUnion, mem_ball, exists_prop] using hcov (mem_univ x)
  obtain ⟨x⟩ := (inferInstance : Nonempty p.Rep)
  obtain ⟨y,hy,_⟩ := net x
  letI : Nonempty s := ⟨⟨y,hy⟩⟩
  letI : Finite s := hs
  refine ⟨toGHSpace s, (dim_rep_iff s n).mpr (finite_dim _ _),?_⟩
  have cmp := ghDist_le_hausdorffDist (isometry_id (α := p.Rep))
    (isometry_subtype_coe (s := s))
  rw [ghDist,p.toGHSpace_rep] at cmp
  refine cmp.trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))
  apply hausdorffDist_le_of_mem_dist (half_pos hε).le
  · intro z _
    obtain ⟨w,hw,hzw⟩ := net z
    exact ⟨w,⟨⟨w,hw⟩,rfl⟩,hzw.le⟩
  · intro z _
    exact ⟨z,⟨z,rfl⟩,by rw [dist_self]; exact (half_pos hε).le⟩

/-- The only dimension-theoretic input needed for sharpness. -/
def SmallWitness (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (_ : Nonempty T),
    (∀ x y : T, dist x y ≤ ε) ∧ ¬ DimLE T n

/-- Approximate each space by its product with a small higher-dimensional space. -/
theorem dimension_compl_dense {n : ℕ} (h : SmallWitness n) :
    Dense {p : GHSpace | DimLE p.Rep n}ᶜ := by
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨T,mT,cT,ne,hdiam,hbad⟩ := h _ (half_pos hε)
  obtain ⟨y⟩ := ne
  letI : Nonempty T := ⟨y⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty p.Rep)
  have right : Isometry (fun b : T => (x,b)) := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    simp [Prod.dist_eq, dist_nonneg]
  have left : Isometry (fun a : p.Rep => (a,y)) := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    simp [Prod.dist_eq, dist_nonneg]
  refine ⟨toGHSpace (p.Rep × T),fun he =>
    hbad (((dim_rep_iff _ _).mp he).of_isometry right),?_⟩
  have cmp := ghDist_le_hausdorffDist left isometry_id
  rw [ghDist,p.toGHSpace_rep] at cmp
  refine cmp.trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))
  apply hausdorffDist_le_of_mem_dist (half_pos hε).le
  · intro z _
    exact ⟨z,⟨z,rfl⟩,by rw [dist_self]; exact (half_pos hε).le⟩
  · intro z _
    refine ⟨(z.1,y),⟨z.1,rfl⟩,?_⟩
    rw [Prod.dist_eq,dist_self]
    exact max_le (half_pos hε).le (hdiam _ _)

/-- Proper Gδ level, expressed as Gδ with non-Gδ complement. -/
theorem dimension_exact {n : ℕ} (h : SmallWitness n) :
    IsGδ {p : GHSpace | DimLE p.Rep n} ∧ ¬ IsGδ {p : GHSpace | DimLE p.Rep n}ᶜ := by
  refine ⟨dimension_sublevel n,fun hc => ?_⟩
  obtain ⟨p,hp,hn⟩ := (Dense.inter_of_Gδ (dimension_sublevel n) hc
    (dimension_dense n) (dimension_compl_dense h)).nonempty
  exact hn hp

/-- An open refinement of multiplicity one partitions a connected space. -/
theorem dim_zero_dist [CompactSpace X] [PreconnectedSpace X] (h : DimLE X 0) (x y : X) :
    x = y := by
  by_contra ne
  let U := ({({x} : Set X)ᶜ, ({y} : Set X)ᶜ} : Set (Set X))
  have op : ∀ A ∈ U, IsOpen A := by
    rintro A (rfl | hA)
    · exact isClosed_singleton.isOpen_compl
    · rw [show A = _ from hA]
      exact isClosed_singleton.isOpen_compl
  have cov : univ ⊆ ⋃₀ U := by
    intro z _
    by_cases hz : z = x
    · exact ⟨_,Or.inr rfl, by subst z; exact ne⟩
    · exact ⟨_,Or.inl rfl,hz⟩
  obtain ⟨I,_,V,hV,hc,lo,sub⟩ := h U op cov
  obtain ⟨i,hi⟩ := hc x
  let W := ⋃ j, ⋃ (_ : j ≠ i), V j
  have dis : Disjoint (V i) W := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.mp hw
    let e : Fin 2 → I := fun k => if k = 0 then i else j
    have inj : Function.Injective e := by
      intro a b
      revert a b
      simp [Fin.forall_fin_two,e,hj,hj.symm]
    exact lo z e inj (by simpa [Fin.forall_fin_two,e] using And.intro hz hz')
  have cover : univ ⊆ V i ∪ W := by
    intro z _
    obtain ⟨j,hj⟩ := hc z
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,e,hj⟩)
  have hy : y ∈ V i := isPreconnected_univ.subset_left_of_subset_union (hV i)
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => hV j) dis cover
      ⟨x,mem_univ _,hi⟩ (mem_univ y)
  obtain ⟨A,ha,hs⟩ := sub i
  rcases ha with rfl | ha
  · exact hs hi rfl
  · rw [show A = _ from ha] at hs
    exact hs hy rfl

theorem interval_witness : SmallWitness 0 := by
  intro ε hε
  let T := Icc (0 : ℝ) ε
  let x : T := ⟨0,le_rfl,hε.le⟩
  let y : T := ⟨ε,hε.le,le_rfl⟩
  haveI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine ⟨T,inferInstance,inferInstance,⟨x⟩,?_,fun h =>
    hε.ne (congrArg Subtype.val (dim_zero_dist h x y))⟩
  intro a b
  rw [Subtype.dist_eq,Real.dist_eq]
  have ha := a.property
  have hb := b.property
  exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

theorem dimension_zero_exact :
    IsGδ {p : GHSpace | DimLE p.Rep 0} ∧ ¬ IsGδ {p : GHSpace | DimLE p.Rep 0}ᶜ :=
  dimension_exact interval_witness

/-! ## Continuous reductions from arbitrary Gδ subsets of Baire space -/

open Filter Topology

def cylinder (x : ℕ → ℕ) (k : ℕ) : Set (ℕ → ℕ) := {y | ∀ i < k, y i = x i}

theorem cylinder_open (x : ℕ → ℕ) (k : ℕ) : IsOpen (cylinder x k) := by
  have e : cylinder x k = (Finset.range k : Set ℕ).pi (fun i => {x i}) := by
    ext y
    simp [cylinder]
  rw [e]
  exact isOpen_set_pi (Finset.range k).finite_toSet fun _ _ => isOpen_discrete _

theorem cylinder_inside {x : ℕ → ℕ} {U : Set (ℕ → ℕ)} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ k, ∀ m ≥ k, cylinder x m ⊆ U := by
  obtain ⟨I,u,hi,sub⟩ := isOpen_pi_iff.mp hu x hx
  refine ⟨I.sup id + 1, fun m hm y hy => sub ?_⟩
  intro i h
  have hl : i ≤ I.sup id := Finset.le_sup (f := id) h
  rw [hy i (lt_of_lt_of_le (Nat.lt_succ_of_le hl) hm)]
  exact (hi i h).2

structure Stage (A : Set X) where
  index : ℕ
  z : X
  outside : z ∉ A
  r : ℝ
  pos : 0 < r

def Stage.region {A : Set X} (s : Stage A) := closedBall s.z s.r

theorem Stage.center {A : Set X} (s : Stage A) : s.z ∈ s.region :=
  mem_closedBall_self s.pos.le

theorem next_stage {A : Set X} (dc : Dense Aᶜ) {V : ℕ → Set X} (ho : ∀ i, IsOpen (V i))
    (hd : ∀ i, Dense (V i)) (m : ℕ) (s : Stage A) (P : Prop) :
    ∃ t : Stage A, t.r ≤ 1 / (m + 1 : ℝ) ∧ t.region ⊆ s.region ∧
      (P → t.index = s.index + 1 ∧ t.region ⊆ V s.index) ∧
      (¬ P → t.index = s.index ∧ t.z = s.z) := by
  have hp : (0 : ℝ) < 1 / (m + 1 : ℝ) :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  by_cases h : P
  · have ne := (hd s.index).inter_open_nonempty _ isOpen_ball
      (show (ball s.z s.r).Nonempty from ⟨_,mem_ball_self s.pos⟩)
    have op : IsOpen (ball s.z s.r ∩ V s.index) := isOpen_ball.inter (ho s.index)
    obtain ⟨z,hz,hout⟩ := dc.inter_open_nonempty _ op ne
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hz)
    have hsub := (closedBall_subset_closedBall (min_le_left r (1/(m+1 : ℝ)))).trans sub
    exact ⟨⟨s.index+1,z,hout,_,lt_min hr hp⟩, min_le_right _ _,
      fun _ hy => ball_subset_closedBall (hsub hy).1,
      fun _ => ⟨rfl,fun _ hy => (hsub hy).2⟩, fun hn => (hn h).elim⟩
  · exact ⟨⟨s.index,s.z,s.outside,_,lt_min s.pos hp⟩, min_le_right _ _,
      closedBall_subset_closedBall (min_le_left _ _),
      fun h' => (h h').elim,fun _ => ⟨rfl,rfl⟩⟩

/-- A dense Gδ set with dense complement in a nonempty complete metric
space is Π⁰₂-hard. A step advances only when the current prefix certifies
membership in the next source open set. Otherwise the center is unchanged. -/
theorem dense_reduction [CompleteSpace X] [Nonempty X] {A : Set X}
    (ga : IsGδ A) (da : Dense A) (dc : Dense Aᶜ)
    {B : Set (ℕ → ℕ)} (gb : IsGδ B) :
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ f ⁻¹' A = B := by
  classical
  obtain ⟨V,hV,eV⟩ := ga.eq_iInter_nat
  obtain ⟨U,hU,eU⟩ := gb.eq_iInter_nat
  have hd : ∀ i, Dense (V i) := fun i => da.mono (by rw [eV]; exact iInter_subset V i)
  choose step bound sub adv stay using next_stage dc hV hd
  obtain ⟨z,hz⟩ := dc.nonempty
  let run (x : ℕ → ℕ) : ℕ → Stage A := Nat.rec (⟨0,z,hz,1,one_pos⟩ : Stage A)
    (fun m s => step m s (cylinder x m ⊆ U s.index))
  have nested (x : ℕ → ℕ) : Antitone (fun m => (run x m).region) :=
    antitone_nat_of_succ_le fun m => sub m (run x m) _
  have small (x : ℕ → ℕ) (m : ℕ) : (run x (m+1)).r ≤ 1/(m+1 : ℝ) :=
    bound m (run x m) _
  have lim : ∀ x, ∃ y, Tendsto (fun m => (run x m).z) atTop (𝓝 y) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.mpr
    intro ε hp
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hp
    refine ⟨m+1, fun k hk => ?_⟩
    exact (mem_closedBall.mp (nested x hk (run x k).center)).trans_lt
      ((small x m).trans_lt hm)
  choose f hf using lim
  have inside (x : ℕ → ℕ) (m : ℕ) : f x ∈ (run x m).region :=
    isClosed_closedBall.mem_of_tendsto (hf x)
      ((eventually_ge_atTop m).mono fun k hk => nested x hk (run x k).center)
  have agree (x y : ℕ → ℕ) (m : ℕ) (h : y ∈ cylinder x m) : run y m = run x m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have eq : ∀ i < m, y i = x i := fun i hi => h i (Nat.lt_succ_of_lt hi)
      have ec : cylinder y m = cylinder x m := by
        ext w
        exact ⟨fun hw i hi => (hw i hi).trans (eq i hi),
          fun hw i hi => (hw i hi).trans (eq i hi).symm⟩
      change step m (run y m) (cylinder y m ⊆ U (run y m).index) =
        step m (run x m) (cylinder x m ⊆ U (run x m).index)
      rw [ih eq,ec]
  refine ⟨f,continuous_def.mpr ?_,?_⟩
  · intro W hw
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hw (f x) hx
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨_,?_,cylinder_open x (m+1),fun _ _ => rfl⟩
    intro y hy
    have h1 := inside y (m+1)
    rw [agree x y _ hy] at h1
    have h2 := inside x (m+1)
    apply he
    apply mem_ball.mpr
    linarith [mem_closedBall.mp h1, mem_closedBall.mp h2, small x m,
      dist_triangle_right (f y) (f x) (run x (m+1)).z]
  · ext x
    change f x ∈ A ↔ x ∈ B
    have progress (h : f x ∈ A ∨ x ∈ B) :
        ∀ i, ∃ m, (run x m).index = i ∧ cylinder x m ⊆ U i := by
      have eventually (k : ℕ) : ∃ m, (run x m).index = (run x k).index ∧
          cylinder x m ⊆ U (run x k).index := by
        by_contra he
        have fixed : ∀ m ≥ k, (run x m).index = (run x k).index ∧
            (run x m).z = (run x k).z := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact ⟨rfl,rfl⟩
          | succ m _ ih =>
            have hs : ¬ cylinder x m ⊆ U (run x m).index :=
              fun e => he ⟨m,ih.1,by rwa [← ih.1]⟩
            have hh := stay m (run x m) _ hs
            exact ⟨hh.1.trans ih.1,hh.2.trans ih.2⟩
        rcases h with ha|hb
        · have e : f x = (run x k).z := tendsto_nhds_unique (hf x)
            (tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono
              fun m hm => (fixed m hm).2.symm))
          exact (run x k).outside (e ▸ ha)
        · rw [eU] at hb
          obtain ⟨m,hm⟩ := cylinder_inside (hU _) (mem_iInter.mp hb (run x k).index)
          exact he ⟨max m k,(fixed _ (le_max_right _ _)).1,hm _ (le_max_left _ _)⟩
      intro i
      induction i with
      | zero => exact eventually 0
      | succ i ih =>
        obtain ⟨m,hi,hm⟩ := ih
        have e : (run x (m+1)).index = i+1 :=
          (adv m (run x m) _ (show cylinder x m ⊆ U (run x m).index by rwa [hi])).1.trans
            (congrArg Nat.succ hi)
        simpa only [e] using eventually (m+1)
    constructor
    · intro h
      rw [eU]
      apply mem_iInter.mpr
      intro i
      obtain ⟨m,_,hm⟩ := progress (Or.inl h) i
      exact hm (fun _ _ => rfl)
    · intro h
      rw [eV]
      apply mem_iInter.mpr
      intro i
      obtain ⟨m,hi,hm⟩ := progress (Or.inr h) i
      rw [← hi] at hm ⊢
      exact (adv m (run x m) _ hm).2 (inside x (m+1))

/-- Exact Gδ level and universality for continuous reductions from Baire space. -/
def PiTwoComplete (A : Set GHSpace) : Prop :=
  IsGδ A ∧ ¬ IsGδ Aᶜ ∧ ∀ B : Set (ℕ → ℕ), IsGδ B →
    ∃ f : (ℕ → ℕ) → GHSpace, Continuous f ∧ f ⁻¹' A = B

theorem dimension_complete {n : ℕ} (h : SmallWitness n) :
    PiTwoComplete {p : GHSpace | DimLE p.Rep n} :=
  ⟨dimension_sublevel n, (dimension_exact h).2,
    fun _ hb => dense_reduction (dimension_sublevel n) (dimension_dense n)
      (dimension_compl_dense h) hb⟩

theorem dimension_zero_complete :
    PiTwoComplete {p : GHSpace | DimLE p.Rep 0} :=
  dimension_complete interval_witness

/-- Truncating the distance preserves the topology. Thus a single compactum
above the proposed bound suffices at every approximation scale. -/
theorem small_of_witness {n : ℕ} {T : Type} [MetricSpace T] [CompactSpace T]
    [Nonempty T] (h : ¬ DimLE T n) : SmallWitness n := by
  intro ε hp
  let d (x y : T) := min (dist x y) ε
  have tri : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    unfold d
    rcases le_total (dist x y) ε with l|l
    · rw [min_eq_left l]
      rcases le_total (dist y z) ε with r|r
      · rw [min_eq_left r]
        exact (min_le_left _ _).trans (dist_triangle x y z)
      · rw [min_eq_right r]
        exact (min_le_right _ _).trans (le_add_of_nonneg_left dist_nonneg)
    · rw [min_eq_right l]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min dist_nonneg hp.le))
  have topo : ∀ s : Set T, IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, d x y < r → y ∈ s := by
    intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro hs x hx
      obtain ⟨r,hr,sub⟩ := hs x hx
      refine ⟨min r ε,lt_min hr hp, fun y hy => sub (mem_ball.mpr ?_)⟩
      rw [dist_comm]
      rcases min_lt_iff.mp hy with l|l
      · exact l.trans_le (min_le_left _ _)
      · exact (l.not_ge (min_le_right _ _)).elim
    · intro hs x hx
      obtain ⟨r,hr,sub⟩ := hs x hx
      refine ⟨r,hr,fun y hy => sub y ((min_le_left _ _).trans_lt ?_)⟩
      rw [dist_comm]
      exact mem_ball.mp hy
  have sep : ∀ x y, d x y = 0 → x = y := by
    intro x y hxy
    by_contra ne
    exact (lt_min (dist_pos.mpr ne) hp).ne' hxy
  let m := MetricSpace.ofDistTopology d
    (fun x => by simp [d,hp.le]) (fun x y => by simp only [d,dist_comm x y]) tri topo sep
  exact ⟨T,m,‹CompactSpace T›,‹Nonempty T›,fun _ _ => min_le_right _ _,h⟩

/-- Every proper dimension sublevel is Π⁰₂-complete. -/
theorem dimension_complete_iff (n : ℕ) :
    PiTwoComplete {p : GHSpace | DimLE p.Rep n} ↔
      {p : GHSpace | DimLE p.Rep n} ≠ univ := by
  constructor
  · intro h eq
    exact h.2.1 (by rw [eq,compl_univ]; exact isOpen_empty.isGδ)
  · intro ne
    obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr ne
    exact dimension_complete (small_of_witness (T := p.Rep) hp)

/-- Specialization to the classical dimension lower bound for the unit cube. -/
theorem dimension_complete_of_cube {n : ℕ}
    (cube : ¬ DimLE (Fin (n+1) → Icc (0 : ℝ) 1) n) :
    PiTwoComplete {p : GHSpace | DimLE p.Rep n} :=
  dimension_complete (small_of_witness cube)

#print axioms dimension_complete_iff
#print axioms dimension_complete_of_cube
#print axioms dimension_dense
#print axioms dimension_compl_dense
#print axioms dimension_exact
#print axioms dimension_zero_exact
#print axioms dense_reduction
#print axioms dimension_complete
#print axioms dimension_zero_complete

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
