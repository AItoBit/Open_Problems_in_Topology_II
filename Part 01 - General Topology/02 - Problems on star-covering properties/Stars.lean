import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
Chapter 2, Question 12. A real-set criterion for property (a) in the restricted
Niemytzki plane. The second coordinate of an interior point is the square root
of its ordinary Euclidean height. See the accompanying proof of the coordinate
and neighbourhood change in Stars.md.
-/

open Set Topology

namespace StarCovering
noncomputable section

abbrev H := ℝ × Ioi (0 : ℝ)
def hit (x : ℝ) (r : ℝ) (p : H) : Prop :=
  p.2.val < r ∧ |x - p.1| < r * p.2.val

private theorem height (p : H) : 0 < p.2.val := p.2.property

private theorem hitMono {x r s : ℝ} {p : H} (h : r ≤ s) (hp : hit x r p) :
    hit x s p := ⟨hp.1.trans_le h, hp.2.trans_le (mul_le_mul_of_nonneg_right h (height p).le)⟩

private theorem hitOpen (x r : ℝ) : IsOpen {p : H | hit x r p} :=
  (isOpen_lt (show Continuous (fun p : H => p.2.val) by fun_prop)
    (continuous_const (y := r))).inter (isOpen_lt (f := fun p : H => |x - p.1|) (g := fun p : H => r * p.2.val) (by fun_prop) (by fun_prop))

private theorem shadowOpen (p : H) (r : ℝ) : IsOpen {x : ℝ | hit x r p} := by
  by_cases h : p.2.val < r
  · simp only [hit, h, true_and]
    exact isOpen_lt (by fun_prop) continuous_const
  · simp [hit, h]

private def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem stepPos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem stepAnti : Antitone step := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem stepSmall {r : ℝ} (h : 0 < r) : ∃ n, step n < r := exists_nat_one_div_lt h

/-- Closed-cover version of the Δ-set condition. -/
def Delta (X : Set ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 < f x) →
    ∃ K : ℕ → Set ℝ, (∀ n, IsClosed (K n)) ∧ Monotone K ∧
      (∀ x : X, ∃ n, x.val ∈ K n) ∧ ∀ n (x : X), x.val ∈ K n → step n ≤ f x

private theorem finiteLayers {P : Type} (E : ℕ → Set P) (F : Set P) (m : ℕ)
    (fin : ∀ i, (E i ∩ F).Finite)
    (stop : ∀ i, m ≤ i → ∀ p ∈ E i, p ∉ F) : ((⋃ i, E i) ∩ F).Finite := by
  refine ((finite_Iio m).biUnion (t := fun i => E i ∩ F) (fun i _ => fin i)).subset ?_
  rintro p ⟨hp,hf⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact mem_biUnion (lt_of_not_ge fun h => stop i h p hi hf) ⟨hi,hf⟩

section Shells
variable {Y : Type} [TopologicalSpace Y] (K : CompactExhaustion Y)
private def shell (j : ℕ) := K j \ interior (K.shiftr j)
private def core (j : ℕ) := K.shiftr.shiftr j
private theorem shellCompact (j : ℕ) : IsCompact (shell K j) :=
  (K.isCompact j).diff isOpen_interior
private theorem shellMem (x : Y) : x ∈ shell K (K.find x) :=
  ⟨K.mem_find x, fun h => (K.mem_diff_shiftr_find x).2 (interior_subset h)⟩
private theorem shellOut (j : ℕ) {x : Y} (h : x ∈ shell K j) : x ∉ core K j := by
  cases j with
  | zero => exact fun hh => hh
  | succ j => exact fun hh => h.2 (K.shiftr.subset_interior_succ j hh)
end Shells

/-- A point chosen from the dense set can hit x at prescribed scale while
its unit shadow stays inside a prescribed open set. -/
private theorem choosePoint {D : Set H} (hd : Dense D)
    {V : Set ℝ} (hv : IsOpen V) {x : ℝ} (hx : x ∈ V)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    ∃ p ∈ D, hit x t p ∧ p.2.val < a ∧ ∀ y, hit y 1 p → y ∈ V := by
  obtain ⟨ε, he, ball⟩ := Metric.isOpen_iff.mp hv x hx
  let r := min t (min a (ε/2))
  have hr : 0 < r := by unfold r; positivity
  have rt : r ≤ t := min_le_left _ _
  have ra : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have re : r ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  let p : H := (x, ⟨r/2, by show 0 < r/2; positivity⟩)
  have hO : IsOpen {p : H | |x - p.1| < ε/2} := isOpen_lt (by fun_prop) continuous_const
  have ho : IsOpen {p : H | p.2.val < r} := isOpen_lt (by fun_prop) continuous_const
  have hm : p ∈ {p : H | hit x t p} ∩ {p : H | |x - p.1| < ε/2} ∩
      {p : H | p.2.val < r} := by
    refine ⟨⟨⟨show r/2 < t by linarith, ?_⟩, ?_⟩, show r/2 < r by linarith⟩
    · change |x - x| < t * (r/2)
      simpa using mul_pos ht (half_pos hr)
    · change |x - x| < ε/2
      simpa using half_pos he
  obtain ⟨q,hq,⟨hq1,hq2⟩,hq3⟩ := hd.exists_mem_open
    (((hitOpen x t).inter hO).inter ho) ⟨_,hm⟩
  refine ⟨q,hq,hq1,lt_of_lt_of_le hq3 ra,fun y hy => ball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have h := abs_sub_le y q.1 x
  rw [abs_sub_comm q.1 x] at h
  change |x - q.1| < ε/2 at hq2
  change q.2.val < r at hq3
  linarith [hy.2]

private theorem openLayer {D : Set H} (hd : Dense D) {V : Set ℝ} (hv : IsOpen V)
    {t : ℝ} (ht : 0 < t) :
    ∃ E ⊆ D, (∀ p ∈ E, p.2.val < t) ∧ (∀ x ∈ V, ∃ p ∈ E, hit x t p) ∧
      (∀ p ∈ E, ∀ y, hit y 1 p → y ∈ V) ∧
      (∀ x, (E ∩ {p | hit x 1 p}).Finite) ∧
      (∀ a > (0:ℝ), (E ∩ {p | a ≤ p.2.val}).Finite) := by
  letI : LocallyCompactSpace V := hv.locallyCompactSpace
  let K := CompactExhaustion.choice V
  let W (j : ℕ) := V \ (Subtype.val '' core K j)
  have WO (j) : IsOpen (W j) := hv.sdiff
    ((K.shiftr.shiftr.isCompact j).image continuous_subtype_val).isClosed
  let good (j : ℕ) := {p : H | p ∈ D ∧ p.2.val < step j ∧ p.2.val < t ∧ ∀ y, hit y 1 p → y ∈ W j}
  let U (p : H) := {x : ℝ | hit x t p}
  have sub (j) : (Subtype.val '' shell K j) ⊆ ⋃ p ∈ good j, U p := by
    rintro _ ⟨x,hx,rfl⟩
    have xW : x.val ∈ W j := by
      refine ⟨x.property, ?_⟩
      rintro ⟨y,hy,he⟩
      exact shellOut K j hx ((Subtype.ext he : y = x) ▸ hy)
    obtain ⟨p,hp,htp,hs,hW⟩ := choosePoint hd (WO j) xW ht (stepPos j)
    exact mem_biUnion (show p ∈ good j from ⟨hp,hs,htp.1,hW⟩) htp
  choose E subE finE covE using fun j => ((shellCompact K j).image continuous_subtype_val
    ).elim_finite_subcover_image (c := U) (fun p _ => shadowOpen p t) (sub j)
  refine ⟨⋃ j, E j, iUnion_subset fun j p hp => (subE j hp).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact (subE j hj).2.2.1
  · intro x hx
    let y : V := ⟨x,hx⟩
    obtain ⟨p,hp,hpt⟩ := mem_iUnion₂.mp (covE (K.find y) ⟨y,shellMem K y,rfl⟩)
    exact ⟨p,mem_iUnion.mpr ⟨_,hp⟩,hpt⟩
  · intro p hp y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact ((subE j hj).2.2.2 y hy).1
  · intro x
    by_cases h : x ∈ V
    · let y : V := ⟨x,h⟩
      obtain ⟨m,hm⟩ := K.shiftr.shiftr.exists_mem y
      apply finiteLayers E _ m (fun i => (finE i).inter_of_left _)
      intro i hi p hp hhit
      exact ((subE i hp).2.2.2 x hhit).2 ⟨y,K.shiftr.shiftr.subset hi hm,rfl⟩
    · apply finiteLayers E _ 0 (fun i => (finE i).inter_of_left _)
      exact fun i _ p hp hhit => h ((subE i hp).2.2.2 x hhit).1
  · intro a ha
    obtain ⟨m,hm⟩ := stepSmall ha
    apply finiteLayers E _ m (fun i => (finE i).inter_of_left _)
    intro i hi p hp hhit
    exact not_le.mpr (((subE i hp).2.1.trans_le (stepAnti hi)).trans hm) hhit

private theorem avoidFinite {E : Set H} {x : ℝ} (h : (E ∩ {p | hit x 1 p}).Finite) :
    ∃ r > (0:ℝ), ∀ p ∈ E, ¬hit x r p := by
  have aux (F : Set H) (fin : F.Finite) :
      ∃ r > (0 : ℝ), r ≤ 1 ∧ ∀ p ∈ F, r ≤ p.2.val := by
    induction F, fin using Set.Finite.induction_on with
    | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
    | @insert p F _ _ ih =>
      obtain ⟨r, hr, h1, hall⟩ := ih
      refine ⟨min r p.2.val, lt_min hr (height p), (min_le_left _ _).trans h1, ?_⟩
      rintro q (rfl | hq)
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hall _ hq)
  obtain ⟨r,hr,h1,hall⟩ := aux _ h
  exact ⟨r,hr,fun p hp hh => not_lt.mpr (hall p ⟨hp,hitMono h1 hh⟩) hh.1⟩

private theorem boundary {X : Set ℝ} (hX : Delta X) {D : Set H} (hd : Dense D)
    (f : X → ℝ) (hf : ∀ x, 0 < f x) :
    ∃ E ⊆ D, (∀ x : X, ∃ p ∈ E, hit x.val (f x) p) ∧
      (∀ x : X, ∃ r > (0:ℝ), ∀ p ∈ E, ¬hit x.val r p) ∧
      (∀ a > (0:ℝ), (E ∩ {p | a ≤ p.2.val}).Finite) := by
  classical
  obtain ⟨K,hc,hm,hk,hl⟩ := hX f hf
  let V (n : ℕ) := (⋃ i ∈ Iio n, K i)ᶜ
  have ho (n : ℕ) : IsOpen (V n) := ((finite_Iio n).isClosed_biUnion (fun i _ => hc i)).isOpen_compl
  choose E subE low covE outE finE highE using fun n => openLayer hd (ho n) (stepPos n)
  refine ⟨⋃ n, E n, iUnion_subset subE, ?_, ?_, ?_⟩
  · intro x
    let n := Nat.find (hk x)
    have hV : x.val ∈ V n := by
      intro hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      exact Nat.find_min (hk x) hi hx
    obtain ⟨p,hp,hh⟩ := covE n x.val hV
    exact ⟨p,mem_iUnion.mpr ⟨n,hp⟩,hitMono (hl n x (Nat.find_spec (hk x))) hh⟩
  · intro x
    obtain ⟨m,hm⟩ := hk x
    apply avoidFinite
    apply finiteLayers E _ (m+1) (fun i => finE i x.val)
    intro i hi p hp hhit
    exact outE i p hp x.val hhit (mem_biUnion (show m ∈ Iio i from hi) hm)
  · intro a ha
    obtain ⟨m,hm⟩ := stepSmall ha
    apply finiteLayers E _ m (fun i => highE i a ha)
    intro i hi p hp hhit
    exact not_le.mpr (((low i p hp).trans_le (stepAnti hi)).trans hm) hhit

/-- The subspace with the open upper half-plane and the points X of the bottom line. -/
abbrev Plane (X : Set ℝ) := H ⊕ X

def planeTopology (X : Set ℝ) : TopologicalSpace (Plane X) where
  IsOpen U := IsOpen {p : H | Sum.inl p ∈ U} ∧
    ∀ x : X, Sum.inr x ∈ U → ∃ r > (0:ℝ), ∀ p : H, hit x.val r p → Sum.inl p ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ => ⟨1,one_pos,fun _ _ => trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, ?_⟩
    rintro x ⟨hx,hy⟩
    obtain ⟨r,hr,hUr⟩ := hU.2 x hx
    obtain ⟨s,hs,hVs⟩ := hV.2 x hy
    exact ⟨min r s,lt_min hr hs,fun p hp =>
      ⟨hUr p (hitMono (min_le_left _ _) hp),hVs p (hitMono (min_le_right _ _) hp)⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · change IsOpen ((Sum.inl : H → Plane X) ⁻¹' ⋃₀ S)
      rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · rintro x ⟨U,hU,hx⟩
      obtain ⟨r,hr,hUr⟩ := (hS U hU).2 x hx
      exact ⟨r,hr,fun p hp => ⟨U,hU,hUr p hp⟩⟩

/-- Cover formulation of property (a). Each point has a neighbourhood meeting E
in at most that point, which expresses closedness and discreteness together. -/
def PropertyA (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ C : Set (Set Y), (∀ U ∈ C, IsOpen U) → (∀ y, ∃ U ∈ C, y ∈ U) →
    ∀ D : Set Y, Dense D → ∃ E ⊆ D,
      (∀ y, ∃ V, IsOpen V ∧ y ∈ V ∧ ∀ z ∈ E, z ∈ V → z = y) ∧
      ∀ y, ∃ U ∈ C, y ∈ U ∧ ∃ z ∈ E, z ∈ U

/-- The natural sum topology must not be used for the bottom line. -/
def NiemytzkiA (X : Set ℝ) := @PropertyA (Plane X) (planeTopology X)

private def near (q p : H) :=
  q.2.val < 2 * p.2.val ∧ |p.1 - q.1| < p.2.val * p.2.val

private theorem nearOpenLeft (p : H) : IsOpen {q | near q p} := by
  unfold near
  exact (isOpen_lt (f := fun q : H => q.2.val) (g := fun _ => 2 * p.2.val)
    (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun q : H => |p.1 - q.1|) (g := fun _ => p.2.val * p.2.val)
    (by fun_prop) continuous_const)

private theorem nearOpenRight (q : H) : IsOpen {p | near q p} := by
  unfold near
  exact (isOpen_lt (f := fun _ : H => q.2.val) (g := fun p => 2 * p.2.val)
    continuous_const (by fun_prop)).inter
    (isOpen_lt (f := fun p : H => |p.1 - q.1|) (g := fun p => p.2.val * p.2.val)
    (by fun_prop) (by fun_prop))

private theorem nearSelf (p : H) : near p p :=
  ⟨by linarith [height p], by simpa using mul_pos (height p) (height p)⟩

private theorem nearHit {x r : ℝ} {q p : H} (h : near q p) (h' : near p q)
    (hp : hit x (r / 4) p) : hit x r q := by
  have hr : 0 < r := by linarith [height p,hp.1]
  refine ⟨by linarith [hp.1,h.1], ?_⟩
  apply lt_of_le_of_lt (abs_sub_le x p.1 q.1)
  have hh := mul_lt_mul_of_pos_right hp.1 (height p)
  have hh' := mul_lt_mul_of_pos_left h'.1 hr
  linarith [hp.2,h.2]

private def interiorStar {X : Set ℝ} (C : Set (Set (Plane X))) (E : Set H) :=
  {q : H | ∃ U ∈ C, Sum.inl q ∈ U ∧ ∃ p ∈ E, Sum.inl p ∈ U}

private theorem fillInterior {X : Set ℝ} (C : Set (Set (Plane X)))
    (ho : ∀ U ∈ C, @IsOpen _ (planeTopology X) U)
    (hc : ∀ y, ∃ U ∈ C, y ∈ U) {D : Set H} (hd : Dense D)
    {B : Set H} (hb : ∀ x : X, ∃ U ∈ C, Sum.inr x ∈ U ∧ ∃ p ∈ B, Sum.inl p ∈ U) :
    ∃ E ⊆ D, (∀ q : H, q ∈ interiorStar C B ∨ q ∈ interiorStar C E) ∧
      (∀ x : X, ∃ r > (0:ℝ), ∀ p ∈ E, ¬hit x.val r p) ∧
      (∀ q : H, ∃ V : Set H, IsOpen V ∧ q ∈ V ∧ (E ∩ V).Finite) := by
  letI : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  let K := CompactExhaustion.choice H
  let G := interiorStar C B
  have Gopen : IsOpen G := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro q ⟨U,hU,hq,hp⟩
    exact ⟨{z : H | Sum.inl z ∈ U}, fun z hz => ⟨U,hU,hz,hp⟩, (ho U hU).1, hq⟩
  let W (p : H) := {q : H | near q p ∧ near p q ∧
    ∃ U ∈ C, Sum.inl q ∈ U ∧ Sum.inl p ∈ U}
  have ow (p) : IsOpen (W p) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro q ⟨hn,hm,U,hU,hq,hp⟩
    refine ⟨{z | near z p} ∩ {z | near p z} ∩ {z | Sum.inl z ∈ U}, ?_,
      ((nearOpenLeft p).inter (nearOpenRight p)).inter (ho U hU).1, ⟨hn,hm⟩,hq⟩
    exact fun z hz => ⟨hz.1.1,hz.1.2,U,hU,hz.2,hp⟩
  let good (j : ℕ) := {p : H | p ∈ D ∧ p ∉ core K j ∧ ∃ q ∉ G, near q p ∧ near p q}
  have cov (j : ℕ) : shell K j \ G ⊆ ⋃ p ∈ good j, W p := by
    rintro q ⟨hq,hg⟩
    obtain ⟨U,hU,hu⟩ := hc (Sum.inl q)
    have oo : IsOpen (core K j)ᶜ := (K.shiftr.shiftr.isCompact j).isClosed.isOpen_compl
    obtain ⟨p,hp,⟨⟨h1,h2⟩,hk⟩,hpu⟩ := hd.exists_mem_open
      ((((nearOpenRight q).inter (nearOpenLeft q)).inter oo).inter (ho U hU).1)
      ⟨q,⟨⟨nearSelf q,nearSelf q⟩,shellOut K j hq⟩,hu⟩
    exact mem_biUnion (show p ∈ good j from ⟨hp,hk,q,hg,h1,h2⟩) ⟨h1,h2,U,hU,hu,hpu⟩
  choose E subE finE covE using fun j => ((shellCompact K j).diff Gopen
    ).elim_finite_subcover_image (c := W) (fun p _ => ow p) (cov j)
  refine ⟨⋃ j, E j, iUnion_subset fun j p hp => (subE j hp).1, ?_, ?_, ?_⟩
  · intro q
    by_cases h : q ∈ G
    · exact Or.inl h
    obtain ⟨p,hp,_,_,U,hU,hq,hpu⟩ := mem_iUnion₂.mp (covE (K.find q) ⟨shellMem K q,h⟩)
    exact Or.inr ⟨U,hU,hq,p,mem_iUnion.mpr ⟨_,hp⟩,hpu⟩
  · intro x
    obtain ⟨U,hU,hx,hbU⟩ := hb x
    obtain ⟨r,hr,hu⟩ := (ho U hU).2 x hx
    refine ⟨r/4,by positivity,?_⟩
    intro p hp hhit
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    obtain ⟨q,hg,h1,h2⟩ := (subE j hj).2.2
    exact hg ⟨U,hU,hu q (nearHit h1 h2 hhit),hbU⟩
  · intro q
    obtain ⟨m,hm⟩ := K.shiftr.shiftr.exists_mem q
    refine ⟨interior (core K (m+1)),isOpen_interior,
      K.shiftr.shiftr.subset_interior_succ _ hm,?_⟩
    apply finiteLayers E _ (m+1) (fun i => (finE i).inter_of_left _)
    intro i hi p hp hpV
    exact (subE i hp).2.1 (K.shiftr.shiftr.subset hi (interior_subset hpV))

private def over (X : Set ℝ) (V : Set H) : Set (Plane X)
  | Sum.inl p => p ∈ V
  | Sum.inr _ => False

private def bubble {X : Set ℝ} (x : X) (r : ℝ) : Set (Plane X)
  | Sum.inl p => hit x.val r p
  | Sum.inr y => y = x

private theorem overOpen (X : Set ℝ) {V : Set H} (hv : IsOpen V) :
    @IsOpen _ (planeTopology X) (over X V) := ⟨hv,fun _ h => False.elim h⟩

private theorem bubbleOpen {X : Set ℝ} (x : X) {r : ℝ} (hr : 0 < r) :
    @IsOpen _ (planeTopology X) (bubble x r) := by
  refine ⟨hitOpen x.val r, ?_⟩
  intro y hy
  change y = x at hy
  subst y
  exact ⟨r, hr, fun _ h => h⟩

theorem delta_of_niemytzkiA {X : Set ℝ} (ha : NiemytzkiA X) : Delta X := by
  letI : TopologicalSpace (Plane X) := planeTopology X
  intro f hf
  let C := insert (over X univ) (range (fun x : X => bubble x (f x)))
  have oC : ∀ U ∈ C, IsOpen U := by
    rintro U (rfl | ⟨x,rfl⟩)
    · exact overOpen X isOpen_univ
    · exact bubbleOpen x (hf x)
  have cC : ∀ y, ∃ U ∈ C, y ∈ U := by
    rintro (p | x)
    · exact ⟨_,Or.inl rfl,trivial⟩
    · exact ⟨_,Or.inr ⟨x,rfl⟩,rfl⟩
  have hd : Dense (over X univ) := by
    apply dense_iff_inter_open.mpr
    rintro U hu ⟨(p | x),hx⟩
    · exact ⟨_,hx,trivial⟩
    · obtain ⟨r,hr,h⟩ := hu.2 x hx
      let p : H := (x.val,⟨r/2, half_pos hr⟩)
      have hh : hit x.val r p := by
        refine ⟨half_lt_self hr,?_⟩
        change |x.val-x.val| < r * (r/2)
        simpa using mul_pos hr (half_pos hr)
      exact ⟨_,h p hh,trivial⟩
  obtain ⟨E,subE,cd,cov⟩ := ha C oC cC _ hd
  let K (n : ℕ) := (⋃ p : H, ⋃ (_ : Sum.inl p ∈ E), {z : ℝ | hit z (step n) p})ᶜ
  have memK (n) (x : ℝ) : x ∈ K n ↔ ∀ p : H, Sum.inl p ∈ E → ¬hit x (step n) p := by
    simp [K]
  refine ⟨K,fun n => (isOpen_iUnion fun p => isOpen_iUnion fun _ => shadowOpen p _).isClosed_compl,
    ?_, ?_, ?_⟩
  · intro i j hij x hx
    exact (memK j x).mpr fun p hp hh => (memK i x).mp hx p hp (hitMono (stepAnti hij) hh)
  · intro x
    obtain ⟨V,hV,hx,hcd⟩ := cd (Sum.inr x)
    obtain ⟨r,hr,hrV⟩ := hV.2 x hx
    obtain ⟨n,hn⟩ := stepSmall hr
    refine ⟨n,(memK _ _).mpr ?_⟩
    intro p hp hh
    exact Sum.inl_ne_inr (hcd _ hp (hrV p (hitMono hn.le hh)))
  · intro n x hx
    obtain ⟨U,hU,hu,y,hy,hyU⟩ := cov (Sum.inr x)
    rcases hU with (rfl | ⟨z,rfl⟩)
    · exact False.elim hu
    change x = z at hu
    subst z
    cases y with
    | inr y => exact False.elim (subE hy)
    | inl p =>
      exact le_of_not_gt fun h => (memK n x.val).mp hx p hy (hitMono h.le hyU)

theorem niemytzkiA_of_delta {X : Set ℝ} (hx : Delta X) : NiemytzkiA X := by
  classical
  letI : TopologicalSpace (Plane X) := planeTopology X
  intro C oC cC R hR
  let D := {p : H | Sum.inl p ∈ R}
  have hd : Dense D := by
    apply dense_iff_inter_open.mpr
    rintro V ho ⟨q,hq⟩
    obtain ⟨(p | x),hp,hv⟩ := hR.inter_open_nonempty (over X V) (overOpen X ho)
      ⟨Sum.inl q,hq⟩
    · exact ⟨p,hp,hv⟩
    · exact False.elim hp
  choose U hU hxu using fun x : X => cC (Sum.inr x)
  choose f hf hin using fun x : X => (oC (U x) (hU x)).2 x (hxu x)
  obtain ⟨B,hB,hcover,havoid,hfin⟩ := boundary hx hd f hf
  have hb (x : X) : ∃ V ∈ C, Sum.inr x ∈ V ∧ ∃ p ∈ B, Sum.inl p ∈ V := by
    obtain ⟨p,hp,hh⟩ := hcover x
    exact ⟨U x,hU x,hxu x,p,hp,hin x p hh⟩
  obtain ⟨E,hE,hall,hoff,hloc⟩ := fillInterior C oC cC hd hb
  refine ⟨over X (B ∪ E),?_,?_,?_⟩
  · rintro (p | x) h
    · exact union_subset hB hE h
    · exact False.elim h
  · rintro (q | x)
    · obtain ⟨V,hV,hq,hfV⟩ := hloc q
      let W := V ∩ {p : H | q.2.val/2 < p.2.val}
      have ow : IsOpen W := hV.inter (isOpen_lt continuous_const (by fun_prop))
      have fq := hfin (q.2.val/2) (half_pos (height q))
      have fin : (((B ∪ E) ∩ W) \ {q}).Finite := by
        apply (fq.union hfV).subset
        rintro p ⟨⟨h | h,hw⟩,_⟩
        · exact Or.inl ⟨h,show q.2.val/2 ≤ p.2.val from le_of_lt (show q.2.val/2 < p.2.val from hw.2)⟩
        · exact Or.inr ⟨h,hw.1⟩
      refine ⟨_,overOpen X (ow.sdiff fin.isClosed),
        ⟨⟨hq,half_lt_self (height q)⟩,fun h => h.2 rfl⟩,?_⟩
      rintro (p | y) hp hw
      · change p ∈ W \ (((B ∪ E) ∩ W) \ {q}) at hw
        by_cases he : p = q
        · exact congrArg Sum.inl he
        · exact False.elim (hw.2 ⟨⟨hp,hw.1⟩,he⟩)
      · exact False.elim hp
    · obtain ⟨r,hr,hb'⟩ := havoid x
      obtain ⟨s,hs,he'⟩ := hoff x
      refine ⟨_,bubbleOpen x (lt_min hr hs),rfl,?_⟩
      rintro (p | y) hp hw
      · change p ∈ B ∪ E at hp
        rcases hp with h | h
        · exact False.elim (hb' p h (hitMono (min_le_left _ _) hw))
        · exact False.elim (he' p h (hitMono (min_le_right _ _) hw))
      · exact False.elim hp
  · rintro (q | x)
    · rcases hall q with ⟨V,hV,hq,p,hp,hpV⟩ | ⟨V,hV,hq,p,hp,hpV⟩
      · exact ⟨V,hV,hq,Sum.inl p,Or.inl hp,hpV⟩
      · exact ⟨V,hV,hq,Sum.inl p,Or.inr hp,hpV⟩
    · obtain ⟨V,hV,hy,p,hp,hpV⟩ := hb x
      exact ⟨V,hV,hy,Sum.inl p,Or.inl hp,hpV⟩

/-- Chapter 2, Question 12, margin 49. -/
theorem niemytzkiA_iff_delta (X : Set ℝ) : NiemytzkiA X ↔ Delta X :=
  ⟨delta_of_niemytzkiA,niemytzkiA_of_delta⟩

/-- Increasing-cover definition of a Δ-set. The trace on X of each K n is
relatively closed. Taking complements gives the decreasing-open-expansion version. -/
def IsDeltaSet (X : Set ℝ) : Prop :=
  ∀ A : ℕ → Set X, Monotone A → (∀ x, ∃ n, x ∈ A n) →
    ∃ K : ℕ → Set ℝ, (∀ n, IsClosed (K n)) ∧ Monotone K ∧
      (∀ x : X, ∃ n, x.val ∈ K n) ∧ ∀ n (x : X), x.val ∈ K n → x ∈ A n

theorem delta_iff_closed_cover (X : Set ℝ) : Delta X ↔ IsDeltaSet X := by
  classical
  constructor
  · intro h A hA hc
    let m (x : X) := Nat.find (hc x)
    obtain ⟨K,hK,hm,ho,hr⟩ := h (fun x => step (m x)) (fun _ => stepPos _)
    refine ⟨K,hK,hm,ho,?_⟩
    intro n x hx
    have le : m x ≤ n := by
      by_contra! hlt
      have hh : step (m x) < step n := one_div_lt_one_div_of_lt
        (by positivity) (add_lt_add_right (Nat.cast_lt.mpr hlt) _)
      exact hh.not_ge (hr n x hx)
    exact hA le (Nat.find_spec (hc x))
  · intro h f hf
    let A (n : ℕ) := {x : X | step n ≤ f x}
    exact h A (fun _ _ hle _ hh => (stepAnti hle).trans hh)
      (fun x => let ⟨n,hn⟩ := stepSmall (hf x); ⟨n,hn.le⟩)

/-- Ordinary open disc centred at (x,ρ), radius ρ, with height written as y². -/
def disc (x ρ : ℝ) (p : H) : Prop :=
  (x - p.1)^2 + (p.2.val^2 - ρ)^2 < ρ^2

private theorem disc_hit {x r : ℝ} (hr : 0 < r) {p : H}
    (hd : disc x (r^2/2) p) : hit x r p := by
  have hp := height p
  unfold disc at hd
  have hu : (x - p.1)^2 < (r * p.2.val)^2 := by
    linarith [sq_nonneg (p.2.val^2)]
  have hs : p.2.val^2 * p.2.val^2 < r^2 * p.2.val^2 := by
    linarith [sq_nonneg (x - p.1)]
  refine ⟨(sq_lt_sq₀ hp.le hr.le).mp ((mul_lt_mul_iff_left₀ (pow_pos hp 2)).mp hs),?_⟩
  simpa only [abs_of_pos (mul_pos hr hp)] using sq_lt_sq.mp hu

private theorem hit_disc {x r ρ : ℝ} (hr : 0 < r) (hs : r^2 ≤ ρ) {p : H}
    (h : hit x r p) : disc x ρ p := by
  have hp := height p
  have ha : (x - p.1)^2 < (r * p.2.val)^2 := by
    rw [sq_lt_sq, abs_of_pos (mul_pos hr hp)]
    exact h.2
  have hb := mul_lt_mul_of_pos_right ((sq_lt_sq₀ hp.le hr.le).mpr h.1) (pow_pos hp 2)
  have hc := mul_le_mul_of_nonneg_right hs (sq_nonneg p.2.val)
  unfold disc
  linarith

/-- The formal topology has exactly the tangent-disc neighbourhood condition. -/
theorem open_iff_discs {X : Set ℝ} (U : Set (Plane X)) :
    @IsOpen _ (planeTopology X) U ↔ IsOpen {p : H | Sum.inl p ∈ U} ∧
    ∀ x : X, Sum.inr x ∈ U → ∃ ρ > (0:ℝ), ∀ p : H, disc x.val ρ p → Sum.inl p ∈ U := by
  constructor
  · intro h
    refine ⟨h.1,fun x hx => ?_⟩
    obtain ⟨r,hr,hV⟩ := h.2 x hx
    exact ⟨r^2/2, by positivity, fun p hp => hV p (disc_hit hr hp)⟩
  · rintro ⟨h,h'⟩
    refine ⟨h,fun x hx => ?_⟩
    obtain ⟨ρ,hρ,hV⟩ := h' x hx
    let r := min 1 ρ
    have hr : 0 < r := lt_min one_pos hρ
    have hs : r^2 ≤ ρ := by
      rw [sq]
      exact (mul_le_of_le_one_left hr.le (min_le_left 1 ρ)).trans (min_le_right _ _)
    exact ⟨r,hr,fun p hp => hV p (hit_disc hr hs hp)⟩

/-- The answer to Question 12 in terms of increasing closed refinements. -/
theorem niemytzki_propertyA_iff_deltaSet (X : Set ℝ) :
    NiemytzkiA X ↔ IsDeltaSet X :=
  (niemytzkiA_iff_delta X).trans (delta_iff_closed_cover X)

#print axioms delta_of_niemytzkiA
#print axioms niemytzkiA_of_delta
#print axioms niemytzkiA_iff_delta
#print axioms delta_iff_closed_cover
#print axioms open_iff_discs
#print axioms niemytzki_propertyA_iff_deltaSet

end
end StarCovering
