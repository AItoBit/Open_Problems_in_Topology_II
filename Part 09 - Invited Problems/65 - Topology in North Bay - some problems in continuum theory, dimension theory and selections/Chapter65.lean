import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fiberwise interval maps in Chapter 65

The construction below uses a splitting property of open sections.
It does not assume the existence of an interval map or a Cantor-valued map.
-/

open Filter Topology Set Function

namespace TopologyII.Chapter65

abbrev Segment := ↥(Set.Icc (0 : ℝ) 1)
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

def Factor (f : X → Y) : Prop :=
  ∃ g : X → Y × Segment, Continuous g ∧ Surjective g ∧ ∀ x, (g x).1 = f x

def Fiberwise (f : X → Y) : Prop :=
  ∃ h : X → Segment, Continuous h ∧ ∀ y t, ∃ x, f x = y ∧ h x = t

def Bula (f : X → Y) : Prop :=
  ∃ F H : Set X, IsClosed F ∧ IsClosed H ∧ Disjoint F H ∧ f '' F = univ ∧ f '' H = univ

theorem factor_iff (hf : Continuous f) : Factor f ↔ Fiberwise f := by
  constructor
  · rintro ⟨g, hg, gs, he⟩
    refine ⟨_, hg.snd, fun y t => ?_⟩
    obtain ⟨x, hx⟩ := gs (y,t)
    exact ⟨x, (he x).symm.trans (congrArg Prod.fst hx), congrArg Prod.snd hx⟩
  · rintro ⟨h, hc, hh⟩
    refine ⟨_, hf.prodMk hc, ?_, fun _ => rfl⟩
    rintro ⟨y,t⟩
    obtain ⟨x, h1, h2⟩ := hh y t
    exact ⟨x, Prod.ext h1 h2⟩

omit [TopologicalSpace Y] in
theorem Fiberwise.bula (h : Fiberwise f) : Bula f := by
  obtain ⟨g, hg, hs⟩ := h
  have full (t : Segment) : f '' (g ⁻¹' {t}) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx, ht⟩ := hs y t
    exact ⟨x, ht, hx⟩
  let a : Segment := ⟨0, le_rfl, zero_le_one⟩
  let b : Segment := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨_, _, isClosed_singleton.preimage hg, isClosed_singleton.preimage hg,
    disjoint_left.mpr ?_, full a, full b⟩
  exact fun _ ha hb => zero_ne_one (congrArg Subtype.val
    ((show g _ = a from ha).symm.trans (show g _ = b from hb)))

/-- An open set meeting every fiber. -/
structure Slice (f : X → Y) where
  U : Set X
  op : IsOpen U
  hit : ∀ y, ∃ x ∈ U, f x = y

/-- Two smaller open sections with disjoint closures inside each parent. -/
structure Split (f : X → Y) where
  child : Slice f → Bool → Slice f
  sub : ∀ s i, closure (child s i).U ⊆ s.U
  sep : ∀ s i j x, x ∈ closure (child s i).U → x ∈ closure (child s j).U → i = j

abbrev Piece (f : X → Y) := Slice f × ℝ

/-- Pair a section with the left endpoint of its dyadic interval. -/
def next (S : Split f) (δ : ℝ) (p : Piece f) (b : Bool) : Piece f :=
  (S.child p.1 b, if b then p.2 + δ else p.2)

noncomputable def level (S : Split f) (s : Slice f) : ℕ → Segment → Piece f
  | 0, _ => (s, 0)
  | n+1, t =>
    let p := level S s n t
    let δ := (1/2 : ℝ)^(n+1)
    next S δ p (decide (p.2 + δ < t.val))

variable (S : Split f) (s : Slice f)

omit [TopologicalSpace Y] in
theorem finite_level (n : ℕ) : (range (level S s n)).Finite := by
  induction n with
  | zero => exact (finite_singleton (s, (0:ℝ))).subset (by rintro _ ⟨t, rfl⟩; rfl)
  | succ n ih =>
    let g : Piece f × Bool → Piece f := fun p => next S ((1/2)^(n+1)) p.1 p.2
    apply ((ih.prod (finite_univ (α := Bool))).image g).subset
    rintro _ ⟨t, rfl⟩
    exact ⟨(level S s n t, decide ((level S s n t).2 + (1/2 : ℝ)^(n+1) < t.val)),
      ⟨mem_range_self t, mem_univ _⟩, rfl⟩

omit [TopologicalSpace Y] in
theorem nested (n : ℕ) (t : Segment) :
    closure (level S s (n+1) t).1.U ⊆ closure (level S s n t).1.U :=
  (S.sub (level S s n t).1 (decide ((level S s n t).2 + (1/2 : ℝ)^(n+1) < t.val))).trans subset_closure

omit [TopologicalSpace Y] in
theorem separate (n : ℕ) (t v : Segment) (x : X)
    (ht : x ∈ closure (level S s n t).1.U)
    (hv : x ∈ closure (level S s n v).1.U) : level S s n t = level S s n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (nested S s n t ht) (nested S s n v hv)
    rw [level] at ht hv ⊢
    rw [e] at ht ⊢
    exact congrArg (next S _ (level S s n v)) (S.sep _ _ _ x ht hv)

omit [TopologicalSpace Y] in
theorem bounds (n : ℕ) (t : Segment) :
    t.val ∈ Icc (level S s n t).2 ((level S s n t).2 + (1/2 : ℝ)^n) := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    obtain ⟨hl, hr⟩ := ih
    simp only [level, next, decide_eq_true_eq, mem_Icc, pow_succ]
    split <;> constructor <;> linarith

def graph (S : Split f) (s : Slice f) : Set (X × Segment) :=
  ⋂ n : ℕ, ⋃ p ∈ range (level S s n),
    closure p.1.U ×ˢ {t : Segment | t.val ∈ Icc p.2 (p.2 + (1/2:ℝ)^n)}

omit [TopologicalSpace Y] in
theorem closed_graph : IsClosed (graph S s) :=
  isClosed_iInter fun n => (finite_level S s n).isClosed_biUnion fun _ _ =>
    isClosed_closure.prod (isClosed_Icc.preimage continuous_subtype_val)

omit [TopologicalSpace Y] in
theorem unique_value {x : X} {t v : Segment}
    (ht : (x,t) ∈ graph S s) (hv : (x,v) ∈ graph S s) : t = v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  by_contra hn
  have hp := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  obtain ⟨n, hn'⟩ := (lim.eventually (gt_mem_nhds hp)).exists
  obtain ⟨_, ⟨a, rfl⟩, ha, hat⟩ := mem_iUnion₂.mp (mem_iInter.mp ht n)
  obtain ⟨_, ⟨b, rfl⟩, hb, hbv⟩ := mem_iUnion₂.mp (mem_iInter.mp hv n)
  rw [separate S s n a b x ha hb] at hat
  obtain ⟨ta, tb⟩ := hat
  obtain ⟨va, vb⟩ := hbv
  exact (not_le_of_gt hn') (abs_le.mpr ⟨by linarith, by linarith⟩)

omit [TopologicalSpace Y] in
theorem realizes (hc : ∀ y, IsCompact (f ⁻¹' {y})) (y : Y) (t : Segment) :
    ∃ x, f x = y ∧ (x,t) ∈ graph S s := by
  let F := f ⁻¹' {y}
  let T (n : ℕ) := closure (level S s n t).1.U
  have h : (F ∩ ⋂ n, T n).Nonempty := by
    apply (hc y).inter_iInter_nonempty T (fun _ => isClosed_closure)
    intro u
    obtain ⟨x, hx, he⟩ := (level S s (u.sup id) t).1.hit y
    have hm : Antitone T := antitone_nat_of_succ_le fun i => nested S s i t
    exact ⟨x, he, mem_iInter₂.mpr fun i hi =>
      hm (show i ≤ u.sup id from Finset.le_sup (f := id) hi) (subset_closure hx)⟩
  obtain ⟨x, hx, ht⟩ := h
  exact ⟨x, hx, mem_iInter.mpr fun n => mem_iUnion₂.mpr
    ⟨_, mem_range_self t, mem_iInter.mp ht n, bounds S s n t⟩⟩

omit [TopologicalSpace Y] in
theorem fiberwise_of_split [NormalSpace X] (hc : ∀ y, IsCompact (f ⁻¹' {y}))
    (hs : Surjective f) (S : Split f) : Fiberwise f := by
  let u : Slice f := ⟨univ, isOpen_univ, fun y => by
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x, trivial, hx⟩⟩
  let R := graph S u
  let D := Prod.fst '' R
  have hd : IsClosed D := isClosedMap_fst_of_compactSpace _ (closed_graph S u)
  have sel (x : D) : ∃ t, (x.val, t) ∈ R := by
    obtain ⟨⟨a,t⟩, ha, he⟩ := x.property
    exact ⟨t, (show a = x.val from he) ▸ ha⟩
  choose h hh using sel
  have ch : Continuous h := by
    rw [continuous_iff_isClosed]
    intro C hC
    have eq : h ⁻¹' C = Subtype.val ⁻¹' (Prod.fst '' (R ∩ (Prod.snd ⁻¹' C))) := by
      ext x
      constructor
      · exact fun hx => ⟨(x.val,h x), ⟨hh x, hx⟩, rfl⟩
      · rintro ⟨⟨a,t⟩, ⟨ha, ht⟩, he⟩
        have ha' : (x.val,t) ∈ R := (show a = x.val from he) ▸ ha
        change h x ∈ C
        exact (unique_value S u ha' (hh x)) ▸ (show t ∈ C from ht)
    rw [eq]
    exact (isClosedMap_fst_of_compactSpace _
      ((closed_graph S u).inter (hC.preimage continuous_snd))).preimage continuous_subtype_val
  let H : C(D, ℝ) := ⟨_, continuous_subtype_val.comp ch⟩
  obtain ⟨g, hg, hg'⟩ := H.exists_extension_forall_mem_of_isClosedEmbedding
    (t := Icc (0:ℝ) 1) (fun x => (h x).property) ⟨0, le_rfl, zero_le_one⟩
    hd.isClosedEmbedding_subtypeVal
  refine ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _, fun y t => ?_⟩
  obtain ⟨x, he, hx⟩ := realizes S u hc y t
  let z : D := ⟨x, (x,t), hx, rfl⟩
  exact ⟨x, he, Subtype.ext ((congrFun hg' z).trans
    (congrArg Subtype.val (unique_value S u (hh z) hx)))⟩

/-- A clopen basis expressed by its neighborhood criterion. -/
def ClopenBase (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∀ V, IsOpen V → y ∈ V → ∃ U, IsClopen U ∧ y ∈ U ∧ U ⊆ V

theorem patch [LindelofSpace Y] (hb : ClopenBase Y) (V : Y → Set Y)
    (ho : ∀ y, IsOpen (V y)) (hc : ∀ y, y ∈ V y) :
    ∃ j : Y → Y, (∀ y, y ∈ V (j y)) ∧ ∀ y, ∀ᶠ z in 𝓝 y, j z = j y := by
  classical
  rcases isEmpty_or_nonempty Y with hy | hn
  · exact ⟨id, hc, fun y => isEmptyElim y⟩
  obtain ⟨y₀⟩ := hn
  choose U hu hm hs using fun y => hb y (V y) (ho y) (hc y)
  obtain ⟨r, hr, hcover⟩ := isLindelof_univ.elim_countable_subcover U
    (fun y => (hu y).isOpen) (fun y _ => mem_iUnion.mpr ⟨y, hm y⟩)
  obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (hcover (mem_univ y₀))
  obtain ⟨g, rfl⟩ := hr.exists_eq_range ⟨a, ha⟩
  have covers (y : Y) : ∃ n, y ∈ U (g n) := by
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
    exact ⟨n, h⟩
  let k y := Nat.find (covers y)
  have hits (y : Y) : y ∈ U (g (k y)) := Nat.find_spec (covers y)
  refine ⟨g ∘ k, fun y => hs _ (hits y), fun y => ?_⟩
  have cl : IsClosed (⋃ n ∈ Iio (k y), U (g n)) :=
    (finite_Iio _).isClosed_biUnion (fun i _ => (hu _).isClosed)
  have hnot : y ∉ ⋃ n ∈ Iio (k y), U (g n) := by
    intro he
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp he
    exact Nat.find_min (covers y) hi hiy
  filter_upwards [(hu _).isOpen.mem_nhds (hits y), cl.isOpen_compl.mem_nhds hnot]
    with z hz hz'
  apply congrArg g
  exact le_antisymm (Nat.find_min' (covers z) hz) (le_of_not_gt fun h =>
    hz' (mem_iUnion₂.mpr ⟨k z, h, hits z⟩))

theorem choose_pair [T2Space X] [NormalSpace X] {W : Set X} (hw : IsOpen W)
    {a b : X} (ha : a ∈ W) (hb : b ∈ W) (hne : a ≠ b) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ closure U ⊆ W ∧
      closure V ⊆ W ∧ Disjoint (closure U) (closure V) := by
  obtain ⟨A,B,hA,hB,ha',hb',hd⟩ := t2_separation hne
  obtain ⟨U,hu,hau,huc⟩ := normal_exists_closure_subset isClosed_singleton
    (hw.inter hA) (singleton_subset_iff.mpr ⟨ha, ha'⟩)
  obtain ⟨V,hv,hbv,hvc⟩ := normal_exists_closure_subset isClosed_singleton
    (hw.inter hB) (singleton_subset_iff.mpr ⟨hb, hb'⟩)
  exact ⟨U,V,hu,hv,hau (mem_singleton _),hbv (mem_singleton _),
    huc.trans inter_subset_left,hvc.trans inter_subset_left,
    hd.mono (huc.trans inter_subset_right) (hvc.trans inter_subset_right)⟩

/-- Perfection in the form needed for the splitting argument. -/
def NoIsolatedFibers (f : X → Y) : Prop :=
  ∀ x : X, ∀ W, IsOpen W → x ∈ W → ∃ z ∈ W, f z = f x ∧ x ≠ z

theorem split_clopen [LindelofSpace Y] [T2Space X] [NormalSpace X]
    (hb : ClopenBase Y) (hf : Continuous f) (ho : IsOpenMap f)
    (hp : NoIsolatedFibers f) : Nonempty (Split f) := by
  classical
  have localPair (w : Slice f) (y : Y) :
      ∃ U V, IsOpen U ∧ IsOpen V ∧ y ∈ f '' U ∧ y ∈ f '' V ∧ closure U ⊆ w.U ∧
        closure V ⊆ w.U ∧ Disjoint (closure U) (closure V) := by
    obtain ⟨a,ha,ea⟩ := w.hit y
    obtain ⟨b,hb',eb,hne⟩ := hp a w.U w.op ha
    obtain ⟨U,V,hu,hv,au,bv,huc,hvc,hd⟩ := choose_pair w.op ha hb' hne
    exact ⟨U,V,hu,hv,⟨a,au,ea⟩,⟨b,bv,eb.trans ea⟩,huc,hvc,hd⟩
  choose U V hu hv hitU hitV su sv sd using localPair
  choose j hj hj' using fun w => patch hb (fun y => f '' U w y ∩ f '' V w y)
    (fun y => (ho _ (hu w y)).inter (ho _ (hv w y))) (fun y => ⟨hitU w y, hitV w y⟩)
  let W (w : Slice f) (i : Bool) : Y → Set X := if i then V w else U w
  have op (w : Slice f) (i : Bool) (y : Y) : IsOpen (W w i y) := by
    cases i
    · exact hu w y
    · exact hv w y
  have hit (w : Slice f) (i : Bool) (y : Y) : y ∈ f '' W w i (j w y) := by
    cases i
    · exact (hj w y).1
    · exact (hj w y).2
  let E (w : Slice f) (i : Bool) := {x | x ∈ W w i (j w (f x))}
  have ev (w : Slice f) (x : X) : ∀ᶠ z in 𝓝 x, j w (f z) = j w (f x) :=
    hf.continuousAt.eventually (hj' w (f x))
  have eo (w : Slice f) (i : Bool) : IsOpen (E w i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [ev w x, (op w i (j w (f x))).mem_nhds hx] with z hz hz'
    exact show z ∈ W w i (j w (f z)) from hz.symm ▸ hz'
  have eh (w : Slice f) (i : Bool) (y : Y) : ∃ x ∈ E w i, f x = y := by
    obtain ⟨x, hx, he⟩ := hit w i y
    exact ⟨x, show x ∈ W w i (j w (f x)) from he.symm ▸ hx, he⟩
  have ec (w : Slice f) (i : Bool) (x : X) (hx : x ∈ closure (E w i)) :
      x ∈ closure (W w i (j w (f x))) := by
    apply mem_closure_iff.mpr
    intro A ha hxa
    obtain ⟨B,hB,hbo,hxb⟩ := mem_nhds_iff.mp (ev w x)
    obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := mem_closure_iff.mp hx _ (ha.inter hbo) ⟨hxa,hxb⟩
    exact ⟨z,hz, (show j w (f z) = j w (f x) from hB hz') ▸
      (show z ∈ W w i (j w (f z)) from hz'')⟩
  refine ⟨⟨fun w i => ⟨E w i, eo w i, eh w i⟩, ?_, ?_⟩⟩
  · intro w i x hx
    cases i
    · exact su w _ (ec w false x hx)
    · exact sv w _ (ec w true x hx)
  · intro w i k x hx hz
    have nd : x ∈ closure (U w (j w (f x))) → x ∉ closure (V w (j w (f x))) := fun h => disjoint_left.mp (sd w (j w (f x))) h
    cases i <;> cases k
    · rfl
    · exact False.elim (nd (ec w false x hx) (ec w true x hz))
    · exact False.elim (nd (ec w false x hz) (ec w true x hx))
    · rfl

theorem factor_clopen [LindelofSpace Y] [T2Space X] [NormalSpace X]
    (hb : ClopenBase Y) (hf : Continuous f) (ho : IsOpenMap f)
    (hs : Surjective f) (hc : ∀ y, IsCompact (f ⁻¹' {y}))
    (hp : NoIsolatedFibers f) : Factor f ∧ Fiberwise f ∧ Bula f := by
  obtain ⟨S⟩ := split_clopen hb hf ho hp
  have h := fiberwise_of_split hc hs S
  exact ⟨(factor_iff hf).mpr h, h, h.bula⟩

#print axioms factor_iff
#print axioms Fiberwise.bula
#print axioms fiberwise_of_split
#print axioms factor_clopen

section Selections

variable {Z : Type*} [MetricSpace Z] {Φ : Y → Set Z}

def Lower (Φ : Y → Set Z) : Prop :=
  ∀ U, IsOpen U → IsOpen {y | (Φ y ∩ U).Nonempty}

def Upper (Φ : Y → Set Z) : Prop :=
  ∀ U, IsOpen U → IsOpen {y | Φ y ⊆ U}

structure Tube (Φ : Y → Set Z) where
  U : Y → Set Z
  op : ∀ y, IsOpen (U y)
  loc : ∀ y, ∀ᶠ z in 𝓝 y, U z = U y
  hit : ∀ y, (Φ y ∩ U y).Nonempty

variable [LindelofSpace Y]

theorem refine_tube (hb : ClopenBase Y) (hl : Lower Φ) (T : Tube Φ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : Tube Φ, (∀ y, closure (B.U y) ⊆ T.U y) ∧
      ∀ y, ∀ a ∈ closure (B.U y), ∀ b ∈ closure (B.U y), dist a b ≤ ε := by
  choose x hx ht using fun y => T.hit y
  choose δ hd hs using fun y => Metric.mem_nhds_iff.mp ((T.op y).mem_nhds (ht y))
  let r (y : Y) := min (δ y / 2) (ε / 2)
  let U y := Metric.ball (x y) (r y)
  have hc y : closure (U y) ⊆ Metric.closedBall (x y) (r y) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have ev y : ∀ᶠ z in 𝓝 y, T.U z = T.U y ∧ (Φ z ∩ U y).Nonempty := by
    have hr : 0 < r y := lt_min (half_pos (hd y)) (half_pos he)
    exact (T.loc y).and ((hl _ Metric.isOpen_ball).mem_nhds
      (show (Φ y ∩ U y).Nonempty from ⟨x y, hx y, Metric.mem_ball_self hr⟩))
  choose V hv vo vm using fun y => mem_nhds_iff.mp (ev y)
  obtain ⟨j,hj,hj'⟩ := patch hb V vo vm
  have h y : T.U y = T.U (j y) ∧ (Φ y ∩ U (j y)).Nonempty := hv _ (hj y)
  refine ⟨⟨U ∘ j, fun _ => Metric.isOpen_ball, fun y => (hj' y).mono
    (fun _ hz => congrArg U hz), fun y => (h y).2⟩, ?_, ?_⟩
  · intro y a ha
    rw [(h y).1]
    apply hs
    have d := (Metric.mem_closedBall.mp (hc (j y) ha)).trans (min_le_left _ _)
    exact Metric.mem_ball.mpr (d.trans_lt (half_lt_self (hd _)))
  · intro y a ha b hb'
    have da := (Metric.mem_closedBall.mp (hc (j y) ha)).trans (min_le_right _ _)
    have db := (Metric.mem_closedBall.mp (hc (j y) hb')).trans (min_le_right _ _)
    exact (dist_triangle_right a b (x (j y))).trans (by linarith)

theorem select_in_open (hb : ClopenBase Y) (hl : Lower Φ)
    (hc : ∀ y, IsCompact (Φ y)) {W : Set Z} (hw : IsOpen W)
    (hh : ∀ y, (Φ y ∩ W).Nonempty) :
    ∃ g : Y → Z, Continuous g ∧ ∀ y, g y ∈ Φ y ∩ W := by
  choose step shrink small using fun (n : ℕ) (T : Tube Φ) =>
    refine_tube hb hl T (1 / (n + 1)) (by positivity)
  let A : Tube Φ := ⟨fun _ => W, fun _ => hw, fun _ => Eventually.of_forall fun _ => rfl, hh⟩
  let T (n : ℕ) : Tube Φ := Nat.rec A step n
  have sub (n : ℕ) (y : Y) : closure ((T (n+1)).U y) ⊆ (T n).U y := shrink n (T n) y
  have existsVal (y : Y) : (Φ y ∩ ⋂ n : ℕ, closure ((T n).U y)).Nonempty := by
    apply (hc y).inter_iInter_nonempty _ (fun _ => isClosed_closure)
    intro u
    obtain ⟨x,hx,hx'⟩ := (T (u.sup id)).hit y
    have hm : Antitone (fun n => closure ((T n).U y)) :=
      antitone_nat_of_succ_le fun i => (sub i y).trans subset_closure
    exact ⟨x, hx, mem_iInter₂.mpr fun i hi =>
      hm (show i ≤ u.sup id from Finset.le_sup (f := id) hi) (subset_closure hx')⟩
  choose g hg hg' using existsVal
  refine ⟨g, continuous_iff_continuousAt.mpr ?_,
    fun y => ⟨hg y, sub 0 y (mem_iInter.mp (hg' y) 1)⟩⟩
  intro y
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  filter_upwards [(T (n+1)).loc y] with z hz
  have h := mem_iInter.mp (hg' z) (n+1)
  rw [hz] at h
  exact (small n (T n) y _ h _ (mem_iInter.mp (hg' y) (n+1))).trans_lt hn

theorem point_selections (hb : ClopenBase Y) (hl : Lower Φ)
    (hc : ∀ y, IsCompact (Φ y)) (hp : ∀ y, ∃ a ∈ Φ y, ∃ b ∈ Φ y, a ≠ b) :
    ∃ g h : Y → Z, Continuous g ∧ Continuous h ∧
      ∀ y, g y ∈ Φ y ∧ h y ∈ Φ y ∧ g y ≠ h y := by
  let Ψ y := Φ y ×ˢ Φ y
  have hψ : Lower Ψ := by
    intro W hw
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨⟨a,b⟩,⟨ha,hb'⟩,hw'⟩
    obtain ⟨U,V,hu,hv,au,bv,hsub⟩ := isOpen_prod_iff.mp hw a b hw'
    filter_upwards [(hl _ hu).mem_nhds (show (Φ y ∩ U).Nonempty from ⟨a,ha,au⟩),
      (hl _ hv).mem_nhds (show (Φ y ∩ V).Nonempty from ⟨b,hb',bv⟩)] with z hz hz'
    obtain ⟨u,hu',hu''⟩ := hz
    obtain ⟨v,hv',hv''⟩ := hz'
    exact ⟨(u,v), ⟨hu',hv'⟩, hsub ⟨hu'',hv''⟩⟩
  have op : IsOpen {p : Z × Z | p.1 ≠ p.2} := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hh (y : Y) : (Ψ y ∩ {p | p.1 ≠ p.2}).Nonempty := by
    obtain ⟨a,ha,b,hb',hne⟩ := hp y
    exact ⟨(a,b), ⟨ha,hb'⟩, hne⟩
  obtain ⟨g,hg,hs⟩ := select_in_open hb hψ (fun y => (hc y).prod (hc y)) op hh
  exact ⟨_,_,hg.fst,hg.snd, fun y => ⟨(hs y).1.1,(hs y).1.2,(hs y).2⟩⟩

theorem strict_upper_selection (hb : ClopenBase Y) (hl : Lower Φ)
    (hc : ∀ y, IsCompact (Φ y)) (hp : ∀ y, ∃ a ∈ Φ y, ∃ b ∈ Φ y, a ≠ b) :
    ∃ θ : Y → Set Z, Upper θ ∧ ∀ y, IsCompact (θ y) ∧ (θ y).Nonempty ∧
      θ y ⊆ Φ y ∧ (Φ y \ θ y).Nonempty := by
  obtain ⟨g,h,hg,_,hs⟩ := point_selections hb hl hc hp
  refine ⟨fun y => {g y}, fun U hu => ?_, fun y => ⟨isCompact_singleton,
    singleton_nonempty _, singleton_subset_iff.mpr (hs y).1, h y, (hs y).2.1, (hs y).2.2.symm⟩⟩
  simpa only [singleton_subset_iff] using (show IsOpen {y | g y ∈ U} from hu.preimage hg)

#print axioms point_selections
#print axioms strict_upper_selection

end Selections

end TopologyII.Chapter65
