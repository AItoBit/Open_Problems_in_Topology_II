import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Fixed point results for Chapter 31

The triod is a union of three coordinate intervals with a common endpoint.
The limit uses the induced topology on the actual space of threads.
-/
noncomputable section
namespace TopologyII.Chapter31
open Set Topology unitInterval

def FPP (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → X, Continuous f → ∃ x, f x = x

theorem interval_fpp : FPP I := by
  intro f hf
  exact intermediate_value_univ₂ (a := (1 : I)) (b := (0 : I)) hf continuous_id
    (f 1).property.2 (f 0).property.1

def fanSet (A : Type*) : Set (A → I) :=
  {x | ∀ i j, i ≠ j → x i = 0 ∨ x j = 0}

abbrev Fan (A : Type*) := ↥(fanSet A)
abbrev Triod := Fan (Fin 3)

theorem fan_closed (A : Type*) : IsClosed (fanSet A) := by
  have he : fanSet A = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
      {x : A → I | x i = 0} ∪ {x | x j = 0} := by
    ext x
    simp [fanSet]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply j) continuous_const)

instance fanCompact (A : Type*) : CompactSpace (Fan A) :=
  isCompact_iff_compactSpace.mp (fan_closed A).isCompact

variable {A : Type*}

def hub (A : Type*) : Fan A := ⟨fun _ => 0, fun _ _ _ => Or.inl rfl⟩

def arm [DecidableEq A] (i : A) (t : I) : Fan A :=
  ⟨fun j => if j = i then t else 0, by
    intro j k h
    by_cases hj : j = i
    · exact Or.inr (if_neg (fun hk => h (hj.trans hk.symm)))
    · exact Or.inl (if_neg hj)⟩

theorem arm_continuous [DecidableEq A] (i : A) : Continuous (arm i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp [h, continuous_id']
  · simp [h, continuous_const]

theorem fan_fpp (A : Type*) : FPP (Fan A) := by
  classical
  intro f hf
  by_cases hh : f (hub A) = hub A
  · exact ⟨hub A,hh⟩
  have aux : ∃ i, (f (hub A)).val i ≠ 0 := by
    by_contra! h
    exact hh (Subtype.ext (funext h))
  obtain ⟨i,hi⟩ := aux
  let g (t : I) := (f (arm i t)).val i
  have hg : Continuous g := (continuous_apply i).comp
    (hf.comp (arm_continuous i)).subtype_val
  obtain ⟨t,ht⟩ := interval_fpp g hg
  have hn : g t ≠ 0 := by
    intro he
    have hz := ht.symm.trans he
    have ha : arm i 0 = hub A := by
      apply Subtype.ext
      funext j
      simp [arm,hub]
    exact hi (by simpa [hz,g,ha] using he)
  refine ⟨arm i t,Subtype.ext (funext (fun j => ?_))⟩
  by_cases hji : j = i
  · subst j
    simpa [arm, g] using ht
  · exact ((f (arm i t)).property i j (Ne.symm hji)).resolve_left hn |>.trans
      (if_neg hji).symm

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def Split (b : X → X) : Prop :=
  ∃ s : X → X, Continuous s ∧ ∀ x, b (s x) = x

theorem problem4_split (f g : Triod → Triod) (hf : Split f) (hg : Continuous g) :
    ∃ x, f x = g x := by
  obtain ⟨s,hs,rs⟩ := hf
  obtain ⟨x,hx⟩ := fan_fpp _ (g ∘ s) (hg.comp hs)
  exact ⟨s x,(rs x).trans hx.symm⟩

/-! ## Inverse limits -/

def threadSet (b : ℕ → X → X) : Set (ℕ → X) :=
  {x | ∀ n, b n (x (n+1)) = x n}

abbrev Limit (b : ℕ → X → X) := ↥(threadSet b)

theorem limit_compact [CompactSpace X] [T2Space X] (b : ℕ → X → X)
    (hb : ∀ n, Continuous (b n)) : CompactSpace (Limit b) := by
  have he : threadSet b = ⋂ n, {x : ℕ → X | b n (x (n+1)) = x n} := by
    ext x
    simp [threadSet]
  apply isCompact_iff_compactSpace.mp
  rw [he]
  exact (isClosed_iInter fun n =>
    isClosed_eq ((hb n).comp (continuous_apply (n+1))) (continuous_apply n)).isCompact

private def lower (b : ℕ → X → X) : ℕ → ℕ → X → X
  | 0, _ => id
  | n+1, k => if k ≤ n then lower b n k ∘ b n else id

omit [TopologicalSpace X] in
private theorem lower_self (b : ℕ → X → X) (n : ℕ) (u : X) :
    lower b n n u = u := by
  cases n <;> simp [lower]

omit [TopologicalSpace X] in
private theorem lower_next (b : ℕ → X → X) (n k : ℕ) (h : k < n) (u : X) :
    b k (lower b n (k+1) u) = lower b n k u := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases he : k = n
    · subst k
      simp only [lower_self,lower,le_refl,if_true,Function.comp_apply]
      simp
    · have h' : k < n := by omega
      simp only [lower, if_pos (show k+1 ≤ n from h'), if_pos h'.le, Function.comp_apply]
      exact ih h' _

private theorem lower_cont (b : ℕ → X → X) (hb : ∀ k, Continuous (b k)) (n k : ℕ) :
    Continuous (lower b n k) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    rw [lower]
    split
    · exact ih.comp (hb n)
    · exact continuous_id

private def fill (b s : ℕ → X → X) (n : ℕ) : ℕ → X → X
  | 0 => lower b n 0
  | k+1 => if k < n then lower b n (k+1) else s k ∘ fill b s n k

omit [TopologicalSpace X] in
private theorem fill_low (b s : ℕ → X → X) (n k : ℕ) (hk : k ≤ n) :
    fill b s n k = lower b n k := by
  cases k with
  | zero => rfl
  | succ k => simp [fill,show k < n from hk]

theorem limit_section (b : ℕ → X → X) (hb : ∀ k, Continuous (b k))
    (rs : ∀ k, Split (b k)) (n : ℕ) :
    ∃ s : X → Limit b, Continuous s ∧ ∀ x, (s x).val n = x := by
  unfold Split at rs
  choose s hs hbs using rs
  have thread (x : X) : (fun k => fill b s n k x) ∈ threadSet b := by
    intro k
    change b k (fill b s n (k+1) x) = fill b s n k x
    by_cases hk : k < n
    · rw [fill_low b s n (k+1) hk, fill_low b s n k hk.le]
      exact lower_next b n k hk x
    · rw [fill, if_neg hk, Function.comp_apply, hbs]
  refine ⟨fun x => ⟨_,thread x⟩, Continuous.subtype_mk ?_ _, ?_⟩
  · apply continuous_pi
    intro k
    change Continuous (fill b s n k)
    induction k with
    | zero => exact lower_cont b hb n 0
    | succ k ih =>
      rw [fill]
      split
      · exact lower_cont b hb n _
      · exact (hs k).comp ih
  · intro x
    change fill b s n n x = x
    rw [fill_low b s n n le_rfl, lower_self]

theorem limit_fpp [CompactSpace X] [T2Space X] (fx : FPP X)
    (b : ℕ → X → X) (hb : ∀ n, Continuous (b n)) (rs : ∀ n, Split (b n)) :
    FPP (Limit b) := by
  letI := limit_compact b hb
  intro f hf
  let F (i : ℕ) := {x : Limit b | (f x).val i = x.val i}
  have cl (i : ℕ) : IsClosed (F i) :=
    isClosed_eq ((continuous_apply i).comp hf.subtype_val)
      ((continuous_apply i).comp continuous_subtype_val)
  have ne (i : ℕ) : (F i).Nonempty := by
    obtain ⟨s,hs,he⟩ := limit_section b hb rs i
    obtain ⟨x,hx⟩ := fx (fun x => (f (s x)).val i)
      ((continuous_apply i).comp (hf.comp hs).subtype_val)
    exact ⟨s x,hx.trans (he x).symm⟩
  have dec (i : ℕ) : F (i+1) ⊆ F i :=
    fun x hx => ((f x).property i).symm.trans ((congrArg (b i) hx).trans (x.property i))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F dec ne (cl 0).isCompact cl
  exact ⟨x,Subtype.ext (funext (mem_iInter.mp hx))⟩

theorem problem2_split (b : ℕ → Triod → Triod)
    (hb : ∀ n, Continuous (b n)) (rs : ∀ n, Split (b n)) : FPP (Limit b) :=
  limit_fpp (fan_fpp _) b hb rs

/-- A commuting pair without coincidence induces a fixed-point-free self-map. -/
theorem problem4_to_obstruction (f g : X → X) (hg : Continuous g)
    (comm : Function.Commute f g) (sep : ∀ x, f x ≠ g x) :
    ¬ FPP (Limit (fun _ => f)) := by
  let L := Limit (fun _ => f)
  let F (x : L) : L := ⟨fun n => g (x.val (n+1)), fun n =>
    (comm (x.val (n+2))).trans (congrArg g (x.property (n+1)))⟩
  have hf : Continuous F :=
    Continuous.subtype_mk (continuous_pi fun n => hg.comp
      ((continuous_apply (n+1)).comp continuous_subtype_val)) _
  intro h
  obtain ⟨x,hx⟩ := h F hf
  exact sep (x.val 1) ((x.property 0).trans (congrArg (fun y : L => y.val 0) hx).symm)

/-! ## Almost continuous retracts with the ambient codomain -/

def Almost (r : X → Y) : Prop :=
  ∀ W : Set (X × Y), IsOpen W → (∀ x, (x,r x) ∈ W) →
    ∃ g : X → Y, Continuous g ∧ ∀ x, (x,g x) ∈ W

def AlmostRetract (S : Set X) : Prop :=
  ∃ r : X → X, Almost r ∧ (∀ x, r x ∈ S) ∧ ∀ x ∈ S, r x = x

theorem fixed_of_almost [T2Space X] (h : FPP X) {r : X → X} (hr : Almost r) :
    ∃ x, r x = x := by
  by_contra! hn
  obtain ⟨g,hg,ne⟩ := hr {p | p.2 ≠ p.1}
    (isOpen_ne_fun continuous_snd continuous_fst) hn
  obtain ⟨x,hx⟩ := h g hg
  exact ne x hx

theorem problem14_extendible [T2Space X] (h : FPP X) {S : Set X} (hr : AlmostRetract S)
    (f : S → S) (g : X → X) (hg : Continuous g) (he : ∀ x : S, g x.val = (f x).val) :
    ∃ x, f x = x := by
  obtain ⟨r,ar,into,fix⟩ := hr
  have ha : Almost (g ∘ r) := by
    intro W op gr
    obtain ⟨v,hv,gv⟩ := ar ((fun p : X × X => (p.1,g p.2)) ⁻¹' W)
      (op.preimage (continuous_fst.prodMk (hg.comp continuous_snd))) gr
    exact ⟨g ∘ v,hg.comp hv,gv⟩
  obtain ⟨x,hx⟩ := fixed_of_almost h ha
  have hxS : x ∈ S := by
    have eq := (he ⟨r x,into x⟩).symm.trans hx
    exact eq ▸ (f ⟨r x,into x⟩).property
  refine ⟨⟨x,hxS⟩,Subtype.ext ((he ⟨x,hxS⟩).symm.trans ?_)⟩
  change g x = x
  simpa only [Function.comp_apply,fix x hxS] using hx

theorem square_almost_retract (br : FPP (I × I)) {S : Set (I × I)}
    (cl : IsClosed S) (hr : AlmostRetract S) : FPP S := by
  letI : TietzeExtension.{0,0} I := TietzeExtension.of_retract
    (⟨Subtype.val,continuous_subtype_val⟩ : C(I, ℝ))
    ⟨Set.projIcc 0 1 (show (0 : ℝ) ≤ 1 by exact zero_le_one), continuous_projIcc⟩
    (by ext x; simp)
  intro f hf
  let a : C(S, I × I) := ⟨fun x => (f x).val, hf.subtype_val⟩
  obtain ⟨g,hg⟩ := a.exists_restrict_eq cl
  exact problem14_extendible br hr f g (map_continuous g) (fun x =>
    congrArg (fun q : C(S, I × I) => q x) hg)

theorem problem14_two_steps (br : FPP (I × I)) {S : Set (I × I)}
    (cl : IsClosed S) (hs : AlmostRetract S) {T : Set S} (ht : AlmostRetract T)
    (ext : ∀ f : T → T, Continuous f →
      ∃ g : S → S, Continuous g ∧ ∀ x : T, g x.val = (f x).val) : FPP T := by
  intro f hf
  obtain ⟨g,hg,he⟩ := ext f hf
  exact problem14_extendible (square_almost_retract br cl hs) ht f g hg he

/-! ## Invariant fibers and unions -/

theorem fixed_on_invariant (S : Set X) (h : FPP S) (f : X → X) (hf : Continuous f)
    (inv : MapsTo f S S) : ∃ x, f x = x := by
  obtain ⟨x,hx⟩ := h (fun x => ⟨f x.val,inv x.property⟩)
    ((hf.comp continuous_subtype_val).subtype_mk _)
  exact ⟨x.val,congrArg Subtype.val hx⟩

theorem problem15_16_fibers [CompactSpace X] (q : X → I) (hq : Continuous q)
    (onto : Function.Surjective q) (fib : ∀ t, FPP ↥{x | q x = t})
    (f : X → X) (hf : Continuous f)
    (respect : ∀ x y, q x = q y → q (f x) = q (f y)) : ∃ x, f x = x := by
  choose s hs using (fun t => onto t)
  let g (t : I) := q (f (s t))
  have sem (x : X) : g (q x) = q (f x) := respect _ _ (hs _)
  have hg : Continuous g := by
    apply (hq.isClosedMap.isQuotientMap hq onto).continuous_iff.mpr
    rw [show g ∘ q = q ∘ f from funext sem]
    exact hq.comp hf
  obtain ⟨t,ht⟩ := interval_fpp g hg
  refine fixed_on_invariant _ (fib t) f hf ?_
  intro x hx
  exact (sem x).symm.trans ((congrArg g (show q x = t from hx)).trans ht)

theorem problem24_27_product (h : FPP X) (f : X × I → X × I) (hf : Continuous f)
    (respect : ∀ x y t, (f (x,t)).2 = (f (y,t)).2) : ∃ z, f z = z := by
  obtain ⟨a,_⟩ := h id continuous_id
  obtain ⟨t,ht⟩ := interval_fpp (fun t => (f (a,t)).2)
    (hf.comp (continuous_const.prodMk continuous_id)).snd
  obtain ⟨x,hx⟩ := h (fun x => (f (x,t)).1)
    (hf.comp (continuous_id.prodMk continuous_const)).fst
  exact ⟨(x,t), Prod.ext hx ((respect x a t).trans ht)⟩

private theorem fixed_side (S T : Set X) (hs : IsClosed S) (ht : IsClosed T)
    (cov : S ∪ T = univ) (p : X) (inter : S ∩ T = {p}) (fs : FPP S)
    (f : X → X) (hf : Continuous f) (hp : f p ∈ S) : ∃ x, f x = x := by
  classical
  have ps : p ∈ S := (show p ∈ S ∩ T by rw [inter]; exact rfl).1
  let r (x : X) := if x ∈ S then x else p
  have hr : Continuous r := by
    have a : ContinuousOn r S := continuousOn_id.congr (fun _ hx => if_pos hx)
    have b : ContinuousOn r T := by
      apply continuousOn_const.congr
      intro x hx
      by_cases h : x ∈ S
      · have : x = p := show x ∈ ({p} : Set X) from inter ▸ (show x ∈ S ∩ T from ⟨h,hx⟩)
        exact (if_pos h).trans this
      · exact if_neg h
    exact continuousOn_univ.mp (cov ▸ a.union_of_isClosed b hs ht)
  have into (x : X) : r x ∈ S := by
    unfold r
    split <;> assumption
  obtain ⟨x,hx⟩ := fixed_on_invariant S fs (r ∘ f) (hr.comp hf) (fun _ _ => into _)
  by_cases h : f x ∈ S
  · exact ⟨x,by simpa [r,h] using hx⟩
  · have eq : p = x := by simpa [r,h] using hx
    exact (h (eq ▸ hp)).elim

theorem problem23_point (S T : Set X) (hs : IsClosed S) (ht : IsClosed T)
    (cov : S ∪ T = univ) (p : X) (inter : S ∩ T = {p}) (fs : FPP S) (ft : FPP T) :
    FPP X := by
  intro f hf
  have h : f p ∈ S ∪ T := by rw [cov]; trivial
  rcases h with hp | hp
  · exact fixed_side S T hs ht cov p inter fs f hf hp
  · exact fixed_side T S ht hs ((union_comm _ _).trans cov) p
      ((inter_comm _ _).trans inter) ft f hf hp

/-- A fixed point on the cylinder exists when each horizontal slice has
a connected set of solutions of the first-coordinate equation. -/
theorem problem24_27_connected [CompactSpace X] [T2Space X] (h : FPP X)
    (f : X × I → X × I) (hf : Continuous f)
    (conn : ∀ t : I, IsPreconnected {x : X | (f (x,t)).1 = x}) :
    ∃ z, f z = z := by
  let E := {z : X × I | (f z).1 = z.1}
  let A := Prod.snd '' (E ∩ {z | (f z).2 ≤ z.2})
  let B := Prod.snd '' (E ∩ {z | z.2 ≤ (f z).2})
  have cl : IsClosed E := isClosed_eq hf.fst continuous_fst
  have ca : IsClosed A :=
    ((cl.inter (isClosed_le hf.snd continuous_snd)).isCompact.image continuous_snd).isClosed
  have cb : IsClosed B :=
    ((cl.inter (isClosed_le continuous_snd hf.snd)).isCompact.image continuous_snd).isClosed
  have ex (t : I) : ∃ x : X, (x,t) ∈ E :=
    h (fun x => (f (x,t)).1) (hf.comp (continuous_id.prodMk continuous_const)).fst
  have cover : univ ⊆ A ∪ B := by
    intro t _
    obtain ⟨x,hx⟩ := ex t
    rcases le_total (f (x,t)).2 t with lt | gt
    · exact Or.inl ⟨(x,t),⟨hx,lt⟩,rfl⟩
    · exact Or.inr ⟨(x,t),⟨hx,gt⟩,rfl⟩
  obtain ⟨a,ha⟩ := ex 1
  obtain ⟨b,hb⟩ := ex 0
  obtain ⟨t,_,ta,tb⟩ := isPreconnected_closed_iff.mp isPreconnected_univ A B ca cb cover
    ⟨1,mem_univ _,(a,1),⟨ha,(f (a,1)).2.property.2⟩,rfl⟩
    ⟨0,mem_univ _,(b,0),⟨hb,(f (b,0)).2.property.1⟩,rfl⟩
  obtain ⟨⟨x,t'⟩,⟨hx,hl⟩,ht⟩ := ta
  obtain ⟨⟨y,t''⟩,⟨hy,hr⟩,ht'⟩ := tb
  change t' = t at ht
  change t'' = t at ht'
  subst t' t''
  have cg : Continuous (fun x => (f (x,t)).2) :=
    (hf.comp (continuous_id.prodMk continuous_const)).snd
  obtain ⟨w,hw,eq⟩ := (conn t).intermediate_value₂ hx hy cg.continuousOn
    (continuousOn_const (c := t)) hl hr
  exact ⟨(w,t), Prod.ext hw eq⟩

end TopologyII.Chapter31

#print axioms TopologyII.Chapter31.fan_fpp
#print axioms TopologyII.Chapter31.problem2_split
#print axioms TopologyII.Chapter31.problem4_split
#print axioms TopologyII.Chapter31.problem4_to_obstruction
#print axioms TopologyII.Chapter31.problem14_two_steps
#print axioms TopologyII.Chapter31.problem15_16_fibers
#print axioms TopologyII.Chapter31.problem23_point
#print axioms TopologyII.Chapter31.problem24_27_product
#print axioms TopologyII.Chapter31.problem24_27_connected
