import Mathlib.Topology.Algebra.Group.Basic

/-!
Moscow questions on topological algebra. Questions 2.2, 2.6, 2.7.
The universal property and generation of F(X) are hypotheses, so the proofs
apply to any realization of the Markov free group with its indicated inclusion.
-/
namespace Moscow
open Topology
universe u v
variable {X : Type u} {G : Type v} [Group G]

/-- Closure of a subset under the group Mal'tsev operation. -/
def MClosed (S : Set G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b⁻¹ * c ∈ S

def HeapAssoc (m : X → X → X → X) : Prop :=
  ∀ a b c d e, m (m a b c) d e = m a b (m c d e)

/-- Only surjectivity of the retraction and its M-homomorphism property are needed. -/
theorem heapAssoc_of_quotient {S : Set G} (h : MClosed S) (m : X → X → X → X)
    (r : S → X) (hr : Function.Surjective r)
    (hm : ∀ a b c : S, r ⟨a.val * b.val⁻¹ * c.val, h _ a.property _ b.property _ c.property⟩ =
        m (r a) (r b) (r c)) : HeapAssoc m := by
  intro a b c d e
  obtain ⟨a, rfl⟩ := hr a
  obtain ⟨b, rfl⟩ := hr b
  obtain ⟨c, rfl⟩ := hr c
  obtain ⟨d, rfl⟩ := hr d
  obtain ⟨e, rfl⟩ := hr e
  rw [← hm, ← hm, ← hm, ← hm]
  congr 1
  apply Subtype.ext
  simp only [mul_assoc]

/-- Choosing an origin turns an associative Mal'tsev algebra into a group. -/
def heapGroup (e : X) (m : X → X → X → X) (h : HeapAssoc m)
    (hl : ∀ a b, m a a b = b) (hr : ∀ a b, m a b b = a) : Group X where
  mul x y := m x e y
  one := e
  inv y := m e y e
  one_mul := hl e
  mul_one x := hr x e
  mul_assoc x y z := h x e y e z
  inv_mul_cancel y := by change m (m e y e) e y = e; rw [h, hl, hr]

/-- Question 2.2. The group is constructed on X with its given topology.
For X empty one may instead use the empty embedding into a one-element group. -/
theorem question22 [TopologicalSpace X] (e : X) {S : Set G} (h : MClosed S)
    (m : X → X → X → X) (hl : ∀ a b, m a a b = b) (hr : ∀ a b, m a b b = a)
    (hc : Continuous (fun p : X × X × X => m p.1 p.2.1 p.2.2))
    (r : S → X) (hs : Function.Surjective r)
    (hm : ∀ a b c : S, r ⟨a.val * b.val⁻¹ * c.val, h _ a.property _ b.property _ c.property⟩ =
        m (r a) (r b) (r c)) :
    ∃ _ : Group X, IsTopologicalGroup X ∧ ∀ x y z : X, m x y z = x * y⁻¹ * z := by
  have ha := heapAssoc_of_quotient h m r hs hm
  letI := heapGroup e m ha hl hr
  refine ⟨inferInstance, ?_, ?_⟩
  · exact { continuous_mul := hc.comp (continuous_fst.prodMk
              (continuous_const.prodMk continuous_snd))
            continuous_inv := hc.comp (continuous_const.prodMk
              (continuous_id.prodMk continuous_const)) }
  · intro x y z
    change m x y z = m (m x e (m e y e)) e z
    rw [← ha x e e y e, hr, ha, hl]

/-- The order-two action swaps two copies of G. -/
structure Twist (G : Type v) where
  left : G
  right : G
  flip : Bool

namespace Twist
def mul (a b : Twist G) : Twist G :=
  ⟨a.left * (if a.flip then b.right else b.left),
   a.right * (if a.flip then b.left else b.right), a.flip ^^ b.flip⟩

def inv (a : Twist G) : Twist G :=
  ⟨if a.flip then a.right⁻¹ else a.left⁻¹,
   if a.flip then a.left⁻¹ else a.right⁻¹, a.flip⟩

instance : Group (Twist G) where
  mul := mul
  one := ⟨1,1,false⟩
  inv := inv
  mul_assoc := by
    change ∀ a b c : Twist G, mul (mul a b) c = mul a (mul b c)
    rintro ⟨x,y,_|_⟩ ⟨u,v,_|_⟩ ⟨p,q,_|_⟩ <;> simp [mul, mul_assoc]
  mul_one := by
    change ∀ a : Twist G, mul a ⟨1,1,false⟩ = a
    rintro ⟨x,y,_|_⟩ <;> simp [mul]
  one_mul := by
    change ∀ a : Twist G, mul ⟨1,1,false⟩ a = a
    rintro ⟨x,y,_|_⟩ <;> simp [mul]
  inv_mul_cancel := by
    change ∀ a : Twist G, mul (inv a) a = ⟨1,1,false⟩
    rintro ⟨x,y,_|_⟩ <;> simp [mul, inv]

def trace (a : Twist G) := (a.left, a.right, a.flip)
variable [TopologicalSpace G]
instance : TopologicalSpace (Twist G) := TopologicalSpace.induced trace inferInstance

omit [Group G] in
theorem emb : IsEmbedding (@trace G) where
  eq_induced := rfl
  injective := by rintro ⟨x,y,b⟩ ⟨u,v,c⟩; simp [trace]

instance [T2Space G] : T2Space (Twist G) := emb.t2Space

omit [Group G] in
theorem cl : Continuous (@left G) := emb.continuous.fst
omit [Group G] in
theorem cr : Continuous (@right G) := emb.continuous.snd.fst
omit [Group G] in
theorem cf : Continuous (@flip G) := emb.continuous.snd.snd

omit [Group G] in
theorem byFlip [TopologicalSpace X] {b : X → Bool} (hb : Continuous b)
    {f g : X → G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if b x then f x else g x) := by
  apply Continuous.if _ hf hg
  have hp : IsClopen {x | b x = true} :=
    (isClopen_discrete ({true} : Set Bool)).preimage hb
  simp [hp.frontier_eq]

instance [IsTopologicalGroup G] : IsTopologicalGroup (Twist G) where
  continuous_mul := by
    apply emb.isInducing.continuous_iff.mpr
    have hc : Continuous (fun p : Bool × Bool => p.1 ^^ p.2) :=
      continuous_of_discreteTopology
    exact ((cl.comp continuous_fst).mul (byFlip (cf.comp continuous_fst)
      (cr.comp continuous_snd) (cl.comp continuous_snd))).prodMk
        (((cr.comp continuous_fst).mul (byFlip (cf.comp continuous_fst)
          (cl.comp continuous_snd) (cr.comp continuous_snd))).prodMk
            (hc.comp ((cf.comp continuous_fst).prodMk (cf.comp continuous_snd))))
  continuous_inv := by
    apply emb.isInducing.continuous_iff.mpr
    exact (byFlip cf cr.inv cl.inv).prodMk ((byFlip cf cl.inv cr.inv).prodMk cf)

def letter (x : G) : Twist G := ⟨x, x⁻¹, true⟩

omit [TopologicalSpace G] in
theorem self_inverse (x : G) : (letter x)⁻¹ = letter x := by
  change inv (letter x) = _
  simp [inv, letter]

theorem continuous_letter [IsTopologicalGroup G] : Continuous (@letter G _) :=
  emb.isInducing.continuous_iff.mpr
    (continuous_id.prodMk (continuous_id.inv.prodMk continuous_const))
end Twist

abbrev Word (X : Type u) := List (X × Bool)

def eval (i : X → G) : Word X → G
  | [] => 1
  | (x,b) :: w => (if b then i x else (i x)⁻¹) * eval i w

def parity : Word X → Bool
  | [] => false
  | _ :: w => !(parity w)

def normalize (b : Bool) : Word X → Word X
  | [] => []
  | (x,_) :: w => (x,b) :: normalize (!b) w

theorem parity_normal (b : Bool) (w : Word X) : parity (normalize b w) = parity w := by
  induction w generalizing b with
  | nil => rfl
  | cons h t ih => simp [normalize, parity, ih]

theorem normalized (a b : Bool) (w : Word X) :
    normalize a (normalize b w) = normalize a w := by
  induction w generalizing a b with
  | nil => rfl
  | cons h t ih => simp [normalize, ih]

/-- Odd length and alternating odd words, taken in the group. -/
def OddWords (i : X → G) : Set G := {g | ∃ w, parity w = true ∧ eval i w = g}
def M (i : X → G) : Set G :=
  {g | ∃ w, parity w = true ∧ eval i (normalize true w) = g}

theorem memM (i : X → G) (x : X) : i x ∈ M i :=
  ⟨[(x,true)], rfl, by simp [normalize, eval]⟩

theorem M_odd (i : X → G) : M i ⊆ OddWords i := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨normalize true w, (parity_normal true w).trans hw, rfl⟩

/-- This computation also proves that the alternating word is independent of
the choice of representatives, even before restricting to odd length. -/
theorem compute (i : X → G) (f : G →* Twist G)
    (hf : ∀ x, f (i x) = Twist.letter (i x)) (w : Word X) :
    f (eval i w) = ⟨eval i (normalize true w), eval i (normalize false w), parity w⟩ := by
  induction w with
  | nil => exact f.map_one
  | cons hb t ih =>
    rcases hb with ⟨x,b⟩
    have hg : f (if b then i x else (i x)⁻¹) = Twist.letter (i x) := by
      cases b <;> simp [hf, Twist.self_inverse]
    rw [eval, map_mul, hg, ih]
    cases ht : parity t <;> simp only [parity, ht] <;> rfl

variable [TopologicalSpace X] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The extension clause of the free group's universal property. -/
def Extension (i : X → G) : Prop :=
  ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (k : X → H), Continuous k → ∃ f : G →* H, Continuous f ∧ ∀ x, f (i x) = k x

theorem alternating (i : X → G) (hi : Continuous i) (h : Extension i) :
    ∃ a : G → G, Continuous a ∧ (∀ w, a (eval i w) = eval i (normalize true w)) ∧
        ∃ b : G → Bool, Continuous b ∧ ∀ w, b (eval i w) = parity w := by
  obtain ⟨f,fc,hf⟩ := h (Twist G) (Twist.letter ∘ i) (Twist.continuous_letter.comp hi)
  exact ⟨Twist.left ∘ f, Twist.cl.comp fc, fun w => congrArg Twist.left (compute i f hf w),
    Twist.flip ∘ f, Twist.cf.comp fc, fun w => congrArg Twist.flip (compute i f hf w)⟩

/-- Question 2.6. A continuous map on the whole group computes the formula.
Its restriction always defines the continuous retraction in the question. -/
theorem question26 (i : X → G) (hi : Continuous i) (h : Extension i) :
    ∃ s : OddWords i → M i, Continuous s ∧
      ∀ w (hw : parity w = true), (s ⟨eval i w, w, hw, rfl⟩).val =
        eval i (normalize true w) := by
  obtain ⟨a,ca,ha,_⟩ := alternating i hi h
  have hm : ∀ g : OddWords i, a g.val ∈ M i := by
    rintro ⟨_,w,hw,rfl⟩
    exact ⟨w,hw,(ha w).symm⟩
  exact ⟨_, (ca.comp continuous_subtype_val).subtype_mk hm, fun w _ => ha w⟩

/-- Question 2.7(iii). The two clopen parity classes allow the extension
to be constant on even words. -/
theorem question27iii (i : X → G) (hi : Continuous i) (h : Extension i)
    (gen : ∀ g, ∃ w, eval i w = g) (e : M i) :
    ∃ r : G → M i, Continuous r ∧ ∀ z : M i, r z.val = z := by
  obtain ⟨a,ca,ha,b,cb,hb⟩ := alternating i hi h
  let p := fun g => if b g then a g else e.val
  have hp : ∀ g, p g ∈ M i := by
    intro g
    obtain ⟨w,rfl⟩ := gen g
    simp only [p, hb, ha]
    split
    · exact ⟨w, by assumption, rfl⟩
    · exact e.property
  refine ⟨_, (Twist.byFlip cb ca continuous_const).subtype_mk hp, ?_⟩
  rintro ⟨_, w, hw, rfl⟩
  apply Subtype.ext
  change p _ = _
  simp [p, hb, ha, parity_normal, hw, normalized]

/-- Question 2.7(i). Compose the preceding map with the M-retraction. -/
theorem question27i (i : X → G) (hi : Continuous i) (h : Extension i)
    (gen : ∀ g, ∃ w, eval i w = g) (x₀ : X)
    (p : M i → X) (cp : Continuous p) (hp : ∀ x, p ⟨i x, memM i x⟩ = x) :
    ∃ r : G → X, Continuous r ∧ ∀ x, r (i x) = x := by
  obtain ⟨r,cr,hr⟩ := question27iii i hi h gen ⟨i x₀, memM i x₀⟩
  refine ⟨p ∘ r, cp.comp cr, fun x => ?_⟩
  exact (congrArg p (hr ⟨i x, memM i x⟩)).trans (hp x)

omit [T2Space G] in
/-- Question 2.7(ii). A nonempty M-closed subset is itself a topological group
after transport by the choice of an origin. -/
theorem question27ii (S : Set G) (e : S) (h : MClosed S) :
    ∃ _ : Group S, IsTopologicalGroup S := by
  let m := fun a b c : S => (⟨a.val * b.val⁻¹ * c.val, h _ a.property _ b.property _ c.property⟩ : S)
  have hl : ∀ a b, m a a b = b := by intro a b; apply Subtype.ext; simp [m]
  have hr : ∀ a b, m a b b = a := by intro a b; apply Subtype.ext; simp [m, mul_assoc]
  have hc : Continuous (fun p : S × S × S => m p.1 p.2.1 p.2.2) := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd.fst).inv).mul
        (continuous_subtype_val.comp continuous_snd.snd)
  obtain ⟨gr,t,_⟩ := question22 e h m hl hr hc id Function.surjective_id (fun _ _ _ => rfl)
  exact ⟨gr,t⟩

#print axioms question22
#print axioms question26
#print axioms question27i
#print axioms question27ii
#print axioms question27iii
end Moscow
