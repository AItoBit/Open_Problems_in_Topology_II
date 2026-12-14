import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Bases
import Mathlib.Analysis.Convex.Basic

/-!
# Chapter 16. Consequences of two-point fibers and countable networks

The implications are proved for individual spaces. They do not assume
a forcing axiom or establish consistency of one.
-/

open Set Topology TopologicalSpace

namespace PerfectCompacta

universe u v w

/-- No three distinct points can have the same image. -/
def AtMostTwo {X M : Type*} (f : X → M) : Prop :=
  ∀ a b c, f a = f b → f b = f c → a = b ∨ b = c ∨ a = c

/-- The order-two premetric conclusion of Fremlin's problem. -/
def PremetricTwo (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type v) (_ : MetricSpace M) (f : C(X, M)), Function.Surjective f ∧ AtMostTwo f

def MetricFibers (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type v) (_ : MetricSpace M) (f : C(X, M)), Function.Surjective f ∧
    ∀ y, MetrizableSpace (f ⁻¹' {y})

theorem finite_fiber {X M : Type*} {f : X → M} (h : AtMostTwo f) (y : M) :
    (f ⁻¹' {y}).Finite := by
  classical
  by_cases hs : (f ⁻¹' {y}).Subsingleton
  · exact hs.finite
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hs
  change f a = y at ha
  change f b = y at hb
  refine ((finite_singleton b).insert a).subset ?_
  intro c hc
  change f c = y at hc
  rcases h a b c (ha.trans hb.symm) (hb.trans hc.symm) with e | e | e
  · exact (hab e).elim
  · exact Or.inr e.symm
  · exact Or.inl e.symm

/-- A positive answer for a given compactum in Q1 supplies the type of
map sought in Q7. The fibers are finite T₁ spaces. -/
theorem metric_fibers_of_two {X : Type u} [TopologicalSpace X] [T1Space X]
    (h : PremetricTwo.{u,v} X) : MetricFibers.{u,v} X := by
  obtain ⟨M, mM, f, hf, h₂⟩ := h
  refine ⟨M, mM, f, hf, fun y => ?_⟩
  haveI := (finite_fiber h₂ y).to_subtype
  infer_instance

/-- Q3 under the order-two conclusion of Q1. If both families of
slices fail to distinguish points, a whole rectangle collapses. -/
theorem product_factor {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (h : PremetricTwo.{u,v} (X × Y)) :
    MetrizableSpace X ∨ MetrizableSpace Y := by
  obtain ⟨M, mM, f, _, h₂⟩ := h
  let g : C(Y × X, M) := ⟨fun z => f (z.2, z.1), f.continuous.comp continuous_swap⟩
  by_cases hx : Function.Injective f.curry
  · exact Or.inl (f.curry.continuous.isClosedEmbedding hx).isEmbedding.metrizableSpace
  right
  apply Topology.IsEmbedding.metrizableSpace (f := g.curry)
  apply IsClosedEmbedding.isEmbedding
  apply g.curry.continuous.isClosedEmbedding
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hx
  intro c d hcd
  have h₁ : f (a,c) = f (b,c) := congrArg (fun q : C(Y, M) => q c) hab
  have h₃ : f (b,c) = f (b,d) := congrArg (fun q : C(X, M) => q b) hcd
  rcases h₂ _ _ _ h₁ h₃ with e | e | e
  · exact (hne (congrArg Prod.fst e)).elim
  · exact congrArg Prod.snd e
  · exact congrArg Prod.snd e

/-- A continuous strict midpoint operation turns an order-two map
into an embedding in a metric function space. -/
theorem midpoint_test {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (m : C(X × X, X)) (diag : ∀ a, m (a,a) = a) (symm : ∀ a b, m (a,b) = m (b,a))
    (left : ∀ a b, m (a,b) = a → a = b) (h : PremetricTwo.{u,v} X) :
    MetrizableSpace X := by
  obtain ⟨M, mM, f, _, h₂⟩ := h
  let g := (f.comp m).curry
  have hi : Function.Injective g := by
    intro a b hab
    have e (z : X) : f (m (a,z)) = f (m (b,z)) := congrArg (fun q : C(X, M) => q z) hab
    have ea := e a
    have eb := e b
    rw [diag, symm b a] at ea
    rw [diag] at eb
    rcases h₂ _ _ _ ea eb with eq | eq | eq
    · exact left a b eq.symm
    · rw [symm] at eq
      exact (left b a eq).symm
    · exact eq
  exact (g.continuous.isClosedEmbedding hi).isEmbedding.metrizableSpace

/-- Q5 for compact convex sets admitting a map as in Q1. No local
convexity of the ambient real vector space is required for this step. -/
theorem convex_metrizable {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K) (h : PremetricTwo.{u,v} K) :
    MetrizableSpace K := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  haveI := isCompact_iff_compactSpace.mp hc
  let m : C(K × K, K) := ⟨fun z => ⟨midpoint ℝ z.1.val z.2.val,
    hv.midpoint_mem z.1.property z.2.property⟩, by
      apply Continuous.subtype_mk
      simp only [midpoint_eq_smul_add]
      exact ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).const_smul _⟩
  exact midpoint_test m (fun a => Subtype.ext (midpoint_self ℝ a.val))
    (fun a b => Subtype.ext (midpoint_comm a.val b.val))
    (fun a b he => Subtype.ext ((midpoint_eq_left_iff ℝ).mp (congrArg Subtype.val he))) h

/-- A relative neighborhood can always be shrunk to a relatively open
set. The asymmetry condition is preserved by shrinking. -/
def WeaklySeparated {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : S → Set S, (∀ a, IsOpen (U a) ∧ a ∈ U a) ∧
    ∀ a b, a ≠ b → a ∉ U b ∨ b ∉ U a

def CountableNetwork (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ N : Set (Set X), N.Countable ∧
    ∀ x : X, ∀ U, IsOpen U → x ∈ U → ∃ A ∈ N, x ∈ A ∧ A ⊆ U

/-- The necessary direction paired with Q16. -/
theorem network_forbids_uncountable_weak_separation {X : Type u} [TopologicalSpace X]
    (h : CountableNetwork X) (S : Set X) (hw : WeaklySeparated S) : S.Countable := by
  obtain ⟨N, hN, hn⟩ := h
  obtain ⟨U, hu, hs⟩ := hw
  have step (a : S) : ∃ A : N, a.val ∈ A.val ∧ ∀ b : S, b.val ∈ A.val → b ∈ U a := by
    obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp (hu a).1
    have ha : a.val ∈ V := show a ∈ Subtype.val ⁻¹' V by rw [he]; exact (hu a).2
    obtain ⟨A, hA, haA, hsub⟩ := hn a.val V hv ha
    exact ⟨⟨A, hA⟩, haA, fun b hb => by rw [← he]; exact hsub hb⟩
  choose F ha hsub using step
  have hi : Function.Injective F := by
    intro a b he
    by_contra hne
    exact (hs a b hne).elim (fun h => h (hsub b a (he ▸ ha a)))
      (fun h => h (hsub a b (he.symm ▸ ha b)))
  haveI := hN.to_subtype
  exact countable_coe_iff.mp hi.countable

end PerfectCompacta

#print axioms PerfectCompacta.metric_fibers_of_two
#print axioms PerfectCompacta.product_factor
#print axioms PerfectCompacta.midpoint_test
#print axioms PerfectCompacta.convex_metrizable
#print axioms PerfectCompacta.network_forbids_uncountable_weak_separation
