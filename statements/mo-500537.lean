import Mathlib

/-!
# The induced order of an internal topological poset

Source: https://mathoverflow.net/questions/500537/change-of-group-for-internal-categories

Scope: the explicit general question about a poset object in H-spaces.
The objects are balanced orbits; the order is given by aligning two group
coordinates in the same right H-coset. The canonical arrow identification
preserves the input arrow topology, including when its incidence map into
the object square is not an embedding. The identity and composition agree
with the maps induced from the input, including their continuity.
-/

open Function Set Topology

namespace OMA.S_mo_500537

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The balanced quotient of `G × X` by the right diagonal `H` action. -/
def orbitSetoid (X : Type*) [MulAction H X] : Setoid (G × X) where
  r p q := ∃ h : H, q.1 = p.1 * (h : G) ∧ p.2 = h • q.2
  iseqv := by
    constructor
    · intro p
      exact ⟨1, by simp, by simp⟩
    · rintro p q ⟨h, hg, hx⟩
      refine ⟨h⁻¹, ?_, ?_⟩
      · rw [hg, Subgroup.coe_inv, mul_assoc, mul_inv_cancel, mul_one]
      · rw [hx, smul_smul, inv_mul_cancel, one_smul]
    · rintro p q r ⟨h, hg, hx⟩ ⟨k, kg, kx⟩
      refine ⟨h * k, ?_, ?_⟩
      · rw [kg, hg, Subgroup.coe_mul, mul_assoc]
      · rw [hx, kx, mul_smul]

abbrev Induced (X : Type*) [MulAction H X] := Quotient (orbitSetoid H X)

variable {H}
variable {X Y Z : Type*} [MulAction H X] [MulAction H Y] [MulAction H Z]

def mk (p : G × X) : Induced H X := Quotient.mk (orbitSetoid H X) p

def leftMultiply (g : G) : Induced H X → Induced H X :=
  Quotient.map (fun p : G × X => (g * p.1, p.2)) (by
    rintro p q ⟨h, hg, hx⟩
    exact ⟨h, by change g * q.1 = (g * p.1) * (h : G); rw [hg, mul_assoc], hx⟩)

def lift (f : X → Y) (hf : ∀ (h : H) x, f (h • x) = h • f x) :
    Induced H X → Induced H Y :=
  Quotient.map (fun p : G × X => (p.1, f p.2)) (by
    rintro p q ⟨h, hg, hx⟩
    exact ⟨h, hg, by rw [hx, hf]⟩)

abbrev Fiber (f : X → Z) (g : Y → Z) := {p : X × Y // f p.1 = g p.2}

section Pullback

variable (f : X → Z) (g : Y → Z)
variable (hf : ∀ (h : H) x, f (h • x) = h • f x)
variable (hg : ∀ (h : H) y, g (h • y) = h • g y)

abbrev fiberAction : MulAction H (Fiber f g) where
  smul h p := ⟨(h • p.1.1, h • p.1.2), by rw [hf, hg, p.2]⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul h k p := Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))

abbrev IndOfFiber := @Induced G _ H (Fiber f g) (fiberAction f g hf hg)

def fiberMk (p : G × Fiber f g) : IndOfFiber f g hf hg :=
  @mk G _ H (Fiber f g) (fiberAction f g hf hg) p

abbrev IndFiber := Fiber (lift f hf) (lift g hg)

def comparison : IndOfFiber f g hf hg → IndFiber f g hf hg :=
  Quotient.lift (fun p : G × Fiber f g =>
    ⟨(mk (p.1, p.2.1.1), mk (p.1, p.2.1.2)), by
      change mk (H := H) (p.1, f p.2.1.1) = mk (p.1, g p.2.1.2)
      rw [p.2.2]⟩) (by
    rintro p q ⟨h, he, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · exact @Quotient.sound _ (orbitSetoid H X) _ _
        ⟨h, he, congrArg (fun r : Fiber f g => r.1.1) hp⟩
    · exact @Quotient.sound _ (orbitSetoid H Y) _ _
        ⟨h, he, congrArg (fun r : Fiber f g => r.1.2) hp⟩)

end Pullback

section Order

variable [PartialOrder X]

def precedes (a b : Induced H X) : Prop :=
  ∃ (g : G) (x y : X), x ≤ y ∧ a = mk (g, x) ∧ b = mk (g, y)

section Arrows

variable {A : Type*} [MulAction H A]
variable (s t : A → X)
variable (hs : ∀ (h : H) a, s (h • a) = h • s a)
variable (ht : ∀ (h : H) a, t (h • a) = h • t a)
variable (rel : ∀ x y : X, x ≤ y ↔ ∃ a : A, s a = x ∧ t a = y)

abbrev Comparisons := {p : Induced H X × Induced H X // precedes p.1 p.2}

def arrowToComparison (a : Induced H A) : Comparisons (H := H) (X := X) :=
  ⟨(lift s hs a, lift t ht a), by
    refine Quotient.inductionOn a ?_
    rintro ⟨g, a⟩
    exact ⟨g, s a, t a, (rel _ _).mpr ⟨a, rfl, rfl⟩, rfl, rfl⟩⟩

variable [TopologicalSpace G] [TopologicalSpace A]

/-- The topology on comparable pairs retains the topology of the input arrows. -/
abbrev comparisonTopology : TopologicalSpace (Comparisons (H := H) (X := X)) :=
  TopologicalSpace.coinduced (arrowToComparison s t hs ht rel) inferInstance

end Arrows

end Order

section Model

variable {A : Type*} [MulAction H A] [PartialOrder X]
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [TopologicalSpace A]
variable [ContinuousSMul H X] [ContinuousSMul H A]

/-- The explicit model of the induced internal poset, with its original arrow topology. -/
theorem main :
    ∀ (monotone_smul : ∀ h : H, Monotone (fun x : X => h • x))
    (s t : A → X) (hs : ∀ (h : H) a, s (h • a) = h • s a)
    (ht : ∀ (h : H) a, t (h • a) = h • t a)
    (rel : ∀ x y : X, x ≤ y ↔ ∃ a : A, s a = x ∧ t a = y)
    (thin : Injective (fun a => (s a, t a)))
    (identity : X → A) (hi : ∀ (h : H) x, identity (h • x) = h • identity x)
    (hic : Continuous identity)
    (comp : Fiber t s → A)
    (hcomp : letI : MulAction H (Fiber t s) := fiberAction t s ht hs
      ∀ (h : H) p, comp (h • p) = h • comp p)
    (hcc : Continuous comp),
    (∃ order : PartialOrder (Induced H X),
      (∀ a b : G × X, @LE.le _ order.toLE (mk a) (mk b) ↔
        ∃ h : H, b.1 = a.1 * (h : G) ∧ a.2 ≤ h • b.2) ∧
      (∀ g : G, ∀ a b : Induced H X, @LE.le _ order.toLE a b →
        @LE.le _ order.toLE (leftMultiply g a) (leftMultiply g b))) ∧
    Continuous (fun p : G × Induced H X => leftMultiply p.1 p.2) ∧
    (∃ arrows : @Homeomorph (Induced H A) (Comparisons (H := H) (X := X)) _
        (comparisonTopology s t hs ht rel),
      ∀ a, arrows a = arrowToComparison s t hs ht rel a) ∧
    (∃ identityG : Induced H X → Induced H A,
      Continuous identityG ∧ ∀ g x, identityG (mk (g, x)) = mk (g, identity x)) ∧
    (∃ compG : IndFiber t s ht hs → Induced H A,
      Continuous compG ∧ ∀ p : G × Fiber t s,
        compG (comparison t s ht hs (fiberMk t s ht hs p)) = mk (p.1, comp p.2)) := by
  sorry

end Model

end OMA.S_mo_500537
