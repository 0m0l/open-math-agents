import Mathlib.Init

/-!
MO 512356. Here is a way to detect nonreducedness by computing a section
functor. Over P¹ glue two affine planes with coordinates x,y by
  x∞ = x₀,   y∞ = t² y₀ + t x₀²
on the overlap (t the coordinate at zero). This is an affine-line torsor
over P¹ × A¹, hence smooth and quasi-projective. Take X = P¹.
The open locus in Hom(X,Y) where projection to P¹ has degree one is
Aut(P¹) times the section scheme: compose with the inverse automorphism.

We compute the section scheme over every coefficient ring. Coordinates
on the two charts are finite coefficient sequences in t and t⁻¹.
Equality of x forces it constant. For y the three Laurent supports are
disjoint (nonpositive, ≥2, and 1), so equality of coefficients needs
only multiplication and zero. The result is Spec k[a]/(a²). We also
exhibit the section over the dual numbers invisible on field points.
-/

namespace OMA.S_mo_512356

structure Chart (A : Type) where
  x : Nat → A
  y : Nat → A

def finiteChart {A : Type} (z : A) (p : Chart A) : Prop :=
  ∃ N : Nat, ∀ i : Nat, N ≤ i → p.x i = z ∧ p.y i = z

def glue {A : Type} (z : A) (mul : A → A → A) (p q : Chart A) : Prop :=
  finiteChart z p ∧ finiteChart z q ∧
  (∀ i : Nat, p.x i = (if i = 0 then q.x 0 else z)) ∧
  (∀ i : Nat, q.x (i+1) = z) ∧
  (∀ i : Nat, q.y i = z) ∧
  (∀ i : Nat, (if i = 0 then mul (p.x 0) (p.x 0) else p.y (i-1)) = z)

def constantChart {A : Type} (z a : A) : Chart A :=
  ⟨fun i => if i = 0 then a else z, fun _ => z⟩

def dualMul {A : Type} (add mul : A → A → A) (p q : A × A) : A × A :=
  (mul p.1 q.1, add (mul p.1 q.2) (mul p.2 q.1))

theorem main :
    (∀ (A : Type) (z : A) (mul : A → A → A) (p q : Chart A),
      glue z mul p q ↔ ∃ a, mul a a = z ∧
        p = constantChart z a ∧ q = constantChart z a) ∧
    (∀ (A : Type) (z u : A) (add mul : A → A → A), u ≠ z →
      add z z = z → mul z z = z → mul z u = z → mul u z = z →
      ∃ p : Chart (A × A), glue (z,z) (dualMul add mul) p p ∧ p.x 0 ≠ (z,z)) := by
  sorry

end OMA.S_mo_512356
