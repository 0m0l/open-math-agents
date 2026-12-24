import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Multiplicative extensions of rational Kirchberg automorphisms

Source: https://mathoverflow.net/questions/152748

This is the second question, for n ≥ 2. Can lifts through the specified
K₀-identity map respect composition? No preservation of the identity by
the choice of lifts is assumed.

A denotes the stabilized source. B denotes one copy of the simple target
M_ℚ ⊗ 𝒪_∞ ⊗ 𝕂. The argument applies to any two complex C*-algebras
with the following standard inputs, spelled out as hypotheses:
* the target factor is simple for closed two-sided *-ideals,
* K₀ is functorial, sends the zero map to zero, and respects finite
  direct sums in the given coordinates,
* the stable Kirchberg–Phillips realization theorem for the source
  (K₁ = 0), in the form that every additive automorphism of ℚⁿ lifts
  to a *-automorphism of A.

The last input concerns only A. No lifting property into the direct sum
is postulated. The theorem neither constructs individual lifts nor treats
a K₀-isomorphism as an isomorphism of C*-algebras.
-/

namespace OMA.S_mo_152748

def singleAt {n : ℕ} {E : Type} [Zero E] (i : Fin n) (x : E) : Fin n → E :=
  fun k => if k = i then x else 0

structure StarMap {X Y : Type} [Zero X] [Zero Y] [Sub X] [Sub Y] [Mul X] [Mul Y]
    [Star X] [Star Y] [SMul ℂ X] [SMul ℂ Y] [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop where
  cont : Continuous f
  zero : f 0 = 0
  sub : ∀ x y, f (x - y) = f x - f y
  mul : ∀ x y, f (x * y) = f x * f y
  adj : ∀ x, f (star x) = star (f x)
  scale : ∀ c : ℂ, ∀ x, f (c • x) = c • f x

def SimpleTarget (B : Type) [NonUnitalCStarAlgebra B] : Prop :=
  ∀ I : Set B, IsClosed I → (0 : B) ∈ I →
    (∀ x ∈ I, ∀ y ∈ I, x - y ∈ I) →
    (∀ c : ℂ, ∀ x ∈ I, c • x ∈ I) →
    (∀ x ∈ I, star x ∈ I) →
    (∀ b : B, ∀ x ∈ I, b * x ∈ I) →
    (∀ b : B, ∀ x ∈ I, x * b ∈ I) →
    (∃ x ∈ I, x ≠ 0) → ∀ b : B, b ∈ I

def IsAut {A : Type} [NonUnitalCStarAlgebra A] (f : A → A) : Prop :=
  StarMap f ∧ ∃ g : A → A, StarMap g ∧ g ∘ f = id ∧ f ∘ g = id

abbrev V (n : ℕ) := Fin n → ℚ

/-- The four types of induced maps used in the argument. Their values
on functions that are not *-homomorphisms are irrelevant. -/
structure KMaps (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (n : ℕ) where
  src : (A → A) → V n → V n
  dst : ((Fin n → B) → Fin n → B) → V n → V n
  cross : (A → Fin n → B) → V n → V n
  factor : (B → B) → ℚ → ℚ
  src_id : ∀ x, src id x = x
  src_comp : ∀ (f g : A → A), StarMap f → StarMap g → ∀ x, src (f ∘ g) x = src f (src g x)
  pre : ∀ (ψ : A → Fin n → B) (f : A → A), StarMap ψ → StarMap f → ∀ x, cross (ψ ∘ f) x = cross ψ (src f x)
  post : ∀ (f : (Fin n → B) → Fin n → B) (ψ : A → Fin n → B), StarMap f → StarMap ψ → ∀ x, cross (f ∘ ψ) x = dst f (cross ψ x)
  factor_zero : ∀ q, factor (fun _ => 0) q = 0
  entry : ∀ (f : (Fin n → B) → Fin n → B), StarMap f → ∀ i j q,
    dst f (singleAt j q) i = factor (fun x => f (singleAt j x) i) q

/-- Stable classification input, independent of the map ψ. -/
def Realizes {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {n : ℕ} (K : KMaps A B n) : Prop :=
  ∀ u : V n ≃+ V n, ∃ f : A → A, IsAut f ∧ ∀ x, K.src f x = u x

theorem main :
    ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      (n : ℕ), 2 ≤ n → SimpleTarget B →
    ∀ (K : KMaps A B n), Realizes K →
    ∀ (ψ : A → Fin n → B), StarMap ψ → Function.Injective ψ →
      (∀ x, K.cross ψ x = x) →
      ¬ ∃ β : (A → A) → (Fin n → B) → Fin n → B,
        (∀ f, IsAut f → StarMap (β f)) ∧
        (∀ f, IsAut f → β f ∘ ψ = ψ ∘ f) ∧
        (∀ f g, IsAut f → IsAut g → β (f ∘ g) = β f ∘ β g) := by
  sorry

end OMA.S_mo_152748
