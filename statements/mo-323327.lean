import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Hom

namespace OMA.S_mo_323327

/-!
# MO 323327. Failure of the type I equivalence assertion

Take the atomic complex von Neumann algebras ℓ∞ on one and on two
points with the identity and transposition gradings. These are directly
the finite products ℂ and ℂ × ℂ with coordinatewise operations, complex
conjugation and sup norm. They act diagonally on ℂ and ℂ². They are
type I (each atom gives a one-dimensional block). For clarity the
two-dimensional commutant calculation is included below. Transposition
is conjugation by the coordinate flip and hence a normal involutive
star automorphism. Factor is used in the question's supercentre sense.

Use the spatial definition of graded W* Morita equivalence: a graded
Hilbert space carrying faithful normal unital actions of A and Bᵒᵖ as
mutual commutants, with both gradings implemented by its parity P.
Here ℂᵒᵖ is canonically ℂ. We exclude even arbitrary ambient complex
algebras D in place of B(H), with only one commutant inclusion and
without requiring normality, star preservation or unitarity. In
particular this obstruction applies without any dimension bound on H.
It answers the type I yes/no question, not the type III classification.
-/

abbrev Diag := ℂ × ℂ

def act (a v : Diag) : Diag := a * v

/-- Twice the even and twice the odd part, avoiding denominators. -/
def Supercentral {A : Type} [Ring A] (γ : A → A) (z : A) : Prop :=
  ∀ a, (z + γ z) * a = a * (z + γ z) ∧
    (z - γ z) * a = γ a * (z - γ z)

def Superfactor {A : Type} [Ring A] [Algebra ℂ A] (γ : A → A) : Prop :=
  ∀ z, Supercentral γ z ↔ ∃ c : ℂ, z = algebraMap ℂ A c

theorem main :
    (∀ T : Diag →ₗ[ℂ] Diag, (∀ a v, T (act a v) = act a (T v)) ↔
      ∃ b, ∀ v, T v = act b v) ∧
    Superfactor (id : ℂ → ℂ) ∧ Superfactor (Prod.swap : Diag → Diag) ∧
    ∀ (D : Type) [Ring D] [Algebra ℂ D] (L : Diag →ₐ[ℂ] D) (R : ℂ →ₐ[ℂ] D),
      Function.Injective L →
      (∀ t : D, (∀ c, t * R c = R c * t) → ∃ b, L b = t) →
      ¬ ∃ P : D, P * P = 1 ∧ ∀ a, P * L a = L a.swap * P := by
  sorry

end OMA.S_mo_323327
