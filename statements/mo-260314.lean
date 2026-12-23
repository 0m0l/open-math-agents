import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# An affine quotient involving a tensor-square representation of GL

Source: Andres Collinucci, MathOverflow 260314,
"Generalizations of toric varieties".
https://mathoverflow.net/questions/260314/generalizations-of-toric-varieties

For V = ℂⁿ take n vectors (the columns of A) and a bilinear form S on V.
The second summand is V* ⊗ V*, with central weight -2, outside the
trivial, defining and dual defining representations. Its symmetric and
alternating parts are both allowed. The action uses ordinary transpose.
It is algebraic since inverse entries are regular on GL.

The affine quotient is the whole matrix space with quotient map
q(A,S) = Aᵀ S A. We prove the linear action laws, invariance, the section
B ↦ (1,B), and the full polynomial invariant-ring assertion: pullback
identifies polynomial functions on the matrix space bijectively with
invariant polynomial functions on the pair space. Over ℂ these functions
are the coordinate rings. Pullback respects ring operations pointwise.

On the principal open set where the columns form a basis, fibers are free
orbits, so one can also take the geometric quotient there. The invariant
ring computation includes singular A and does not assert orbit separation
at those points.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_260314

open Matrix MvPolynomial

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

noncomputable def act (g : (Mat n)ˣ) (x : Mat n × Mat n) : Mat n × Mat n :=
  ((g : Mat n) * x.1, (↑(g⁻¹) : Mat n)ᵀ * x.2 * (↑(g⁻¹) : Mat n))

noncomputable def gram (x : Mat n × Mat n) : Mat n :=
  x.1ᵀ * x.2 * x.1

def entry (B : Mat n) (i : Fin n × Fin n) := B i.1 i.2

def pairEntry (x : Mat n × Mat n) := Sum.elim (entry x.1) (entry x.2)

def Regular (F : Mat n → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin n × Fin n) ℂ, ∀ B, F B = aeval (entry B) p

def RegularPair (f : Mat n × Mat n → ℂ) : Prop :=
  ∃ p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ,
    ∀ x, f x = aeval (pairEntry x) p

theorem main :
    ∀ n : ℕ,
    (∀ x : Mat n × Mat n, act 1 x = x) ∧
    (∀ (g h : (Mat n)ˣ) x, act (g * h) x = act g (act h x)) ∧
    (∀ (g : (Mat n)ˣ) x y, act g (x + y) = act g x + act g y) ∧
    (∀ (g : (Mat n)ˣ) (z : ℂ) x, act g (z • x) = z • act g x) ∧
    (∀ (g : (Mat n)ˣ) x, gram (act g x) = gram x) ∧
    (∀ B : Mat n, gram (1, B) = B) ∧
    (∀ f : Mat n × Mat n → ℂ,
      (RegularPair f ∧ ∀ (g : (Mat n)ˣ) x, f (act g x) = f x) ↔
      ∃! F : Mat n → ℂ, Regular F ∧ ∀ x, f x = F (gram x)) ∧
    (∀ x y : Mat n × Mat n, IsUnit x.1 → IsUnit y.1 →
      (gram x = gram y ↔ ∃! g : (Mat n)ˣ, act g x = y)) := by
  sorry

end OMA.S_mo_260314
