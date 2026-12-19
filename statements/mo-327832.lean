import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Data.Real.Basic

/-!
# Geometry of a bivector that fails Jacobi

Source: https://mathoverflow.net/questions/327832
Credit: @samuelkahessay

The question asks for an underlying geometric structure and, in the
comments, for the connection of its triple bracket to a three-form.
No complete formula for the bivector is specified. Work for any such
bivector on the real algebra A of admissible observables. B is its skew
biderivation and p evaluates an observable at a state. The displayed
integral in the question is the value of the Jacobiator there.

One always gets the algebraic almost Dirac picture: the graph of the
Hamiltonian assignment in A ⊕ A* is its own orthogonal for the standard
split pairing. Here observables represent differentials, and the
Hamiltonian functionals are point derivations. The Jacobiator is an
alternating triderivation. Its values give a three-form on the graph.

There is a sharper test for a three-form on the characteristic directions
themselves. Its pullback equals the Jacobiator exactly when, on each finite
list of test observables, every commutator of Hamiltonian vector fields
at the state can be matched by a single Hamiltonian vector at that state.
This is a pointwise criterion even for infinite-dimensional observable
spaces. It asserts neither smoothness nor closedness of an ambient twist.
For the distinction see also https://arxiv.org/abs/1908.03986.
-/

namespace OMA.S_mo_327832

open Module

/-- Cyclic symmetry, skewness and linearity in the last slot give
precisely an alternating trilinear form over the reals. -/
def IsThreeForm {V : Type*} [AddCommGroup V] [Module ℝ V] (w : V → V → V → ℝ) : Prop :=
  (∀ a b c, w a b c = w b c a) ∧
  (∀ a b c, w a b c = -w b a c) ∧
  (∀ a b c d, w a b (c+d) = w a b c + w a b d) ∧
  (∀ a b (t : ℝ) c, w a b (t • c) = t * w a b c)

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)

noncomputable def X : A →ₗ[ℝ] Dual ℝ A where
  toFun a := p.toLinearMap.comp (B a)
  map_add' a b := by ext c; simp
  map_smul' t a := by ext c; simp

noncomputable def jac (a b c : A) : ℝ :=
  p (B a (B b c) + B b (B c a) + B c (B a b))

noncomputable def commutator (a b : A) : Dual ℝ A :=
  p.toLinearMap.comp ((B a).comp (B b) - (B b).comp (B a))

theorem main : ∀ (A : Type*) [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ),
    (∀ a b, B a b = -B b a) →
    (∀ a b c, B a (b*c) = b * B a c + c * B a b) →
    (∀ a (v : Dual ℝ A), (∀ b, v b + X B p b a = 0) ↔ v = X B p a) ∧
    (∀ a b c, X B p a (b*c) = p b * X B p a c + p c * X B p a b) ∧
    IsThreeForm (jac B p) ∧
    (∀ a b c d, jac B p a b (c*d) = p c * jac B p a b d + p d * jac B p a b c) ∧
    ((∃! w : (LinearMap.range (X B p)) → (LinearMap.range (X B p)) →
        (LinearMap.range (X B p)) → ℝ, IsThreeForm w ∧
      ∀ a b c, w ((X B p).rangeRestrict a) ((X B p).rangeRestrict b)
        ((X B p).rangeRestrict c) = jac B p a b c) ↔
      ∀ (a b : A) (n : ℕ) (h : Fin n → A), ∃ f : A,
        ∀ i, X B p f (h i) = commutator B p a b (h i)) := by
  sorry

end OMA.S_mo_327832
