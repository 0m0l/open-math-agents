import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Hybrid algebras as graded products, with a family beyond Lie superalgebras

Source: David Richter, MathOverflow 48219, "Building Lie-like algebras from
modules over semisimple Lie algebras".
https://mathoverflow.net/questions/48219/building-lie-like-algebras-from-modules-over-semisimple-lie-algebras

The source asks an open-ended question about the structure and examples of
hybrid algebras. We give a structure theorem for the entire class in the post,
and an explicit family of non-Lie examples. No Jacobi identity is imposed in
the definition. The acting complex Lie algebra is semisimple as in the question,
although the proof does not need semisimplicity.

A map on a tensor product is written as its curried bilinear map.
Intertwining for the diagonal tensor action is the displayed Leibniz equation.
The first conclusion says exactly when the given component maps assemble to
a unique graded multiplication on the direct sum with the action by derivations.

For the second conclusion use a copy of End(W) in each degree, with the induced
Lie action. The symmetrized composition is given without the factor 1/2.
Commutativity and the Jordan identity hold on coefficients, hence also on
homogeneous elements with degrees added in the abelian group. The identity
endomorphism in degree zero has nonzero square, ruling out both Lie brackets
and Lie superbrackets with degree zero even.
-/

-- Credit: @fallen-blossom

open scoped DirectSum

namespace OMA.S_mo_48219

def IsHybrid (L : Type*) [LieRing L] {Γ : Type*} [AddCommGroup Γ]
    (V : Γ → Type*) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    [∀ a, LieRingModule L (V a)]
    (φ : ∀ a b, V a →ₗ[ℂ] V b →ₗ[ℂ] V (a + b)) : Prop :=
  ∀ (a b : Γ) (z : L) (x : V a) (y : V b),
    ⁅z, φ a b x y⁆ = φ a b ⁅z, x⁆ y + φ a b x ⁅z, y⁆

theorem main :
    ∀ (L : Type*) [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSemisimple ℂ L]
          (Γ : Type*) [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ],
    (∀ (V : Γ → Type*) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
        [∀ a, LieRingModule L (V a)] [∀ a, LieModule ℂ L (V a)]
        (φ : ∀ a b, V a →ₗ[ℂ] V b →ₗ[ℂ] V (a + b)),
      IsHybrid L V φ ↔
        ∃! μ : (⨁ a, V a) →ₗ[ℂ] (⨁ a, V a) →ₗ[ℂ] (⨁ a, V a),
          (∀ (a b : Γ) (x : V a) (y : V b),
            μ (DirectSum.lof ℂ Γ V a x) (DirectSum.lof ℂ Γ V b y) =
              DirectSum.lof ℂ Γ V (a + b) (φ a b x y)) ∧
          ∀ (z : L) (u v : ⨁ a, V a), ⁅z, μ u v⁆ = μ ⁅z, u⁆ v + μ u ⁅z, v⁆) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [Nontrivial W]
        [LieRingModule L W] [LieModule ℂ L W],
      ∃ J : Module.End ℂ W →ₗ[ℂ] Module.End ℂ W →ₗ[ℂ] Module.End ℂ W,
        (∀ x y, J x y = x * y + y * x) ∧
        IsHybrid L (fun _ : Γ => Module.End ℂ W) (fun _ _ => J) ∧
        (∀ x y, J x y = J y x) ∧
        (∀ x y, J (J (J x x) y) x = J (J x x) (J y x)) ∧
        J 1 1 ≠ 0) := by
  sorry

end OMA.S_mo_48219
