import Mathlib

/-!
# Is there a Calabi-Yau threefold with $h^{1,1}=1$ and $h^{1,2}=0$?

Source: https://mathoverflow.net/questions/349116
Credit: @qadmium
Conventions: S. Picard, arXiv:2501.19313, Def. 1.1 and the Hodge diamond (pp. 1-2).
A smooth connected projective complex threefold with a holomorphic volume form and
b₁ = 0 has b₂ = h¹¹ and b₃ = 2 + 2h¹². Betti numbers use rational singular homology.
-/

namespace OMA.S_mo_349116

open AlgebraicTopology
open scoped Manifold ContDiff

abbrev V := Fin 3 → ℂ

def IsProjective (X : Type) [TopologicalSpace X] [ChartedSpace V X] : Prop :=
  ∃ (N : ℕ) (p : X → Fin (N + 1) → ℂ),
    (∀ x, p x ≠ 0) ∧
    (∀ x y, (∃ a : ℂ, p x = a • p y) → x = y) ∧
    ∀ e ∈ atlas V X, ∀ i : Fin (N + 1),
      let U := {z ∈ e.target | p (e.symm z) i ≠ 0}
      let g := fun z => (p (e.symm z) i)⁻¹ • p (e.symm z)
      IsOpen U ∧ ContDiffOn ℂ ω g U ∧
        ∀ z ∈ U, Function.Injective (fderiv ℂ g z)

def TrivialCanonical (X : Type) [TopologicalSpace X] [ChartedSpace V X] : Prop :=
  ∃ h : OpenPartialHomeomorph X V → V → ℂ,
    ∀ e ∈ atlas V X, ContDiffOn ℂ ω (h e) e.target ∧
      ∀ z ∈ e.target, h e z ≠ 0 ∧
        ∀ d ∈ atlas V X, e.symm z ∈ d.source →
          h e z = h d (d (e.symm z)) * LinearMap.det (fderiv ℂ (d ∘ e.symm) z).toLinearMap

def HasBettiNumber (X : Type) [TopologicalSpace X] (k b : ℕ) : Prop :=
  let H := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
  Nonempty (H.obj (TopCat.of X) ≃ₗ[ℚ] (Fin b → ℚ))

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace V X),
      T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧ ConnectedSpace X ∧
      IsManifold 𝓘(ℂ, V) ω X ∧ IsProjective X ∧ TrivialCanonical X ∧
      HasBettiNumber X 1 0 ∧ HasBettiNumber X 2 1 ∧ HasBettiNumber X 3 2 := by
  sorry

end OMA.S_mo_349116
