import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth approximation of piecewise-linear embeddings and homeomorphisms

MathOverflow question 439845
https://mathoverflow.net/questions/439845
Credit: @deepqntm
-/

namespace OMA.S_mo_439845

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def cube (n : ℕ) : Set (E n) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A locally finite triangulation of the domain on which the map is affine
on each closed simplex. -/
private def IsPiecewiseLinear {n m : ℕ} (f : E n → E m) (U : Set (E n)) : Prop :=
  ∃ K : Geometry.SimplicialComplex ℝ (E n),
    K.space = U ∧
    LocallyFinite (fun s : K.faces => convexHull ℝ ((s : Finset (E n)) : Set (E n))) ∧
    ∀ s ∈ K.faces, ∃ A : E n →ᵃ[ℝ] E m, Set.EqOn f A (convexHull ℝ (s : Set (E n)))

/-- The two approximation questions use uniform error on the whole indicated
domain. A smooth embedding of the cube is smooth up to its corners. -/
theorem main :
    (∀ (n : ℕ) (f : E n → E (n + 1)), ContinuousOn f (cube n) →
      Set.InjOn f (cube n) → IsPiecewiseLinear f (cube n) →
      ∀ ε : ℝ, 0 < ε → ∃ g : E n → E (n + 1),
        ContDiff ℝ ⊤ g ∧ Set.InjOn g (cube n) ∧
          (∀ x ∈ cube n, Function.Injective (fderiv ℝ g x)) ∧
          (∀ x ∈ cube n, dist (f x) (g x) < ε)) ∧
    (∀ (n : ℕ) (f : E n ≃ₜ E n), IsPiecewiseLinear f Set.univ →
      ∀ ε : ℝ, 0 < ε → ∃ g : E n ≃ E n,
        ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ g.symm ∧ ∀ x, dist (f x) (g x) < ε) := by
  sorry

end OMA.S_mo_439845
