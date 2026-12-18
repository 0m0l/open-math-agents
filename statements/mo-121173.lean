import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A uniform Hessian gap with the same stable manifolds

Source: https://mathoverflow.net/questions/121173

The Hessian is the derivative of the Euclidean gradient. The quantitative target is
a prescribed positive lower bound on the absolute value of every critical Hessian
eigenvalue. The stable sets use the negative gradient and the full forward time
interval. The conclusion holds for smooth Morse functions with finitely many critical
points, so it applies in particular to Morse–Smale functions.
-/

namespace OMA.S_mo_121173

open Filter Set Topology
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Euclidean Hessian, viewed as an endomorphism. -/
noncomputable def hessian {n : ℕ} (f : E n → ℝ) (p : E n) : Module.End ℝ (E n) :=
  (fderiv ℝ (gradient f) p).toLinearMap

def criticalPoints {n : ℕ} (f : E n → ℝ) : Set (E n) :=
  {p | gradient f p = 0}

/-- Points whose forward negative-gradient trajectory converges to `p`. -/
def stableSet {n : ℕ} (f : E n → ℝ) (p : E n) : Set (E n) :=
  {x | ∃ γ : ℝ → E n, γ 0 = x ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (-gradient f (γ t)) (Ici 0) t) ∧
    Tendsto γ atTop (𝓝 p)}

/-- The dimension of the sum of the negative eigenspaces. -/
noncomputable def morseIndex {n : ℕ} (f : E n → ℝ) (p : E n) : ℕ :=
  Module.finrank ℝ
    (⨆ eigenvalue : {r : ℝ // r < 0}, (hessian f p).eigenspace (eigenvalue : ℝ) :
      Submodule ℝ (E n))

theorem main :
    ∀ (n : ℕ) (f : E n → ℝ), ContDiff ℝ ∞ f →
      (criticalPoints f).Finite →
      (∀ p ∈ criticalPoints f, ¬ (hessian f p).HasEigenvalue 0) →
      ∀ B : ℝ, 0 < B →
      ∃ (g : E n → ℝ) (c : ℝ), 1 ≤ c ∧ ContDiff ℝ ∞ g ∧
        criticalPoints g = criticalPoints f ∧
        (∀ p, stableSet g p = stableSet f p) ∧
        (∀ p, morseIndex g p = morseIndex f p) ∧
        (∀ p eigenvalue, (hessian g p).eigenspace (c * eigenvalue) = (hessian f p).eigenspace eigenvalue) ∧
        (∀ p ∈ criticalPoints g, ∀ eigenvalue, (hessian g p).HasEigenvalue eigenvalue → B ≤ |eigenvalue|) ∧
        (∀ x a, 0 ≤ a → a ≤ inner ℝ x (gradient f x) → a ≤ inner ℝ x (gradient g x)) := by
  sorry

end OMA.S_mo_121173
