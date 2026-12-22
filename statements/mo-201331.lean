import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Energy-Cauchy sequences on a weighted upper half-space

Source: https://mathoverflow.net/questions/201331
Credit: @Midvoy

Smooth compactly supported functions on the closed half-space are represented by
restrictions of smooth compactly supported functions on the ambient Euclidean space.
The pointwise convergence in (i) is required of the entire sequence.
-/

namespace OMA.S_mo_201331

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin (N + 1))

def halfSpace (N : ℕ) : Set (Space N) := {x | 0 < x (Fin.last N)}

/-- The measure with density `y ^ (1 - α)` on the open upper half-space. -/
noncomputable def weight (N : ℕ) (α : ℝ) : Measure (Space N) :=
  (volume.restrict (halfSpace N)).withDensity
    (fun x => ENNReal.ofReal ((x (Fin.last N)) ^ (1 - α)))

def test {N : ℕ} (f : Space N → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

noncomputable def partialDeriv {N : ℕ} (f : Space N → ℝ) (j : Fin (N + 1)) (x : Space N) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Squaring the energy norm gives the same Cauchy condition. The Euclidean dual
norm of the differential is the Euclidean norm of the gradient. -/
def energyCauchy {N : ℕ} (α : ℝ) (u : ℕ → Space N → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
    (∫ x, ‖fderiv ℝ (u i) x - fderiv ℝ (u j) x‖ ^ 2 ∂weight N α) < ε

/-- Distributional partial derivative on the interior, tested against functions
whose compact support lies entirely in the upper half-space. -/
def weakPartial {N : ℕ} (f g : Space N → ℝ) (j : Fin (N + 1)) : Prop :=
  LocallyIntegrableOn f (halfSpace N) volume ∧ LocallyIntegrableOn g (halfSpace N) volume ∧
    ∀ ψ : Space N → ℝ, test ψ → tsupport ψ ⊆ halfSpace N →
      (∫ x in halfSpace N, f x * partialDeriv ψ j x) = -(∫ x in halfSpace N, g x * ψ x)

theorem main : ∀ (N : ℕ), 0 < N → ∀ (α : ℝ), 0 < α → α < 2 →
    ∀ u : ℕ → Space N → ℝ, (∀ n, test (u n)) → energyCauchy α u →
    ∃ f : Space N → ℝ,
      (∀ᵐ x ∂volume.restrict (halfSpace N), Tendsto (fun n => u n x) atTop (𝓝 (f x))) ∧
      ∀ j : Fin (N + 1), ∃ g : Space N → ℝ, weakPartial f g j ∧ MemLp g 2 (weight N α) ∧
        Tendsto (fun n => eLpNorm (fun x => partialDeriv (u n) j x - g x) 2 (weight N α))
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_201331
