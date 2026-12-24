import Mathlib

namespace OMA.S_mo_215692
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace RellichProblem

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def partialD {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

noncomputable def lap {n : ℕ} (f : Space n → ℝ) (x : Space n) :=
  ∑ i : Fin n, partialD i (partialD i f) x

/-- Interior distributional derivative in coordinate i. -/
def WeakD {n : ℕ} (Ω : Set (Space n)) (i : Fin n) (u v : Space n → ℝ) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, v x * φ x) = -(∫ x in Ω, u x * partialD i φ x)

/-- H² ∩ H₀¹. The compactly supported approximation is in H¹ only.
Second weak derivatives are in L², with no constraint on normal traces. -/
def NavierSpace {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) : Prop :=
  let μ := volume.restrict Ω
  MemLp u 2 μ ∧ ∃ g : Fin n → Space n → ℝ,
    (∀ i, MemLp (g i) 2 μ ∧ WeakD Ω i u (g i) ∧
      ∀ j, ∃ v, MemLp v 2 μ ∧ WeakD Ω j (g i) v) ∧
    ∃ f : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (f k) ∧ HasCompactSupport (f k) ∧ tsupport (f k) ⊆ Ω) ∧
      Tendsto (fun k => eLpNorm (f k - u) 2 μ) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialD i (f k) - g i) 2 μ) atTop (𝓝 0)

noncomputable def source {n : ℕ} (u : Space n → ℝ) (x : Space n) : ℝ :=
  ((n : ℝ)^2 * ((n : ℝ) - 4)^2 / 16) * u x / ‖x‖^4 +
    (u x) ^ (((n : ℝ) + 4) / ((n : ℝ) - 4))

/-- Navier equation by transposition. Both φ and Δφ vanish on the boundary,
so Green's identity transfers both Laplacians to the test function. On smooth
domains this identity is necessary also for the energy formulation by testing
with φ and integrating Δu against the zero-trace function Δφ. -/
def PositiveSolution {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict Ω, 0 < u x) ∧ NavierSpace Ω u ∧
    ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x ∈ frontier Ω, φ x = 0 ∧ lap φ x = 0) →
      IntegrableOn (fun x => source u x * φ x) Ω ∧
      (∫ x in Ω, u x * lap (lap φ) x) = ∫ x in Ω, source u x * φ x

end RellichProblem

open RellichProblem

theorem main : ∀ n : ℕ, 5 ≤ n → ∀ Ω : Set (Space n), IsOpen Ω → Ω.Nonempty →
    ∃ u, PositiveSolution Ω u := by sorry

end OMA.S_mo_215692
