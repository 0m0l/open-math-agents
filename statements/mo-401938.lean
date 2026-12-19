import Mathlib
/-! # How does the topology of minimal surfaces depend on the radius?
https://mathoverflow.net/questions/401938

Use the complex polynomial graph (z,2z(z-4)) in C². A holomorphic graph is a
smooth embedded minimal real surface. Restrict to the closed parameter disk of
radius 100 to give it boundary. In graph coordinates the squared Euclidean
radius is the sum of the two squared complex norms. Distinct path components
merging witnesses noninjectivity in singular H₀ with integer coefficients.
-/
namespace OMA.S_mo_401938
noncomputable section
def height (z : ℂ) : ℂ := 2*z*(z-4)
def radSq (z : ℂ) : ℝ := ‖z‖^2 + ‖height z‖^2
def slice (r : ℝ) : Set ℂ := {z | ‖z‖ ≤ 100 ∧ radSq z < r^2}
theorem main : Differentiable ℂ height ∧ (∀ z : ℂ, ‖z‖ = 100 → 40^2 < radSq z) ∧
    (0 : ℂ) ∈ slice 5 ∧ (4 : ℂ) ∈ slice 5 ∧
    ¬ JoinedIn (slice 5) 0 4 ∧ JoinedIn (slice 40) 0 4 := by sorry
end
end OMA.S_mo_401938
