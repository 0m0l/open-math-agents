import Mathlib
/-! # How are distributions and divergent series summations related?
https://mathoverflow.net/questions/462695

Fourier-coordinate formulation on the circle: smooth tests have rapidly decreasing
Fourier coefficients (indexed here with the opposite sign). Use the weighted ℓ¹
seminorms, an equivalent defining family for the rapid sequence topology.
-/
namespace OMA.S_mo_462695
open Filter
open scoped Topology
noncomputable def weight (k : ℕ) (n : ℤ) : ℝ := (1 + ‖n‖) ^ k
def Rapid (b : ℤ → ℂ) : Prop := ∀ k, Summable (fun n => weight k n * ‖b n‖)
theorem main : ∀ a : ℤ → ℂ,
    (∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ n, ‖a n‖ ≤ C * weight k n) ↔
    (∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ b : ℤ → ℂ, Rapid b →
      Summable (fun n => a n * b n) ∧
      ‖∑' n, a n * b n‖ ≤ C * ∑' n, weight k n * ‖b n‖ ∧
      ∀ χ : ℕ → ℤ → ℂ, (∃ M : ℝ, ∀ j n, ‖χ j n‖ ≤ M) →
        (∀ n, Tendsto (fun j => χ j n) atTop (𝓝 1)) →
        Tendsto (fun j => ∑' n, χ j n * (a n * b n)) atTop (𝓝 (∑' n, a n * b n))) := by sorry
end OMA.S_mo_462695
