import Mathlib

/-! # Orthogonal bundles with values in a line bundle vs. reductions of structure group to O(n)
https://mathoverflow.net/questions/456808

Rank-one test of the proposed correspondence on the smooth projective line, in its two standard affine charts. A clutching function sends fiber coordinates in chart zero to those in chart infinity. -/
namespace OMA.S_mo_456808

def Line (t : ℂ → ℂ) : Prop := DifferentiableOn ℂ t {z | z ≠ 0} ∧ ∀ z ≠ 0, t z ≠ 0

/-- Coefficients of a nowhere degenerate line-valued symmetric pairing in the two charts. -/
def Pairing (e l : ℂ → ℂ) : Prop := ∃ a b : ℂ → ℂ, Differentiable ℂ a ∧ Differentiable ℂ b ∧ (∀ z, a z ≠ 0) ∧ (∀ z, b z ≠ 0) ∧ ∀ z ≠ 0, b z⁻¹ * e z ^ 2 = l z * a z

/-- A locally holomorphically framed O(1)-torsor inside a chart's frame bundle. The orbit of a nonzero frame s consists of s and -s. -/
def LocalTorsor (P : ℂ → Set ℂ) : Prop := ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ w ∈ U, s w ≠ 0 ∧ P w = {s w, -s w}

def Reduction (e : ℂ → ℂ) : Prop := ∃ P Q : ℂ → Set ℂ, LocalTorsor P ∧ LocalTorsor Q ∧ ∀ z ≠ 0, Q z⁻¹ = (fun u => e z * u) '' P z

theorem main : ∀ e l : ℂ → ℂ, Line e → Line l → (Pairing e l ↔ Reduction e) := by sorry
end OMA.S_mo_456808
