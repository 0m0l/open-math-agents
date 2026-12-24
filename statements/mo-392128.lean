import Mathlib

/-!
# Beckmann flow and Kantorovich L¹ optimal transport duality

Source: https://mathoverflow.net/q/392128 (question body: comparing the
Beckmann flow problem `min {∫ |w| : ∇·w = μ - ν}` with the Kantorovich
optimal transport problem for `c(x, y) = |x - y|` and producing a Kantorovich
minimizer from a Beckmann minimizer).

Formalized results (exact discrete graph and 1D ordered-line models):
1. Plan-to-flow map on a finite metric space `(Fin n, d)`: every nonnegative
   transport plan `γ : Fin n → Fin n → ℝ` with marginals `μ, ν` induces a
   directed Beckmann flow `w = γ` satisfying exact discrete divergence balance
   `∑_j (w i j - w j i) = μ i - ν i` and exact transport cost preservation.
2. Kantorovich-Rubinstein weak duality: for any 1-Lipschitz potential
   `φ : Fin n → ℝ` (`|φ i - φ j| ≤ d i j`), BOTH every feasible transport plan
   `γ` and every feasible Beckmann flow `w` satisfy
   `∑_i φ i * (μ i - ν i) ≤ ∑_{i,j} |w i j| * d i j`.
3. Exact 1D summation by parts and optimality certificate: on an ordered line
   `x_0 ≤ x_1 ≤ ... ≤ x_n`, the cumulative Beckmann flux
   `w_k = ∑_{i ≤ k} (μ_i - ν_i)` satisfies the discrete divergence equations
   `w_k - w_{k-1} = μ_k - ν_k` (with `w_n = 0` when `∑ μ = ∑ ν`) and the exact
   cost identity `∑_{k < n} w_k * (x_{k+1} - x_k) = ∑_{i ≤ n} (ν_i - μ_i) * x_i`;
   whenever `w_k ≥ 0` for all `k` (resp. `w_k ≤ 0`), the 1-Lipschitz potential
   `φ(i) = -x_i` (resp. `+x_i`) certifies `w` as a global minimizer of the
   Beckmann problem over ALL feasible flows!
4. Explicit 1D Beckmann-to-Kantorovich recovery on the 3-point ordered line
   `x_0 ≤ x_1 ≤ x_2`: given any nonnegative cumulative Beckmann flux `w_0, w_1 ≥ 0`
   corresponding to `(μ - ν) = (w_0, w_1 - w_0, -w_1)`, we explicitly construct
   a nonnegative transport plan `γ` from `(w_0, w_1)` (via min-flow splitting
   `min w_0 w_1`) whose marginals equal `μ - ν` and whose Kantorovich cost
   `∑ γ_{ij} (x_j - x_i)` equals the exact Beckmann cost
   `w_0 (x_1 - x_0) + w_1 (x_2 - x_1)`!

Not formalized: Smirnov's decomposition theorem for continuous divergence-measure
vector fields `w ∈ M(ℝ^d)` into transport rays.

Credit: @yhay81
-/

namespace OMA.S_mo_392128

/-- Discrete divergence `(div w)_i = ∑_j (w i j - w j i)`. -/
noncomputable def discDiv (n : ℕ) (w : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (w i j - w j i)

/-- Beckmann `L^1` cost `∑_{i,j} |w i j| * d i j`. -/
noncomputable def beckCost (n : ℕ) (d w : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |w i j| * d i j

/-- Cumulative flux `w_k = ∑_{i ≤ k} (μ_i - ν_i)` on `Fin (n + 1)`. -/
noncomputable def cumFlux (n : ℕ) (μ ν : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val ≤ k.val), (μ i - ν i)

/-- Discrete plan-to-flow, Kantorovich-Rubinstein weak duality, 1D ordered-line
summation by parts & optimality, and explicit 3-point Beckmann-to-Kantorovich recovery. -/
theorem main : (∀ (n : ℕ) (μ ν : Fin n → ℝ) (d γ : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ γ i j) → (∀ i, ∑ j, γ i j = μ i) → (∀ j, ∑ i, γ i j = ν j) → (∀ i, discDiv n γ i = μ i - ν i) ∧ beckCost n d γ = ∑ i, ∑ j, γ i j * d i j) ∧ (∀ (n : ℕ) (μ ν φ : Fin n → ℝ) (d w : Fin n → Fin n → ℝ), (∀ i j, |φ i - φ j| ≤ d i j) → (∀ i, discDiv n w i = μ i - ν i) → ∑ i, φ i * (μ i - ν i) ≤ beckCost n d w) ∧ (∀ (n : ℕ) (μ ν x : Fin (n + 1) → ℝ), Monotone x → ∑ i, μ i = ∑ i, ν i → cumFlux n μ ν ⟨n, Nat.lt_succ_self n⟩ = 0 ∧ (∑ k : Fin n, cumFlux n μ ν k.castSucc * (x k.succ - x k.castSucc) = ∑ i : Fin (n + 1), (ν i - μ i) * x i) ∧ ((∀ k : Fin n, 0 ≤ cumFlux n μ ν k.castSucc) → ∀ w : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i, discDiv (n + 1) w i = μ i - ν i) → ∑ k : Fin n, |cumFlux n μ ν k.castSucc| * (x k.succ - x k.castSucc) ≤ beckCost (n + 1) (fun i j => |x i - x j|) w) ∧ ((∀ k : Fin n, cumFlux n μ ν k.castSucc ≤ 0) → ∀ w : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i, discDiv (n + 1) w i = μ i - ν i) → ∑ k : Fin n, |cumFlux n μ ν k.castSucc| * (x k.succ - x k.castSucc) ≤ beckCost (n + 1) (fun i j => |x i - x j|) w)) ∧ (∀ (w₀ w₁ x₀ x₁ x₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → x₀ ≤ x₁ → x₁ ≤ x₂ → let a := min w₀ w₁; let b := w₀ - a; let c := w₁ - a; 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b = w₀ ∧ c - b = w₁ - w₀ ∧ -(a + c) = -w₁ ∧ a * (x₂ - x₀) + b * (x₁ - x₀) + c * (x₂ - x₁) = w₀ * (x₁ - x₀) + w₁ * (x₂ - x₁)) := by sorry

end OMA.S_mo_392128
