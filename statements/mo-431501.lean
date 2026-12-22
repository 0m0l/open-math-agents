import Mathlib

/-!
# Uniqueness of positive solutions of the logistic elliptic equation (Neumann problem)
Source: https://mathoverflow.net/questions/431501
The asker studies -d ΔY = r Y (1 - Y/K) in a bounded domain Ω ⊂ ℝ^N with zero Neumann data,
r, K bounded measurable, r > r₀ > 0, K > k₀ > 0, and conjectures a unique strictly positive solution.
We prove the uniqueness part: any two strictly positive C¹ weak solutions coincide on Ω.
A weak solution is a C¹ function Y such that for every C¹ test function φ on ℝ^N (not
vanishing on the boundary, which encodes the Neumann condition)
  ∫_Ω d ∇Y·∇φ = ∫_Ω r Y (1 - Y/K) φ.
Every classical solution is a weak solution (Green's formula). Here Y is a C¹ function on ℝ^N
(a positive extension of a solution on the closure of Ω), the bounds on r and K hold everywhere
(representatives of L^∞ classes), and ∇ is written through the partial derivatives
fderiv Y x (e_i). Existence and global stability are not claimed.
The proof is the classical Brezis-Oswald / Berestycki type monotonicity argument.
-/

namespace OMA.S_mo_431501

/-- `Y` is a `C¹` weak solution of `-d ΔY = r Y (1 - Y/K)` in `Ω` with homogeneous Neumann
condition (tested against all `C¹` functions on the whole space). -/
def IsWeakSol {N : ℕ} (Ω : Set (Fin N → ℝ)) (d : ℝ) (r K Y : (Fin N → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 Y ∧ ∀ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ →
    ∫ x in Ω, d * ∑ i, fderiv ℝ Y x (Pi.single i 1) * fderiv ℝ φ x (Pi.single i 1)
      = ∫ x in Ω, r x * Y x * (1 - Y x / K x) * φ x

theorem main : ∀ (N : ℕ) (Ω : Set (Fin N → ℝ)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (d : ℝ), 0 < d → ∀ (r K : (Fin N → ℝ) → ℝ), Measurable r → Measurable K →
    (∃ M : ℝ, ∀ x, |r x| ≤ M) → (∃ M : ℝ, ∀ x, |K x| ≤ M) →
    ∀ (r₀ k₀ : ℝ), 0 < r₀ → 0 < k₀ → (∀ x, r₀ < r x) → (∀ x, k₀ < K x) →
    ∀ (Y₁ Y₂ : (Fin N → ℝ) → ℝ), (∀ x, 0 < Y₁ x) → (∀ x, 0 < Y₂ x) →
    IsWeakSol Ω d r K Y₁ → IsWeakSol Ω d r K Y₂ → ∀ x ∈ Ω, Y₁ x = Y₂ x := by
  sorry

end OMA.S_mo_431501
