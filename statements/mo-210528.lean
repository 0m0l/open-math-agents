import Mathlib

/-!
# Classification of the 16 Ising modular tensor categories and the `(E_8)_2` / `Spin(15)_1` central charge match

Source: https://mathoverflow.net/q/210528
- Question body: the Ising modular category `I` has simple objects `1, σ, ψ` with fusion rules
  `σ^2 = 1 + ψ`, `σ ψ = ψ σ = σ`, `ψ^2 = 1`. There are in fact 16 modular tensor categories
  with these fusion rules (DGNO, Appendix B); `I` is distinguished by `d_σ = √2` (as opposed
  to `-√2`) and topological twist `θ_σ = exp(π i / 8)` (as opposed to another eighth root of `-1`).
  It is also noted that `I` coincides with the complex conjugate of `(E_8)_2`.
- Comment 1: the two spherical structures correspond to `d_σ = ±√2` (with positive dimension
  `d_σ = √2` for unitary structures), and there are 8 twists (the 8 eighth roots of `-1`).
- Comment 3: the 8 unitary Ising MTCs are realized by the Virasoro `c = 1/2` minimal model and
  `Spin(2n + 1)_1` for `n = 1, ..., 7`; the `n = 7` case `Spin(15)_1` matches `(E_8)_2` mod 8.
- Comment 5: mentions the coset `(E_8)_1 ⊕ (E_8)_1 / (E_8)_2`.

Formalization conventions:
- Simple objects are indexed by `Fin 3` (`0 = 1`, `1 = σ`, `2 = ψ`) with fusion tensor `isingN`.
- `IsIsingHexagonDatum κ dσ θσ r0 r1 rsp` encodes the exact Kitaev / DGNO Appendix B
  conditions: `κ ∈ {1, -1}` (Frobenius-Schur indicator of `σ`, with
  `F_σ^{σσσ} = (κ / √2) [[1, 1], [1, -1]]`), `dσ^2 = 2`, `rsp^2 = -1`, the hexagon equation
  `∀ a b : Fin 2, r a * F a b * r b = ∑ c : Fin 2, F a c * Rc c * F c b`
  (with `r = ![r0, r1]`, `Rc = ![1, rsp]`), and the ribbon partial-trace equation
  `θσ = (r0 + r1) / dσ`.
- `IsIsingModularDatum dσ θσ` encodes the modular data `S = (1/2) [[1, dσ, 1], [dσ, 0, -dσ], [1, -dσ, 1]]`,
  `T = diag(1, θσ, -1)`: `S = Sᵀ`, `S^2 = I`, `S` and `T` unitary, Verlinde formula for `isingN`,
  and `(S T)^3 = Θ S^2` where `Θ = D^{-1} ∑_a d_a^2 θ_a` (`D = 2`).
- We prove:
  1. `(∃ κ r0 r1 rsp, IsIsingHexagonDatum κ dσ θσ r0 r1 rsp) ↔ (dσ = √2 ∨ dσ = -√2) ∧ θσ^8 = -1`,
     and for every such `(dσ, θσ)` the solution `(κ, r0, r1, rsp)` is unique.
  2. Every such `(dσ, θσ)` satisfies `IsIsingModularDatum dσ θσ` and `isingGauss dσ θσ = θσ`.
  3. The set of all such pairs `(dσ, θσ)` has exact cardinality `16`, and those with `dσ > 0`
     (unitary spherical structure `dσ = √2`) have exact cardinality `8`, namely
     `{(√2, exp(π i (2m + 1) / 8)) | m : Fin 8}`.
  4. The distinguished twist `θσ = exp(π i / 8)` equals `exp(2π i c / 8)` for `c = 1/2`.
  5. With the Sugawara formula `sugawara k dimG hDual = k * dimG / (k + hDual)`:
     for `n = 1, ..., 7`, `c(Spin(2n + 1)_1) = (2n + 1) / 2` gives the 7 remaining unitary twists
     `exp(2π i c / 8) = exp(π i (2n + 1) / 8)`; `c(Spin(15)_1) = 15/2`, `c((E_8)_2) = 31/2`,
     `c((E_8)_1) = 8`, both complex-conjugate phases equal `exp(π i / 8)`, and the coset
     central charge is `2 * c((E_8)_1) - c((E_8)_2) = 1/2`.
- Honestly NOT formalized here: the full categorical equivalence between the Ising CFT,
  `(E_8)_2`, and `Spin(15)_1` vertex operator algebras, nor the physical zero-field Ising model.

Credit: @yhay81
-/

namespace OMA.S_mo_210528

/-- Fusion coefficients `N_{ij}^k` for the Ising fusion rules (`0 = 1`, `1 = σ`, `2 = ψ`). -/
def isingN (i j k : Fin 3) : ℕ :=
  match i, j, k with
  | 0, 0, 0 => 1 | 0, 1, 1 => 1 | 0, 2, 2 => 1
  | 1, 0, 1 => 1 | 1, 1, 0 => 1 | 1, 1, 2 => 1 | 1, 2, 1 => 1
  | 2, 0, 2 => 1 | 2, 1, 1 => 1 | 2, 2, 0 => 1
  | _, _, _ => 0

/-- The `2 × 2` F-matrix `F_σ^{σσσ} = (κ / √2) [[1, 1], [1, -1]]`. -/
noncomputable def isingF (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((κ : ℂ) / (Real.sqrt 2 : ℂ)) • ![![1, 1], ![1, -1]]

/-- Exact Kitaev / DGNO Appendix B hexagon and ribbon-balancing equations for an Ising datum. -/
def IsIsingHexagonDatum (κ dσ : ℝ) (θσ r0 r1 rsp : ℂ) : Prop :=
  (κ = 1 ∨ κ = -1) ∧ dσ ^ 2 = 2 ∧ rsp ^ 2 = -1 ∧
  (∀ a b : Fin 2,
    (![r0, r1] a) * isingF κ a b * (![r0, r1] b) =
      ∑ c : Fin 2, isingF κ a c * (![1, rsp] c) * isingF κ c b) ∧
  θσ = (r0 + r1) / (dσ : ℂ)

/-- Modular `S`-matrix of an Ising MTC (`D = 2`). -/
noncomputable def isingS (dσ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • ![![1, (dσ : ℂ), 1], ![(dσ : ℂ), 0, -(dσ : ℂ)], ![1, -(dσ : ℂ), 1]]

/-- Modular `T`-matrix `diag(1, θσ, -1)` of an Ising MTC. -/
def isingT (θσ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, θσ, -1]

/-- Gauss sum `Θ = D^{-1} ∑_a d_a^2 θ_a` with `D = 2`. -/
noncomputable def isingGauss (dσ : ℝ) (θσ : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (1 + (dσ : ℂ) ^ 2 * θσ + (-1))

/-- Modular data axioms (`S = Sᵀ`, `S^2 = I`, unitarity, Verlinde formula, `(ST)^3 = Θ S^2`). -/
def IsIsingModularDatum (dσ : ℝ) (θσ : ℂ) : Prop :=
  (isingS dσ).transpose = isingS dσ ∧
  isingS dσ * isingS dσ = 1 ∧
  isingS dσ * (isingS dσ).conjTranspose = 1 ∧
  isingT θσ * (isingT θσ).conjTranspose = 1 ∧
  (∀ i j k : Fin 3,
    (∑ a : Fin 3, isingS dσ i a * isingS dσ j a * star (isingS dσ k a) / isingS dσ 0 a) =
      (isingN i j k : ℂ)) ∧
  (isingS dσ * isingT θσ) ^ 3 = isingGauss dσ θσ • (isingS dσ * isingS dσ)

/-- Sugawara central charge `k * dim(g) / (k + h^∨)`. -/
def sugawara (k dimG hDual : ℚ) : ℚ := k * dimG / (k + hDual)

/-- Unitary twist `exp(π i (2m + 1) / 8)` for `m : Fin 8`. -/
noncomputable def isingTwist (m : Fin 8) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I * ((2 * m.val + 1 : ℕ) : ℂ) / 8)

theorem main : (∀ (dσ : ℝ) (θσ : ℂ), ((∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ dσ θσ r0 r1 rsp) ↔ (dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2) ∧ θσ ^ 8 = -1)) ∧ (∀ (dσ : ℝ) (θσ : ℂ) (κ₁ κ₂ : ℝ) (r0₁ r1₁ rsp₁ r0₂ r1₂ rsp₂ : ℂ), IsIsingHexagonDatum κ₁ dσ θσ r0₁ r1₁ rsp₁ → IsIsingHexagonDatum κ₂ dσ θσ r0₂ r1₂ rsp₂ → κ₁ = κ₂ ∧ r0₁ = r0₂ ∧ r1₁ = r1₂ ∧ rsp₁ = rsp₂) ∧ (∀ (dσ : ℝ) (θσ : ℂ), (dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2) → θσ ^ 8 = -1 → IsIsingModularDatum dσ θσ ∧ isingGauss dσ θσ = θσ) ∧ (∃ s : Finset (ℝ × ℂ), s.card = 16 ∧ ∀ p : ℝ × ℂ, p ∈ s ↔ ∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ p.1 p.2 r0 r1 rsp) ∧ (∃ u : Finset (ℝ × ℂ), u.card = 8 ∧ ∀ p : ℝ × ℂ, p ∈ u ↔ (0 < p.1 ∧ ∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ p.1 p.2 r0 r1 rsp)) ∧ (isingGauss (Real.sqrt 2) (isingTwist 0) = Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ) / 8)) ∧ (∀ (n : ℕ) (_hn1 : 1 ≤ n) (hn7 : n ≤ 7), sugawara 1 ((2 * n + 1) * n : ℚ) (2 * n - 1 : ℚ) = ((2 * n + 1 : ℕ) : ℚ) / 2 ∧ Complex.exp (2 * ↑Real.pi * Complex.I * (sugawara 1 ((2 * n + 1) * n : ℚ) (2 * n - 1 : ℚ) : ℂ) / 8) = isingTwist ⟨n, Nat.lt_succ_of_le hn7⟩) ∧ (sugawara 1 105 13 = 15 / 2 ∧ sugawara 2 248 30 = 31 / 2 ∧ sugawara 1 248 30 = 8 ∧ Complex.exp (-2 * ↑Real.pi * Complex.I * (sugawara 1 105 13 : ℂ) / 8) = isingTwist 0 ∧ Complex.exp (-2 * ↑Real.pi * Complex.I * (sugawara 2 248 30 : ℂ) / 8) = isingTwist 0 ∧ 2 * sugawara 1 248 30 - sugawara 2 248 30 = 1 / 2) := by sorry

end OMA.S_mo_210528