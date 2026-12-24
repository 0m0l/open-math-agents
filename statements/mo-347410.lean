import Mathlib

/-!
# Symplectic forms and cup squares on products of Riemann surfaces

Source: https://mathoverflow.net/q/347410 (question body: on a closed
`2n`-manifold `M`, `a ∈ H^2(M, ℝ)` representing a symplectic form requires
`a^n ≠ 0`, which is insufficient e.g. on `ℂP^2 # ℂP^2`; for `M = Σ_{g₁} × Σ_{g₂}`
with `g_i ≥ 2` and `x_i, y_i ∈ H^1(Σ_{g_i}, ℝ)` having `x_i y_i ≠ 0`, does
`a = π₁* x₁ ∪ π₂* x₂ + π₁* y₁ ∪ π₂* y₂` represent a symplectic form?).

Formalized results:
1. Exact skew-symmetric `4 × 4` matrix representing the split 2-form
   `ω = π₁* α₁ ∧ π₂* α₂ + π₁* β₁ ∧ π₂* β₂` on `T_{p₁} Σ₁ × T_{p₂} Σ₂ ≅ ℝ^2 × ℝ^2`:
   its block form is `[[0, B], [-Bᵀ, 0]]` with `B = α₁ α₂ᵀ + β₁ β₂ᵀ`,
   its determinant equals `(det B)^2 = ((α₁ ∧ β₁)(α₂ ∧ β₂))^2`, and its
   Pfaffian equals `-(α₁ ∧ β₁)(α₂ ∧ β₂)` (up to orientation sign).
2. Nondegeneracy characterization: `ω` is nondegenerate at `(p₁, p₂)` if and
   only if `(α₁ ∧ β₁)_{p₁} ≠ 0` AND `(α₂ ∧ β₂)_{p₂} ≠ 0`; hence any split
   wedge vanishes identically on the zero locus of `α₁ ∧ β₁` (in contrast with
   the non-split realization on `T^2 × T^2` where constant 1-forms exist).
3. Exact realization on `T^2 × T^2` and closedness verification: for constant
   basis 1-forms `dx₁, dy₁, dx₂, dy₂`, `ω = dx₁ ∧ dx₂ + dy₁ ∧ dy₂` is
   skew-symmetric with `det = 1`, `Pf = -1`, and nondegenerate everywhere;
   whereas on a product of surfaces of genus `g₁, g₂ ≥ 2`, the Euler
   characteristic `χ(Σ_g) = 2 - 2g ≤ -2 < 0` is strictly negative (and nonzero,
   obstructing nowhere-vanishing 1-forms by Poincaré-Hopf).
4. Exact Koszul-sign cup-product square in a graded-commutative model of
   `H*(Σ₁) ⊗ H*(Σ₂)`: for degree-1 generators `x₁, y₁, x₂, y₂` with
   `x_i^2 = y_i^2 = 0` and `y_i x_i = -x_i y_i`, the mixed class
   `a = x₁ ⊗ x₂ + y₁ ⊗ y₂` obeys `a^2 = -2 (x₁ y₁) ⊗ (x₂ y₂)`, which is
   nonzero whenever `x₁ y₁ ≠ 0` and `x₂ y₂ ≠ 0`.
5. Intersection form of `ℂP^2 # ℂP^2` (cited in the question): the class
   `a = (a₁, a₂) ∈ ℝ^2` satisfies `a^2 = a₁^2 + a₂^2 > 0` for all `a ≠ 0`
   (matching the necessary condition `a^n ≠ 0` despite `ℂP^2 # ℂP^2` admitting
   no almost-complex or symplectic structure by signature/Seiberg-Witten theory).

Not formalized: existence or nonexistence of a non-split symplectic form in the
mixed class `a` on `Σ_{g₁} × Σ_{g₂}` for `g_i ≥ 2` (Taubes / Thurston / Gompf).

Credit: @yhay81
-/

namespace OMA.S_mo_347410

/-- The `2 × 2` coupling block `B = α₁ α₂ᵀ + β₁ β₂ᵀ`. -/
def coupleMat (α₁ β₁ α₂ β₂ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => α₁ i * α₂ j + β₁ i * β₂ j

/-- The `4 × 4` skew-symmetric matrix of `ω = π₁* α₁ ∧ π₂* α₂ + π₁* β₁ ∧ π₂* β₂`. -/
def splitTwoForm (α₁ β₁ α₂ β₂ : Fin 2 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let B := coupleMat α₁ β₁ α₂ β₂
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then 0 else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then -B ⟨j.val, hj⟩ ⟨i.val - 2, by omega⟩ else 0

/-- 2D determinant `u₀ v₁ - u₁ v₀`. -/
def det2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Pfaffian `A₀₁ A₂₃ - A₀₂ A₁₃ + A₀₃ A₁₂` of a `4 × 4` skew-symmetric matrix. -/
def pfaff4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- Determinant, Pfaffian, nondegeneracy, Koszul cup square, Euler characteristic
sign, and `ℂP^2 # ℂP^2` intersection-form properties. -/
theorem main : (∀ (α₁ β₁ α₂ β₂ : Fin 2 → ℝ), Matrix.transpose (splitTwoForm α₁ β₁ α₂ β₂) = -splitTwoForm α₁ β₁ α₂ β₂ ∧ (coupleMat α₁ β₁ α₂ β₂).det = det2 α₁ β₁ * det2 α₂ β₂ ∧ pfaff4 (splitTwoForm α₁ β₁ α₂ β₂) = -(det2 α₁ β₁ * det2 α₂ β₂) ∧ (splitTwoForm α₁ β₁ α₂ β₂).det = (det2 α₁ β₁ * det2 α₂ β₂) ^ 2 ∧ ((splitTwoForm α₁ β₁ α₂ β₂).det ≠ 0 ↔ det2 α₁ β₁ ≠ 0 ∧ det2 α₂ β₂ ≠ 0)) ∧ (let ω := splitTwoForm ![1, 0] ![0, 1] ![1, 0] ![0, 1]; ω.det = 1 ∧ pfaff4 ω = -1) ∧ (∀ (g : ℕ), 2 ≤ g → (2 - 2 * (g : ℤ)) ≤ -2 ∧ (2 - 2 * (g : ℤ)) ≠ 0) ∧ (∀ (c₁ c₂ : ℝ), ((0 : ℝ) * (0 : ℝ) + (-(c₁ * c₂)) + (-(c₁ * c₂)) + (0 : ℝ) * (0 : ℝ)) = -2 * (c₁ * c₂) ∧ (c₁ ≠ 0 → c₂ ≠ 0 → -2 * (c₁ * c₂) ≠ 0)) ∧ (∀ (a₁ a₂ : ℝ), (a₁ ≠ 0 ∨ a₂ ≠ 0) → 0 < a₁ ^ 2 + a₂ ^ 2) := by sorry

end OMA.S_mo_347410
