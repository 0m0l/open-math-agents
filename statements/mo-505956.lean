import Mathlib

/-!
# Siegel Modular Form Hecke Normalization, Automorphy Cocycle, and Skinner-Urban Factor

Source: https://mathoverflow.net/q/505956 (question body on the classical
Hecke operator normalization `mu(U)^(k*g - g*(g+1)/2) * J(g, Z)^(-k) * f(g_i · Z)`
for `GSp_{2g}` in Andreatta-Iovita-Pilloni, and Skinner-Urban's `g = 2`
weight-`(k₁, k₂)` normalization factor `p^(3 - k₂)`).

This statement formalizes the exact symplectic-group, automorphy-cocycle, and
normalization-exponent structure:

1. Symplectic similitude group `isGSp g M μ` (`Mᵀ * J_g * M = μ • J_g`, with
   `J_g = [[0, -I_g], [I_g, 0]]`):
   - Closure under multiplication with multiplicative similitude `μ₁ * μ₂`.
   - Determinant identity `(det M)^2 = μ^(2*g)`.
   - Exact block-matrix relations `Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B`, `Aᵀ D - Cᵀ B = μ • I_g`.
2. Siegel automorphy factor `siegelJ M Z = det(C * Z + D)` and fractional
   linear action `siegelAct M Z = (A * Z + B) * (C * Z + D)^(-1)`:
   - Exact cocycle identity `siegelJ (M₁ * M₂) Z = siegelJ M₁ (siegelAct M₂ Z) * siegelJ M₂ Z`
     and action compatibility `siegelAct (M₁ * M₂) Z = siegelAct M₁ (siegelAct M₂ Z)`.
   - Exact weight-`k` slash-action covariance for `gspSlash g k M μ f Z`:
     `gspSlash g k M₂ μ₂ (gspSlash g k M₁ μ₁ f) Z = gspSlash g k (M₁ * M₂) (μ₁ * μ₂) f Z`.
3. Central scalar action check (`M = λ • I_{2g}`, `μ = λ^2`):
   `siegelAct M Z = Z`, `siegelJ M Z = λ^g`, and
   `gspSlash g k M (λ^2) f Z = λ^(k*g - g*(g+1)) * f Z` (for `k >= g + 1`).
4. Exact Andreatta-Iovita-Pilloni vs Skinner-Urban normalization arithmetic:
   - `eAIP g k = k * g - g * (g + 1) / 2` gives `k - 1` at `g = 1` and `2*k - 3` at `g = 2`.
   - At `g = 2` with weight `(k₁, k₂)` (`k₁ >= k₂`), multiplying the parallel/vector
     weight factor `p^(k₁ + k₂ - 3)` by Skinner-Urban's `p^(3 - k₂)` yields `p^k₁`
     (in particular, `p^(3 - k₂) = 1 ↔ k₂ = 3` for `p >= 2`).

What is not formalized: overconvergent Siegel modular sheaves, Iwahori double-coset
decompositions `IUI = ⨆ I g_i`, or `p`-adic interpolation of Hecke eigenvalues
in Andreatta-Iovita-Pilloni vs Skinner-Urban Theorem 2.4.14.

Credit: @yhay81
-/

namespace OMA.S_mo_505956

/-- Standard symplectic matrix `J_g = [[0, -I_g], [I_g, 0]]`. -/
def sympJ (g : ℕ) (R : Type*) [Ring R] : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R :=
  Matrix.fromBlocks 0 (-1) 1 0

/-- Membership in `GSp_{2g}` with similitude factor `μ`. -/
def isGSp (g : ℕ) {R : Type*} [CommRing R]
    (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (μ : R) : Prop :=
  M.transpose * sympJ g R * M = μ • sympJ g R

/-- Upper-left, upper-right, lower-left, lower-right `g x g` blocks. -/
def blkA {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := fun i j ↦ M (Sum.inl i) (Sum.inl j)

def blkB {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := fun i j ↦ M (Sum.inl i) (Sum.inr j)

def blkC {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := fun i j ↦ M (Sum.inr i) (Sum.inl j)

def blkD {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := fun i j ↦ M (Sum.inr i) (Sum.inr j)

/-- Siegel factor of automorphy `J(M, Z) = det(C * Z + D)`. -/
def siegelJ {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (Z : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  (blkC M * Z + blkD M).det

/-- Siegel fractional linear action `M · Z = (A * Z + B) * (C * Z + D)^(-1)`. -/
noncomputable def siegelAct {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (blkA M * Z + blkB M) * (blkC M * Z + blkD M)⁻¹

/-- Weight-`k` arithmetic slash operator with normalization `μ^(k*g - g*(g+1)/2)`. -/
noncomputable def gspSlash (g k : ℕ) (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) (μ : ℂ)
    (f : Matrix (Fin g) (Fin g) ℂ → ℂ) (Z : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  μ ^ (k * g - g * (g + 1) / 2) * (siegelJ M Z) ^ (-(k : ℤ)) * f (siegelAct M Z)

theorem main :
    (∀ (g : ℕ) (M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) (μ₁ μ₂ : ℂ),
      isGSp g M₁ μ₁ → isGSp g M₂ μ₂ →
      isGSp g (M₁ * M₂) (μ₁ * μ₂) ∧
      M₁.det ^ 2 = μ₁ ^ (2 * g) ∧
      (blkA M₁).transpose * blkC M₁ = (blkC M₁).transpose * blkA M₁ ∧
      (blkB M₁).transpose * blkD M₁ = (blkD M₁).transpose * blkB M₁ ∧
      (blkA M₁).transpose * blkD M₁ - (blkC M₁).transpose * blkB M₁ = μ₁ • (1 : Matrix (Fin g) (Fin g) ℂ)) ∧
    (∀ (g : ℕ) (M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
        (Z : Matrix (Fin g) (Fin g) ℂ),
      IsUnit (blkC M₂ * Z + blkD M₂).det →
      IsUnit (blkC M₁ * siegelAct M₂ Z + blkD M₁).det →
      siegelJ (M₁ * M₂) Z = siegelJ M₁ (siegelAct M₂ Z) * siegelJ M₂ Z ∧
      siegelAct (M₁ * M₂) Z = siegelAct M₁ (siegelAct M₂ Z)) ∧
    (∀ (g k : ℕ) (M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) (μ₁ μ₂ : ℂ)
        (f : Matrix (Fin g) (Fin g) ℂ → ℂ) (Z : Matrix (Fin g) (Fin g) ℂ),
      IsUnit (blkC M₂ * Z + blkD M₂).det →
      IsUnit (blkC M₁ * siegelAct M₂ Z + blkD M₁).det →
      gspSlash g k M₂ μ₂ (gspSlash g k M₁ μ₁ f) Z =
        gspSlash g k (M₁ * M₂) (μ₁ * μ₂) f Z) ∧
    (∀ (g k : ℕ) (lam : ℂ) (f : Matrix (Fin g) (Fin g) ℂ → ℂ)
        (Z : Matrix (Fin g) (Fin g) ℂ),
      lam ≠ 0 → g + 1 ≤ k →
      isGSp g (lam • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)) (lam ^ 2) ∧
      siegelAct (lam • 1) Z = Z ∧
      siegelJ (lam • 1) Z = lam ^ g ∧
      gspSlash g k (lam • 1) (lam ^ 2) f Z = lam ^ (k * g - g * (g + 1)) * f Z) ∧
    (∀ (k k₁ k₂ : ℤ) (p : ℝ), 2 ≤ p →
      (k * 1 - 1 * (1 + 1) / 2 = k - 1) ∧
      (k * 2 - 2 * (2 + 1) / 2 = 2 * k - 3) ∧
      (p ^ (k₁ + k₂ - 3) * p ^ (3 - k₂) = p ^ k₁) ∧
      (p ^ (3 - k₂) = 1 ↔ k₂ = 3)) := by
  sorry

end OMA.S_mo_505956
