import Mathlib

/-!
# Chiral Dirac Gamma Matrices, Clifford Algebra Relations, and Spinor Variation Uniqueness

Source: https://mathoverflow.net/questions/503944

This file formalizes the explicit 4×4 chiral representation of the Dirac gamma matrices from
the question body of MathOverflow 503944 (*Elimination of an unknown function from an
overdetermined system of partial differential equations*) and the algebraic mechanism behind
the triviality of spinor variations (`δψ = 0`) noted in the answer:
1. **Pauli matrices (`σ¹, σ², σ³`):**
   Define `pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ` using the standard matrices and prove
   `(σⁱ)² = 1`, `σⁱ σʲ + σʲ σⁱ = 0` (`i ≠ j`), `σ¹ σ² = i σ³`, `σ² σ³ = i σ¹`, `σ³ σ¹ = i σ²`,
   Hermiticity `(σⁱ)ᴴ = σⁱ`, `trace (σⁱ) = 0`, and `det (σⁱ) = -1`.
2. **Chiral Dirac gamma matrices (`γ⁰, γ¹, γ², γ³`):**
   Define `gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ` with
   `γ⁰ = [[0, -I], [-I, 0]]` and `γⁱ = [[0, σⁱ], [-σⁱ, 0]]` (matching equation `(eq:d1qr22)`
   of the question), and Minkowski metric `mink : Fin 4 → ℂ` (`1, -1, -1, -1`). Prove:
   - Clifford algebra anticommutation relations: `γ^μ γ^ν + γ^ν γ^μ = (2 * η^{μν}) • 1`,
   - Hermiticity / Dirac adjoint relations: `(γ⁰)ᴴ = γ⁰`, `(γⁱ)ᴴ = -γⁱ`, and `γ⁰ (γ^μ)ᴴ γ⁰ = γ^μ`,
   - Chirality matrix `γ⁵ = i γ⁰ γ¹ γ² γ³ = diag(1, 1, -1, -1)` satisfies `(γ⁵)² = 1`,
     `(γ⁵)ᴴ = γ⁵`, `trace γ⁵ = 0`, and `γ⁵ γ^μ + γ^μ γ⁵ = 0`,
   - Linear independence of `{γ⁰, γ¹, γ², γ³}` over `ℂ` and `trace (γ^μ) = 0`.
3. **Dirac–Klein–Gordon factorization and uniqueness of spinor variation (answer):**
   For any complex four-vector `v : Fin 4 → ℂ` (representing `p - A` for a fixed electromagnetic
   potential `A`), define the Dirac slash `diracSlash v = ∑ μ, v μ • gamma μ` and Dirac operator
   `diracOp v = diracSlash v - 1`. Prove:
   - `(diracSlash v + 1) * (diracSlash v - 1) = (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 - 1) • 1`,
   - Whenever `v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 ≠ 1` (off-shell), `diracOp v` is invertible
     and `diracOp v *ᵥ δψ = 0 → δψ = 0` (the only spinor variation solution is trivial).

Conventions:
- Uses `Matrix`, `Complex.I`, `Matrix.conjTranspose`, `Matrix.trace`, `Matrix.det`, and
  `Matrix.mulVec` from Mathlib.

What is not stated:
- The full nonlinear coupled Maxwell–Dirac PDE system, differential-algebraic elimination via
  prolongations/Gröbner bases, and the Cauchy problem for the electromagnetic field are not
  formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_503944

/-- The three 2×2 Pauli matrices `σ¹, σ², σ³` over `ℂ`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![0, 1], ![1, 0]]
  | 1 => ![![0, -Complex.I], ![Complex.I, 0]]
  | 2 => ![![1, 0], ![0, -1]]

/-- Minkowski metric diagonal entries `η = (1, -1, -1, -1)`. -/
def mink : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1

/-- Chiral representation of the 4×4 Dirac gamma matrices (`γ⁰ = [[0, -I], [-I, 0]]`,
`γⁱ = [[0, σⁱ], [-σⁱ, 0]]`). -/
def gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => ![![0, 0, -1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
  | 1 => ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
  | 2 => ![![0, 0, 0, -Complex.I], ![0, 0, Complex.I, 0], ![0, Complex.I, 0, 0], ![-Complex.I, 0, 0, 0]]
  | 3 => ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]]

/-- Chirality matrix `γ⁵ = i γ⁰ γ¹ γ² γ³`. -/
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (gamma 0 * gamma 1 * gamma 2 * gamma 3)

/-- Dirac slash matrix `v_μ γ^μ`. -/
def diracSlash (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ : Fin 4, v μ • gamma μ

/-- Algebraic Fourier-symbol Dirac operator `v_μ γ^μ - I₄`. -/
def diracOp (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diracSlash v - 1

/-- Pauli relations, chiral Clifford algebra `{γ^μ, γ^ν} = 2 η^{μν} I₄`, Hermiticity, chirality
matrix `γ⁵ = diag(1, 1, -1, -1)`, linear independence of `γ^μ`, Klein–Gordon factorization, and
uniqueness of off-shell spinor variations `diracOp v *ᵥ δψ = 0 → δψ = 0`. -/
theorem main : ((∀ i : Fin 3, pauli i * pauli i = 1) ∧ (∀ i j : Fin 3, i ≠ j → pauli i * pauli j + pauli j * pauli i = 0) ∧ pauli 0 * pauli 1 = Complex.I • pauli 2 ∧ pauli 1 * pauli 2 = Complex.I • pauli 0 ∧ pauli 2 * pauli 0 = Complex.I • pauli 1 ∧ (∀ i : Fin 3, (pauli i).conjTranspose = pauli i ∧ (pauli i).trace = 0 ∧ (pauli i).det = -1)) ∧ ((∀ μ ν : Fin 4, gamma μ * gamma ν + gamma ν * gamma μ = (if μ = ν then 2 * mink μ else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ (gamma 0).conjTranspose = gamma 0 ∧ (∀ i : Fin 3, (gamma i.succ).conjTranspose = -gamma i.succ) ∧ (∀ μ : Fin 4, gamma 0 * (gamma μ).conjTranspose * gamma 0 = gamma μ) ∧ (∀ μ : Fin 4, (gamma μ).trace = 0) ∧ gamma5 = Matrix.diagonal ![1, 1, -1, -1] ∧ gamma5 * gamma5 = 1 ∧ gamma5.conjTranspose = gamma5 ∧ gamma5.trace = 0 ∧ (∀ μ : Fin 4, gamma5 * gamma μ + gamma μ * gamma5 = 0) ∧ LinearIndependent ℂ gamma) ∧ (∀ v : Fin 4 → ℂ, (diracSlash v + 1) * diracOp v = (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 - 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 ≠ 1 → ∀ δψ : Fin 4 → ℂ, (diracOp v).mulVec δψ = 0 → δψ = 0)) := by sorry

end OMA.S_mo_503944
