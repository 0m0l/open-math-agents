import Mathlib

/-!
# Linear control systems

Source: https://mathoverflow.net/questions/177441
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

The question asks for a way to compute a bound on the error between the original system and the
system obtained by balanced truncation. The answer formalized here is the a priori error bound of
Enns (1984) and Glover (1984).

Setting: a continuous-time real LTI system `x' = A x + B u`, `y = C x + D u` with `n` states,
`m` inputs and `p` outputs, with transfer function `G(s) = C (s I - A)⁻¹ B + D`.
`A` is Hurwitz (every eigenvalue has negative real part). `P` and `Q` are the controllability and
observability Gramians, that is, the solutions of the Lyapunov equations
`A P + P Aᵀ + B Bᵀ = 0` and `Aᵀ Q + Q A + Cᵀ C = 0` (unique, since `A` is Hurwitz).
`T` is a balancing transformation: `T P Tᵀ = T⁻ᵀ Q T⁻¹ = diag(σ₁, …, σₙ)` with
`σ₁ ≥ σ₂ ≥ … ≥ σₙ > 0` (the Hankel singular values; positivity means the realization is minimal).
The balanced realization is `(T A T⁻¹, T B, C T⁻¹, D)` and the balanced truncation of order `r`
keeps its first `r` states. When `σ_r > σ_{r+1}` (a condition that is empty for `r = 0` and
`r = n`), the truncated system is stable and
`‖G - G_r‖_{H∞} = sup_ω ‖G(iω) - G_r(iω)‖ ≤ 2 (σ_{r+1} + … + σ_n)`,
where `‖·‖` is the spectral norm (largest singular value). The error bound is thus computed by
solving two Lyapunov equations, taking the Hankel singular values, and doubling the sum of the
discarded ones. The H∞ bound is stated pointwise for every frequency `ω`.
-/

namespace OMA.S_mo_177441

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The complexification of a real matrix. -/
noncomputable def cplx {α β : Type} (M : Matrix α β ℝ) : Matrix α β ℂ :=
  M.map (fun x => (x : ℂ))

/-- A real square matrix is Hurwitz: every complex eigenvalue has negative real part. -/
def IsHurwitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (cplx A), μ.re < 0

/-- The transfer function `G(s) = C (s I - A)⁻¹ B + D` of the system `(A, B, C, D)`. -/
noncomputable def transferFn {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (s : ℂ) : Matrix (Fin p) (Fin m) ℂ :=
  cplx C * (s • (1 : Matrix (Fin n) (Fin n) ℂ) - cplx A)⁻¹ * cplx B + cplx D

/-- The state matrix of the truncation keeping the first `r` states. -/
def truncA {n : ℕ} (r : ℕ) (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  A.submatrix (Fin.castLE hr) (Fin.castLE hr)

/-- The input matrix of the truncation keeping the first `r` states. -/
def truncB {n m : ℕ} (r : ℕ) (hr : r ≤ n) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  B.submatrix (Fin.castLE hr) id

/-- The output matrix of the truncation keeping the first `r` states. -/
def truncC {n p : ℕ} (r : ℕ) (hr : r ≤ n) (C : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin r) ℝ :=
  C.submatrix id (Fin.castLE hr)

/-- The a priori error bound of balanced truncation of order `r`:
twice the sum of the discarded Hankel singular values `σ_{r+1}, …, σ_n`. -/
def errorBound {n : ℕ} (σ : Fin n → ℝ) (r : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ)), σ i

/-- Balanced truncation error bound (Enns, Glover): the reduced model `G_r` is stable and
`‖G(iω) - G_r(iω)‖ ≤ 2 (σ_{r+1} + … + σ_n)` for every real frequency `ω`. -/
theorem main : ∀ (n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P Q T : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ) (r : ℕ) (hr : r ≤ n),
    IsHurwitz A →
    A * P + P * Aᵀ + B * Bᵀ = 0 →
    Aᵀ * Q + Q * A + Cᵀ * C = 0 →
    IsUnit T →
    T * P * Tᵀ = diagonal σ →
    (T⁻¹)ᵀ * Q * T⁻¹ = diagonal σ →
    Antitone σ →
    (∀ i, 0 < σ i) →
    (∀ i j : Fin n, (i : ℕ) < r → r ≤ (j : ℕ) → σ j < σ i) →
    IsHurwitz (truncA r hr (T * A * T⁻¹)) ∧
    ∀ ω : ℝ,
      ‖transferFn A B C D ((ω : ℂ) * Complex.I) -
          transferFn (truncA r hr (T * A * T⁻¹)) (truncB r hr (T * B)) (truncC r hr (C * T⁻¹)) D
            ((ω : ℂ) * Complex.I)‖ ≤ errorBound σ r := by
  sorry

end OMA.S_mo_177441
