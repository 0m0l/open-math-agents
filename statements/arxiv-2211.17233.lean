import Mathlib

/-!
# Hodge-Linear Algebra Period Identities for `Sp₄` and `SU(2, 1)`

Source: https://arxiv.org/abs/2211.17233
Gyujin Oh, *Coherent cohomology of Shimura varieties, motivic cohomology, and archimedean
`L`-packets* (`Cohconj_Revised_s.tex`), Section 3.2 (Proposition `Sp4HodgeProp`) and
Section 4.2 (Proposition `SU21HodgeProp`).

What is stated:
1. (Proposition `Sp4HodgeProp`, Hodge-linear algebra core.)
   Let `A, B, C, D, A', B', C', D', M, S : Matrix (Fin 2) (Fin 2) ℂ` satisfy the change of
   basis `Matrix.fromBlocks A B C D = Matrix.fromBlocks 1 M 0 1 * Matrix.fromBlocks A' B' C' D'`
   and the complex-conjugation relations `C' = S * A'`, `D' = -(S * B')`, where
   `S = ![![a, c], ![b, d]]`.
   Define `δ := (Matrix.fromBlocks A B C D).det`, `c⁺ := C.det`, `c⁻ := D.det`, and the
   `Sym²` transition matrix
   `sym2Mat a b c d := ![![a ^ 2, 2 * a * b, b ^ 2], ![a * c, a * d + b * c, b * d], ![c ^ 2, 2 * c * d, d ^ 2]]`
   with `λ := (sym2Mat a b c d).det`.
   Then:
   - `δ = (Matrix.fromBlocks A' B' C' D').det`, `C = C'`, `D = D'`,
   - `δ = 4 * S.det * A'.det * B'.det`,
   - `4 * (c⁺ * c⁻) = δ * S.det`,
   - `λ = (a * d - b * c) ^ 3 = S.det ^ 3`, and
   - `λ * δ ^ 3 = 64 * (c⁺ * c⁻) ^ 3` (hence `δ ≠ 0 → λ = 64 * (c⁺ * c⁻) ^ 3 / δ ^ 3`,
     giving `(vol F¹ H_dR(Ad M))² ~ (c⁺(M) c⁻(M))³ / δ(M)³` up to `ℚ̄ˣ`).
   (Note: in `Cohconj_Revised_s.tex`, the third line of the `Sym²` display prints `c_B(g₁ g₂)`
   as a typo for `c_B(f₂²)`, while the matrix itself has the exact third row `(c², 2cd, d²)`.)
2. (Proposition `SU21HodgeProp`, Hodge-linear algebra core.)
   Let `A, B, C, D, A', B', C', D', M : Matrix (Fin 3) (Fin 3) ℂ`,
   `Y : Matrix (Fin 2) (Fin 2) ℂ`, `μ : ℂ`, and
   `X : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ := Matrix.fromBlocks Y 0 0 (Matrix.of fun _ _ => μ)`,
   reindex-equivalent to a `3 × 3` matrix `X3 : Matrix (Fin 3) (Fin 3) ℂ`.
   If `Matrix.fromBlocks A B C D = Matrix.fromBlocks 1 M 0 1 * Matrix.fromBlocks A' B' C' D'`,
   `C' = X3 * A'`, `D' = -(X3 * B')`, then setting `δ := (Matrix.fromBlocks A B C D).det`,
   `c⁺ := C.det`, `c⁻ := D.det`, and `λ := μ ^ 2 * Y.det`:
   - `X.det = μ * Y.det` and `λ = μ * X.det`,
   - `δ = -8 * X3.det * A'.det * B'.det`, `C = C'`, `D = D'`,
   - `8 * (c⁺ * c⁻) = δ * X3.det`, and
   - if additionally `δ_σ, δ_σb : ℂ` are nonzero with `δ = δ_σ * δ_σb`,
     `δ_σb = μ⁻¹ * δ_σ * Y.det`, `δ_σb = δ_σ⁻¹ * (2 * Real.pi * Complex.I) ^ (-6 : ℤ)`,
     and `μ ≠ 0`, then
     `λ ^ 2 * δ_σb ^ 2 = (2 * Real.pi * Complex.I) ^ 12 * (8 * c⁺ * c⁻) ^ 3`,
     equivalently `λ ^ 2 * δ_σb ^ 2 = (2 : ℂ) ^ 21 * (Real.pi : ℂ) ^ 12 * (c⁺ * c⁻) ^ 3`
     (giving `(vol F¹ H_dR(Ad M))² ~ π⁶ c⁺(BC(M))³ / δ(M_σ̄)` when `c⁻ ~ c⁺` up to `ℚ̄ˣ`).
   (Note: in `Cohconj_Revised_s.tex`, the sign in `D = X B'` omits the minus sign from
   `F_∞ e_i⁻ = -e_i⁻`; with `D' = -(X3 * B')` the exact identity `8 c⁺ c⁻ = δ det X` holds.)

Not stated:
- Automorphic representations, Shimura varieties, `(𝔭, K)`-cohomology, Whittaker periods,
  Lapid-Mao / Furusawa-Morimoto / Wei / Gan-Gross-Prasad conjectures, Deligne's conjecture,
  and the completion of `Theorem MainEvidence` for `Sp₄` and `SU(2, 1)`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2211_17233

open scoped Matrix

def sym2Mat (a b c d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![a ^ 2, 2 * a * b, b ^ 2],
    ![a * c, a * d + b * c, b * d],
    ![c ^ 2, 2 * c * d, d ^ 2]]

def MainClaim : Prop :=
  (∀ (A B C D A' B' C' D' M : Matrix (Fin 2) (Fin 2) ℂ) (a b c d : ℂ),
    let S : Matrix (Fin 2) (Fin 2) ℂ := ![![a, c], ![b, d]]
    let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks A B C D
    let P' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks A' B' C' D'
    P = Matrix.fromBlocks 1 M 0 1 * P' →
    C' = S * A' →
    D' = -(S * B') →
    P.det = P'.det ∧
    C = C' ∧
    D = D' ∧
    P.det = 4 * S.det * A'.det * B'.det ∧
    4 * (C.det * D.det) = P.det * S.det ∧
    (sym2Mat a b c d).det = (a * d - b * c) ^ 3 ∧
    (sym2Mat a b c d).det * P.det ^ 3 = 64 * (C.det * D.det) ^ 3 ∧
    (P.det ≠ 0 → (sym2Mat a b c d).det = 64 * (C.det * D.det) ^ 3 / P.det ^ 3)) ∧
  (∀ (A B C D A' B' C' D' M : Matrix (Fin 3) (Fin 3) ℂ)
      (Y : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ),
    let X : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks Y 0 0 (Matrix.of fun _ _ => μ)
    let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
    let X3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.reindex e e X
    let P : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks A B C D
    let P' : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks A' B' C' D'
    let lam : ℂ := μ ^ 2 * Y.det
    P = Matrix.fromBlocks 1 M 0 1 * P' →
    C' = X3 * A' →
    D' = -(X3 * B') →
    X.det = μ * Y.det ∧
    X3.det = X.det ∧
    lam = μ * X.det ∧
    C = C' ∧
    D = D' ∧
    P.det = -8 * X3.det * A'.det * B'.det ∧
    8 * (C.det * D.det) = P.det * X3.det ∧
    (∀ (δ_σ δ_σb : ℂ),
      δ_σ ≠ 0 → δ_σb ≠ 0 → μ ≠ 0 →
      P.det = δ_σ * δ_σb →
      δ_σb = μ⁻¹ * δ_σ * Y.det →
      δ_σb = δ_σ⁻¹ * (2 * (Real.pi : ℂ) * Complex.I) ^ (-6 : ℤ) →
      lam ^ 2 * δ_σb ^ 2 = (2 * (Real.pi : ℂ) * Complex.I) ^ 12 * (8 * C.det * D.det) ^ 3 ∧
      lam ^ 2 * δ_σb ^ 2 = (2 : ℂ) ^ 21 * (Real.pi : ℂ) ^ 12 * (C.det * D.det) ^ 3))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2211_17233
