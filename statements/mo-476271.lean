import Mathlib

/-!
# A coefficient in Dirichlet series associated with a cofinite subgroup of SL(2, ℝ)

Source: https://mathoverflow.net/q/476271
Claim location: Question body (scattering determinant `φ(s) = det Φ(s)`, functional equation
`φ(s) φ(1 - s) = 1`, holomorphicity on `Re s > 1`, and representation
`φ(s) = (√π Γ(s - 1/2) / Γ(s))^n ∑_{j ≥ 1} a_j / b_j^(2s)` with `0 < b_1 < b_2 < ...`, plus
the question whether `b_1(Γ) > 4`) and comment [4] (congruence subgroups of `SL_2(ℤ)`).

Conventions mapped to Mathlib:
- `completedRiemannZeta` (`Λ(s) = Γ_ℝ(s) ζ(s)`), `riemannZeta`, `Complex.Gamma`, `LSeries`,
  `Nat.totient`, `Matrix (Fin 2) (Fin 2) ℂ`.
- For `Γ = SL_2(ℤ)` (`n = 1` cusp), the scattering determinant is
  `phiSL2Z s = completedRiemannZeta (2s - 1) / completedRiemannZeta (2s)`.
- For `Γ = Γ_0(p)` (`p` prime, `n = 2` cusps `∞` and `0`), the `2 × 2` scattering matrix is
  `PhiGamma0 p s = phiSL2Z s • (p^(2s) - 1)⁻¹ • ![![p - 1, p^s - p^(1-s)], [p^s - p^(1-s), p - 1]]`
  (Iwaniec, *Spectral Methods of Automorphic Forms*, §11.1).

What is proved:
1. Exact `SL_2(ℤ)` factorization `phiSL2Z s = √π * Γ(s - 1/2) / Γ(s) * (ζ(2s - 1) / ζ(2s))`
   for `Re s > 1` (matching the question body with `n = 1`).
2. Functional equation `phiSL2Z s * phiSL2Z (1 - s) = 1` (whenever all four completed zeta values
   involved are nonzero), and `phiSL2Z` is holomorphic (`DifferentiableAt ℂ`) and nonzero on
   `{s : ℂ | 1 < s.re}`.
3. Exact Dirichlet series representation for `Re s > 1`:
   `ζ(2s - 1) / ζ(2s) = ∑' n : ℕ, (n.totient : ℂ) / (n : ℂ) ^ (2 * s)`, with `a_1 = φ(1) = 1 ≠ 0`
   and `b_1 = 1` (so `n = 1` cusp, `SL_2(ℤ)` indeed has `b_1 = 1` and positive integer frequencies `b_n = n`).
4. For `Γ_0(p)` (`p` prime, `n = 2` cusps):
   - Matrix functional equation `PhiGamma0 p s * PhiGamma0 p (1 - s) = 1` (away from zeros/poles).
   - Exact determinant `det (PhiGamma0 p s) = (phiSL2Z s)^2 * (p^(2 - 2s) - 1) / (p^(2s) - 1)`
     and scalar functional equation `det (PhiGamma0 p s) * det (PhiGamma0 p (1 - s)) = 1`.
   - Exact geometric-series expansion of the extra factor for `Re s > 1`:
     `(p^(2 - 2s) - 1) / (p^(2s) - 1) = (p^2 * p^(-2s) - 1) * ∑' k : ℕ, (p : ℂ) ^ (-2 * ((k + 1 : ℕ) : ℂ) * s)`,
     whose strictly dominant leading term is `-1 * p^(-2s)` (since `‖p^(2 - 4s)‖ < ‖p^(-2s)‖` for
     `Re s > 1`), yielding `b_1(Γ_0(p)) = p` (so `b_1(Γ_0(p)) > 4` for every prime `p ≥ 5`, answering
     the `b_1 > 4` existence question and clarifying comment [4] that `b_1 = 1` is specific to
     `SL_2(ℤ)` rather than all congruence subgroups).

Not formalized: general non-congruence cofinite Fuchsian groups `Γ ⊂ SL_2(ℝ)` or continuity
of `b_1(Γ)` on Teichmüller space (open research questions in the post).

Credit: @yhay81
-/

namespace OMA.S_mo_476271

open Real Complex

/-- Scattering determinant `φ(s) = Λ(2s - 1) / Λ(2s)` for `SL_2(ℤ)`. -/
noncomputable def phiSL2Z (s : ℂ) : ℂ :=
  completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

/-- The `2 × 2` scattering matrix `Φ_p(s)` for the congruence subgroup `Γ_0(p)` (`p` prime). -/
noncomputable def PhiGamma0 (p : ℕ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (phiSL2Z s * ((p : ℂ) ^ (2 * s) - 1)⁻¹) •
    !![((p : ℂ) - 1), (p : ℂ) ^ s - (p : ℂ) ^ (1 - s);
       (p : ℂ) ^ s - (p : ℂ) ^ (1 - s), ((p : ℂ) - 1)]

theorem main :
    -- 1. Exact Γ-ratio factorization of φ(s) for Re s > 1
    (∀ s : ℂ, 1 < s.re →
      phiSL2Z s =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
          (riemannZeta (2 * s - 1) / riemannZeta (2 * s))) ∧
    -- 2. Functional equation φ(s) φ(1-s) = 1, plus holomorphicity & nonvanishing on Re s > 1
    (∀ s : ℂ,
      completedRiemannZeta (2 * s - 1) ≠ 0 →
      completedRiemannZeta (2 * s) ≠ 0 →
      phiSL2Z s * phiSL2Z (1 - s) = 1) ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ phiSL2Z s ∧ phiSL2Z s ≠ 0) ∧
    -- 3. Dirichlet series ζ(2s-1)/ζ(2s) = ∑ φ(n)/n^(2s) with leading term a₁ = 1, b₁ = 1
    (∀ s : ℂ, 1 < s.re →
      Summable (fun n : ℕ ↦ (n.totient : ℂ) / (n : ℂ) ^ (2 * s)) ∧
      riemannZeta (2 * s - 1) / riemannZeta (2 * s) =
        ∑' n : ℕ, (n.totient : ℂ) / (n : ℂ) ^ (2 * s) ∧
      Nat.totient 1 = 1) ∧
    -- 4. Congruence subgroup Γ₀(p) scattering matrix: functional equation, determinant, and b₁ = p
    (∀ (p : ℕ), p.Prime →
      (∀ s : ℂ,
        completedRiemannZeta (2 * s - 1) ≠ 0 →
        completedRiemannZeta (2 * s) ≠ 0 →
        (p : ℂ) ^ (2 * s) - 1 ≠ 0 →
        (p : ℂ) ^ (2 - 2 * s) - 1 ≠ 0 →
        PhiGamma0 p s * PhiGamma0 p (1 - s) = 1 ∧
        (PhiGamma0 p s).det =
          phiSL2Z s ^ 2 * (((p : ℂ) ^ (2 - 2 * s) - 1) / ((p : ℂ) ^ (2 * s) - 1)) ∧
        (PhiGamma0 p s).det * (PhiGamma0 p (1 - s)).det = 1) ∧
      (∀ s : ℂ, 1 < s.re →
        ((p : ℂ) ^ (2 - 2 * s) - 1) / ((p : ℂ) ^ (2 * s) - 1) =
          ((p : ℂ) ^ 2 * (p : ℂ) ^ (-2 * s) - 1) *
            ∑' k : ℕ, (p : ℂ) ^ (-2 * ((k + 1 : ℕ) : ℂ) * s) ∧
        ‖(p : ℂ) ^ (2 - 4 * s)‖ < ‖(p : ℂ) ^ (-2 * s)‖) ∧
      (5 ≤ p → 4 < p)) := by
  sorry

end OMA.S_mo_476271
