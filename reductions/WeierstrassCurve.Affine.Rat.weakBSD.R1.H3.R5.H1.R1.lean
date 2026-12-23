import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5
import Mathlib.Analysis.Real.Sqrt

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H1
-- Credit: @Oceanswave

/-!
# Analytic Euler-Product Majorant Separation for Hasse–Weil L-Series Convergence at `s = 2`

Decomposes `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H1` (`LSeriesSummable` at `s = 2` for
every rational elliptic curve `E`) into two independent layers:

1. `H1`: A pure analytic-number-theory theorem proving `LSeriesSummable (fun n ↦ (f n : ℂ)) 2` for
   any multiplicative integer arithmetic function `f : ℕ → ℤ` satisfying the trivial bound
   `|f(p^k)| ≤ (k + 1) p^k` at all primes and a weak Hasse bound `|f(p^k)| ≤ (M √p)^k` for all
   sufficiently large primes `p ≥ P₀`.
2. `H2`: The arithmetic input for rational elliptic curves: multiplicativity of `E.LFunction`, the
   trivial prime-power coefficient bound at all primes, and a weak Hasse prime-power bound at large
   primes (eliminating `LSeriesSummable` and `ℂ`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H1_R1

/-- Analytic Euler-product convergence criterion at `s = 2`: any multiplicative integer sequence
satisfying the trivial prime-power bound at all primes and a weak Hasse bound `|f(p^k)| ≤ (M √p)^k`
for sufficiently large primes yields an absolutely convergent Dirichlet series at `s = 2`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℤ),
    f 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, |(f (p ^ k) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k) →
    (∃ (P₀ : ℕ) (M : ℝ), 1 ≤ M ∧ ∀ p : ℕ, p.Prime → P₀ ≤ p → ∀ k : ℕ,
      |(f (p ^ k) : ℝ)| ≤ (M * Real.sqrt (p : ℝ)) ^ k) →
    LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) 2

/-- Arithmetic prime-power estimates for the Hasse–Weil L-function of a rational elliptic curve:
multiplicativity, the trivial bound at all primes, and a weak Hasse bound at large primes. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.LFunction 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → E.LFunction (m * n) = E.LFunction m * E.LFunction n) ∧
    (∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |(E.LFunction (p ^ k) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k) ∧
    ∃ (P₀ : ℕ) (M : ℝ), 1 ≤ M ∧ ∀ p : ℕ, p.Prime → P₀ ≤ p → ∀ k : ℕ,
      |(E.LFunction (p ^ k) : ℝ)| ≤ (M * Real.sqrt (p : ℝ)) ^ k

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.H1 := by
  intro hEuler hHasse E _
  obtain ⟨h1, hmul, htriv, hbound⟩ := hHasse E
  exact hEuler E.LFunction h1 hmul htriv hbound

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H1_R1
