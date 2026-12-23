import OMAReductions.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R1
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R1_H1_R1

open Finset Filter

/-- A lower estimate from a smoothed explicit formula. The sum of the contributions
from zeros bounds the shortfall of the Chebyshev sum in the residue class one. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ C : ℕ, 8 ≤ C → ∀ᶠ x : ℕ in atTop,
    ∀ (d : ℕ) [NeZero d], d ^ C ≤ x →
      ∃ T : ℝ, 2 ≤ T ∧ T ≤ 2 * (x : ℝ) ^ (2 / (C : ℝ)) ∧
        (C : ℝ) * Real.log ((d : ℝ) * (T + 3)) ≤ 4 * Real.log x ∧
        ∃ S : DirichletCharacter ℂ d → Finset ℂ,
          (∀ χ ρ, ρ ∈ S χ → χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
          (5 / 8 : ℝ) * x ≤
            (d.totient : ℝ) * (∑ p ∈ (Nat.primesLE x).filter (fun p => d ∣ p - 1), Real.log p) +
              A * x * ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) *
                Real.exp (-((1 - ρ.re) * Real.log x))

/-- Exponentially weighted zero density to the left of a specified line.
This is the Laplace sum controlled by log-free density. -/
def H2 : Prop :=
  ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (d : ℕ) [NeZero d] (T R a : ℝ),
    2 ≤ T → 0 < R → 1 ≤ a → D * Real.log ((d : ℝ) * (T + 3)) ≤ R →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ ρ, ρ ∈ S χ → χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T ∧ a ≤ (1 - ρ.re) * R) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) *
        Real.exp (-((1 - ρ.re) * R)) ≤ B * Real.exp (-(a / 2))

/-- Landau–Page exclusion for the moduli and heights of the explicit formula. -/
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ C : ℕ, 8 ≤ C → ∀ᶠ x : ℕ in atTop,
    ∃ E : ℕ, 1 < E ∧ ∀ (d : ℕ) [NeZero d], d ^ C ≤ x → ¬ E ∣ d →
      ∀ (χ : DirichletCharacter ℂ d) (ρ : ℂ), χ.LFunction ρ = 0 →
        1 / 2 ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ 2 * (x : ℝ) ^ (2 / (C : ℝ)) →
        c * C ≤ (1 - ρ.re) * Real.log x

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨A, hA0, hA⟩ := h1
  obtain ⟨B, D, hB0, hD0, hB⟩ := h2
  obtain ⟨c, hc0, hc⟩ := h3
  -- Choose C ≥ max 8 (max (4 * D) (2 * (1 + 8 * A * B) / c)).
  obtain ⟨C, hC1⟩ := exists_nat_ge (max 8 (max (4 * D) (2 * (1 + 8 * A * B) / c)))
  have hC8r : (8 : ℝ) ≤ C := le_trans (le_max_left _ _) hC1
  have hC8 : 8 ≤ C := by exact_mod_cast hC8r
  have hC0 : 0 < C := by omega
  have hCD : 4 * D ≤ (C : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC1)
  have hcC : 2 * (1 + 8 * A * B) ≤ c * C := by
    have hdiv : 2 * (1 + 8 * A * B) / c ≤ (C : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC1)
    have h' := (div_le_iff₀ hc0).mp hdiv
    calc 2 * (1 + 8 * A * B) ≤ (C : ℝ) * c := h'
      _ = c * C := mul_comm _ _
  -- 8 * A * B ≤ exp (c * C / 2), hence A * B * exp (-(c * C / 2)) ≤ 1 / 8.
  have hAB : 8 * A * B ≤ Real.exp (c * C / 2) := by
    have h := Real.add_one_le_exp (c * C / 2)
    have h2 : c * C / 2 + 1 ≤ Real.exp (c * C / 2) := by linarith
    have h3 : (1 : ℝ) + 8 * A * B ≤ c * C / 2 := by linarith [hcC]
    linarith
  have hdec : A * B * Real.exp (-(c * C / 2)) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hA C hC8, hc C hC8, eventually_ge_atTop (2 : ℕ)] with x hx1 hx3 hxge2
  obtain ⟨E, hE1, hE⟩ := hx3
  refine ⟨E, hE1, fun d hd hdC hEd => ?_⟩
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨T, hT2, hTle, hTlog, S, hSzero, hMain⟩ := hx1 d hdC
  have hlogpos : 0 < Real.log x :=
    Real.log_pos (by exact_mod_cast (by linarith : 1 < x))
  -- D * log (d * (T + 3)) ≤ log x, using 4 * D ≤ C and log (d * (T + 3)) ≥ 0.
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_of_lt hd
  have hT3 : (5 : ℝ) ≤ T + 3 := by linarith
  have hdT3 : (1 : ℝ) ≤ (d : ℝ) * (T + 3) :=
    calc (1 : ℝ) ≤ 1 * 5 := by norm_num
      _ ≤ (d : ℝ) * (T + 3) :=
        mul_le_mul hd1 hT3 (by linarith) (by linarith)
  have hDlog : D * Real.log ((d : ℝ) * (T + 3)) ≤ Real.log x := by
    have h := mul_le_mul_of_nonneg_right hCD (Real.log_nonneg hdT3)
    linarith only [h, hTlog]
  have ha : 1 ≤ c * (C : ℝ) := by
    linarith only [hcC, mul_nonneg hA0.le hB0.le]
  have hSgap (χ : DirichletCharacter ℂ d) (ρ : ℂ) (hρ : ρ ∈ S χ) :
      χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T ∧ c * C ≤ (1 - ρ.re) * Real.log x := by
    obtain ⟨hz, hhalf, hlt, ht⟩ := hSzero χ ρ hρ
    exact ⟨hz, hhalf, hlt, ht, hE d hdC hEd χ ρ hz hhalf hlt (ht.trans hTle)⟩
  have hDensity := hB d T (Real.log x) (c * C) hT2 hlogpos ha hDlog S hSgap
  have hErr :=
    mul_le_mul_of_nonneg_left hDensity (mul_nonneg hA0.le (Nat.cast_nonneg x))
  have hSmall := mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  have hPsi : (x : ℝ) / 2 ≤
      (d.totient : ℝ) * (∑ p ∈ (Nat.primesLE x).filter (fun p => d ∣ p - 1), Real.log p) := by
    linarith only [hMain, hErr, hSmall]
  let primes := (Nat.primesLE x).filter (fun p => d ∣ p - 1)
  have hCount : (∑ p ∈ primes, Real.log p) ≤ (primes.card : ℝ) * Real.log x := by
    calc
      (∑ p ∈ primes, Real.log p) ≤ ∑ _p ∈ primes, Real.log x := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
        exact Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hpx)
      _ = (primes.card : ℝ) * Real.log x := by simp [nsmul_eq_mul]
  have hCount' := mul_le_mul_of_nonneg_left hCount (Nat.cast_nonneg d.totient : (0 : ℝ) ≤ d.totient)
  change (x : ℝ) ≤ 2 * Real.log x * ((d.totient * primes.card : ℕ) : ℝ)
  push_cast
  change (x : ℝ) / 2 ≤ (d.totient : ℝ) * (∑ p ∈ primes, Real.log p) at hPsi
  linarith only [hPsi, hCount']

end OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R1_H1_R1
