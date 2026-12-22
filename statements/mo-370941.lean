import Mathlib

/-!
# Discrepancy for roots of quadratic congruences

Source: https://mathoverflow.net/questions/370941
Credit: @romechenko

A frequency bound of order h^A N^(2/3) log(N)^2 yields a power saving
in the interval count. The exponent loss is given explicitly in terms
of A. For the square-root congruence, Hooley's frequency factor gives
an unconditional discrepancy bound with exponent 3/4.
-/

open scoped BigOperators

namespace OMA.S_mo_370941

def roots (f : Polynomial ℤ) (d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 d).filter fun v => (d : ℤ) ∣ f.eval (v : ℤ)

def rootCount (f : Polynomial ℤ) (N : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 N, (roots f d).card

noncomputable def intervalCount (f : Polynomial ℤ) (N : ℕ) (a b : ℝ) : ℕ := by
  classical
  exact ∑ d ∈ Finset.Icc 1 N, ((roots f d).filter fun v =>
    a ≤ (v : ℝ) / (d : ℝ) ∧ (v : ℝ) / (d : ℝ) ≤ b).card

noncomputable def discrepancy (f : Polynomial ℤ) (N : ℕ) (a b : ℝ) : ℝ :=
  |(intervalCount f N a b : ℝ) - (b - a) * (rootCount f N : ℝ)|

noncomputable def exponentialSum (f : Polynomial ℤ) (N h : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ v ∈ roots f d,
    Complex.exp ((2 * Real.pi * (h : ℝ) * (v : ℝ) / (d : ℝ) : ℝ) * Complex.I)

noncomputable def divisorWeight (h : ℕ) : ℝ :=
  ∑ d ∈ h.divisors, (Real.sqrt (d : ℝ))⁻¹

theorem main :
    (∀ A C : ℝ, 0 ≤ A → 0 < C →
      ∃ K : ℝ, 0 < K ∧
        ∀ f : Polynomial ℤ, Irreducible f → f.natDegree = 2 →
          (∀ N : ℕ, 2 ≤ N → (rootCount f N : ℝ) ≤ C * (N : ℝ)) →
          (∀ N h : ℕ, 2 ≤ N → 0 < h →
            ‖exponentialSum f N h‖ ≤
              C * (h : ℝ) ^ A * (N : ℝ) ^ (2 / 3 : ℝ) * Real.log N ^ 2) →
          ∀ (N : ℕ) (a b : ℝ), 2 ≤ N → 0 ≤ a → a ≤ b → b ≤ 1 →
            discrepancy f N a b ≤
              K * (N : ℝ) ^ (1 - 1 / (3 * (A + 1))) * Real.log N ^ 3) ∧
    (∀ Δ : ℤ, (∀ z : ℤ, z ^ 2 ≠ Δ) →
      let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C Δ
      ∃ C : ℝ, 0 < C ∧
        (∀ N h : ℕ, 2 ≤ N → 0 < h →
          ‖exponentialSum f N h‖ ≤ C * (divisorWeight h) ^ 2 *
            ((h : ℝ) ^ (4 / 5 : ℝ) + (N : ℝ) ^ (3 / 4 : ℝ)) * Real.log N ^ 2) ∧
        (∀ (N : ℕ) (a b : ℝ), 2 ≤ N → 0 ≤ a → a ≤ b → b ≤ 1 →
          discrepancy f N a b ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ 3)) := by
  sorry

end OMA.S_mo_370941
