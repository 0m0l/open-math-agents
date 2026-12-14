import OMAReductions.R_oeis_a064097_R1_H2_R1
import Mathlib

-- Reduction oeis-a064097.R1.H2.R1.H2.R1 of step oeis-a064097.R1.H2.R1.H2
-- Credit: @EN1AK

/-!
The rough-prime step reduced to a uniform reserve on odd rough numbers.

For an odd prime `p` in the remaining case, the excluded divisor `4` gives
`p - 1 = 2 * m` with `m` odd. The prime recursion then gives
`a p = 2 + a m`. Since `2 > (5 / 2) * log 2`, the unshifted estimate for `a m`
does not suffice: one needs the explicit positive reserve
`2 - (5 / 2) * log 2`. This is precisely the obstruction along safe-prime
chains. The small primes are split off separately.
-/

namespace OMA.R_oeis_a064097_R1_H2_R1_H2_R1

open Real

/-- The required positive reserve on odd numbers having no small prime divisor. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
  ∀ m : ℕ, 1 < m → Odd m →
    (∀ q : ℕ, q.Prime → q ≤ 2000000 → ¬ q ∣ m) →
    (a m : ℝ) + (2 - (5 / 2 : ℝ) * log 2) ≤ (5 / 2 : ℝ) * log (m : ℝ)

/-- The two small primes that do not have the odd residual form used above. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
  ∀ p : ℕ, p.Prime → p ≤ 3 →
    (a p : ℝ) < (5 / 2 : ℝ) * log (p : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a064097_R1_H2_R1.H2 := by
  intro h1 h2 a ha1 hprime hmul p hp hrough
  by_cases hps : p ≤ 3
  · exact h2 a ha1 hprime hmul p hp hps
  have hp3 : 3 < p := by omega
  have hn4 : ¬ 4 ∣ p - 1 := by
    have h := hrough 2 Nat.prime_two (by norm_num)
    norm_num at h ⊢
    exact h
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have heven : Even (p - 1) := by
    rw [Nat.even_iff]
    have h := Nat.odd_iff.mp hpodd
    omega
  obtain ⟨m, hm⟩ := heven
  have hmeq : p - 1 = 2 * m := by omega
  have hmodd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro hme
    obtain ⟨t, ht⟩ := hme
    apply hn4
    refine ⟨t, ?_⟩
    omega
  have hm1 : 1 < m := by
    by_contra! hmle
    have hmcases : m = 0 ∨ m = 1 := by omega
    rcases hmcases with rfl | rfl <;> omega
  have hroughm : ∀ q : ℕ, q.Prime → q ≤ 2000000 → ¬ q ∣ m := by
    intro q hq hql hqdiv
    apply hrough q hq hql
    obtain ⟨t, ht⟩ := hqdiv
    refine ⟨t, ?_⟩
    rw [hmeq, ht]
    ring
  have hr := h1 a ha1 hprime hmul m hm1 hmodd hroughm
  have ha2 : a 2 = 1 := by
    simpa [ha1] using hprime 2 Nat.prime_two
  have hadd : a (p - 1) = 1 + a m := by
    rw [hmeq, hmul 2 m (by omega) hm1, ha2]
  have hap : a p = 2 + a m := by
    rw [hprime p hp, hadd]
    omega
  have hloglt : log (((2 * m : ℕ) : ℝ)) < log (p : ℝ) := by
    apply Real.log_lt_log (by positivity)
    exact_mod_cast (show 2 * m < p by omega)
  have hlogmul : log (((2 * m : ℕ) : ℝ)) = log 2 + log (m : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    norm_num
  rw [hlogmul] at hloglt
  rw [hap]
  push_cast
  linarith

end OMA.R_oeis_a064097_R1_H2_R1_H2_R1
