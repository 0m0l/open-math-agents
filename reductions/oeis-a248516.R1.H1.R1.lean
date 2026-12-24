import OMAReductions.R_oeis_a248516_R1

-- Reduction oeis-a248516.R1.H1.R1 of oeis-a248516.R1.H1 (even k > 25).
-- Decomposes the even-k tail into:
--   H1: existence of a modular square root r < F_{2k+1} of -1 mod F_{2k+1} (algebraic, provable via Cassini);
--   H2: local Bunyakovsky admissibility (no fixed prime divisor) of Q_{F,r}(m) = ((m * F + r)^2 + 1) / F (provable);
--   H3: the irreducible Bunyakovsky-type prime-value core for discriminant -4 quadratics Q_{F,r}(m).

namespace OMA.R_oeis_a248516_R1_H1_R1

open OMA.S_oeis_a248516
open OMA.R_oeis_a248516_R1

/-- Every odd-indexed Fibonacci number F_{2k+1} (even k > 25) admits a root r < F_{2k+1} of r^2 + 1 = 0 mod F_{2k+1}. -/
def H1 : Prop :=
  ∀ k : ℕ, 25 < k → k % 2 = 0 →
    ∃ r : ℕ, r < Nat.fib (2 * k + 1) ∧ Nat.fib (2 * k + 1) ∣ r ^ 2 + 1

/-- For any F, r with F ∣ r^2 + 1, the quadratic cofactor Q(m) = ((m * F + r)^2 + 1) / F has no fixed prime divisor. -/
def H2 : Prop :=
  ∀ F r : ℕ, F ∣ r ^ 2 + 1 →
    ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ ((m * F + r) ^ 2 + 1) / F

/-- Irreducible analytic core: every admissible discriminant -4 quadratic cofactor attains a prime value at some m >= 1. -/
def H3 : Prop :=
  ∀ F r : ℕ, r < F → F ∣ r ^ 2 + 1 →
    (∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ ((m * F + r) ^ 2 + 1) / F) →
      ∃ m : ℕ, 1 ≤ m ∧ (((m * F + r) ^ 2 + 1) / F).Prime

lemma exists_a_eq_of_prime {F r m : ℕ} (hF : 0 < F) (hr : F ∣ r ^ 2 + 1)
    (hm : 1 ≤ m) (hq : (((m * F + r) ^ 2 + 1) / F).Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = F := by
  have hdvd : F ∣ (m * F + r) ^ 2 + 1 := by
    have heq : (m * F + r) ^ 2 + 1 = F * (m ^ 2 * F + 2 * m * r) + (r ^ 2 + 1) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right _ _) hr
  have hmul : (m * F + r) ^ 2 + 1 = F * (((m * F + r) ^ 2 + 1) / F) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hn_pos : 1 ≤ m * F + r := by nlinarith
  have hFn : F ≤ m * F + r := by
    have h1 : F ≤ m * F := Nat.le_mul_of_pos_left F (by omega)
    omega
  have hFq : F ≤ ((m * F + r) ^ 2 + 1) / F := by
    have hsq : F * F ≤ F * (((m * F + r) ^ 2 + 1) / F) := by
      rw [← hmul]
      nlinarith
    exact Nat.le_of_mul_le_mul_left hsq hF
  exact ⟨m * F + r, hn_pos, a_of hmul (Nat.ne_of_gt hF) hFq hq⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a248516_R1.H1 := by
  intro h1 h2 h3 k hk he
  obtain ⟨r, hr_lt, hr_dvd⟩ := h1 k hk he
  have hadm := h2 (Nat.fib (2 * k + 1)) r hr_dvd
  obtain ⟨m, hm, hprime⟩ := h3 (Nat.fib (2 * k + 1)) r hr_lt hr_dvd hadm
  have hFpos : 0 < Nat.fib (2 * k + 1) := lt_of_le_of_lt (Nat.zero_le r) hr_lt
  exact exists_a_eq_of_prime hFpos hr_dvd hm hprime

end OMA.R_oeis_a248516_R1_H1_R1
