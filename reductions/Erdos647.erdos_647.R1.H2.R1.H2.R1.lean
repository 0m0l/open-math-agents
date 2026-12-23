import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1

namespace OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1

open ArithmeticFunction.sigma Finset
open scoped Classical

-- Each extra prime can at most double the divisor count.
def H1 : Prop :=
  ∀ d p : ℕ, p.Prime → σ 0 (d * p) ≤ σ 0 d * 2

-- Pair divisors on opposite sides of the square root.
def H2 : Prop :=
  ∀ m t : ℕ, m ≤ t^2 → σ 0 m ≤ 2*t

-- Sieve the cofactor after removing small prime factors.
-- The threshold z and the factor budget b may vary with the shift.
def H3 : Prop :=
  ∃ n t : ℕ, 24 < n ∧ n ≤ t^2 ∧ 2*t < n ∧
    ∀ k : ℕ, 0 < k → k ≤ 2*t →
      ∃ d r b z : ℕ, n-k = d*r ∧
        (∀ p : ℕ, p.Prime → p ∣ d → p ≤ k+7) ∧
        (∀ p : ℕ, p.Prime → p ∣ r → z ≤ p) ∧
        r < z^(b+1) ∧ σ 0 d * 2^b ≤ k+2

theorem main : H1 → H2 → H3 → OMA.R_Erdos647_erdos_647_R1_H2_R1.H2 := by
  intro step pair block
  have rough (b d r z : ℕ) (hr : 0 < r)
      (sieve : ∀ p : ℕ, p.Prime → p ∣ r → z ≤ p)
      (size : r < z^(b+1)) : σ 0 (d*r) ≤ σ 0 d * 2^b := by
    induction b generalizing d r with
    | zero =>
      simp only [zero_add, pow_one] at size
      have one : r = 1 := by
        by_contra h
        obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
        exact (not_le_of_gt size) ((sieve p hp hd).trans (Nat.le_of_dvd hr hd))
      simp [one]
    | succ b ih =>
      by_cases one : r = 1
      · rw [one, mul_one]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd one
      have lo := sieve p hp hd
      obtain ⟨q, rfl⟩ := hd
      have hq : 0 < q := Nat.pos_of_mul_pos_left hr
      have small : q < z^(b+1) := by
        by_contra! h
        rw [pow_succ, mul_comm (z^(b+1))] at size
        exact (not_le_of_gt size) (Nat.mul_le_mul lo h)
      rw [← mul_assoc]
      refine (ih (d*p) q hq (fun a ha h => sieve a ha
        (dvd_mul_of_dvd_right h p)) small).trans ?_
      rw [pow_succ, mul_comm (2^b), ← mul_assoc]
      exact Nat.mul_le_mul_right _ (step d p hp)
  
  obtain ⟨n, t, large, sq, gap, cert⟩ := block
  refine ⟨n, n, 2*t, {n}, large, by simp, ?_, ?_⟩
  · intro a ha k pos _ early _
    obtain rfl := mem_singleton.mp ha
    obtain ⟨d, r, b, z, eq, _, sieve, size, budget⟩ := cert k pos early
    have hr : 0 < r := by
      by_contra! h
      rw [show r = 0 by omega, mul_zero] at eq
      omega
    rw [eq]
    exact (rough b d r z hr sieve size).trans budget
  · rw [sum_eq_zero, card_singleton]
    · decide
    intro m hm
    have le : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
    have bound := pair m t (le.trans sq)
    omega

end OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1
