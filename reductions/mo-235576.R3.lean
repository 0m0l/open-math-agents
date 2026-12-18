import OMAStatements.S_mo_235576

/-!
Credit: @bigdegenenergy.

For a prime power, the proper-divisor sum is a geometric sum, and the
quotient is one less than the base prime. The remaining case is an odd
number with at least two distinct prime divisors.
-/

namespace OMA.R_mo_235576_R3

open ArithmeticFunction
open scoped BigOperators

/-- For positive powers of odd primes, only base `3` yields a prime quotient. -/
def H1 : Prop :=
  ∀ p k q : ℕ, p.Prime → Odd p → 0 < k → q.Prime →
    (p ^ k) ^ 2 - 1 = q * (sigma 1 ((p ^ k) ^ 2) - (p ^ k) ^ 2) →
    p = 3 ∧ q = 2

/-- The open remainder: two or more distinct prime factors exclude a prime quotient. -/
def H2 : Prop :=
  ∀ b q : ℕ, Odd b → b.primeFactors.Nontrivial → q.Prime →
    b ^ 2 - 1 ≠ q * (sigma 1 (b ^ 2) - b ^ 2)

theorem primePowerCase : H1 := by
  intro p k q hp hodd hk hq heq
  have hproper : sigma 1 ((p ^ k) ^ 2) - (p ^ k) ^ 2 =
      ∑ i ∈ Finset.range (k * 2), p ^ i := by
    rw [← pow_mul, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Nat.add_sub_cancel]
  have hpos : 0 < ∑ i ∈ Finset.range (k * 2), p ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hbase : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (k * 2), p ^ i) + 1 = p ^ (k * 2) := by
    simpa only [hbase, mul_comm (p - 1)] using geom_sum_mul_add (p - 1) (k * 2)
  rw [hproper, ← pow_mul, ← hgeom, Nat.add_sub_cancel] at heq
  have hqval : p - 1 = q := mul_right_cancel₀ hpos.ne' heq
  have htwo : 2 ∣ q := by
    obtain ⟨a, ha⟩ := hodd
    exact ⟨a, by omega⟩
  have hq2 : q = 2 := (hq.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp htwo
  exact ⟨by omega, hq2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_235576.main := by
  intro h1 h2 b q hb hbgt hbcomp hq heq
  change b ^ 2 - 1 = q * (sigma 1 (b ^ 2) - b ^ 2) at heq
  by_cases hpp : IsPrimePow b
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff b).mp hpp
    have hpodd : Odd p := hb.of_dvd_nat (dvd_pow_self p hk.ne')
    have hp3 := (h1 p k q hp hpodd hk hq heq).1
    have hk1 : 1 < k := by
      by_contra! hle
      have hk_eq : k = 1 := by omega
      exact hbcomp (by simpa [hk_eq] using hp)
    exact ⟨k, hk1, by rw [hp3]⟩
  · have hm := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hbgt).mp hpp
    exact (h2 b q hb hm hq heq).elim

end OMA.R_mo_235576_R3
