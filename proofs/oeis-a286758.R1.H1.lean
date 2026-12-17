import OMAReductions.R_oeis_a286758_R1
import Mathlib

/-! Step oeis-a286758.R1.H1: for a Fermat prime p = A + 1 with A = 2^m, sigma(p-1) = 2A - 1 and
sigma((p-1)p/2) = (A-1)(A+2), and 4(A-1)(A+2) + 5 = (2A-1)(2A+3). -/

namespace OMAProofA286758

open OMA.S_oeis_a286758

theorem geom2 (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sig_eq (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]; rfl

theorem sig2 (m : ℕ) : sigma (2 ^ m) + 1 = 2 ^ (m + 1) := by
  unfold sigma
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  exact geom2 (m + 1)

theorem sigp (p : ℕ) (hp : p.Prime) : sigma p = p + 1 := by
  unfold sigma
  exact Nat.Prime.sum_divisors hp

end OMAProofA286758

open OMAProofA286758 OMA.S_oeis_a286758 in
theorem OMA.solution : OMA.R_oeis_a286758_R1.H1 := by
  intro p hp ⟨k, hk⟩ h3
  set m := 2 ^ k with hm
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      rw [this] at hk; omega
    · exact h
  set A := 2 ^ m with hA
  have hA4 : 4 ≤ A := by
    rw [hA]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
  have hp1 : p - 1 = A := by omega
  have hT : (p - 1) * p / 2 = 2 ^ (m - 1) * p := by
    rw [hp1, hA]
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have hs1 : sigma (p - 1) = 2 * A - 1 := by
    rw [hp1]
    have := sig2 m
    rw [pow_succ, ← hA] at this
    omega
  have hcop : Nat.Coprime (2 ^ (m - 1)) p := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_primes Nat.prime_two hp]
    omega
  have hs2 : sigma ((p - 1) * p / 2) = (A - 1) * (A + 2) := by
    rw [hT, sig_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ← sig_eq, ← sig_eq, sigp p hp]
    have h2 := sig2 (m - 1)
    have e : m - 1 + 1 = m := by omega
    rw [e, ← hA] at h2
    have : sigma (2 ^ (m - 1)) = A - 1 := by omega
    rw [this]
    congr 1
    omega
  rw [hs1, hs2]
  intro hdvd
  have h4 : 2 * A - 1 ∣ 4 * ((A - 1) * (A + 2)) := Dvd.dvd.mul_left hdvd 4
  have hid : (2 * A - 1) * (2 * A + 3) = 4 * ((A - 1) * (A + 2)) + 5 := by
    obtain ⟨B, hB⟩ : ∃ B, A = B + 4 := ⟨A - 4, by omega⟩
    rw [hB]
    have e1 : 2 * (B + 4) - 1 = 2 * B + 7 := by omega
    have e2 : B + 4 - 1 = B + 3 := by omega
    rw [e1, e2]
    ring
  have h5 : 2 * A - 1 ∣ 5 := by
    have := (Nat.dvd_add_right h4).mp (hid ▸ Dvd.intro _ rfl)
    exact this
  have := Nat.le_of_dvd (by norm_num) h5
  omega
