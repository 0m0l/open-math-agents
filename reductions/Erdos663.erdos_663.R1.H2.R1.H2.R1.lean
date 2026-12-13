import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1

namespace OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1

open Finset

/-- A one-sided consequence of the prime number theorem for Chebyshev's theta
function, with a shift of one in its argument. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
    Real.exp ((m * q : ℕ) : ℝ) ^ 2 < (primorial (q - 1) : ℝ) ^ (2 * m + 1)

/-- A uniform lower bound on positive roots of the consecutive product
modulo a primorial. The exponent on the modulus approaches one after
taking the (2m+2)-th root. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ x : ℕ, primorial x ∣ ∏ i ∈ Icc 1 k, (n + i) →
      primorial x ^ (2 * m + 1) ≤ n ^ (2 * (m + 1))

theorem main : H1 → H2 → OMA.R_Erdos663_erdos_663_R1_H2_R1.H2 := by
  classical
  intro hθ hroot k hk m hm
  obtain ⟨Q, hQ⟩ := hθ m hm
  obtain ⟨N, hN⟩ := hroot k hk m hm
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp ((m * Q : ℕ) : ℝ))
  refine ⟨max N B, ?_⟩
  intro n hn
  obtain ⟨hnN, hnB⟩ := max_le_iff.mp hn
  have hex : ∃ p : ℕ, p.Prime ∧ ∀ i ∈ Icc 1 k, ¬ p ∣ n + i := by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + k + 1)
    refine ⟨p, hprime, ?_⟩
    intro i hi hd
    obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
    have := Nat.le_of_dvd (by omega : 0 < n + i) hd
    omega
  let q := Nat.find hex
  refine ⟨q, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  by_cases hq : Q ≤ q
  · have hd : primorial (q - 1) ∣ ∏ i ∈ Icc 1 k, (n + i) := by
      unfold primorial
      apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
      intro p hp
      obtain ⟨hr, hprime⟩ := mem_filter.mp hp
      have hpq : p < q := by
        have := mem_range.mp hr
        have := hprime.pos
        omega
      by_contra h
      apply Nat.find_min hex hpq
      exact ⟨hprime, fun i hi hi' => h (dvd_trans hi' (dvd_prod_of_mem _ hi))⟩
    have hcast : (primorial (q - 1) : ℝ) ^ (2 * m + 1) ≤
        (n : ℝ) ^ (2 * (m + 1)) := by exact_mod_cast hN n hnN (q - 1) hd
    rw [Nat.mul_comm 2 (m + 1), pow_mul] at hcast
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) ((hQ q hq).trans_le hcast)
  · have hsmall : Real.exp ((m * q : ℕ) : ℝ) < (n : ℝ) := by
      refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) (hB.trans_le ?_)
      · exact_mod_cast Nat.mul_le_mul_left m (by omega : q ≤ Q)
      · exact_mod_cast hnB
    have hnpos : 0 < (n : ℝ) := (Real.exp_pos _).trans hsmall
    have hn1 : 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (show 0 < n by exact_mod_cast hnpos)
    exact hsmall.trans_le (le_self_pow₀ hn1 (by omega))

end OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1
