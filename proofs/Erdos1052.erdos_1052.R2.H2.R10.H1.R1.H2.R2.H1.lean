import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H2.R2.H1: in (2^a + 1) * 2^21 * prod (q + 1) = 2^(a+1) * 1565001 * prod q
-- over a set P of odd primes, v2(a) = 2 forces 17 in P, and v2(a) = 3 forces 257, 43 and 11 in P.

/-!
A prime `r ≠ 2` not dividing `1565001 = 3 ^ 4 * 139 ^ 2` that divides the left side divides `∏ q`, so it is a
member of `P`. If `a = 2 ^ k * m` with `m` odd then the Fermat number `2 ^ 2 ^ k + 1` divides `2 ^ a + 1`. For
`k = 2` this gives `17 ∈ P`. For `k = 3` it gives `257 ∈ P`; then `43 ∣ 257 + 1` gives `43 ∈ P` and
`11 ∣ 43 + 1` gives `11 ∈ P`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2.H1 := by
  intro a P ha hP heq
  have mem : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ 1565001 →
      r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) → r ∈ P := by
    intro r hr h2 hc hd
    rw [heq] at hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) h2
      · exact absurd h hc
    · obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
      have e := (Nat.prime_dvd_prime_iff_eq hr (hP q hq).1).mp hrq
      rw [e]
      exact hq
  have fdiv : ∀ k : ℕ, a.factorization 2 = k → 2 ^ 2 ^ k + 1 ∣ 2 ^ a + 1 := by
    intro k hk
    have hprod := Nat.ordProj_mul_ordCompl_eq_self a 2
    have hodd : Odd (ordCompl[2] a) :=
      Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two ha.ne'))
    have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 hodd
    rw [hk] at hprod hd
    rw [one_pow, ← pow_mul, hprod] at hd
    exact hd
  have via : ∀ s ∈ P, ∀ r : ℕ, r ∣ s + 1 → r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) :=
    fun s hs r hr => Dvd.dvd.mul_left (hr.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hs)) _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h17 : 17 ∣ 2 ^ a + 1 := by
      have hd := fdiv 2 h
      norm_num at hd
      exact hd
    exact mem 17 (by norm_num) (by norm_num) (by norm_num)
      (Dvd.dvd.mul_right (Dvd.dvd.mul_right h17 _) _)
  · have h257 : 257 ∣ 2 ^ a + 1 := by
      have hd := fdiv 3 h
      norm_num at hd
      exact hd
    have m257 : 257 ∈ P := mem 257 (by norm_num) (by norm_num) (by norm_num)
      (Dvd.dvd.mul_right (Dvd.dvd.mul_right h257 _) _)
    have m43 : 43 ∈ P := mem 43 (by norm_num) (by norm_num) (by norm_num)
      (via 257 m257 43 (by norm_num))
    have m11 : 11 ∈ P := mem 11 (by norm_num) (by norm_num) (by norm_num)
      (via 43 m43 11 (by norm_num))
    exact ⟨m257, m43, m11⟩
