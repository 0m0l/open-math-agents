import OMAReductions.R_mo_450483_R1_H2_R1
import Mathlib

-- Step mo-450483.R1.H2.R1.H2: For p in 3,5,7,11,13: a^4+b^4=0 in ZMod p forces a=b=0 (decide +kernel), so p | q gives p^4 | n*q with p not dividing n, hence p^4 | q < 17, impossible; so q = 1.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_mo_450483_R1_H2_R1.H2 := by
  show ∀ n r u v q : ℤ, 0 < n → n ∣ r ^ 4 + 1 → 0 < q → Odd q → q < 17 → u ^ 4 + v ^ 4 = n * q → q = 1
  intro n r u v q hn hnr hq hodd hq17 huv
  have key : ∀ p : ℕ, p.Prime → (∀ a b : ZMod p, a ^ 4 + b ^ 4 = 0 → a = 0 ∧ b = 0) →
      17 ≤ (p : ℤ) ^ 4 → ¬ ((p : ℤ) ∣ q) := by
    intro p hp hZ hbig hpq
    have hfact : Fact (1 < p) := ⟨hp.one_lt⟩
    have h0 : ((u ^ 4 + v ^ 4 : ℤ) : ZMod p) = 0 := by
      rw [huv]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n * q) p).mpr (Dvd.dvd.mul_left hpq n)
    have h1 : (u : ZMod p) ^ 4 + (v : ZMod p) ^ 4 = 0 := by
      have h := h0
      push_cast at h
      exact h
    have huv0 := hZ _ _ h1
    have hu' : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp huv0.1
    have hv' : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp huv0.2
    have h4 : (p : ℤ) ^ 4 ∣ n * q := by
      rw [← huv]
      exact dvd_add (pow_dvd_pow_of_dvd hu' 4) (pow_dvd_pow_of_dvd hv' 4)
    have hpn : ¬ (p : ℤ) ∣ n := by
      intro hpn
      have h2 : ((r ^ 4 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 4 + 1) p).mpr (dvd_trans hpn hnr)
      have h3 : (r : ZMod p) ^ 4 + (1 : ZMod p) ^ 4 = 0 := by
        have h := h2
        push_cast at h
        rw [one_pow]
        exact h
      exact one_ne_zero (hZ _ _ h3).2
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h5 : (p : ℤ) ^ 4 ∣ q := hprime.pow_dvd_of_dvd_mul_left 4 hpn h4
    have h6 := Int.le_of_dvd hq h5
    omega
  have h3 : ¬ ((3 : ℤ) ∣ q) := by
    have h := key 3 (by norm_num) (by decide +kernel) (by norm_num)
    exact_mod_cast h
  have h5 : ¬ ((5 : ℤ) ∣ q) := by
    have h := key 5 (by norm_num) (by decide +kernel) (by norm_num)
    exact_mod_cast h
  have h7 : ¬ ((7 : ℤ) ∣ q) := by
    have h := key 7 (by norm_num) (by decide +kernel) (by norm_num)
    exact_mod_cast h
  have h11 : ¬ ((11 : ℤ) ∣ q) := by
    have h := key 11 (by norm_num) (by decide +kernel) (by norm_num)
    exact_mod_cast h
  have h13 : ¬ ((13 : ℤ) ∣ q) := by
    have h := key 13 (by norm_num) (by decide +kernel) (by norm_num)
    exact_mod_cast h
  obtain ⟨k, hk⟩ := hodd
  have hcases : q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> omega
