import OMAStatements.S_oeis_a331021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a331021.main := by
  intro k hk h
  let g := Nat.gcd (k^2) (2^(k-1)-1)
  change k < g at h
  obtain ⟨p,hv⟩ := Nat.exists_factorization_lt_of_lt hk.ne' h
  have hp : p.Prime := by
    by_contra hn
    simp [Nat.factorization_eq_zero_of_not_prime _ hn] at hv
  have hpk := hp.dvd_of_dvd_pow ((Nat.dvd_of_factorization_pos (by omega : g.factorization p ≠ 0)).trans (Nat.gcd_dvd_left _ _))
  have hsq : p^2 ∣ 2^(k-1)-1 := ((hp.pow_dvd_iff_le_factorization (hk.trans h).ne').2 (by have := hp.factorization_pos_of_dvd hk.ne' hpk; omega)).trans (Nat.gcd_dvd_right _ _)
  have := hp.two_le.trans (Nat.le_of_dvd hk hpk)
  have hE := Nat.ModEq.pow_totient ((((Nat.coprime_self_sub_right Nat.one_le_two_pow).2 (Nat.coprime_one_right _)).of_dvd_left (dvd_pow_self 2 (by omega : k-1 ≠ 0))).of_dvd_right hsq)
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at hE
  have hpow := Nat.dvd_gcd hsq hE.symm.dvd'
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hpow
  exact ⟨p,hp,hpk,hpow.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ((((Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right k)).of_dvd_left hpk).symm.of_dvd_left (Nat.gcd_dvd_left _ _) |>.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)))⟩
