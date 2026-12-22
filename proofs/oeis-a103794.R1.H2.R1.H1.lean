import OMAReductions.R_oeis_a103794_R1_H2_R1
import Mathlib

open OMA.S_oeis_a103794

theorem OMA.solution : OMA.R_oeis_a103794_R1_H2_R1.H1 := by
  intro n b hn hb hsieve
  set p := nthPrime n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n - 1)
  have hp_gt2 : 2 < p := by
    have h0 : Nat.nth Nat.Prime 0 = 2 := by
      have hc : Nat.count Nat.Prime 2 = 0 := by decide
      rw [← hc]; exact Nat.nth_count Nat.prime_two
    dsimp [p, nthPrime]
    rw [← h0]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  set c := b - 1
  have hbc : b = c + 1 := by omega
  have hc_pos : 1 ≤ c := by omega
  have hdiff_ge2 : 2 ≤ b ^ p - (b - 1) ^ p := by
    have h1 : (c + 1) ^ 2 ≤ (c + 1) ^ p :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : c ^ p + 2 ≤ (c + 1) ^ p := by
      have hsub : ∀ m : ℕ, 2 ≤ m → c ^ m + 2 ≤ (c + 1) ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => nlinarith
        | succ m hm' ih =>
            have hc1 : 1 ≤ c := hc_pos
            calc
              c ^ (m + 1) + 2 ≤ c ^ (m + 1) + 2 * c := by omega
              _ ≤ (c ^ m + 2) * c := by ring_nf; omega
              _ ≤ (c + 1) ^ m * (c + 1) := Nat.mul_le_mul ih (by omega)
              _ = (c + 1) ^ (m + 1) := by rw [pow_succ]
      exact hsub p (by omega)
    dsimp [c] at h2 ⊢
    rw [hbc]
    exact le_tsub_of_add_le_left h2
  set D := b ^ p - (b - 1) ^ p
  by_contra hnp
  set q := D.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ D := Nat.minFac_dvd D
  have hqsq : q ^ 2 ≤ D := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact q.Prime := ⟨hq⟩
  have hle_pow : c ^ p ≤ (c + 1) ^ p := Nat.pow_le_pow_left (by omega) p
  have hqd_c : q ∣ (c + 1) ^ p - c ^ p := by
    have heq_D : (c + 1) ^ p - c ^ p = D := by
      dsimp [D, c]
      rw [← hbc]
    rw [heq_D]
    exact hqd
  have hzmod_sub : (((c + 1) ^ p - c ^ p : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff ((c + 1) ^ p - c ^ p) q).mpr hqd_c
  rw [Nat.cast_sub hle_pow, sub_eq_zero] at hzmod_sub
  push_cast at hzmod_sub
  have hc0 : (c : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_add, one_pow, zero_pow hp.ne_zero] at hzmod_sub
    exact one_ne_zero hzmod_sub
  have hc1 : ((c : ZMod q) + 1) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hzmod_sub
    exact hc0 (eq_zero_of_pow_eq_zero hzmod_sub.symm)
  set x : ZMod q := ((c : ZMod q) + 1) * (c : ZMod q)⁻¹
  have hx0 : x ≠ 0 := mul_ne_zero hc1 (inv_ne_zero hc0)
  have hx1 : x ≠ 1 := by
    intro h1
    have hmul := congrArg (· * (c : ZMod q)) h1
    dsimp [x] at hmul
    rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one, one_mul] at hmul
    have hadd0 : (c : ZMod q) + 1 = (c : ZMod q) + 0 := by simpa using hmul
    exact one_ne_zero (add_left_cancel hadd0)
  have hxp : x ^ p = 1 := by
    dsimp [x]
    rw [mul_pow, inv_pow, hzmod_sub, mul_inv_cancel₀ (pow_ne_zero p hc0)]
  have hxq : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  set u : (ZMod q)ˣ := Units.mk0 x hx0
  have hup : u ^ p = 1 := Units.ext (by simpa [u] using hxp)
  have huq : u ^ (q - 1) = 1 := Units.ext (by simpa [u] using hxq)
  have hu_ne1 : u ≠ 1 := fun h => hx1 (congrArg Units.val h)
  have hord_p : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
  have hord_q : orderOf u ∣ (q - 1) := orderOf_dvd_of_pow_eq_one huq
  have hord_eq_p : orderOf u = p :=
    (hp.eq_one_or_self_of_dvd (orderOf u) hord_p).resolve_left (orderOf_eq_one_iff.not.mpr hu_ne1)
  rw [hord_eq_p] at hord_q
  obtain ⟨m, hm⟩ := hord_q
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | hne
    · have := hq.two_le; omega
    · omega
  have hqp_gt : p < q := by
    have : p * 1 ≤ p * m := Nat.mul_le_mul_left p hm_pos
    omega
  have hmod1 : q % p = 1 := by
    have hq_eq : q = p * m + 1 := by omega
    rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  exact hsieve q hq hmod1 hqsq hqd
