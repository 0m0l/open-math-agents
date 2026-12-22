import OMAReductions.R_mse_1416221_R1_H2_R1_H2_R1

/-!
# A large prime factor on the positive branch of Reix's trace test

Credit: @Deldor14
Source: https://math.stackexchange.com/questions/1416221 (Tony Reix, first equivalence).
We use the formalization by @mgv27 and the ReixLocal prime-power criterion of
@jacklarmer (PR #35535). A failed Fermat test selects a nontrivial local order
dividing the plus exponent. An odd quotient argument at a prime divisor of
that order supplies the extra factor of two.
-/

namespace ReixPlus

private theorem two_ne {r : ℕ} (hr : 2 < r) : (2 : ZMod r) ≠ 0 := by
  intro h
  have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
  exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) hd)

private theorem minus_ne {r : ℕ} (hr : 2 < r) : (-1 : ZMod r) ≠ 1 := by
  intro h
  apply two_ne hr
  rw [show (2 : ZMod r) = 1 + 1 by norm_num]
  exact eq_neg_iff_add_eq_zero.mp h.symm

private theorem plus_power {n r : ℕ} (hd : r ∣ 2^n + 1) :
    (2 : ZMod r)^n = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hd

/-- If 2^n is -1 then the two-part of r-1 strictly exceeds that of n. -/
private theorem lift_two {n r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hd : r ∣ 2^n + 1) (a : ℕ) (ha : 2^a ∣ n) : 2^(a+1) ∣ r-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hf := ZMod.pow_card_sub_one_eq_one (two_ne hr2)
  have step (b : ℕ) (hb : 2^b ∣ n) (hc : 2^b ∣ r-1) : 2^(b+1) ∣ r-1 := by
    obtain ⟨m, hm⟩ := hb
    obtain ⟨k, hk⟩ := hc
    have he : Even k := by
      by_contra ho
      apply minus_ne hr2
      calc
        (-1 : ZMod r) = (-1)^k := (Nat.not_even_iff_odd.mp ho).neg_one_pow.symm
        _ = (2^n)^k := by rw [plus_power hd]
        _ = (2^(r-1))^m := by
          rw [← pow_mul, ← pow_mul, hm, hk, mul_right_comm]
        _ = 1 := by rw [hf, one_pow]
    rw [hk, pow_succ]
    exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp he)
  apply step a ha
  induction a with
  | zero => simp
  | succ a ih =>
    have h := (pow_dvd_pow 2 (Nat.le_succ a)).trans ha
    exact step a h (ih h)

private theorem exponent_dvd {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hd : p ∣ mersenne q) : q ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hx : (2 : ZMod p)^q = 1 := by
    unfold mersenne at hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow q 2 (by decide))] at hd
    simpa [sub_eq_zero] using hd
  rcases hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx) with h | h
  · have he := orderOf_eq_one_iff.mp h
    have h1 : (1 : ZMod p) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using he
    exact (one_ne_zero (add_left_cancel h1)).elim
  · rw [← h]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne hp2))

end ReixPlus

open ReixPlus

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H2_R1.H1 := by
  intro q hq hq2 hf hret
  rw [← ReixLocal.mersenne_fermat_factor hq2] at hf
  have hw : ∃ p e : ℕ, p.Prime ∧ p^(e+1) ∣ mersenne q ∧
      ¬ p^(e+1) ∣ 9^(2^(q-1)-1)-1 := by
    by_contra! h
    apply hf
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    cases k with
    | zero => simp
    | succ k => exact h p k hp hd
  obtain ⟨p, e, hp, hd, hn⟩ := hw
  have hpm := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hd
  have hp3 : 3 < p := by
    have h2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr (mersenne_odd.mpr (by omega)) (even_iff_two_dvd.mpr hpm)
    have h3 : p ≠ 3 := by
      rintro rfl
      have := mersenne_mod_three (hq.odd_of_ne_two (by omega)) (by omega)
      have := Nat.mod_eq_zero_of_dvd hpm
      omega
    have := hp.two_le
    omega
  have hcase := (ReixLocal.seed_return_iff q hq hq2).mp hret p (e+1) hp hd
  have hplus := hcase.resolve_left (fun h => hn ((ReixLocal.nine_order_dvd_iff _ _).mp h))
  have hM : mersenne q = 2 * 2 ^ (q - 1) - 1 := by
    unfold mersenne
    conv_lhs => rw [show q = q - 1 + 1 by omega, pow_succ']
  have ho := ReixLocal.order_dvd_factor_minus_one (L := 2^(q-1)) hp hp3
    (by positivity) (hM ▸ hd) hcase
  obtain ⟨l, hl, hlo⟩ := Nat.exists_prime_and_dvd (n := orderOf (9 : ZMod (p^(e+1)))) (by
    intro hone
    apply hn
    rw [← ReixLocal.nine_order_dvd_iff, hone]
    exact one_dvd _)
  have hlplus := hlo.trans hplus
  have hl2 : 2 < l := by
    have hv : 2 ∣ 2^(q-1) := dvd_pow_self 2 (by omega)
    have := hl.two_le
    by_contra! h
    rw [show l = 2 by omega] at hlplus
    omega
  have hlq : l ≠ q := by
    rintro rfl
    have : Fact l.Prime := ⟨hl⟩
    exact minus_ne hl2 ((plus_power hlplus).symm.trans (ZMod.pow_card_sub_one_eq_one (two_ne hl2)))
  have hprod : 2 * (q*l) ∣ p-1 := by
    have hc := (Nat.coprime_primes hq hl).mpr (Ne.symm hlq)
    have hodd := (hq.odd_of_ne_two (by omega)).mul (hl.odd_of_ne_two (by omega))
    exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (hp.even_sub_one (by omega)))
      (hc.mul_dvd_of_dvd_of_dvd (exponent_dvd hp (by omega) hq hpm) (hlo.trans ho))
  refine ⟨p, l, hp, hpm, hl, hlplus, hlq, hprod, ?_⟩
  intro a ha
  have hv := lift_two hl hl2 hlplus a ha
  refine ⟨hv, ?_⟩
  have hle := Nat.le_of_dvd (by omega : 0 < l-1) hv
  have hpbound := Nat.le_of_dvd (by omega : 0 < p-1) hprod
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q
    (show 2^(a+1)+1 ≤ l by omega))) (by omega)
