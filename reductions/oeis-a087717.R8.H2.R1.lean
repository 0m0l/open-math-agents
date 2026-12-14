import OMAReductions.R_oeis_a087717_R8

-- Credit: @ilpoli

/-!
# Least factors in the fifth-step division of A087717

The factors 17, 23, and 29 give descent within nine iterates of the
original seed. The remaining factors 11, 13, and 19 each force further
prime values unless the orbit already descends.
-/

namespace OMA.R_oeis_a087717_R8_H2_R1

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R8

private theorem nonprime_of_dvd {x d : ℕ} (hd : d.Prime) (hdiv : d ∣ x)
    (hgt : d < x) : ¬ x.Prime := by
  intro hx
  exact (ne_of_lt hgt) (prime_dvd_prime_eq hd hx hdiv).symm

private theorem odd_minFac_ge_three {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1) :
    3 ≤ x.minFac := by
  have hprime := Nat.minFac_prime (by omega : x ≠ 1)
  have := hprime.two_le
  have := minFac_ne_two x hodd
  omega

private theorem composite_step_lt {x p d : ℕ} (hx : 2 ≤ x) (hc : ¬ x.Prime)
    (hd : d ≤ x.minFac) (hb : x < p * d) : step x < p := by
  rw [step_comp x hx hc, Nat.div_lt_iff_lt_mul (Nat.minFac_pos x)]
  exact hb.trans_le (Nat.mul_le_mul_left p hd)

private theorem odd_composite_drops {x p : ℕ} (hx : 2 ≤ x) (hc : ¬ x.Prime)
    (hodd : x % 2 = 1) (hb : x < 3 * p) : step x < p :=
  composite_step_lt hx hc (odd_minFac_ge_three hx hodd) (by omega)

private theorem odd_dvd_three_step {x : ℕ} (hodd : x % 2 = 1) (h3 : x % 3 = 0)
    (hgt : 3 < x) : step x = x / 3 := by
  have hd := Nat.dvd_of_mod_eq_zero h3
  have hminle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
  have hmin := odd_minFac_ge_three (by omega) hodd
  rw [step_comp x (by omega) (nonprime_of_dvd Nat.prime_three hd hgt)]
  congr 1
  omega

private theorem lift_descent {p x j : ℕ} (hx : step^[j] p = x)
    (hw : ∃ t : ℕ, step^[t] x < p) : ∃ t : ℕ, step^[t] p < p := by
  obtain ⟨t, ht⟩ := hw
  exact ⟨t + j, by simpa only [Function.iterate_add_apply, hx] using ht⟩

theorem first_quotient {p : ℕ} (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (hp3 : (8 * p - 7).Prime)
    (hp4 : (16 * p - 15).Prime) (hc : ¬ (32 * p - 31).Prime)
    (hgt : 19 < p) : step^[6] p = (32 * p - 31) / (32 * p - 31).minFac := by
  have h3 := three_steps p hp hp1 hp2
  have h4 : step^[4] p = 16 * p - 15 := by
    rw [Function.iterate_succ_apply' step 3 p, h3, step_prime _ hp3]
    omega
  have h5 : step^[5] p = 32 * p - 31 := by
    rw [Function.iterate_succ_apply' step 4 p, h4, step_prime _ hp4]
    omega
  rw [Function.iterate_succ_apply' step 5 p, h5, step_comp _ (by omega) hc]

set_option maxHeartbeats 1000000 in
private theorem large_factor_drops {p q m : ℕ} (hgt : 19 < p) (h3 : p % 3 = 1)
    (h5 : p % 5 = 1) (hm : q * m = 32 * p - 31)
    (hq : q = 17 ∨ q = 23 ∨ q = 29) : ∃ j ≤ 3, step^[j] m < p := by
  have hb : 4 ≤ m ∧ m < 2 * p ∧ (2 * m - 1) % 3 = 0 ∧
      (q = 17 → (2 * m - 1) / 3 % 5 = 0) := by
    rcases hq with rfl | rfl | rfl <;> omega
  by_cases hmp : m.Prime
  · have hs : step m = 2 * m - 1 := step_prime m hmp
    have hss : step^[2] m = (2 * m - 1) / 3 := by
      change step (step m) = _
      rw [hs, odd_dvd_three_step (by omega) hb.2.2.1 (by omega)]
    rcases hq with rfl | rfl | rfl
    · let u := (2 * m - 1) / 3
      have hu5 := hb.2.2.2 rfl
      change u % 5 = 0 at hu5
      have huodd : u % 2 = 1 := by dsimp [u]; omega
      have hub : 5 < u ∧ u < 2 * p := by dsimp [u]; omega
      refine ⟨3, by decide, ?_⟩
      rw [Function.iterate_succ_apply' step 2 m, hss]
      change step u < p
      exact odd_composite_drops (x := u) (by omega)
        (nonprime_of_dvd (by decide : Nat.Prime 5) (Nat.dvd_of_mod_eq_zero hu5) hub.1)
        huodd (by omega)
    · exact ⟨2, by decide, by rw [hss]; omega⟩
    · exact ⟨2, by decide, by rw [hss]; omega⟩
  · have hm2 := hb.1
    have hmod : m % 2 = 1 := by rcases hq with rfl | rfl | rfl <;> omega
    exact ⟨1, by decide, odd_composite_drops (by omega) hmp hmod (by omega)⟩

private theorem small_factor_or_remaining {p : ℕ} (hgt : 19 < p)
    (hp : p.Prime) (h3 : p % 3 = 1) (h5 : p % 5 = 1)
    (hp2 : (4 * p - 3).Prime) (hmf : (32 * p - 31).minFac ≤ 36) :
    (32 * p - 31).minFac = 11 ∨ (32 * p - 31).minFac = 13 ∨
    (32 * p - 31).minFac = 17 ∨ (32 * p - 31).minFac = 19 ∨
    (32 * p - 31).minFac = 23 ∨ (32 * p - 31).minFac = 29 := by
  let q := (32 * p - 31).minFac
  have hqprime : q.Prime := Nat.minFac_prime (by omega : 32 * p - 31 ≠ 1)
  have hqdiv : q ∣ 32 * p - 31 := Nat.minFac_dvd _
  change q ≤ 36 at hmf
  change q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29
  have hq2 := hqprime.two_le
  have hex : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 31 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hqdiv
      have := Nat.mod_eq_zero_of_dvd hqdiv
      omega
    · intro h; rw [h] at hqdiv
      have := Nat.mod_eq_zero_of_dvd hqdiv
      omega
    · intro h; rw [h] at hqdiv
      have := Nat.mod_eq_zero_of_dvd hqdiv
      omega
    · intro h; rw [h] at hqdiv
      have h7 : (4 * p - 3) % 7 = 0 := by
        have := Nat.mod_eq_zero_of_dvd hqdiv
        omega
      have := prime_dvd_prime_eq (by decide : Nat.Prime 7) hp2 (Nat.dvd_of_mod_eq_zero h7)
      omega
    · intro h; rw [h] at hqdiv
      have h31 : p % 31 = 0 := by
        have := Nat.mod_eq_zero_of_dvd hqdiv
        omega
      have he := prime_dvd_prime_eq (by decide : Nat.Prime 31) hp (Nat.dvd_of_mod_eq_zero h31)
      have : ¬ (4 * 31 - 3).Prime := by decide
      rw [he] at hp2
      exact this hp2
  interval_cases q <;> simp_all <;> norm_num at hqprime

theorem level_five_large_factors {p : ℕ} (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (h5 : p % 5 = 1) (hp3 : (8 * p - 7).Prime)
    (hp4 : (16 * p - 15).Prime) (hc : ¬ (32 * p - 31).Prime)
    (hmf : (32 * p - 31).minFac ≤ 36) (hgt : 19 < p)
    (h11 : (32 * p - 31).minFac ≠ 11)
    (h13 : (32 * p - 31).minFac ≠ 13)
    (h19 : (32 * p - 31).minFac ≠ 19) : ∃ j ≤ 9, step^[j] p < p := by
  let q := (32 * p - 31).minFac
  let m := (32 * p - 31) / q
  have h3 := mod_three p hp hp1 hp2 (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  have hq : q = 17 ∨ q = 23 ∨ q = 29 := by
    simpa [q, h11, h13, h19] using small_factor_or_remaining hgt hp h3 h5 hp2 hmf
  have hmul : q * m = 32 * p - 31 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  obtain ⟨j, hj, hj'⟩ := large_factor_drops hgt h3 h5 hmul hq
  have h6 := first_quotient hp hp1 hp2 hp3 hp4 hc hgt
  exact ⟨j + 6, by omega, by simpa only [Function.iterate_add_apply, h6] using hj'⟩

private theorem odd_minFac_ge_five {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1)
    (h3 : x % 3 ≠ 0) : 5 ≤ x.minFac := by
  have hlo := odd_minFac_ge_three hx hodd
  have hprime := Nat.minFac_prime (by omega : x ≠ 1)
  have hne3 : x.minFac ≠ 3 := by
    intro h
    have hd := Nat.minFac_dvd x
    rw [h] at hd
    exact h3 (Nat.mod_eq_zero_of_dvd hd)
  have hne4 : x.minFac ≠ 4 := by
    intro h
    rw [h] at hprime
    norm_num at hprime
  omega

private theorem odd_minFac_ge_seven {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1)
    (h3 : x % 3 ≠ 0) (h5 : x % 5 ≠ 0) : 7 ≤ x.minFac := by
  have hlo := odd_minFac_ge_five hx hodd h3
  have hprime := Nat.minFac_prime (by omega : x ≠ 1)
  have hne5 : x.minFac ≠ 5 := by
    intro h
    have hd := Nat.minFac_dvd x
    rw [h] at hd
    exact h5 (Nat.mod_eq_zero_of_dvd hd)
  have hne6 : x.minFac ≠ 6 := by
    intro h
    rw [h] at hprime
    norm_num at hprime
  omega

private theorem odd_dvd_five_step {x : ℕ} (hodd : x % 2 = 1) (h3 : x % 3 ≠ 0)
    (h5 : x % 5 = 0) (hgt : 5 < x) : step x = x / 5 := by
  have hd := Nat.dvd_of_mod_eq_zero h5
  have hminle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hd
  have hmin := odd_minFac_ge_five (by omega) hodd h3
  rw [step_comp x (by omega) (nonprime_of_dvd (by decide : Nat.Prime 5) hd hgt)]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem eleven_gate {p m : ℕ} (hp : 19 < p) (h3 : p % 3 = 1)
    (hm : 11 * m = 32 * p - 31) :
    (∃ j ≤ 3, step^[j] m < p) ∨ (m.Prime ∧ ((2 * m - 1) / 3).Prime) := by
  have hmb : 4 ≤ m ∧ m < 3 * p ∧ m % 2 = 1 ∧ m % 3 = 2 := by omega
  by_cases hmprime : m.Prime
  · let w := (2 * m - 1) / 3
    have htwo : step^[2] m = w := by
      change step (step m) = _
      rw [step_prime _ hmprime, odd_dvd_three_step (by omega) (by omega) (by omega)]
    by_cases hwprime : w.Prime
    · exact Or.inr ⟨hmprime, hwprime⟩
    · left
      refine ⟨3, by decide, ?_⟩
      rw [Function.iterate_succ_apply' step 2 m, htwo]
      have hwb : 2 ≤ w ∧ w < 3 * p ∧ w % 2 = 1 := by dsimp [w]; omega
      exact odd_composite_drops hwb.1 hwprime hwb.2.2 hwb.2.1
  · exact Or.inl ⟨1, by decide, odd_composite_drops (by omega) hmprime hmb.2.2.1 hmb.2.1⟩

set_option maxHeartbeats 1200000 in
theorem thirteen_gate {p m : ℕ} (hp : 19 < p) (h3 : p % 3 = 1) (h5 : p % 5 = 1)
    (hm : 13 * m = 32 * p - 31) :
    (∃ j ≤ 6, step^[j] m < p) ∨
      (m.Prime ∧ (2 * m - 1).Prime ∧ ((4 * m - 3) / 5).Prime ∧
        ((2 * ((4 * m - 3) / 5) - 1) / 3).Prime) := by
  have hmb : 4 ≤ m ∧ m < 3 * p ∧ m % 2 = 1 ∧ m % 3 = 1 ∧ m % 5 = 2 := by omega
  by_cases hmprime : m.Prime
  · have hstep := step_prime m hmprime
    by_cases htwo : (2 * m - 1).Prime
    · let w := (4 * m - 3) / 5
      have hw : step^[3] m = w := by
        change step (step (step m)) = w
        rw [hstep, step_prime _ htwo,
          show 2 * (2 * m - 1) - 1 = 4 * m - 3 by omega,
          odd_dvd_five_step (by omega) (by omega) (by omega) (by omega)]
      have hwb : 4 ≤ w ∧ w < 3 * p ∧ w % 2 = 1 ∧ w % 3 = 2 := by dsimp [w]; omega
      by_cases hwprime : w.Prime
      · let t := (2 * w - 1) / 3
        have ht : step^[2] w = t := by
          change step (step w) = t
          rw [step_prime _ hwprime, odd_dvd_three_step (by omega) (by omega) (by omega)]
        by_cases htprime : t.Prime
        · exact Or.inr ⟨hmprime, htwo, hwprime, htprime⟩
        · left
          refine ⟨3 + 3, by decide, ?_⟩
          rw [Function.iterate_add_apply, hw, Function.iterate_succ_apply' step 2 w, ht]
          have htb : 2 ≤ t ∧ t < 3 * p ∧ t % 2 = 1 := by dsimp [t, w]; omega
          exact odd_composite_drops htb.1 htprime htb.2.2 htb.2.1
      · left
        refine ⟨4, by decide, ?_⟩
        rw [Function.iterate_succ_apply' step 3 m, hw]
        exact odd_composite_drops (by omega) hwprime hwb.2.2.1 hwb.2.1
    · left
      refine ⟨2, by decide, ?_⟩
      change step (step m) < p
      rw [hstep]
      exact composite_step_lt (by omega) htwo
        (odd_minFac_ge_five (by omega) (by omega) (by omega)) (by omega)
  · exact Or.inl ⟨1, by decide, odd_composite_drops (by omega) hmprime hmb.2.2.1 hmb.2.1⟩

set_option maxHeartbeats 1500000 in
theorem nineteen_gate {p m : ℕ} (hp : 19 < p) (h3 : p % 3 = 1) (h5 : p % 5 = 1)
    (hm : 19 * m = 32 * p - 31) :
    (∃ j ≤ 7, step^[j] m < p) ∨
      (m.Prime ∧ (2 * m - 1).Prime ∧ (4 * m - 3).Prime ∧ ((8 * m - 7) / 5).Prime ∧
        ((2 * ((8 * m - 7) / 5) - 1) / 3).Prime) := by
  have hmb : 4 ≤ m ∧ m < 3 * p ∧ m % 2 = 1 ∧ m % 3 = 1 ∧ m % 5 = 4 := by omega
  by_cases hmprime : m.Prime
  · have hstep := step_prime m hmprime
    by_cases htwo : (2 * m - 1).Prime
    · have hstep2 : step^[2] m = 4 * m - 3 := by
        change step (step m) = _
        rw [hstep, step_prime _ htwo]
        omega
      by_cases hfour : (4 * m - 3).Prime
      · let w := (8 * m - 7) / 5
        have hw : step^[4] m = w := by
          rw [Function.iterate_succ_apply' step 3 m, Function.iterate_succ_apply' step 2 m,
              hstep2, step_prime _ hfour, show 2 * (4 * m - 3) - 1 = 8 * m - 7 by omega,
              odd_dvd_five_step (by omega) (by omega) (by omega) (by omega)]
        have hwb : 4 ≤ w ∧ w < 3 * p ∧ w % 2 = 1 ∧ w % 3 = 2 := by dsimp [w]; omega
        by_cases hwprime : w.Prime
        · let t := (2 * w - 1) / 3
          have ht : step^[2] w = t := by
            change step (step w) = t
            rw [step_prime _ hwprime, odd_dvd_three_step (by omega) (by omega) (by omega)]
          by_cases htprime : t.Prime
          · exact Or.inr ⟨hmprime, htwo, hfour, hwprime, htprime⟩
          · left
            refine ⟨3 + 4, by decide, ?_⟩
            rw [Function.iterate_add_apply, hw, Function.iterate_succ_apply' step 2 w, ht]
            have htb : 2 ≤ t ∧ t < 3 * p ∧ t % 2 = 1 := by dsimp [t, w]; omega
            exact odd_composite_drops htb.1 htprime htb.2.2 htb.2.1
        · left
          refine ⟨5, by decide, ?_⟩
          rw [Function.iterate_succ_apply' step 4 m, hw]
          exact odd_composite_drops (by omega) hwprime hwb.2.2.1 hwb.2.1
      · left
        refine ⟨3, by decide, ?_⟩
        rw [Function.iterate_succ_apply' step 2 m, hstep2]
        exact composite_step_lt (by omega) hfour
          (odd_minFac_ge_seven (by omega) (by omega) (by omega) (by omega)) (by omega)
    · left
      refine ⟨2, by decide, ?_⟩
      change step (step m) < p
      rw [hstep]
      exact composite_step_lt (by omega) htwo
        (odd_minFac_ge_seven (by omega) (by omega) (by omega) (by omega)) (by omega)
  · exact Or.inl ⟨1, by decide, odd_composite_drops (by omega) hmprime hmb.2.2.1 hmb.2.1⟩

/-- Least factor 11, after two required primes. -/
def H1 : Prop :=
  ∀ p : ℕ, 19 < p → p.Prime → p % 5 = 1 → (2 * p - 1).Prime →
    (4 * p - 3).Prime → (8 * p - 7).Prime → (16 * p - 15).Prime →
    (32 * p - 31).minFac = 11 →
    let m := (32 * p - 31) / 11
    m.Prime → ((2 * m - 1) / 3).Prime → ∃ j : ℕ, step^[j] m < p

/-- Least factor 13, after four required primes and two forced divisions. -/
def H2 : Prop :=
  ∀ p : ℕ, 19 < p → p.Prime → p % 5 = 1 → (2 * p - 1).Prime →
    (4 * p - 3).Prime → (8 * p - 7).Prime → (16 * p - 15).Prime →
    (32 * p - 31).minFac = 13 →
    let m := (32 * p - 31) / 13
    let w := (4 * m - 3) / 5
    m.Prime → (2 * m - 1).Prime → w.Prime → ((2 * w - 1) / 3).Prime →
    ∃ j : ℕ, step^[j] m < p

/-- Least factor 19, after five required primes and two forced divisions. -/
def H3 : Prop :=
  ∀ p : ℕ, 19 < p → p.Prime → p % 5 = 1 → (2 * p - 1).Prime →
    (4 * p - 3).Prime → (8 * p - 7).Prime → (16 * p - 15).Prime →
    (32 * p - 31).minFac = 19 →
    let m := (32 * p - 31) / 19
    let w := (8 * m - 7) / 5
    m.Prime → (2 * m - 1).Prime → (4 * m - 3).Prime → w.Prime →
    ((2 * w - 1) / 3).Prime → ∃ j : ℕ, step^[j] m < p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087717_R8.H2 := by
  intro h11 h13 h19 p hp hp1 hp2 hp5 hp3 hp4 hc hmax hgt
  let x := 32 * p - 31
  have hpmod3 := mod_three p hp hp1 hp2 (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  have h6 : step^[6] p = x / x.minFac := first_quotient hp hp1 hp2 hp3 hp4 hc hgt
  have hprod : x.minFac * (x / x.minFac) = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  by_cases hq11 : x.minFac = 11
  · rw [hq11] at h6 hprod
    apply lift_descent h6
    rcases eleven_gate hgt hpmod3 hprod with ⟨j, _, hj⟩ | ⟨hm, hw⟩
    · exact ⟨j, hj⟩
    · exact h11 p hgt hp hp5 hp1 hp2 hp3 hp4 hq11 hm hw
  by_cases hq13 : x.minFac = 13
  · rw [hq13] at h6 hprod
    apply lift_descent h6
    rcases thirteen_gate hgt hpmod3 hp5 hprod with ⟨j, _, hj⟩ | ⟨hm, hm1, hw, ht⟩
    · exact ⟨j, hj⟩
    · exact h13 p hgt hp hp5 hp1 hp2 hp3 hp4 hq13 hm hm1 hw ht
  by_cases hq19 : x.minFac = 19
  · rw [hq19] at h6 hprod
    apply lift_descent h6
    rcases nineteen_gate hgt hpmod3 hp5 hprod with ⟨j, _, hj⟩ | ⟨hm, hm1, hm2, hw, ht⟩
    · exact ⟨j, hj⟩
    · exact h19 p hgt hp hp5 hp1 hp2 hp3 hp4 hq19 hm hm1 hm2 hw ht
  obtain ⟨j, _, hj⟩ :=
    level_five_large_factors hp hp1 hp2 hp5 hp3 hp4 hc hmax hgt hq11 hq13 hq19
  exact ⟨j, hj⟩

end OMA.R_oeis_a087717_R8_H2_R1
