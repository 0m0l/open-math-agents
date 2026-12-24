import OMAReductions.R_mse_3534503_R3
import Mathlib

/-!
# Reduction mse-3534503.R3.H2.R1

Eliminates all small closed supports `S` (`|S| ≤ 2` unconditionally for every odd prime `r`,
and `|S| = 3` for `r = 3` and `r = 5`), proves the structural divisibility constraints
(`p ∤ Φ_r(p)`, `r ∤ Φ_r(r)`, `2 * r + 1 ≤ p` for `p ∈ S \ {r}`, and `p * P ∣ Φ_r(r)`
whenever `S = {r, p, P}`), and splits the remaining open core into:
- `H1`: 3-element closed supports with `7 ≤ r` and `p * P ∣ ∑ i ∈ Finset.range r, r ^ i`.
- `H2`: closed supports of cardinality at least 4.
-/

namespace OMA.R_mse_3534503_R3_H2_R1

open Finset

private lemma sum_range_pow_mod_self (p r : ℕ) (hp : 1 < p) (hr : 0 < r) :
    (∑ i ∈ Finset.range r, p ^ i) % p = 1 := by
  cases r with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ', pow_zero]
    have hdvd : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) := by
      refine Finset.dvd_sum fun i _ => ?_
      exact dvd_pow_self p (Nat.succ_ne_zero i)
    rcases hdvd with ⟨t, ht⟩
    rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private lemma not_dvd_sum_range_pow_self (p r : ℕ) (hp : p.Prime) (hr : 0 < r) :
    ¬ p ∣ ∑ i ∈ Finset.range r, p ^ i := by
  intro hdvd
  have hmod := sum_range_pow_mod_self p r hp.one_lt hr
  have h0 : (∑ i ∈ Finset.range r, p ^ i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

private lemma one_lt_sum_range_pow (p r : ℕ) (hp : 1 < p) (hr : 2 ≤ r) :
    1 < ∑ i ∈ Finset.range r, p ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [Finset.sum_range_succ', pow_zero, Finset.sum_range_succ', pow_one]
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, p ^ (i + 2) := Nat.zero_le _
  omega

private lemma lt_sum_range_pow_div_r (p r : ℕ) (hp : 2 * r + 1 ≤ p) (hr : 2 < r) :
    r < ∑ i ∈ Finset.range r, p ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  rw [Finset.sum_range_succ', pow_zero, Finset.sum_range_succ', pow_one]
  have h0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), p ^ (i + 2) := Nat.zero_le _
  omega

private lemma padicValNat_sum_range_pow_eq_one {r p : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hp : p.Prime) (hd : r ∣ p - 1) :
    padicValNat r (∑ i ∈ Finset.range r, p ^ i) = 1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hnd : ¬ r ∣ p := fun h => by
    have := Nat.dvd_sub h hd
    rw [show p - (p - 1) = 1 by have := hp.two_le; omega] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have hgeom : p ^ r - 1 = (∑ i ∈ Finset.range r, p ^ i) * (p - 1) := by
    have h := geom_sum_mul (p : ℤ) r
    have hp1' : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    zify [hp1', hp.one_le]
    push_cast
    exact h.symm
  have hlte := padicValNat.pow_sub_pow (p := r) (hr.odd_of_ne_two (by omega))
    (x := p) (y := 1) (by have := hp.two_le; omega) hd hnd (n := r) hr.ne_zero
  have hS0 : ∑ i ∈ Finset.range r, p ^ i ≠ 0 := by
    have := one_lt_sum_range_pow p r hp.one_lt (by omega); omega
  rw [one_pow, hgeom, padicValNat.mul hS0 (by have := hp.two_le; omega), padicValNat_self] at hlte
  omega

private lemma exists_other_prime_factor_of_sum_r (r : ℕ) (hr : r.Prime) (hr2 : 2 < r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ ∑ i ∈ Finset.range r, r ^ i ∧ q ≠ r := by
  set M := ∑ i ∈ Finset.range r, r ^ i
  have hM1 : 1 < M := one_lt_sum_range_pow r r hr.one_lt (by omega)
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  refine ⟨q, hqp, hqd, ?_⟩
  intro hqr
  subst q
  exact not_dvd_sum_range_pow_self r r hr hr.pos hqd

private lemma dvd_sum_r_of_three_set {r p P : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hp : p.Prime) (hP : P.Prime) (hrp : r < p) (hpP : p < P)
    (hclosed_p : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q ∈ ({r, p, P} : Finset ℕ))
    (hclosed_P : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, P ^ i → q ∈ ({r, p, P} : Finset ℕ)) :
    p ∣ ∑ i ∈ Finset.range r, r ^ i ∧ P ∣ ∑ i ∈ Finset.range r, r ^ i := by
  have hstep : ∀ x y : ℕ, x.Prime → y.Prime → r < x → r < y → x ≠ y →
      (∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, x ^ i → q = r ∨ q = x ∨ q = y) →
      (∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, y ^ i → q = r ∨ q = x ∨ q = y) →
      x ∣ ∑ i ∈ Finset.range r, r ^ i := by
    intro x y hx hy hrx hry hxy hcx hcy
    have hx_not : ¬ x ∣ ∑ i ∈ Finset.range r, x ^ i := not_dvd_sum_range_pow_self x r hx hr.pos
    have hy_not : ¬ y ∣ ∑ i ∈ Finset.range r, y ^ i := not_dvd_sum_range_pow_self y r hy hr.pos
    have hpow_y : ∃ a b : ℕ, ∑ i ∈ Finset.range r, y ^ i = r ^ a * x ^ b ∧ 0 < b := by
      set My := ∑ i ∈ Finset.range r, y ^ i
      have hMy0 : My ≠ 0 := (Nat.pos_of_ne_zero (by
        have := one_lt_sum_range_pow y r hy.one_lt (by omega); omega)).ne'
      have hsub : My.primeFactors ⊆ {r, x} := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        rcases hcy q hq.1 hq.2.1 with rfl | rfl | rfl
        · simp
        · simp
        · exact False.elim (hy_not hq.2.1)
      have hMy_eq : My = r ^ My.factorization r * x ^ My.factorization x := by
        have hprod := Nat.factorization_prod_pow_eq_self hMy0
        conv_lhs => rw [← hprod]
        rw [Finsupp.prod]
        have hsupp : My.factorization.support ⊆ {r, x} := by
          rwa [Nat.support_factorization]
        rw [Finset.prod_subset hsupp]
        · rw [Finset.prod_pair (by omega : r ≠ x)]
        · intro q _ hq
          rw [Finsupp.notMem_support_iff.mp hq, pow_zero]
      have hb_pos : 0 < My.factorization x := by
        by_contra hb0
        have hbz : My.factorization x = 0 := by omega
        rw [hbz, pow_zero, mul_one] at hMy_eq
        have hMy1 : 1 < My := one_lt_sum_range_pow y r hy.one_lt (by omega)
        have ha_pos : 0 < My.factorization r := by
          by_contra ha0
          have haz : My.factorization r = 0 := by omega
          rw [haz, pow_zero] at hMy_eq
          omega
        have hr_dvd : r ∣ My := by
          rw [hMy_eq]; exact dvd_pow_self r (by omega)
        have hMy_ge : y ^ 2 < My := by
          have hsub : ({0, 2} : Finset ℕ) ⊆ range r := by
            intro i hi
            simp only [mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl <;> exact mem_range.mpr (by omega)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => y ^ i) hsub
            (fun i _ _ => Nat.zero_le (y ^ i))
          have : 1 + y ^ 2 ≤ My := by simpa using hle
          omega
        have hd_y : r ∣ y - 1 := by
          have : Fact r.Prime := ⟨hr⟩
          have h0 : (∑ i ∈ Finset.range r, (y : ZMod r) ^ i) = 0 := by
            have hcast := (ZMod.natCast_eq_zero_iff My r).mpr hr_dvd
            change (((∑ i ∈ range r, y ^ i) : ℕ) : ZMod r) = 0 at hcast
            push_cast at hcast
            exact hcast
          have hpow : (y : ZMod r) ^ r = 1 := by
            have hg := geom_sum_mul (y : ZMod r) r
            rw [h0, zero_mul] at hg
            exact sub_eq_zero.mp hg.symm
          have hferm : (y : ZMod r) ^ r = (y : ZMod r) := ZMod.pow_card (y : ZMod r)
          have hy1 : (y : ZMod r) = 1 := hferm.symm.trans hpow
          have hcast : ((y - 1 : ℕ) : ZMod r) = 0 := by
            rw [Nat.cast_sub hy.one_le, Nat.cast_one, hy1, sub_self]
          exact (ZMod.natCast_eq_zero_iff (y - 1) r).mp hcast
        have hMy_val : padicValNat r My = 1 := padicValNat_sum_range_pow_eq_one hr hr2 hy hd_y
        have ha1 : My.factorization r = 1 := by
          rw [Nat.factorization_def My hr]
          exact hMy_val
        rw [ha1, pow_one] at hMy_eq
        have : r < y ^ 2 := by nlinarith
        omega
      exact ⟨My.factorization r, My.factorization x, hMy_eq, hb_pos⟩
    rcases hpow_y with ⟨_, b, hMy_eq, hb_pos⟩
    have hx_dvd_My : x ∣ ∑ i ∈ Finset.range r, y ^ i := by
      rw [hMy_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self x (by omega)) _
    have hyr_mod_x : (y : ZMod x) ^ r = 1 := by
      have h0 : (∑ i ∈ Finset.range r, (y : ZMod x) ^ i) = 0 := by
        have := (ZMod.natCast_eq_zero_iff _ x).mpr hx_dvd_My
        push_cast at this
        exact this
      have hg := geom_sum_mul (y : ZMod x) r
      rw [h0, zero_mul] at hg
      exact sub_eq_zero.mp hg.symm
    set Mx := ∑ i ∈ Finset.range r, x ^ i
    have hMx0 : Mx ≠ 0 := (Nat.pos_of_ne_zero (by
      have := one_lt_sum_range_pow x r hx.one_lt (by omega); omega)).ne'
    have hsub_x : Mx.primeFactors ⊆ {r, y} := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hcx q hq.1 hq.2.1 with rfl | rfl | rfl
      · simp
      · exact False.elim (hx_not hq.2.1)
      · simp
    have hMx_eq : Mx = r ^ Mx.factorization r * y ^ Mx.factorization y := by
      have hprod := Nat.factorization_prod_pow_eq_self hMx0
      conv_lhs => rw [← hprod]
      rw [Finsupp.prod]
      have hsupp : Mx.factorization.support ⊆ {r, y} := by
        rwa [Nat.support_factorization]
      rw [Finset.prod_subset hsupp]
      · rw [Finset.prod_pair (by omega : r ≠ y)]
      · intro q _ hq
        rw [Finsupp.notMem_support_iff.mp hq, pow_zero]
    have hMx_mod_x : (Mx : ZMod x) = 1 := by
      have h1 := sum_range_pow_mod_self x r hx.one_lt hr.pos
      change Mx % x = 1 at h1
      have hdiv : x ∣ Mx - 1 := ⟨Mx / x, by have := Nat.div_add_mod Mx x; omega⟩
      have hcast : ((Mx - 1 : ℕ) : ZMod x) = 0 := (ZMod.natCast_eq_zero_iff _ x).mpr hdiv
      have hge1 : 1 ≤ Mx := by have := one_lt_sum_range_pow x r hx.one_lt (by omega); omega
      rw [Nat.cast_sub hge1, Nat.cast_one] at hcast
      exact sub_eq_zero.mp hcast
    have hMx_r_pow : ((r : ZMod x) ^ Mx.factorization r) ^ r = 1 := by
      have h1 : (Mx : ZMod x) ^ r = 1 := by rw [hMx_mod_x, one_pow]
      rw [hMx_eq] at h1
      push_cast at h1
      have hy_pow : ((y : ZMod x) ^ Mx.factorization y) ^ r = 1 := by
        rw [← pow_mul, mul_comm (Mx.factorization y) r, pow_mul, hyr_mod_x, one_pow]
      rw [mul_pow, hy_pow, mul_one] at h1
      exact h1
    have hc_pos : Mx.factorization r = 1 := by
      have hd_x : r ∣ x - 1 := by
        haveI : Fact x.Prime := ⟨hx⟩
        have hy1 : (y : ZMod x) ≠ 1 := by
          intro h1
          have h0 : (∑ i ∈ Finset.range r, (y : ZMod x) ^ i) = 0 := by
            have := (ZMod.natCast_eq_zero_iff _ x).mpr hx_dvd_My
            push_cast at this; exact this
          rw [h1] at h0
          simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
          have : x ∣ r := (ZMod.natCast_eq_zero_iff r x).mp h0
          have := Nat.le_of_dvd hr.pos this
          omega
        have hord : orderOf (y : ZMod x) = r := by
          rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hyr_mod_x) with h1 | h2
          · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
          · exact h2
        have hy0 : (y : ZMod x) ≠ 0 := by
          intro h0; rw [h0, zero_pow hr.ne_zero] at hyr_mod_x; exact zero_ne_one hyr_mod_x
        have hdvd := ZMod.orderOf_dvd_card_sub_one hy0
        rwa [hord] at hdvd
      rw [Nat.factorization_def Mx hr]
      exact padicValNat_sum_range_pow_eq_one hr hr2 hx hd_x
    rw [hc_pos, pow_one] at hMx_r_pow
    have hx_dvd_rr : x ∣ r ^ r - 1 := by
      have hge1 : 1 ≤ r ^ r := Nat.one_le_pow r r hr.pos
      have hcast : ((r ^ r - 1 : ℕ) : ZMod x) = 0 := by
        rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, hMx_r_pow, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ x).mp hcast
    have hgeom : (r - 1) * ∑ i ∈ Finset.range r, r ^ i = r ^ r - 1 := by
      have hge1 : 1 ≤ r := hr.one_le
      have hge2 : 1 ≤ r ^ r := Nat.one_le_pow r r hr.pos
      zify [hge1, hge2]
      push_cast
      exact mul_geom_sum (r : ℤ) r
    rw [← hgeom] at hx_dvd_rr
    have hcop : Nat.Coprime x (r - 1) := by
      exact hx.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact hcop.dvd_of_dvd_mul_left hx_dvd_rr
  have hcp' : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q = r ∨ q = p ∨ q = P := by
    intro q hq hd
    have hm := hclosed_p q hq hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm
  have hcP' : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, P ^ i → q = r ∨ q = p ∨ q = P := by
    intro q hq hd
    have hm := hclosed_P q hq hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm
  refine ⟨hstep p P hp hP hrp (by omega) (by omega) hcp' hcP',
    hstep P p hP hp (by omega) hrp (by omega) ?_ ?_⟩
  · intro q hq hd; rcases hcP' q hq hd with h | h | h <;> tauto
  · intro q hq hd; rcases hcp' q hq hd with h | h | h <;> tauto

/-- No 3-element closed support exists for any odd prime `r ≥ 7`, with `p * P ∣ Φ_r(r)`. -/
def H1 : Prop :=
  ∀ r p P : ℕ, r.Prime → 7 ≤ r → p.Prime → P.Prime → r < p → p < P →
    r ∣ p - 1 → r ∣ P - 1 → p * P ∣ ∑ i ∈ Finset.range r, r ^ i →
    (∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q = r ∨ q = p ∨ q = P) →
    (∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, P ^ i → q = r ∨ q = p ∨ q = P) →
    False

/-- No closed support of cardinality at least 4 exists for any odd prime `r`. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 2 < r →
    ∀ S : Finset ℕ, 4 ≤ S.card → r ∈ S →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p = r ∨ r ∣ p - 1)) →
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q ∈ S) →
      False

theorem main : H1 → H2 → OMA.R_mse_3534503_R3.H2 := by
  intro h1 h2 r hr hr2 hcore
  rcases hcore with ⟨S, hrS, hS_props, hS_closed⟩
  by_cases hcard4 : 4 ≤ S.card
  · exact h2 r hr hr2 S hcard4 hrS hS_props hS_closed
  · have hcard_ge2 : 2 ≤ S.card := by
      obtain ⟨q, hqp, hqd, hqr⟩ := exists_other_prime_factor_of_sum_r r hr hr2
      have hqS : q ∈ S := hS_closed r hrS q hqp hqd
      exact Finset.one_lt_card.mpr ⟨r, hrS, q, hqS, hqr.symm⟩
    have hcard_ne2 : S.card ≠ 2 := by
      intro h2c
      obtain ⟨p, q, hpq, hSpq⟩ := Finset.card_eq_two.mp h2c
      have hS_pair : ∃ P : ℕ, P ≠ r ∧ S = {r, P} := by
        rw [hSpq] at hrS
        rcases Finset.mem_insert.mp hrS with rfl | hmem
        · exact ⟨q, hpq.symm, hSpq⟩
        · have hqr : r = q := Finset.mem_singleton.mp hmem
          subst hqr
          exact ⟨p, hpq, by rw [hSpq, Finset.pair_comm]⟩
      rcases hS_pair with ⟨P, hPr, rfl⟩
      have hP_prop := hS_props P (by simp)
      have hP_prime : P.Prime := hP_prop.1
      have hr_dvd_P : r ∣ P - 1 := by
        rcases hP_prop.2.2 with h | h
        · exact False.elim (hPr h)
        · exact h
      have hP_ge : 2 * r + 1 ≤ P := by
        rcases hr_dvd_P with ⟨t, ht⟩
        have ht0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; have := hP_prime.two_le; omega
        have ht_even : Even t := by
          have hP_odd : Odd P := hP_prime.odd_of_ne_two (by omega)
          have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
          rcases hP_odd with ⟨u, hu⟩
          rcases hr_odd with ⟨v, hv⟩
          have hprod : r * t = 2 * u := by omega
          rw [hv] at hprod
          by_contra hnot
          have ht_odd : Odd t := Nat.not_even_iff_odd.mp hnot
          rcases ht_odd with ⟨w, hw⟩
          have hEq : (2 * v + 1) * (2 * w + 1) = 2 * (2 * v * w + v + w) + 1 := by ring
          rw [hw, hEq] at hprod
          omega
        rcases ht_even with ⟨u, hu⟩
        have hrt := Nat.mul_le_mul_left r (show 2 ≤ t by omega)
        omega
      set MP := ∑ i ∈ Finset.range r, P ^ i
      have hMP_not_P : ¬ P ∣ MP := not_dvd_sum_range_pow_self P r hP_prime hr.pos
      have hMP_gt : r < MP := lt_sum_range_pow_div_r P r hP_ge hr2
      have hMP_only_r : ∀ q : ℕ, q.Prime → q ∣ MP → q = r := by
        intro q hqp hqd
        have hm := hS_closed P (by simp) q hqp hqd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · rfl
        · exact False.elim (hMP_not_P hqd)
      have hMP0 : MP ≠ 0 := by omega
      have hMP_eq : MP = r ^ MP.factorization r := by
        have hprod := Nat.factorization_prod_pow_eq_self hMP0
        conv_lhs => rw [← hprod]
        rw [Finsupp.prod]
        have hsupp : MP.factorization.support ⊆ {r} := by
          intro q hq
          rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
          exact Finset.mem_singleton.mpr (hMP_only_r q hq.1 hq.2.1)
        rw [Finset.prod_subset hsupp]
        · simp
        · intro q _ hq
          rw [Finsupp.notMem_support_iff.mp hq, pow_zero]
      have hfac1 : MP.factorization r = 1 := by
        rw [Nat.factorization_def MP hr]
        exact padicValNat_sum_range_pow_eq_one hr hr2 hP_prime hr_dvd_P
      rw [hfac1, pow_one] at hMP_eq
      omega
    have hcard3 : S.card = 3 := by omega
    have hS_erase : (S.erase r).card = 2 := by
      rw [Finset.card_erase_of_mem hrS, hcard3]
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hS_erase
    have hS_eq : S = {r, u, v} := by
      rw [← Finset.insert_erase hrS, huv_eq]
    have hu_in : u ∈ S := by rw [hS_eq]; simp
    have hv_in : v ∈ S := by rw [hS_eq]; simp
    have hur : u ≠ r := by
      have : u ∈ S.erase r := by rw [huv_eq]; simp
      exact (Finset.mem_erase.mp this).1
    have hvr : v ≠ r := by
      have : v ∈ S.erase r := by rw [huv_eq]; simp
      exact (Finset.mem_erase.mp this).1
    have hu_gt : r < u := by
      rcases (hS_props u hu_in).2.2 with h | ⟨t, ht⟩
      · exact False.elim (hur h)
      · have ht0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; have := (hS_props u hu_in).1.two_le; omega
        have hrt := Nat.mul_le_mul_left r (show 1 ≤ t by omega)
        rw [Nat.mul_one] at hrt
        omega
    have hv_gt : r < v := by
      rcases (hS_props v hv_in).2.2 with h | ⟨t, ht⟩
      · exact False.elim (hvr h)
      · have ht0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; have := (hS_props v hv_in).1.two_le; omega
        have hrt := Nat.mul_le_mul_left r (show 1 ≤ t by omega)
        rw [Nat.mul_one] at hrt
        omega
    obtain ⟨p, P, hp_in, hP_in, hrp, hpP, hS3⟩ :
        ∃ p P : ℕ, p ∈ S ∧ P ∈ S ∧ r < p ∧ p < P ∧ S = {r, p, P} := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨u, v, hu_in, hv_in, hu_gt, hlt, hS_eq⟩
      · refine ⟨v, u, hv_in, hu_in, hv_gt, hgt, ?_⟩
        rw [hS_eq]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hp_prime : p.Prime := (hS_props p hp_in).1
    have hP_prime : P.Prime := (hS_props P hP_in).1
    have hr_dvd_p : r ∣ p - 1 := by
      rcases (hS_props p hp_in).2.2 with h | h
      · omega
      · exact h
    have hr_dvd_P : r ∣ P - 1 := by
      rcases (hS_props P hP_in).2.2 with h | h
      · omega
      · exact h
    have hcp : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q ∈ ({r, p, P} : Finset ℕ) := by
      intro q hq hd; rw [← hS3]; exact hS_closed p hp_in q hq hd
    have hcP : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, P ^ i → q ∈ ({r, p, P} : Finset ℕ) := by
      intro q hq hd; rw [← hS3]; exact hS_closed P hP_in q hq hd
    obtain ⟨hp_dvd_r, hP_dvd_r⟩ := dvd_sum_r_of_three_set hr hr2 hp_prime hP_prime hrp hpP hcp hcP
    have hpP_cop : Nat.Coprime p P :=
      hp_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp_prime hP_prime).mp hd
        omega
    have hpP_dvd : p * P ∣ ∑ i ∈ Finset.range r, r ^ i :=
      hpP_cop.mul_dvd_of_dvd_of_dvd hp_dvd_r hP_dvd_r
    by_cases hr3 : r = 3
    · subst hr3
      have hsum3 : ∑ i ∈ Finset.range 3, 3 ^ i = 13 := by norm_num [Finset.sum_range_succ]
      rw [hsum3] at hpP_dvd
      have hle : p * P ≤ 13 := Nat.le_of_dvd (by norm_num) hpP_dvd
      have : 4 ≤ p := by omega
      have : 5 ≤ P := by omega
      nlinarith
    · by_cases hr5 : r = 5
      · subst hr5
        have hsum5 : ∑ i ∈ Finset.range 5, 5 ^ i = 781 := by norm_num [Finset.sum_range_succ]
        rw [hsum5] at hp_dvd_r hP_dvd_r hpP_dvd
        have h781 : (781 : ℕ) = 11 * 71 := by norm_num
        have hp11 : Nat.Prime 11 := by norm_num
        have hp71 : Nat.Prime 71 := by norm_num
        have hp_eq : p = 11 := by
          rw [h781] at hp_dvd_r hP_dvd_r
          rcases hp_prime.dvd_mul.mp hp_dvd_r with h11 | h71
          · exact (Nat.prime_dvd_prime_iff_eq hp_prime hp11).mp h11
          · have hp71' := (Nat.prime_dvd_prime_iff_eq hp_prime hp71).mp h71
            rcases hP_prime.dvd_mul.mp hP_dvd_r with h11' | h71'
            · have := (Nat.prime_dvd_prime_iff_eq hP_prime hp11).mp h11'; omega
            · have := (Nat.prime_dvd_prime_iff_eq hP_prime hp71).mp h71'; omega
        have hP_eq : P = 71 := by
          rw [h781] at hP_dvd_r
          rcases hP_prime.dvd_mul.mp hP_dvd_r with h11' | h71'
          · have := (Nat.prime_dvd_prime_iff_eq hP_prime hp11).mp h11'; omega
          · exact (Nat.prime_dvd_prime_iff_eq hP_prime hp71).mp h71'
        subst hp_eq hP_eq
        have h3221 : (3221 : ℕ).Prime := by norm_num
        have hd3221 : 3221 ∣ ∑ i ∈ Finset.range 5, 11 ^ i := by
          refine ⟨5, ?_⟩
          norm_num [Finset.sum_range_succ]
        have hm := hcp 3221 h3221 hd3221
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · have hr7 : 7 ≤ r := by
          have : r ≠ 4 := by intro h; rw [h] at hr; exact absurd hr (by norm_num)
          have : r ≠ 6 := by intro h; rw [h] at hr; exact absurd hr (by norm_num)
          omega
        refine h1 r p P hr hr7 hp_prime hP_prime hrp hpP hr_dvd_p hr_dvd_P hpP_dvd ?_ ?_
        · intro q hq hd
          have hm := hcp q hq hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm
        · intro q hq hd
          have hm := hcP q hq hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm

end OMA.R_mse_3534503_R3_H2_R1
