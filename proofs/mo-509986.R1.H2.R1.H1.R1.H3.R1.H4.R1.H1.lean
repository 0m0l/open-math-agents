import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1

lemma cyclotomic_eval_two_prime {d : ℕ} (hd : d.Prime) :
    ((Polynomial.cyclotomic d ℤ).eval 2).natAbs = 2 ^ d - 1 := by
  have : Fact d.Prime := ⟨hd⟩
  have hpoly := Polynomial.cyclotomic_prime_mul_X_sub_one ℤ d
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at heval
  have heq : (Polynomial.cyclotomic d ℤ).eval 2 = (2 : ℤ) ^ d - 1 := by linarith
  have habs := congrArg Int.natAbs heq
  have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hrhs : ((2 : ℤ) ^ d - 1).natAbs = 2 ^ d - 1 := by
    simpa using Int.natAbs_natCast_sub_natCast_of_ge h1le
  exact habs.trans hrhs

lemma odd_sq_mod_eight {q : ℕ} (hodd : q % 2 = 1) : q ^ 2 % 8 = 1 := by
  set a := q / 4
  set rq := q % 4
  have hdecomp : q = 4 * a + rq := by omega
  have hrq : rq = 1 ∨ rq = 3 := by omega
  have hsq : q ^ 2 = 8 * (2 * a ^ 2 + a * rq) + rq ^ 2 := by
    rw [hdecomp]
    ring
  rcases hrq with hrq | hrq <;>
  · rw [hrq] at hsq
    omega

lemma two_pow_sub_one_mod_eight {d : ℕ} (hd : 3 ≤ d) : (2 ^ d - 1) % 8 = 7 := by
  have hsplit : 2 ^ d = 8 * 2 ^ (d - 3) := by
    calc
      2 ^ d = 2 ^ (3 + (d - 3)) := by congr 1; omega
      _ = 2 ^ 3 * 2 ^ (d - 3) := pow_add 2 3 (d - 3)
      _ = 8 * 2 ^ (d - 3) := by ring
  have hpos : 1 ≤ 2 ^ (d - 3) := Nat.one_le_pow (d - 3) 2 (by decide)
  omega

lemma exists_cofactor_prime_of_prime_order {q d : ℕ} (hq : 65536 < q) (hqp : q.Prime)
    (hd33 : 33 ≤ d) (hd_prime : d.Prime) (hd_odd : Odd d) (hsq : q ^ 2 ∣ 2 ^ d - 1) :
    ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = d ∧ 2 * d ∣ r - 1 ∧ q ^ 2 * r ∣ 2 ^ d - 1 := by
  obtain ⟨c, hc⟩ := hsq
  have hd3 : 3 ≤ d := by omega
  have hmod7 : (2 ^ d - 1) % 8 = 7 := two_pow_sub_one_mod_eight hd3
  have hq_odd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd hqp).resolve_left (by omega)
  have hq2_mod : q ^ 2 % 8 = 1 := odd_sq_mod_eight hq_odd
  have hc_ne1 : c ≠ 1 := by
    intro hc1
    rw [hc1, mul_one] at hc
    omega
  let r := c.minFac
  have hr_prime : r.Prime := Nat.minFac_prime hc_ne1
  have hr_dvd_c : r ∣ c := Nat.minFac_dvd c
  obtain ⟨t, ht⟩ := hr_dvd_c
  have hq2r_dvd : q ^ 2 * r ∣ 2 ^ d - 1 := ⟨t, by rw [hc, ht]; ring⟩
  have hr_dvd_2d : r ∣ 2 ^ d - 1 := ⟨q ^ 2 * t, by rw [hc, ht]; ring⟩
  have hr_ne2 : r ≠ 2 := by
    intro hr2
    obtain ⟨u, hu⟩ := hr_dvd_2d
    rw [hr2] at hu
    omega
  have hr_odd : r % 2 = 1 := (Nat.Prime.eq_two_or_odd hr_prime).resolve_left hr_ne2
  have hr_ge3 : 3 ≤ r := by
    have := hr_prime.two_le
    omega
  have : Fact r.Prime := ⟨hr_prime⟩
  have : Fact d.Prime := ⟨hd_prime⟩
  have h1le_d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hz0 : ((2 ^ d - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_dvd_2d
  rw [Nat.cast_sub h1le_d, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz0
  have h2_ne1 : (2 : ZMod r) ≠ 1 := by
    intro h1
    have h10 : (1 : ZMod r) = 0 := by
      have : (2 : ZMod r) - 1 = 0 := sub_eq_zero.mpr h1
      norm_num at this
    exact one_ne_zero h10
  have hr_ord : orderOf (2 : ZMod r) = d := orderOf_eq_prime hz0 h2_ne1
  have h2_ne0 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hrd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hrd2
    omega
  have hd_dvd_r1 : d ∣ r - 1 := by
    rw [← hr_ord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne0)
  obtain ⟨k, hk⟩ := hd_dvd_r1
  obtain ⟨v, hv⟩ := hd_odd
  set j := k / 2
  have hk_even : k = 2 * j := by
    have hpar : r - 1 = (2 * v + 1) * k := by rw [hk, hv]
    have h2 : (2 * v + 1) * k = 2 * (v * k) + k := by ring
    omega
  have h2d_dvd : 2 * d ∣ r - 1 := ⟨j, by rw [hk, hk_even]; ring⟩
  exact ⟨r, hr_prime, hr_ord, h2d_dvd, hq2r_dvd⟩

lemma cyclotomic_prod_properDivisors_eq {k : ℕ} (hk : 0 < k) :
    ((Polynomial.cyclotomic k ℤ).eval 2).natAbs *
      ∏ i ∈ Nat.properDivisors k, ((Polynomial.cyclotomic i ℤ).eval 2).natAbs =
      2 ^ k - 1 := by
  have hpoly :
      Polynomial.cyclotomic k ℤ * ∏ i ∈ Nat.properDivisors k, Polynomial.cyclotomic i ℤ =
        Polynomial.X ^ k - 1 :=
    (Polynomial.eq_cyclotomic_iff hk (Polynomial.cyclotomic k ℤ)).mp rfl
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at heval
  have habs := congrArg Int.natAbsHom heval
  rw [map_mul, map_prod] at habs
  simp only [Int.natAbsHom_apply] at habs
  have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hrhs : ((2 : ℤ) ^ k - 1).natAbs = 2 ^ k - 1 := by
    simpa using Int.natAbs_natCast_sub_natCast_of_ge h1le
  rwa [hrhs] at habs

lemma composite_cyclotomic_mul_dvd {d : ℕ} (hd33 : 33 ≤ d) (hd_odd : Odd d)
    (hd_not_prime : ¬ d.Prime) :
    3 ≤ d.minFac ∧ d.minFac ^ 2 ≤ d ∧
      ((Polynomial.cyclotomic d ℤ).eval 2).natAbs * (2 ^ (d / d.minFac) - 1) ∣ 2 ^ d - 1 := by
  have hd_pos : 0 < d := by omega
  have hd_ne1 : d ≠ 1 := by omega
  have hmin_prime : d.minFac.Prime := Nat.minFac_prime hd_ne1
  have hmin_dvd : d.minFac ∣ d := Nat.minFac_dvd d
  have hmin_ne2 : d.minFac ≠ 2 := by
    intro h2
    obtain ⟨u, hu⟩ := hd_odd
    obtain ⟨v, hv⟩ := hmin_dvd
    rw [h2] at hv
    omega
  have hmin3 : 3 ≤ d.minFac := by
    have := hmin_prime.two_le
    omega
  have hmin_sq : d.minFac ^ 2 ≤ d := Nat.minFac_sq_le_self hd_pos hd_not_prime
  set m := d / d.minFac
  have hm_mul : d.minFac * m = d := Nat.mul_div_cancel' hmin_dvd
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hm_mul
    omega
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne0
  have hm_dvd : m ∣ d := ⟨d.minFac, by rw [mul_comm]; exact hm_mul.symm⟩
  have hm_lt : m < d := by nlinarith
  let f : ℕ → ℕ := fun i => ((Polynomial.cyclotomic i ℤ).eval 2).natAbs
  have hprod_d : f d * ∏ i ∈ Nat.properDivisors d, f i = 2 ^ d - 1 :=
    cyclotomic_prod_properDivisors_eq hd_pos
  have hprod_m : ∏ i ∈ Nat.divisors m, f i = 2 ^ m - 1 := by
    rw [← Nat.insert_self_properDivisors hm_ne0, Finset.prod_insert Nat.self_notMem_properDivisors]
    exact cyclotomic_prod_properDivisors_eq hm_pos
  have hsub : Nat.divisors m ⊆ Nat.properDivisors d := by
    intro i hi
    obtain ⟨hi_dvd, _⟩ := Nat.mem_divisors.mp hi
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_trans hi_dvd hm_dvd, lt_of_le_of_lt (Nat.le_of_dvd hm_pos hi_dvd) hm_lt⟩
  have hdvd_prop : 2 ^ m - 1 ∣ ∏ i ∈ Nat.properDivisors d, f i := by
    rw [← hprod_m]
    exact Finset.prod_dvd_prod_of_subset (Nat.divisors m) (Nat.properDivisors d) f hsub
  have hmul_dvd : f d * (2 ^ m - 1) ∣ 2 ^ d - 1 := by
    rw [← hprod_d]
    exact Nat.mul_dvd_mul_left (f d) hdvd_prop
  exact ⟨hmin3, hmin_sq, hmul_dvd⟩

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro q hq hqp hd33 hd_odd hsq_cyc
  set d := orderOf (2 : ZMod q)
  by_cases hd_prime : d.Prime
  · have hcyc_eq : ((Polynomial.cyclotomic d ℤ).eval 2).natAbs = 2 ^ d - 1 :=
      cyclotomic_eval_two_prime hd_prime
    have hsq_d : q ^ 2 ∣ 2 ^ d - 1 := hcyc_eq ▸ hsq_cyc
    exact Or.inl ⟨hd_prime, hcyc_eq,
      exists_cofactor_prime_of_prime_order hq hqp hd33 hd_prime hd_odd hsq_d⟩
  · obtain ⟨hmin3, hmin_sq, hmul_dvd⟩ := composite_cyclotomic_mul_dvd hd33 hd_odd hd_prime
    exact Or.inr ⟨hd_prime, hmin3, hmin_sq, hmul_dvd⟩
