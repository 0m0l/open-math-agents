import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H1

lemma cyclotomic_eval_two_dvd_pow_sub_one (m : ℕ) :
    ((Polynomial.cyclotomic m ℤ).eval 2).natAbs ∣ 2 ^ m - 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hQ
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at heval
  have habs := congrArg Int.natAbs heval
  rw [Int.natAbs_mul] at habs
  have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hrhs : ((2 : ℤ) ^ m - 1).natAbs = 2 ^ m - 1 := by
    simpa using Int.natAbs_natCast_sub_natCast_of_ge h1le
  rw [hrhs] at habs
  exact ⟨(Q.eval 2).natAbs, habs⟩

lemma sq_dvd_cyclotomic_at_order {q : ℕ} (hq : q.Prime)
    (hd_pos : 0 < orderOf (2 : ZMod q))
    (hsq : q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1) :
    q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs := by
  set d := orderOf (2 : ZMod q)
  have hpoly :
      Polynomial.cyclotomic d ℤ * ∏ i ∈ Nat.properDivisors d, Polynomial.cyclotomic i ℤ =
        Polynomial.X ^ d - 1 :=
    (Polynomial.eq_cyclotomic_iff hd_pos (Polynomial.cyclotomic d ℤ)).mp rfl
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at heval
  have habs := congrArg Int.natAbsHom heval
  rw [map_mul, map_prod] at habs
  simp only [Int.natAbsHom_apply] at habs
  have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hrhs : ((2 : ℤ) ^ d - 1).natAbs = 2 ^ d - 1 := by
    simpa using Int.natAbs_natCast_sub_natCast_of_ge h1le
  rw [hrhs] at habs
  have hcop_q :
      Nat.Coprime q (∏ i ∈ Nat.properDivisors d, ((Polynomial.cyclotomic i ℤ).eval 2).natAbs) := by
    refine Nat.Coprime.prod_right fun i hi => hq.coprime_iff_not_dvd.mpr ?_
    intro hdiv_cyc
    obtain ⟨hi_dvd, hi_lt⟩ := Nat.mem_properDivisors.mp hi
    have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hi_dvd hd_pos
    have hdiv_pow : q ∣ 2 ^ i - 1 := dvd_trans hdiv_cyc (cyclotomic_eval_two_dvd_pow_sub_one i)
    have h1le_i : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hz : ((2 ^ i - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdiv_pow
    rw [Nat.cast_sub h1le_i, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    have hd_dvd_i : d ∣ i := orderOf_dvd_of_pow_eq_one hz
    have := Nat.le_of_dvd hi_pos hd_dvd_i
    omega
  have hcop_sq :
      Nat.Coprime (q ^ 2)
        (∏ i ∈ Nat.properDivisors d, ((Polynomial.cyclotomic i ℤ).eval 2).natAbs) :=
    hcop_q.pow_left 2
  have hsq_prod :
      q ^ 2 ∣
        ((Polynomial.cyclotomic d ℤ).eval 2).natAbs *
          ∏ i ∈ Nat.properDivisors d, ((Polynomial.cyclotomic i ℤ).eval 2).natAbs := by
    rwa [habs]
  exact hcop_sq.dvd_of_dvd_mul_right hsq_prod

lemma mod_eight_mul_order_dichotomy {q d : ℕ} (hmod8 : q % 8 = 1 ∨ q % 8 = 7)
    (hd_odd : Odd d) (hd_div : d ∣ (q - 1) / 2) :
    (q % 8 = 1 ∧ 8 * d ∣ q - 1) ∨
    (q % 8 = 7 ∧ (8 * d ∣ q + 2 * d - 1 ∨ 8 * d ∣ q - 2 * d - 1)) := by
  obtain ⟨u, hu⟩ := hd_odd
  obtain ⟨k, hk⟩ := hd_div
  have hq_eq : q = 2 * d * k + 1 := by
    have h1 : q = 2 * ((q - 1) / 2) + 1 := by omega
    rw [h1, hk]
    ring
  set a := d / 4
  set rd := d % 4
  have hd_decomp : d = 4 * a + rd := by omega
  have hrd_cases : rd = 1 ∨ rd = 3 := by omega
  set b := k / 4
  set rk := k % 4
  have hk_decomp : k = 4 * b + rk := by omega
  have hrk_cases : rk = 0 ∨ rk = 1 ∨ rk = 2 ∨ rk = 3 := by omega
  have hq_mod_form :
      q = 8 * (4 * a * b + a * rk + rd * b) + (2 * rd * rk + 1) := by
    rw [hq_eq, hd_decomp, hk_decomp]
    ring
  rcases hmod8 with hq1 | hq7
  · left
    refine ⟨hq1, ?_⟩
    have hrk0 : rk = 0 := by
      rcases hrd_cases with hrd | hrd <;>
      rcases hrk_cases with hrk | hrk | hrk | hrk <;>
      · rw [hrd, hrk] at hq_mod_form
        omega
    refine ⟨b, ?_⟩
    have hsub : q - 1 = 2 * d * (4 * b) := by
      have hk0 : k = 4 * b := by omega
      rw [hq_eq, hk0]
      omega
    rw [hsub]
    ring
  · right
    refine ⟨hq7, ?_⟩
    rcases hrd_cases with hrd1 | hrd3
    · left
      have hrk3 : rk = 3 := by
        rcases hrk_cases with hrk | hrk | hrk | hrk <;>
        · rw [hrd1, hrk] at hq_mod_form
          omega
      refine ⟨b + 1, ?_⟩
      have hk3 : k = 4 * b + 3 := by omega
      have hadd : q + 2 * d - 1 = 2 * d * (4 * b + 3) + 2 * d := by
        rw [hq_eq, hk3]
        omega
      rw [hadd]
      ring
    · right
      have hrk1 : rk = 1 := by
        rcases hrk_cases with hrk | hrk | hrk | hrk <;>
        · rw [hrd3, hrk] at hq_mod_form
          omega
      refine ⟨b, ?_⟩
      have hk1 : k = 4 * b + 1 := by omega
      have hsub : q - 2 * d - 1 = 2 * d * (4 * b) := by
        have hq_exp : q = 2 * d * (4 * b) + 2 * d + 1 := by
          rw [hq_eq, hk1]
          ring
        omega
      rw [hsub]
      ring

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H1

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro q _ hqp hmod8 hd_odd hd_div hsq
  have hd_pos : 0 < orderOf (2 : ZMod q) := by
    obtain ⟨u, hu⟩ := hd_odd
    omega
  exact ⟨sq_dvd_cyclotomic_at_order hqp hd_pos hsq,
    mod_eight_mul_order_dichotomy hmod8 hd_odd hd_div⟩
