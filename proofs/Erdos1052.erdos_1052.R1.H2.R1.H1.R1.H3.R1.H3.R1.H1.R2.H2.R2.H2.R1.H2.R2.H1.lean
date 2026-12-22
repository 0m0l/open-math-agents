import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R2
import Mathlib

namespace E1052QR29

/-- 29 is not a square modulo r when its order carries the full 2-part of r - 1. -/
theorem not_sq (r t : ℕ) (hr : r.Prime) (hord : orderOf (29 : ZMod r) = 2 ^ (t + 1))
    (hv : padicValNat 2 (r - 1) = t + 1) (hr2 : 2 < r) : ¬ IsSquare (29 : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩
  rintro ⟨y, hy⟩
  have hdvd : 2 ^ (t + 1) ∣ r - 1 := by
    rw [← hv]
    exact pow_padicValNat_dvd
  have hndvd : ¬ 2 ^ (t + 1 + 1) ∣ r - 1 := by
    rw [← hv]
    exact pow_succ_padicValNat_not_dvd (by omega)
  have h2 : 2 ∣ r - 1 := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
  have hhalf : 2 * ((r - 1) / 2) = r - 1 := Nat.mul_div_cancel' h2
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h29 : (29 : ZMod r) = 0 := by simpa using hy
    have h1 := pow_orderOf_eq_one (29 : ZMod r)
    rw [hord, h29, zero_pow (by positivity)] at h1
    exact zero_ne_one h1
  have hpow : (29 : ZMod r) ^ ((r - 1) / 2) = 1 := by
    rw [hy, ← pow_two, ← pow_mul, hhalf]
    exact ZMod.pow_card_sub_one_eq_one hy0
  have h3 := orderOf_dvd_of_pow_eq_one hpow
  rw [hord] at h3
  apply hndvd
  rw [pow_succ, mul_comm, ← hhalf]
  exact Nat.mul_dvd_mul_left 2 h3

theorem neg_one_sq29 : IsSquare (-1 : ZMod 29) := ⟨12, by decide⟩

theorem pow17_29 : (17 : ZMod 29) ^ 4 = 1 := by decide

theorem four_dvd_of_pow (j : ℕ) (h : (17 : ZMod 64) ^ j = 1) : 4 ∣ j := by
  have h4 : (17 : ZMod 64) ^ 4 = 1 := by decide
  have hj : j = 4 * (j / 4) + j % 4 := (Nat.div_add_mod j 4).symm
  rw [hj, pow_add, pow_mul, h4, one_pow, one_mul] at h
  have hlt : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h0 : j % 4 = 0 := by
    generalize j % 4 = b at h hlt
    interval_cases b
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  exact Nat.dvd_of_mod_eq_zero h0

theorem main (r t : ℕ) (hr : r.Prime) (hr29 : 29 < r) (ht : 10 ≤ t)
    (hord : orderOf (29 : ZMod r) = 2 ^ (t + 1)) (hv : padicValNat 2 (r - 1) = t + 1) :
    ¬ 29 ∣ r + 1 ∧ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 29 ∧ q ∣ r + 1 ∧ q < r := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have hns := not_sq r t hr hord hv (by omega)
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 29) (q := r)
    (by norm_num) (by omega)
  have hns29 : ¬ IsSquare ((r : ℕ) : ZMod 29) := by
    intro h
    apply hns
    have := hrec.mp h
    exact_mod_cast this
  have h29 : ¬ 29 ∣ r + 1 := by
    intro h
    apply hns29
    have hz : ((r + 1 : ℕ) : ZMod 29) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have hr1 : ((r : ℕ) : ZMod 29) = -1 := by
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    rw [hr1]
    exact neg_one_sq29
  refine ⟨h29, ?_⟩
  have hdvd : 2 ^ (t + 1) ∣ r - 1 := by
    rw [← hv]
    exact pow_padicValNat_dvd
  have h2048 : 2 ^ 11 ∣ r - 1 := dvd_trans (pow_dvd_pow 2 (by omega)) hdvd
  obtain ⟨c, hc⟩ := h2048
  -- r = 2048 c + 1, so r + 1 = 2 * (1024 c + 1)
  have hm : r + 1 = 2 * (1024 * c + 1) := by omega
  have hmpos : 1024 * c + 1 ≠ 0 := by omega
  have hc0 : 0 < c := by omega
  by_cases hex : ∃ q : ℕ, q.Prime ∧ q ∣ 1024 * c + 1 ∧ q ≠ 17
  · obtain ⟨q, hq, hqd, hq17⟩ := hex
    have hqr : q ∣ r + 1 := by
      rw [hm]
      exact Dvd.dvd.mul_left hqd 2
    refine ⟨q, hq, ?_, hq17, ?_, hqr, ?_⟩
    · rintro rfl
      obtain ⟨e, he⟩ := hqd
      omega
    · rintro rfl
      exact h29 hqr
    · have := Nat.le_of_dvd (by omega) hqd
      omega
  · exfalso
    push_neg at hex
    have hpw := Nat.eq_prime_pow_of_unique_prime_dvd hmpos
      (fun {d} hd hdd => hex d hd hdd)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, 1024 * c + 1 = 17 ^ j := ⟨_, hpw⟩
    -- 17 ^ j = 1 in ZMod 64
    have h64 : (17 : ZMod 64) ^ j = 1 := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod 64) hj
      push_cast at hcast
      rw [← hcast]
      have h1024 : (1024 : ZMod 64) = 0 := by decide
      rw [h1024, zero_mul, zero_add]
    obtain ⟨i, hi⟩ := four_dvd_of_pow j h64
    have h17 : (17 : ZMod 29) ^ j = 1 := by
      rw [hi, pow_mul, pow17_29, one_pow]
    apply hns29
    have hcast := congrArg (Nat.cast : ℕ → ZMod 29) (hm.trans (by rw [hj]))
    push_cast at hcast
    rw [h17] at hcast
    have hr1 : ((r : ℕ) : ZMod 29) = 1 := by
      have : ((r : ℕ) : ZMod 29) + 1 = 1 + 1 := by
        rw [hcast]
        norm_num
      exact add_right_cancel this
    rw [hr1]
    exact ⟨1, by norm_num⟩

end E1052QR29

open E1052QR29 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R2.H1 := by
  exact fun r t hr hr29 ht hord hv => E1052QR29.main r t hr hr29 ht hord hv
