import OMAReductions.R_mo_506281_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
Write n = p^(w+3) m with p not dividing m. If a divisor missing p^3 is
abundant, then p^2 m is abundant too. Keeping just the four largest terms
in the prime-power divisor sum of n already violates the excess bound.
-/

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_mo_506281_R1_H2_R1.H1 := by
  intro n p h hn hp hc hs hw d hd ha
  by_contra hmiss
  obtain ⟨e, m, hm, hnfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have cp := hp.coprime_iff_not_dvd.mpr hm
  have he : 3 ≤ e := by
    rw [hnfac] at hc
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((cp.pow_left 3).dvd_of_dvd_mul_right hc)
  obtain ⟨w, rfl⟩ : ∃ w, e = w + 3 := ⟨e - 3, by omega⟩
  have hm0 : m ≠ 0 := fun e => hm (by rw [e]; exact dvd_zero p)
  have hsub : d ∣ p^2 * m := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q i hq hi
    by_cases eq : q = p
    · subst q
      have hi2 : i ≤ 2 := by
        by_contra! hi3
        exact hmiss ((pow_dvd_pow p hi3).trans hi)
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hi2) _
    · have hdiv := hi.trans hd
      rw [hnfac] at hdiv
      exact dvd_mul_of_dvd_right
        ((Nat.coprime_pow_primes _ _ hq hp eq).dvd_of_dvd_mul_left hdiv) _
  let P := p + p^2 + p^3
  have hbase : 2 * (p^3 * m) < P * sigma 1 m := by
    have hab : 2 * (p^2 * m) < sigma 1 (p^2 * m) := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp (ha.of_dvd hsub (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm0))
    rw [isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _),
      sigma_one_apply_prime_pow hp] at hab
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at hab
    dsimp [P]
    calc
      _ = p * (2 * (p^2 * m)) := by ring
      _ < p * ((1 + p + p^2) * sigma 1 m) := Nat.mul_lt_mul_of_pos_left hab hp.pos
      _ = _ := by ring
  have lower : p^w * (P+1) * sigma 1 m ≤ sigma 1 n := by
    rw [hnfac, isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _),
      sigma_one_apply_prime_pow hp, sum_range_add (fun i => p^i) w 4]
    apply Nat.mul_le_mul_right
    refine le_trans ?_ (Nat.le_add_left _ _)
    dsimp [P]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    exact le_of_eq (by ring)
  have bad : (P+1) * (2*n) < P * sigma 1 n := by
    calc
      _ = p^w * (P+1) * (2 * (p^3*m)) := by rw [hnfac, pow_add]; ring
      _ < p^w * (P+1) * (P * sigma 1 m) :=
        Nat.mul_lt_mul_of_pos_left hbase (Nat.mul_pos (pow_pos hp.pos w) (Nat.succ_pos P))
      _ = P * (p^w * (P+1) * sigma 1 m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left P lower
  rw [hs, add_mul, one_mul, mul_add] at bad
  exact (not_lt_of_ge hw) (Nat.lt_of_add_lt_add_left bad)
