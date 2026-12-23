import OMAStatements.S_mo_484064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hp2 := hp.two_le
  have hpos : 0 < 2 ^ p - 1 := by
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 1 < p); omega
  have hA : ∀ q ∈ (2 ^ p - 1).primeFactorsList, p + 1 ≤ q := fun q hq => by
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have : Fact q.Prime := ⟨hqp⟩
    have h1 : (2 : ZMod q) ^ p = 1 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactorsList hq)
      rw [Nat.cast_sub (by omega)] at h0; push_cast at h0; exact sub_eq_zero.mp h0
    have h5 : orderOf (2 : ZMod q) = p :=
      ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left fun h =>
        hqp.one_lt.ne' (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp
          (by push_cast; linear_combination orderOf_eq_one_iff.mp h)))
    have h6 : (2 : ZMod q) ≠ 0 := by rintro h; simp [h, hp.ne_zero] at h1
    have h7 := Nat.le_of_dvd (by have := hqp.two_le; omega) (h5 ▸ ZMod.orderOf_dvd_card_sub_one h6)
    have := hqp.two_le; omega
  have hB : (p + 1) ^ ArithmeticFunction.cardFactors (2 ^ p - 1) ≤ 2 ^ p := by
    have h := List.pow_card_le_prod (2 ^ p - 1).primeFactorsList (p + 1) hA
    rw [Nat.prod_primeFactorsList hpos.ne', ← ArithmeticFunction.cardFactors_apply] at h; omega
  set k := ArithmeticFunction.cardFactors (2 ^ p - 1)
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hp.one_lt))]
  have h8 := Real.log_le_log (by positivity) (by exact_mod_cast hB : ((p : ℝ) + 1) ^ k ≤ 2 ^ p)
  simp only [Real.log_pow] at h8
  nlinarith [Real.log_le_log (by exact_mod_cast hp.pos : (0 : ℝ) < p) (show (p : ℝ) ≤ p + 1 by linarith),
    Real.log_two_lt_d9, (Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
