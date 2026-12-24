import OMAStatements.S_mo_241773

open OMA.S_mo_241773
open Filter

private theorem val_dp (p : ℕ) [Fact p.Prime] (a : ℚ) (ha : a ≠ 0) (n : ℕ) :
    padicValRat p (a ^ n / (n.factorial : ℚ)) =
      (n : ℤ) * padicValRat p a - (padicValNat p n.factorial : ℤ) := by
  rw [padicValRat.div (pow_ne_zero _ ha) (by exact_mod_cast Nat.factorial_ne_zero n),
    padicValRat.pow, padicValRat.of_nat]

theorem OMA.solution : type_of% @OMA.S_mo_241773.main := by
  have htwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := by
    exact padicValRat.self (by decide : 1 < (2 : ℕ))
  have vfour : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, vtwo]
    norm_num
  have hpow (k : ℕ) : padicValNat 2 (2 ^ k).factorial + 1 = 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', padicValNat_factorial_mul]
      omega
  have hone (k : ℕ) :
      padicValRat 2 ((2 : ℚ) ^ (2 ^ k) / ((2 ^ k).factorial : ℚ)) = 1 := by
    rw [val_dp 2 2 (by norm_num), vtwo, mul_one]
    have h := hpow k
    omega
  refine ⟨?_, ?_, hone, ?_⟩
  · intro p hp hp2
    letI : Fact p.Prime := ⟨hp⟩
    have hp3 : 2 ≤ p - 1 := by
      have := hp.two_le
      omega
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b.toNat + 1, ?_⟩
    intro n hn
    rw [val_dp p p (by exact_mod_cast hp.ne_zero), padicValRat.self hp.one_lt, mul_one]
    have hn0 : n ≠ 0 := by omega
    have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn0
    have h' := Nat.mul_le_mul_right (padicValNat p n.factorial) hp3
    omega
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b.toNat, ?_⟩
    intro n hn
    rw [val_dp 2 4 (by norm_num), vfour]
    have h := padicValNat_factorial_le 2 n
    omega
  · intro h
    have hle (N : ℕ) : N ≤ 2 ^ N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ N := pow_pos (by decide) _
        omega
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h 2
    have bad := hN (2 ^ N) (hle N)
    rw [hone] at bad
    omega
