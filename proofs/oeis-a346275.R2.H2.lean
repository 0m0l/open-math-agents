import OMAReductions.R_oeis_a346275_R2

-- Step oeis-a346275.R2.H2: hypothesis H2 of reduction oeis-a346275.R2
-- Credit: @aren209
-- H2 := ∀ p n : ℕ, p.Prime → orderOf (10 : ZMod p) = p - 1 → p ≤ n + 1 →
--     ¬ (p - 1) ∣ n → ∃ i : ℕ, i < n ∧ p ∣ (10 ^ n - 1) / 9 + 2 * 10 ^ i

theorem OMA.solution : OMA.R_oeis_a346275_R2.H2 := by
  intro p n hp ho hpn hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hd (one_dvd n)
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h10 : (10 : ZMod 3) = 1 := by decide
    rw [h10, orderOf_one] at ho
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p - 1) := by
    have := hp.two_le
    exact ⟨by omega⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
    rw [ZMod.natCast_eq_zero_iff] at h2'
    have hle := Nat.le_of_dvd (by norm_num) h2'
    have := hp.two_le
    omega
  have h9ne : (9 : ZMod p) ≠ 0 := by
    intro h9
    have h9' : ((9 : ℕ) : ZMod p) = 0 := by simpa using h9
    rw [ZMod.natCast_eq_zero_iff] at h9'
    have h3 : p ∣ 3 * 3 := by simpa using h9'
    have := hp.two_le
    rcases hp.dvd_mul.mp h3 with h | h <;>
      have hle := Nat.le_of_dvd (by norm_num) h <;> omega
  have h9dvd_all : ∀ m : ℕ, 9 ∣ 10 ^ m - 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      have hk : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have hsplit : 10 ^ (k + 1) - 1 = 10 * (10 ^ k - 1) + 9 := by
        rw [pow_succ]
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih 10) dvd_rfl
  let R : ℕ := (10 ^ n - 1) / 9
  have hR : 9 * R + 1 = 10 ^ n := by
    have hmul : 9 * R = 10 ^ n - 1 := Nat.mul_div_cancel' (h9dvd_all n)
    have h1 : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hRz : (9 : ZMod p) * (R : ZMod p) + 1 = (10 : ZMod p) ^ n := by
    have hz := congrArg (Nat.cast : ℕ → ZMod p) hR
    simpa using hz
  have hRne : (R : ZMod p) ≠ 0 := by
    intro hR0
    rw [hR0, mul_zero, zero_add] at hRz
    have hord : orderOf (10 : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one hRz.symm
    rw [ho] at hord
    exact hd hord
  let ξ : ZMod p := -(R : ZMod p) / (2 : ZMod p)
  have hξne : ξ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hRne) h2ne
  have hξpow : ξ ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hξne
  have hprim : IsPrimitiveRoot (10 : ZMod p) (p - 1) :=
    IsPrimitiveRoot.iff_orderOf.mpr ho
  obtain ⟨i, hi, hpow⟩ := hprim.eq_pow_of_pow_eq_one hξpow
  refine ⟨i, by omega, ?_⟩
  change p ∣ R + 2 * 10 ^ i
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hpow]
  dsimp only [ξ]
  field_simp [h2ne]
  ring
