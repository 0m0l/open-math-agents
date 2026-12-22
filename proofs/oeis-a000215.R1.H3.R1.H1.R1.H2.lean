import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1

-- Step oeis-a000215.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a000215.R1.H3.R1.H1.R1
-- Credit: @Yukinoa111
-- H2 := ∀ t : ℕ, Odd t → 1 < t → (16 * t ^ 2 + 1).Prime →   ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1.H2 := by
  intro t ht_odd ht_gt hp hdvd
  set p := 16 * t ^ 2 + 1 with hp_def
  have : Fact p.Prime := ⟨hp⟩
  have h2_pow : (2 : ZMod p) ^ (4 * t) = 1 := by
    have hle : 1 ≤ 2 ^ (4 * t) := Nat.one_le_pow _ _ (by norm_num)
    have hz : ((2 ^ (4 * t) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hi2 : ((4 * t : ℕ) : ZMod p) ^ 2 = -1 := by
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hnat : (4 * t) ^ 2 + 1 = p := by rw [hp_def]; ring
    have h1 : ((4 * t : ℕ) : ZMod p) ^ 2 + 1 = (p : ZMod p) := by
      have hcast : (((4 * t) ^ 2 + 1 : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast hnat
      simpa using hcast
    rw [hp0] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hsq : ((4 * t + 1 : ℕ) : ZMod p) ^ 2 = 2 * ((4 * t : ℕ) : ZMod p) := by
    have h1 : ((4 * t + 1 : ℕ) : ZMod p) ^ 2 =
        (((4 * t : ℕ) : ZMod p) ^ 2 + 1) + 2 * ((4 * t : ℕ) : ZMod p) := by
      push_cast; ring
    rw [h1, hi2, neg_add_cancel, zero_add]
  have hpow : ((4 * t + 1 : ℕ) : ZMod p) ^ (p / 2) = 1 := by
    have hhalf : p / 2 = 2 * (4 * t ^ 2) := by omega
    rw [hhalf, pow_mul, hsq, mul_pow]
    have h2t : (2 : ZMod p) ^ (4 * t ^ 2) = 1 := by
      rw [show 4 * t ^ 2 = (4 * t) * t by ring, pow_mul, h2_pow, one_pow]
    have h4t : ((4 * t : ℕ) : ZMod p) ^ (4 * t ^ 2) = 1 := by
      rw [show 4 * t ^ 2 = 2 * (2 * t ^ 2) by ring, pow_mul, hi2]
      rw [show 2 * t ^ 2 = 2 * (t ^ 2) by ring, pow_mul]
      norm_num
    rw [h2t, h4t, mul_one]
  have hleg_cast : ((legendreSym p (4 * t + 1 : ℕ) : ℤ) : ZMod p) = 1 := by
    rw [legendreSym.eq_pow]
    simpa using hpow
  have hleg_val : legendreSym p (4 * t + 1 : ℕ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have hmod8 : (4 * t) % 8 = 4 := by
      obtain ⟨k, rfl⟩ := ht_odd
      omega
    have hsym := OMA.R_oeis_a000215_R1.symbol_obstruction (4 * t) hmod8
    have hpeq : (4 * t) ^ 2 + 1 = p := by rw [hp_def]; ring
    rw [hpeq] at hsym
    exact hsym
  rw [hleg_val] at hleg_cast
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
    have hneg1 : (-1 : ZMod p) = 1 := by simpa using hleg_cast
    have : (2 : ZMod p) = 0 := by linear_combination -hneg1
    simpa using this
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
  have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
  have hpgt : 2 < p := by rw [hp_def]; nlinarith
  omega
