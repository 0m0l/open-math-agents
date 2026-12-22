import OMAReductions.R_oeis_a064237_R1

-- Step oeis-a064237.R1.H1: p = 2m+1 prime => p^2 | C(2m,m) - (-1)^m 4^(2m).
-- Credit: @Clavskob
-- The congruence C(m+k,2k)(-16)^k = C(2k,k) mod p^2 is reused from the LTS Wiki (credit line kept below),
-- specialised to k = m.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/OeisA179537.conjecture2.lean#L1792-L1890 (via LTS Wiki)
private lemma choose_leg_cong_mod_p_sq {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hk : k ≤ (p - 1) / 2) :
    (Nat.choose ((p - 1) / 2 + k) (2 * k) : ZMod (p ^ 2)) * (-16 : ZMod (p ^ 2)) ^ k =
      (Nat.choose (2 * k) k : ZMod (p ^ 2)) := by
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  -- Prove by induction on k!
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    -- Step ratio:
    --   (2k+2)*(2k+1) * C(m+k+1, 2k+2) = (m+k+1)*(m-k) * C(m+k, 2k)
    --   (k+1) * C(2k+2, k+1) = 2*(2k+1) * C(2k, k)
    -- And 4 * (m + k + 1) * (m - k) = (2m + 1)^2 - (2k + 1)^2 = p^2 - (2k + 1)^2 ≡ -(2k + 1)^2 (mod p^2)!
    -- So in ZMod (p^2):
    --   (2k+2)*(2k+1) * C(m+k+1, 2k+2) * (-16)^(k+1)
    --   = (-4) * (4*(m+k+1)*(m-k)) * C(m+k, 2k) * (-16)^k
    --   = (-4) * (-(2k+1)^2) * C(2k, k)
    --   = 4 * (2k+1)^2 * C(2k, k)
    --   = 2*(2k+1) * (k+1) * C(2k+2, k+1)
    --   = (2k+2)*(2k+1) * C(2k+2, k+1)!
    -- Cancel the unit (2k+2)*(2k+1) in ZMod (p^2) since 2k+2 ≤ 2m < p!
    have hA : (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have hc1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 2 by omega)
      have hc0 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k + 2 - (k + 1) = k + 1 by omega] at hc1
      rw [show 2 * k - k = k by omega] at hc0
      apply Nat.mul_right_cancel (mul_pos (Nat.factorial_pos (k + 1)) (Nat.factorial_pos k))
      have hf2 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      have hfk : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      calc (k + 1) * Nat.choose (2 * k + 2) (k + 1) * ((k + 1).factorial * k.factorial)
          = Nat.choose (2 * k + 2) (k + 1) * (k + 1).factorial * (k + 1).factorial := by rw [hfk]; ring
        _ = (2 * k + 2).factorial := hc1
        _ = (2 * k + 2) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by rw [hf2, ← hc0]
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1).factorial * k.factorial) := by rw [hfk]; ring
    have hB : (2 * k + 2) * (2 * k + 1) * Nat.choose (m + k + 1) (2 * k + 2) =
        (m + k + 1) * (m - k) * Nat.choose (m + k) (2 * k) := by
      have hc1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k + 2 ≤ m + k + 1 by omega)
      have hc0 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ m + k by omega)
      rw [show m + k + 1 - (2 * k + 2) = m - k - 1 by omega] at hc1
      rw [show m + k - 2 * k = m - k by omega] at hc0
      apply Nat.mul_right_cancel (mul_pos (Nat.factorial_pos (2 * k)) (Nat.factorial_pos (m - k - 1)))
      have hf2k : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      have hfmk : (m - k).factorial = (m - k) * (m - k - 1).factorial := by
        conv_lhs => rw [show m - k = (m - k - 1) + 1 by omega]
        rw [Nat.factorial_succ]; congr 1; omega
      have hfmk1 : (m + k + 1).factorial = (m + k + 1) * (m + k).factorial := Nat.factorial_succ _
      calc (2 * k + 2) * (2 * k + 1) * Nat.choose (m + k + 1) (2 * k + 2) * ((2 * k).factorial * (m - k - 1).factorial)
          = Nat.choose (m + k + 1) (2 * k + 2) * (2 * k + 2).factorial * (m - k - 1).factorial := by rw [hf2k]; ring
        _ = (m + k + 1).factorial := hc1
        _ = (m + k + 1) * (Nat.choose (m + k) (2 * k) * (2 * k).factorial * (m - k).factorial) := by rw [hfmk1, ← hc0]
        _ = (m + k + 1) * (m - k) * Nat.choose (m + k) (2 * k) * ((2 * k).factorial * (m - k - 1).factorial) := by
              rw [hfmk]; ring
    have h4prod : (4 * ((m + k + 1 : ℕ) : ZMod (p ^ 2)) * ((m - k : ℕ) : ZMod (p ^ 2))) =
        -(((2 * k + 1 : ℕ) : ZMod (p ^ 2)) ^ 2) := by
      have hnat : 4 * (m + k + 1) * (m - k) + (2 * k + 1) ^ 2 = p ^ 2 := by
        have hle : k ≤ m := by omega
        zify [hle]
        have : (p : ℤ) = 2 * m + 1 := by omega
        rw [this]; ring
      have hc := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hnat
      rw [ZMod.natCast_self] at hc
      push_cast at hc ⊢
      linear_combination hc
    have hunit : IsUnit (((2 * k + 2) * (2 * k + 1) : ℕ) : ZMod (p ^ 2)) := by
      rw [ZMod.isUnit_iff_coprime]
      have hc1 : Nat.Coprime (2 * k + 2) p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      have hc2 : Nat.Coprime (2 * k + 1) p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      exact (hc1.mul_left hc2).pow_right 2
    apply hunit.mul_left_cancel
    have hBc : (((2 * k + 2) * (2 * k + 1) : ℕ) : ZMod (p ^ 2)) * (Nat.choose (m + k + 1) (2 * k + 2) : ZMod (p ^ 2)) =
        ((m + k + 1 : ℕ) : ZMod (p ^ 2)) * ((m - k : ℕ) : ZMod (p ^ 2)) * (Nat.choose (m + k) (2 * k) : ZMod (p ^ 2)) := by
      have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hB
      simpa only [Nat.cast_mul] using this
    have hAc : ((k + 1 : ℕ) : ZMod (p ^ 2)) * (Nat.choose (2 * k + 2) (k + 1) : ZMod (p ^ 2)) =
        (2 : ZMod (p ^ 2)) * ((2 * k + 1 : ℕ) : ZMod (p ^ 2)) * (Nat.choose (2 * k) k : ZMod (p ^ 2)) := by
      have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hA
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    rw [show m + (k + 1) = m + k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ (-16 : ZMod (p ^ 2))]
    calc (((2 * k + 2) * (2 * k + 1) : ℕ) : ZMod (p ^ 2)) *
          ((Nat.choose (m + k + 1) (2 * k + 2) : ZMod (p ^ 2)) * ((-16 : ZMod (p ^ 2)) ^ k * (-16)))
        = ((((2 * k + 2) * (2 * k + 1) : ℕ) : ZMod (p ^ 2)) * (Nat.choose (m + k + 1) (2 * k + 2) : ZMod (p ^ 2))) *
            ((-16 : ZMod (p ^ 2)) ^ k * (-16)) := by ring
      _ = (-4 : ZMod (p ^ 2)) * (4 * ((m + k + 1 : ℕ) : ZMod (p ^ 2)) * ((m - k : ℕ) : ZMod (p ^ 2))) *
            ((Nat.choose (m + k) (2 * k) : ZMod (p ^ 2)) * (-16 : ZMod (p ^ 2)) ^ k) := by rw [hBc]; ring
      _ = 4 * ((2 * k + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 * (Nat.choose (2 * k) k : ZMod (p ^ 2)) := by
            rw [h4prod, ih']; ring
      _ = 2 * ((2 * k + 1 : ℕ) : ZMod (p ^ 2)) *
            (2 * ((2 * k + 1 : ℕ) : ZMod (p ^ 2)) * (Nat.choose (2 * k) k : ZMod (p ^ 2))) := by ring
      _ = 2 * ((2 * k + 1 : ℕ) : ZMod (p ^ 2)) *
            (((k + 1 : ℕ) : ZMod (p ^ 2)) * (Nat.choose (2 * k + 2) (k + 1) : ZMod (p ^ 2))) := by rw [← hAc]
      _ = (((2 * k + 2) * (2 * k + 1) : ℕ) : ZMod (p ^ 2)) * (Nat.choose (2 * k + 2) (k + 1) : ZMod (p ^ 2)) := by
            push_cast; ring
theorem OMA.solution : OMA.R_oeis_a064237_R1.H1 := by
  intro m hp hm
  have h5 : 5 ≤ m + m + 1 := by omega
  have e : (m + m + 1 - 1) / 2 = m := by omega
  have key := choose_leg_cong_mod_p_sq (p := m + m + 1) (k := m) hp h5 (by omega)
  rw [e, show 2 * m = m + m by omega, Nat.choose_self] at key
  have hz : (((((m + m).choose m : ℤ) - (-1 : ℤ) ^ m * 4 ^ (m + m) : ℤ)) : ZMod ((m + m + 1) ^ 2)) = 0 := by
    have h16 : (4 : ZMod ((m + m + 1) ^ 2)) ^ (m + m) = 16 ^ m := by
      rw [← two_mul, pow_mul]; norm_num
    push_cast
    rw [h16, ← mul_pow]
    have : (-1 : ZMod ((m + m + 1) ^ 2)) * 16 = -16 := by ring
    rw [this]
    exact sub_eq_zero.mpr (by simpa using key.symm)
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  simpa using this
