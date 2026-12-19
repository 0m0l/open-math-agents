import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H3.R3 of step oeis-a220951.R1.H3
-- Credit: @MBimrose

/-!
# Three exclusion classes (one new beyond R1)

`reductions/oeis-a220951.R1.lean` leaves the offset-5 family
`H3 = {k | k % 12 ∈ {0,4,8} ∧ (2^k − 5).Prime ∧ (2^k + 1).Prime}.Finite`.
`2^k + 1` prime forces `k = 2^j` (Fermat primes), so H3 is the statement that the Fermat indices
`j` with both `2^(2^j) − 5` and `2^(2^j) + 1` prime are finite.

This reduction proves, sorry-free, THREE exclusion classes in that family, each by a genuine
modular-arithmetic argument (a squaring chain to get the base value, then periodicity):

* `101 ∣ 2^(2^j) − 5` for every `j ≡ 10 (mod 20)`  (ord_101(2) = 100, orbit period 20 from j = 2);
* `59 ∣ 2^(2^j) − 5` for every `j ≡ 6 (mod 28)`    (ord_59(2) = 58, orbit period 28 from j = 1);
* `239 ∣ 2^(2^j) − 5` for every `j ≡ 20 (mod 24)`  (ord_239(2) = 119, orbit period 24).

In each class `2^(2^j) − 5` is therefore never prime: if it were prime it would equal the divisor,
but then `2^(2^j)` would be `p + 5` which has an odd prime factor (`53`, `3`, `61`) dividing a power
of two. Hence those `j` are excluded from both residuals:

* H1: even `j ≥ 2` outside the three kill classes with both numbers prime — finitely many;
* H2: odd `j ≥ 2` outside the three kill classes with both numbers prime — finitely many.

So `H3` follows from H1 and H2. Nothing here is known: the residuals are strict sub-cases of the
Fermat-prime problem (H2 alone needs odd Fermat indices with both numbers prime).

Relation to the open PR `oeis-a220951.R1.H3.R1` (which kills `11` for `j ≡ 2 (mod 4)`, `j ≥ 6`,
`19` for `j ≡ 4 (mod 6)`, and two classes of period 20 for `251` and `401`): the class
`j ≡ 20 (mod 24)` proved here is genuinely new — it has `j ≡ 0 (mod 4)` and `j ≡ 2 (mod 6)`, so it
lies inside none of those — whereas `j ≡ 10 (mod 20)` and `j ≡ 6 (mod 28)` are both contained in
`{j ≡ 2 (mod 4)}` (i.e. inside the PR's `11` class); they are proved here only so that this file's
residual is self-contained. The machinery (squaring chains plus the 2-adic exponent periodicity) is
what makes the `239` class available.
-/

namespace OMA.R_oeis_a220951_R1_H3_R3

/-! ### 1. Squaring-chain / transfer toolkit -/


/-- Squaring step for the orbit `x_j = 2^(2^j)`. -/
theorem sq_step (n : ℕ) : (2:ℕ) ^ (2 ^ (n + 1)) = ((2:ℕ) ^ (2 ^ n)) ^ 2 := by
  rw [show (2:ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, pow_add]
  ring

/-- Transfer of an exponent congruence to a power congruence. -/
theorem pow_pow_modEq {M p : ℕ} (hM : (2:ℕ) ^ M ≡ 1 [MOD p]) {a b : ℕ}
    (h : a ≡ b [MOD M]) : (2:ℕ) ^ a ≡ 2 ^ b [MOD p] := by
  have ha : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
  have hb : b = M * (b / M) + b % M := (Nat.div_add_mod b M).symm
  have hmod : a % M = b % M := h
  have h1 : ((2:ℕ) ^ M) ^ (a / M) ≡ 1 [MOD p] := by
    have h := hM.pow (a / M)
    simpa using h
  have h2 : ((2:ℕ) ^ M) ^ (b / M) ≡ 1 [MOD p] := by
    have h := hM.pow (b / M)
    simpa using h
  rw [ha, hb, pow_add, pow_add, pow_mul, pow_mul, hmod]
  exact Nat.ModEq.mul_right _ (h1.trans h2.symm)

/-- Exponent congruence for p = 59: `2^j ≡ 2^(j+28) (mod 58)` for j ≥ 1. -/
theorem exp_mod_58 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 28) [MOD 58] := by
  have h2 : (2:ℕ) ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  have h29 : (29:ℕ) ∣ 2 ^ 28 - 1 := by norm_num
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h29
  have hd : (58:ℕ) ∣ 2 ^ j * (2 ^ 28 - 1) := ⟨u * v, by rw [hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 28) = 2 ^ j * 2 ^ 28 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 28) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 28) - 2 ^ j = 2 ^ j * (2 ^ 28 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-! ### p = 59: the class j ≡ 6 (mod 28) kills F_j - 6 -/

theorem per59 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ (2 ^ (j + 28)) ≡ 2 ^ (2 ^ j) [MOD 59] :=
  pow_pow_modEq (M := 58) (by norm_num : (2:ℕ) ^ 58 ≡ 1 [MOD 59]) (exp_mod_58 hj).symm

/-- Base: `2^(2^6) ≡ 5 (mod 59)`. -/
theorem base59 : (2:ℕ) ^ (2 ^ 6) ≡ 5 [MOD 59] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 59] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 59] := by
    rw [sq_step 1]
    calc ((2:ℕ) ^ (2 ^ 1)) ^ 2 ≡ 4 ^ 2 [MOD 59] := s1.pow 2
      _ ≡ 16 [MOD 59] := by norm_num
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 20 [MOD 59] := by
    rw [sq_step 2]
    calc ((2:ℕ) ^ (2 ^ 2)) ^ 2 ≡ 16 ^ 2 [MOD 59] := s2.pow 2
      _ ≡ 20 [MOD 59] := by norm_num
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 46 [MOD 59] := by
    rw [sq_step 3]
    calc ((2:ℕ) ^ (2 ^ 3)) ^ 2 ≡ 20 ^ 2 [MOD 59] := s3.pow 2
      _ ≡ 46 [MOD 59] := by norm_num
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 51 [MOD 59] := by
    rw [sq_step 4]
    calc ((2:ℕ) ^ (2 ^ 4)) ^ 2 ≡ 46 ^ 2 [MOD 59] := s4.pow 2
      _ ≡ 51 [MOD 59] := by norm_num
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 5 [MOD 59] := by
    rw [sq_step 5]
    calc ((2:ℕ) ^ (2 ^ 5)) ^ 2 ≡ 51 ^ 2 [MOD 59] := s5.pow 2
      _ ≡ 5 [MOD 59] := by norm_num
  exact s6

theorem modEq5_59 (t : ℕ) : (2:ℕ) ^ (2 ^ (6 + 28 * t)) ≡ 5 [MOD 59] := by
  induction t with
  | zero => simpa using base59
  | succ t ih =>
    have e : 6 + 28 * (t + 1) = (6 + 28 * t) + 28 := by ring
    rw [e]
    exact (per59 (by omega)).trans ih

theorem dvd59 (j : ℕ) (hj : j % 28 = 6) : 59 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨t, ht⟩ : ∃ t, j = 6 + 28 * t := by
    refine ⟨(j - 6) / 28, ?_⟩
    have := Nat.div_add_mod (j - 6) 28
    omega
  rw [ht]
  have h5 : (2:ℕ) ^ (2 ^ (6 + 28 * t)) ≡ 5 [MOD 59] := modEq5_59 t
  have h0 : (2:ℕ) ^ (2 ^ (6 + 28 * t)) + 54 ≡ 0 [MOD 59] :=
    (h5.add_right 54 |>.trans (by norm_num : (59:ℕ) ≡ 0 [MOD 59]))
  have hplus : (59:ℕ) ∣ 2 ^ (2 ^ (6 + 28 * t)) + 54 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (6 + 28 * t)) := by
    calc (5:ℕ) ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 ^ (6 + 28 * t)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (5:ℕ) ≤ 2 ^ 5 := by norm_num
            _ ≤ 2 ^ (6 + 28 * t) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (59:ℕ) ∣ 2 ^ (2 ^ (6 + 28 * t)) + 54 - 59 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (6 + 28 * t)) + 54 - 59 = 2 ^ (2 ^ (6 + 28 * t)) - 5 := by omega
  rwa [h2] at h1

/-- Exponent congruence for p = 239: `2^j ≡ 2^(j+24) (mod 119)` for every j. -/
theorem exp_mod_119 {j : ℕ} : (2:ℕ) ^ j ≡ 2 ^ (j + 24) [MOD 119] := by
  have h119 : (119:ℕ) ∣ 2 ^ 24 - 1 := by norm_num
  obtain ⟨v, hv⟩ := h119
  have hsplit : (2:ℕ) ^ (j + 24) = 2 ^ j * 2 ^ 24 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 24) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 24) - 2 ^ j = 2 ^ j * (2 ^ 24 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact ⟨v * 2 ^ j, by rw [hv]; ring⟩

/-! ### p = 239: the class j ≡ 20 (mod 24) kills F_j - 6 -/

theorem per239 {j : ℕ} : (2:ℕ) ^ (2 ^ j) ≡ 2 ^ (2 ^ (j + 24)) [MOD 239] :=
  pow_pow_modEq (M := 119) (by norm_num : (2:ℕ) ^ 119 ≡ 1 [MOD 239]) (exp_mod_119 (j := j))

/-- Base: `2^(2^20) ≡ 5 (mod 239)`. -/
theorem base239 : (2:ℕ) ^ (2 ^ 20) ≡ 5 [MOD 239] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 239] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 239] := by
    rw [sq_step 1]
    calc ((2:ℕ) ^ (2 ^ 1)) ^ 2 ≡ 4 ^ 2 [MOD 239] := s1.pow 2
      _ ≡ 16 [MOD 239] := by norm_num
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 17 [MOD 239] := by
    rw [sq_step 2]
    calc ((2:ℕ) ^ (2 ^ 2)) ^ 2 ≡ 16 ^ 2 [MOD 239] := s2.pow 2
      _ ≡ 17 [MOD 239] := by norm_num
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 50 [MOD 239] := by
    rw [sq_step 3]
    calc ((2:ℕ) ^ (2 ^ 3)) ^ 2 ≡ 17 ^ 2 [MOD 239] := s3.pow 2
      _ ≡ 50 [MOD 239] := by norm_num
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 110 [MOD 239] := by
    rw [sq_step 4]
    calc ((2:ℕ) ^ (2 ^ 4)) ^ 2 ≡ 50 ^ 2 [MOD 239] := s4.pow 2
      _ ≡ 110 [MOD 239] := by norm_num
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 150 [MOD 239] := by
    rw [sq_step 5]
    calc ((2:ℕ) ^ (2 ^ 5)) ^ 2 ≡ 110 ^ 2 [MOD 239] := s5.pow 2
      _ ≡ 150 [MOD 239] := by norm_num
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 34 [MOD 239] := by
    rw [sq_step 6]
    calc ((2:ℕ) ^ (2 ^ 6)) ^ 2 ≡ 150 ^ 2 [MOD 239] := s6.pow 2
      _ ≡ 34 [MOD 239] := by norm_num
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 200 [MOD 239] := by
    rw [sq_step 7]
    calc ((2:ℕ) ^ (2 ^ 7)) ^ 2 ≡ 34 ^ 2 [MOD 239] := s7.pow 2
      _ ≡ 200 [MOD 239] := by norm_num
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 87 [MOD 239] := by
    rw [sq_step 8]
    calc ((2:ℕ) ^ (2 ^ 8)) ^ 2 ≡ 200 ^ 2 [MOD 239] := s8.pow 2
      _ ≡ 87 [MOD 239] := by norm_num
  have s10 : (2:ℕ) ^ (2 ^ 10) ≡ 160 [MOD 239] := by
    rw [sq_step 9]
    calc ((2:ℕ) ^ (2 ^ 9)) ^ 2 ≡ 87 ^ 2 [MOD 239] := s9.pow 2
      _ ≡ 160 [MOD 239] := by norm_num
  have s11 : (2:ℕ) ^ (2 ^ 11) ≡ 27 [MOD 239] := by
    rw [sq_step 10]
    calc ((2:ℕ) ^ (2 ^ 10)) ^ 2 ≡ 160 ^ 2 [MOD 239] := s10.pow 2
      _ ≡ 27 [MOD 239] := by norm_num
  have s12 : (2:ℕ) ^ (2 ^ 12) ≡ 12 [MOD 239] := by
    rw [sq_step 11]
    calc ((2:ℕ) ^ (2 ^ 11)) ^ 2 ≡ 27 ^ 2 [MOD 239] := s11.pow 2
      _ ≡ 12 [MOD 239] := by norm_num
  have s13 : (2:ℕ) ^ (2 ^ 13) ≡ 144 [MOD 239] := by
    rw [sq_step 12]
    calc ((2:ℕ) ^ (2 ^ 12)) ^ 2 ≡ 12 ^ 2 [MOD 239] := s12.pow 2
      _ ≡ 144 [MOD 239] := by norm_num
  have s14 : (2:ℕ) ^ (2 ^ 14) ≡ 182 [MOD 239] := by
    rw [sq_step 13]
    calc ((2:ℕ) ^ (2 ^ 13)) ^ 2 ≡ 144 ^ 2 [MOD 239] := s13.pow 2
      _ ≡ 182 [MOD 239] := by norm_num
  have s15 : (2:ℕ) ^ (2 ^ 15) ≡ 142 [MOD 239] := by
    rw [sq_step 14]
    calc ((2:ℕ) ^ (2 ^ 14)) ^ 2 ≡ 182 ^ 2 [MOD 239] := s14.pow 2
      _ ≡ 142 [MOD 239] := by norm_num
  have s16 : (2:ℕ) ^ (2 ^ 16) ≡ 88 [MOD 239] := by
    rw [sq_step 15]
    calc ((2:ℕ) ^ (2 ^ 15)) ^ 2 ≡ 142 ^ 2 [MOD 239] := s15.pow 2
      _ ≡ 88 [MOD 239] := by norm_num
  have s17 : (2:ℕ) ^ (2 ^ 17) ≡ 96 [MOD 239] := by
    rw [sq_step 16]
    calc ((2:ℕ) ^ (2 ^ 16)) ^ 2 ≡ 88 ^ 2 [MOD 239] := s16.pow 2
      _ ≡ 96 [MOD 239] := by norm_num
  have s18 : (2:ℕ) ^ (2 ^ 18) ≡ 134 [MOD 239] := by
    rw [sq_step 17]
    calc ((2:ℕ) ^ (2 ^ 17)) ^ 2 ≡ 96 ^ 2 [MOD 239] := s17.pow 2
      _ ≡ 134 [MOD 239] := by norm_num
  have s19 : (2:ℕ) ^ (2 ^ 19) ≡ 31 [MOD 239] := by
    rw [sq_step 18]
    calc ((2:ℕ) ^ (2 ^ 18)) ^ 2 ≡ 134 ^ 2 [MOD 239] := s18.pow 2
      _ ≡ 31 [MOD 239] := by norm_num
  have s20 : (2:ℕ) ^ (2 ^ 20) ≡ 5 [MOD 239] := by
    rw [sq_step 19]
    calc ((2:ℕ) ^ (2 ^ 19)) ^ 2 ≡ 31 ^ 2 [MOD 239] := s19.pow 2
      _ ≡ 5 [MOD 239] := by norm_num
  exact s20

theorem modEq5_239 (t : ℕ) : (2:ℕ) ^ (2 ^ (20 + 24 * t)) ≡ 5 [MOD 239] := by
  induction t with
  | zero => simpa using base239
  | succ t ih =>
    have e : 20 + 24 * (t + 1) = (20 + 24 * t) + 24 := by ring
    rw [e]
    exact (per239 (j := 20 + 24 * t)).symm.trans ih

theorem dvd239 (j : ℕ) (hj : j % 24 = 20) : 239 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨t, ht⟩ : ∃ t, j = 20 + 24 * t := by
    refine ⟨(j - 20) / 24, ?_⟩
    have := Nat.div_add_mod (j - 20) 24
    omega
  rw [ht]
  have h5 : (2:ℕ) ^ (2 ^ (20 + 24 * t)) ≡ 5 [MOD 239] := modEq5_239 t
  have h0 : (2:ℕ) ^ (2 ^ (20 + 24 * t)) + 234 ≡ 0 [MOD 239] :=
    (h5.add_right 234 |>.trans (by norm_num : (239:ℕ) ≡ 0 [MOD 239]))
  have hplus : (239:ℕ) ∣ 2 ^ (2 ^ (20 + 24 * t)) + 234 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (20 + 24 * t)) := by
    calc (5:ℕ) ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 ^ (20 + 24 * t)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (5:ℕ) ≤ 2 ^ 5 := by norm_num
            _ ≤ 2 ^ (20 + 24 * t) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (239:ℕ) ∣ 2 ^ (2 ^ (20 + 24 * t)) + 234 - 239 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (20 + 24 * t)) + 234 - 239 = 2 ^ (2 ^ (20 + 24 * t)) - 5 := by omega
  rwa [h2] at h1


/-! ### p = 101: the class j ≡ 10 (mod 20) kills `2^(2^j) − 5` -/

/-- Exponent congruence for p = 101: `2^j ≡ 2^(j+20) (mod 100)` for j ≥ 2. -/
theorem exp_mod_100 {j : ℕ} (hj : 2 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 20) [MOD 100] := by
  have h4 : (4:ℕ) ∣ 2 ^ j := by
    refine ⟨2 ^ (j - 2), ?_⟩
    conv_lhs => rw [show j = (j - 2) + 2 by omega]
    rw [pow_add]
    norm_num
    ring
  have h25 : (25:ℕ) ∣ 2 ^ 20 - 1 := by norm_num
  obtain ⟨u, hu⟩ := h4
  obtain ⟨v, hv⟩ := h25
  have hd : (100:ℕ) ∣ 2 ^ j * (2 ^ 20 - 1) := ⟨u * v, by rw [hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 20) = 2 ^ j * 2 ^ 20 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 20) - 2 ^ j = 2 ^ j * (2 ^ 20 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

theorem per101 {j : ℕ} (hj : 2 ≤ j) : (2:ℕ) ^ (2 ^ (j + 20)) ≡ 2 ^ (2 ^ j) [MOD 101] :=
  pow_pow_modEq (M := 100) (by norm_num : (2:ℕ) ^ 100 ≡ 1 [MOD 101]) (exp_mod_100 hj).symm

/-- Base: `2^(2^10) ≡ 5 (mod 101)`. -/
theorem base101 : (2:ℕ) ^ (2 ^ 10) ≡ 5 [MOD 101] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 101] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 101] := by
    rw [sq_step 1]
    calc ((2:ℕ) ^ (2 ^ 1)) ^ 2 ≡ 4 ^ 2 [MOD 101] := s1.pow 2
      _ ≡ 16 [MOD 101] := by norm_num
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 54 [MOD 101] := by
    rw [sq_step 2]
    calc ((2:ℕ) ^ (2 ^ 2)) ^ 2 ≡ 16 ^ 2 [MOD 101] := s2.pow 2
      _ ≡ 54 [MOD 101] := by norm_num
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 88 [MOD 101] := by
    rw [sq_step 3]
    calc ((2:ℕ) ^ (2 ^ 3)) ^ 2 ≡ 54 ^ 2 [MOD 101] := s3.pow 2
      _ ≡ 88 [MOD 101] := by norm_num
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 68 [MOD 101] := by
    rw [sq_step 4]
    calc ((2:ℕ) ^ (2 ^ 4)) ^ 2 ≡ 88 ^ 2 [MOD 101] := s4.pow 2
      _ ≡ 68 [MOD 101] := by norm_num
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 79 [MOD 101] := by
    rw [sq_step 5]
    calc ((2:ℕ) ^ (2 ^ 5)) ^ 2 ≡ 68 ^ 2 [MOD 101] := s5.pow 2
      _ ≡ 79 [MOD 101] := by norm_num
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 80 [MOD 101] := by
    rw [sq_step 6]
    calc ((2:ℕ) ^ (2 ^ 6)) ^ 2 ≡ 79 ^ 2 [MOD 101] := s6.pow 2
      _ ≡ 80 [MOD 101] := by norm_num
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 37 [MOD 101] := by
    rw [sq_step 7]
    calc ((2:ℕ) ^ (2 ^ 7)) ^ 2 ≡ 80 ^ 2 [MOD 101] := s7.pow 2
      _ ≡ 37 [MOD 101] := by norm_num
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 56 [MOD 101] := by
    rw [sq_step 8]
    calc ((2:ℕ) ^ (2 ^ 8)) ^ 2 ≡ 37 ^ 2 [MOD 101] := s8.pow 2
      _ ≡ 56 [MOD 101] := by norm_num
  have s10 : (2:ℕ) ^ (2 ^ 10) ≡ 5 [MOD 101] := by
    rw [sq_step 9]
    calc ((2:ℕ) ^ (2 ^ 9)) ^ 2 ≡ 56 ^ 2 [MOD 101] := s9.pow 2
      _ ≡ 5 [MOD 101] := by norm_num
  exact s10

theorem modEq5_101 (t : ℕ) : (2:ℕ) ^ (2 ^ (10 + 20 * t)) ≡ 5 [MOD 101] := by
  induction t with
  | zero => simpa using base101
  | succ t ih =>
    have e : 10 + 20 * (t + 1) = (10 + 20 * t) + 20 := by ring
    rw [e]
    exact (per101 (by omega)).trans ih

theorem dvd101 (j : ℕ) (hj : j % 20 = 10) : 101 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨t, ht⟩ : ∃ t, j = 10 + 20 * t := by
    refine ⟨(j - 10) / 20, ?_⟩
    have := Nat.div_add_mod (j - 10) 20
    omega
  rw [ht]
  have h5 : (2:ℕ) ^ (2 ^ (10 + 20 * t)) ≡ 5 [MOD 101] := modEq5_101 t
  have h0 : (2:ℕ) ^ (2 ^ (10 + 20 * t)) + 96 ≡ 0 [MOD 101] :=
    (h5.add_right 96 |>.trans (by norm_num : (101:ℕ) ≡ 0 [MOD 101]))
  have hplus : (101:ℕ) ∣ 2 ^ (2 ^ (10 + 20 * t)) + 96 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (10 + 20 * t)) := by
    calc (5:ℕ) ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 ^ (10 + 20 * t)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (5:ℕ) ≤ 2 ^ 5 := by norm_num
            _ ≤ 2 ^ (10 + 20 * t) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (101:ℕ) ∣ 2 ^ (2 ^ (10 + 20 * t)) + 96 - 101 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (10 + 20 * t)) + 96 - 101 = 2 ^ (2 ^ (10 + 20 * t)) - 5 := by omega
  rwa [h2] at h1

/-! ### 2. The three kill classes exclude their indices -/

/-- `j ≡ 10 (mod 20)` is excluded: `101 ∣ 2^(2^j) − 5`, and `2^(2^j) = 106` is impossible. -/
theorem not_kill_101 {j : ℕ} (hj : j % 20 = 10) (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : (101 : ℕ) ∣ 2 ^ (2 ^ j) - 5 := dvd101 j hj
  have heq : 2 ^ (2 ^ j) - 5 = 101 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have h106 : (2 : ℕ) ^ (2 ^ j) = 106 := by omega
  have h53 : (53 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [h106]; norm_num
  have h532 : (53 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h53
  norm_num at h532

/-- `j ≡ 6 (mod 28)` is excluded: `59 ∣ 2^(2^j) − 5`, forcing `2^j = 6`, impossible. -/
theorem not_kill_59 {j : ℕ} (hj : j % 28 = 6) (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : (59 : ℕ) ∣ 2 ^ (2 ^ j) - 5 := dvd59 j hj
  have heq : 2 ^ (2 ^ j) - 5 = 59 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have h64 : (2 : ℕ) ^ (2 ^ j) = 64 := by omega
  have h6 : (2 : ℕ) ^ (2 ^ j) = 2 ^ 6 := by rw [h64]; norm_num
  have hj6 : 2 ^ j = 6 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h6
  have h3 : (3 : ℕ) ∣ 2 ^ j := by rw [hj6]; norm_num
  have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  norm_num at h32

/-- `j ≡ 20 (mod 24)` is excluded: `239 ∣ 2^(2^j) − 5`, and `2^(2^j) = 244` is impossible. -/
theorem not_kill_239 {j : ℕ} (hj : j % 24 = 20) (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : (239 : ℕ) ∣ 2 ^ (2 ^ j) - 5 := dvd239 j hj
  have heq : 2 ^ (2 ^ j) - 5 = 239 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have h244 : (2 : ℕ) ^ (2 ^ j) = 244 := by omega
  have h61 : (61 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [h244]; norm_num
  have h612 : (61 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h61
  norm_num at h612

/-! ### 3. The Fermat-index residual -/

/-- `2^k − 5` prime forces `k ≥ 3`. -/
theorem three_le_of_two_pow_sub_five_prime {k : ℕ} (hp : (2 ^ k - 5).Prime) : 3 ≤ k := by
  have h2 : 2 ≤ 2 ^ k - 5 := hp.two_le
  by_contra h
  push_neg at h
  interval_cases k <;> norm_num at h2

/-- `2^k + 1` prime forces `k = 2^j` (Fermat primes, Mathlib `Nat.pow_of_pow_add_prime`). -/
theorem eq_two_pow_of_two_pow_add_one_prime {k : ℕ} (hk : k ≠ 0)
    (hp : (2 ^ k + 1).Prime) : ∃ j : ℕ, k = 2 ^ j :=
  Nat.pow_of_pow_add_prime (a := 2) (by norm_num) hk hp

/-- A Fermat index whose two numbers are prime lies outside the three kill classes. -/
theorem not_mem_kill {j : ℕ} (h5 : (2 ^ (2 ^ j) - 5).Prime) (h1 : (2 ^ (2 ^ j) + 1).Prime) :
    j % 20 ≠ 10 ∧ j % 28 ≠ 6 ∧ j % 24 ≠ 20 :=
  ⟨fun h => not_kill_101 h h5, fun h => not_kill_59 h h5, fun h => not_kill_239 h h5⟩

/-- **Even residual**: even Fermat indices `j ≥ 2` outside the kill classes with both numbers
prime. -/
def H1 : Prop :=
  {j : ℕ | 2 ≤ j ∧ j % 2 = 0 ∧ j % 20 ≠ 10 ∧ j % 28 ≠ 6 ∧ j % 24 ≠ 20 ∧
    (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite

/-- **Odd residual**: odd Fermat indices `j ≥ 2` outside the kill classes with both numbers
prime. -/
def H2 : Prop :=
  {j : ℕ | 2 ≤ j ∧ j % 2 = 1 ∧ j % 20 ≠ 10 ∧ j % 28 ≠ 6 ∧ j % 24 ≠ 20 ∧
    (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite

/-- The two residuals bound the Fermat-index set. -/
theorem finite_fermat_index_set (h1 : H1) (h2 : H2) :
    {j : ℕ | (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite := by
  refine (h1.union h2).subset ?_
  rintro j ⟨hp5, hp1⟩
  obtain ⟨h20, h28, h24⟩ := not_mem_kill hp5 hp1
  have hj2 : 2 ≤ j := by
    have h3 : 3 ≤ 2 ^ j := three_le_of_two_pow_sub_five_prime hp5
    by_contra h
    push_neg at h
    interval_cases j <;> norm_num at h3
  have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hpar with h | h
  · exact Or.inl ⟨hj2, h, h20, h28, h24, hp5, hp1⟩
  · exact Or.inr ⟨hj2, h, h20, h28, h24, hp5, hp1⟩

/-! ### 4. The reduction -/

/-- **`H3` follows from the two residuals**: `2^k + 1` prime forces `k = 2^j`, so every `k` in the
H3 set is `2^j` for a Fermat index `j` with both numbers prime, and those are finite by H1/H2. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H3 := by
  intro h1 h2
  have hF : {j : ℕ | (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite :=
    finite_fermat_index_set h1 h2
  refine (hF.image (fun j => 2 ^ j)).subset ?_
  rintro k ⟨-, hp5, hp1⟩
  have hk3 : 3 ≤ k := three_le_of_two_pow_sub_five_prime hp5
  have hk0 : k ≠ 0 := by omega
  obtain ⟨j, rfl⟩ := eq_two_pow_of_two_pow_add_one_prime hk0 hp1
  exact ⟨j, ⟨hp5, hp1⟩, rfl⟩

end OMA.R_oeis_a220951_R1_H3_R3
