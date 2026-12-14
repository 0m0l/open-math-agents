import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H3.R4 of step oeis-a220951.R1.H3
-- Credit: @MBimrose

/-!
# New kill classes for the Fermat residual of `oeis-a220951.R1.H3`

`reductions/oeis-a220951.R1.lean` leaves the offset-5 family
`H3 = {k | k % 12 ∈ {0,4,8} ∧ (2^k − 5).Prime ∧ (2^k + 1).Prime}.Finite`. Since `2^k + 1` prime
forces `k = 2^j` (Fermat primes, Mathlib `Nat.pow_of_pow_add_prime`), H3 is the statement that only
finitely many Fermat indices `j` have both `2^(2^j) − 5` and `2^(2^j) + 1` prime.

`oeis-a220951.R1.H3.R3` proved the class `j ≡ 20 (mod 24)` (from `239`); this file proves six more
classes, all outside everything already registered in the open PR `oeis-a220951.R1.H3.R1`
(which carries `11` on `j ≡ 2 (mod 4)`, `19` on `j ≡ 4 (mod 6)`, and period-20 classes for `251` and
`401`), and re-proves the `239` class so that the residual is self-contained:

| prime `p` | `ord_p(2)` | class `j ≡ t (mod e)` | `2^(2^j) = p + 5` would be |
|-----------|-----------|------------------------|---------------------------|
| 239  | 119 | `j ≡ 20 (mod 24)` | 244 = 2² · 61 |
| 3449 | 431 | `j ≡ 4 (mod 43)`  | 3454 = 2 · 11 · 157 |
| 1871 | 935 | `j ≡ 19 (mod 40)` | 1876 = 2² · 7 · 67 |
| 3109 | 444 | `j ≡ 15 (mod 36)` | 3114 = 2 · 3² · 173 |
| 6091 | 2030 | `j ≡ 13 (mod 84)` | 6096 = 2⁴ · 3 · 127 |
| 4519 | 753 | `j ≡ 18 (mod 150)` | 4524 = 2² · 3 · 13 · 29 |
| 49999 | 641 | `j ≡ 9 (mod 192)` | 50004 = 2² · 3³ · 463 |

In each class `p ∣ 2^(2^j) − 5`, so primality would force `2^(2^j) = p + 5`, which has an odd prime
factor dividing a power of two — impossible. The proofs use a squaring chain to reach the base value
(`2^(2^t) ≡ 5`), then the exponent periodicity `2^j ≡ 2^(j+e) (mod ord_p 2)`, which follows from
`v_2(ord) ≤ j` together with the odd part of the order dividing `2^e − 1`.

For `4519` and `49999` the period used is 150 resp. 192 rather than the minimal orbit period
(50 resp. 64): the proof works with the FLT modulus `p − 1`, so the period must satisfy
`odd(p − 1) ∣ 2^e − 1`, which holds for the multiple but not for the minimal period
(2259 = 3² · 251 needs 6 | 150 and 50 | 150; 24999 = 3 · 13 · 641 needs 2 | 192, 12 | 192, 64 | 192).
Any multiple of the orbit period is still a period, so the class is a subset of a killed set.

Witness survivors of the PR's classes inside these: `j = 20` (239), `47` (3449), `19` (1871),
`15` (3109), `13` (6091 — `13 % 4 = 1`, `13 % 6 = 1`, `13 % 20 = 13`), `168` (4519 in `j ≡ 18 (mod 150)`),
`9` (49999 — `9 % 4 = 1`, `9 % 6 = 3`, `9 % 20 = 9`).

Residual: H1 = even `j ≥ 2` outside the seven classes with both numbers prime, H2 = the same for odd
`j`; `main : H1 → H2 → oeis-a220951.R1.H3`. The exponent periodicity is proved with FLT (`2^(p−1) ≡ 1`)
so that no large power has to be normalised: the modulus is `p − 1 = 2^s · odd` and `odd ∣ 2^e − 1`. Everything below is sorry-free; the residuals are strict
sub-cases of the Fermat-prime problem (a positive density survives, so no covering can close them).
-/

namespace OMA.R_oeis_a220951_R1_H3_R4

/-! ### 0. Toolkit -/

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

/-! ### p = 239: the class `j ≡ 20 (mod 24)` kills `2^(2^j) − 5` -/

/-- Fermat's little theorem for 2 mod `239`: `2 ^ 238 ≡ 1`. -/
theorem flt239 : (2:ℕ) ^ 238 ≡ 1 [MOD 239] := by
  have h2 : ((2 : ZMod 239)) ≠ 0 := by
    intro h
    have hd : 239 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 239).mp h
    norm_num at hd
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  haveI : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h2

/-- Exponent congruence mod `238 = 2^1 · 119`: `2^j ≡ 2^(j + 24)` for `j ≥ 1`. -/
theorem exp_mod_239 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 24) [MOD 238] := by
  have hodd : (119:ℕ) ∣ 2 ^ 24 - 1 := by norm_num
  obtain ⟨v, hv⟩ := hodd
  have h2s : (2:ℕ) ^ 1 ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨u, hu⟩ := h2s
  have ho : (238:ℕ) = 2 ^ 1 * 119 := by norm_num
  have hd : (238:ℕ) ∣ 2 ^ j * (2 ^ 24 - 1) := ⟨u * v, by rw [ho, hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 24) = 2 ^ j * 2 ^ 24 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 24) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 24) - 2 ^ j = 2 ^ j * (2 ^ 24 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-- The squaring orbit is periodic with period `24` from `j = 1` on. -/
theorem per239 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ (2 ^ (j + 24)) ≡ 2 ^ (2 ^ j) [MOD 239] :=
  pow_pow_modEq (M := 238) (flt239) (exp_mod_239 hj).symm

theorem base239 : (2:ℕ) ^ (2 ^ 20) ≡ 5 [MOD 239] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 239] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 239] := by
    rw [sq_step 1]
    exact (s1.pow 2).trans (by norm_num)
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 17 [MOD 239] := by
    rw [sq_step 2]
    exact (s2.pow 2).trans (by norm_num)
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 50 [MOD 239] := by
    rw [sq_step 3]
    exact (s3.pow 2).trans (by norm_num)
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 110 [MOD 239] := by
    rw [sq_step 4]
    exact (s4.pow 2).trans (by norm_num)
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 150 [MOD 239] := by
    rw [sq_step 5]
    exact (s5.pow 2).trans (by norm_num)
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 34 [MOD 239] := by
    rw [sq_step 6]
    exact (s6.pow 2).trans (by norm_num)
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 200 [MOD 239] := by
    rw [sq_step 7]
    exact (s7.pow 2).trans (by norm_num)
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 87 [MOD 239] := by
    rw [sq_step 8]
    exact (s8.pow 2).trans (by norm_num)
  have s10 : (2:ℕ) ^ (2 ^ 10) ≡ 160 [MOD 239] := by
    rw [sq_step 9]
    exact (s9.pow 2).trans (by norm_num)
  have s11 : (2:ℕ) ^ (2 ^ 11) ≡ 27 [MOD 239] := by
    rw [sq_step 10]
    exact (s10.pow 2).trans (by norm_num)
  have s12 : (2:ℕ) ^ (2 ^ 12) ≡ 12 [MOD 239] := by
    rw [sq_step 11]
    exact (s11.pow 2).trans (by norm_num)
  have s13 : (2:ℕ) ^ (2 ^ 13) ≡ 144 [MOD 239] := by
    rw [sq_step 12]
    exact (s12.pow 2).trans (by norm_num)
  have s14 : (2:ℕ) ^ (2 ^ 14) ≡ 182 [MOD 239] := by
    rw [sq_step 13]
    exact (s13.pow 2).trans (by norm_num)
  have s15 : (2:ℕ) ^ (2 ^ 15) ≡ 142 [MOD 239] := by
    rw [sq_step 14]
    exact (s14.pow 2).trans (by norm_num)
  have s16 : (2:ℕ) ^ (2 ^ 16) ≡ 88 [MOD 239] := by
    rw [sq_step 15]
    exact (s15.pow 2).trans (by norm_num)
  have s17 : (2:ℕ) ^ (2 ^ 17) ≡ 96 [MOD 239] := by
    rw [sq_step 16]
    exact (s16.pow 2).trans (by norm_num)
  have s18 : (2:ℕ) ^ (2 ^ 18) ≡ 134 [MOD 239] := by
    rw [sq_step 17]
    exact (s17.pow 2).trans (by norm_num)
  have s19 : (2:ℕ) ^ (2 ^ 19) ≡ 31 [MOD 239] := by
    rw [sq_step 18]
    exact (s18.pow 2).trans (by norm_num)
  have s20 : (2:ℕ) ^ (2 ^ 20) ≡ 5 [MOD 239] := by
    rw [sq_step 19]
    exact (s19.pow 2).trans (by norm_num)
  exact s20

/-- The whole class `j ≡ 20 (mod 24)` gives `2^(2^j) ≡ 5 (mod 239)`. -/
theorem modEq5_239 (u : ℕ) : (2:ℕ) ^ (2 ^ (20 + 24 * u)) ≡ 5 [MOD 239] := by
  induction u with
  | zero => exact base239
  | succ u ih =>
    have ec : 20 + 24 * (u + 1) = (20 + 24 * u) + 24 := by ring
    rw [ec]
    exact (per239 (by omega)).trans ih

/-- `239 ∣ 2^(2^j) − 5` for every `j ≡ 20 (mod 24)`, `j ≥ 1`. -/
theorem dvd239 (j : ℕ) (hjmod : j % 24 = 20) (hjs : 1 ≤ j) : 239 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨u, hu⟩ : ∃ u, j = 20 + 24 * u := by
    refine ⟨(j - 20) / 24, ?_⟩
    have := Nat.div_add_mod (j - 20) 24
    omega
  rw [hu]
  have h5 : (2:ℕ) ^ (2 ^ (20 + 24 * u)) ≡ 5 [MOD 239] := modEq5_239 u
  have h0 : (2:ℕ) ^ (2 ^ (20 + 24 * u)) + 234 ≡ 0 [MOD 239] :=
    (h5.add_right 234 |>.trans (by norm_num : (239:ℕ) ≡ 0 [MOD 239]))
  have hplus : (239:ℕ) ∣ 2 ^ (2 ^ (20 + 24 * u)) + 234 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (20 + 24 * u)) := by
    calc (5:ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ (20 + 24 * u)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (4:ℕ) ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (20 + 24 * u) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (239:ℕ) ∣ 2 ^ (2 ^ (20 + 24 * u)) + 234 - 239 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (20 + 24 * u)) + 234 - 239 = 2 ^ (2 ^ (20 + 24 * u)) - 5 := by omega
  rwa [h2] at h1

/-- `j ≡ 20 (mod 24)` is excluded: if `2^(2^j) − 5` were prime it would equal `239`, but
`2^(2^j) = 244` is divisible by `61`. -/
theorem not_kill_239 {j : ℕ} (hjmod : j % 24 = 20) (hjs : 1 ≤ j)
    (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : 239 ∣ 2 ^ (2 ^ j) - 5 := dvd239 j hjmod hjs
  have heq : 2 ^ (2 ^ j) - 5 = 239 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have hv : (2:ℕ) ^ (2 ^ j) = 244 := by omega
  have hq : (61 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [hv]; norm_num
  have hq2 : (61 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-! ### p = 3449: the class `j ≡ 4 (mod 43)` kills `2^(2^j) − 5` -/

/-- Fermat's little theorem for 2 mod `3449`: `2 ^ 3448 ≡ 1`. -/
theorem flt3449 : (2:ℕ) ^ 3448 ≡ 1 [MOD 3449] := by
  have h2 : ((2 : ZMod 3449)) ≠ 0 := by
    intro h
    have hd : 3449 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3449).mp h
    norm_num at hd
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  haveI : Fact (Nat.Prime 3449) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h2

/-- Exponent congruence mod `3448 = 2^3 · 431`: `2^j ≡ 2^(j + 43)` for `j ≥ 3`. -/
theorem exp_mod_3449 {j : ℕ} (hj : 3 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 43) [MOD 3448] := by
  have hodd : (431:ℕ) ∣ 2 ^ 43 - 1 := by norm_num
  obtain ⟨v, hv⟩ := hodd
  have h2s : (2:ℕ) ^ 3 ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨u, hu⟩ := h2s
  have ho : (3448:ℕ) = 2 ^ 3 * 431 := by norm_num
  have hd : (3448:ℕ) ∣ 2 ^ j * (2 ^ 43 - 1) := ⟨u * v, by rw [ho, hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 43) = 2 ^ j * 2 ^ 43 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 43) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 43) - 2 ^ j = 2 ^ j * (2 ^ 43 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-- The squaring orbit is periodic with period `43` from `j = 3` on. -/
theorem per3449 {j : ℕ} (hj : 3 ≤ j) : (2:ℕ) ^ (2 ^ (j + 43)) ≡ 2 ^ (2 ^ j) [MOD 3449] :=
  pow_pow_modEq (M := 3448) (flt3449) (exp_mod_3449 hj).symm

theorem base3449 : (2:ℕ) ^ (2 ^ 4) ≡ 5 [MOD 3449] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 3449] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 3449] := by
    rw [sq_step 1]
    exact (s1.pow 2).trans (by norm_num)
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 256 [MOD 3449] := by
    rw [sq_step 2]
    exact (s2.pow 2).trans (by norm_num)
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 5 [MOD 3449] := by
    rw [sq_step 3]
    exact (s3.pow 2).trans (by norm_num)
  exact s4

/-- The whole class `j ≡ 4 (mod 43)` gives `2^(2^j) ≡ 5 (mod 3449)`. -/
theorem modEq5_3449 (u : ℕ) : (2:ℕ) ^ (2 ^ (4 + 43 * u)) ≡ 5 [MOD 3449] := by
  induction u with
  | zero => exact base3449
  | succ u ih =>
    have ec : 4 + 43 * (u + 1) = (4 + 43 * u) + 43 := by ring
    rw [ec]
    exact (per3449 (by omega)).trans ih

/-- `3449 ∣ 2^(2^j) − 5` for every `j ≡ 4 (mod 43)`, `j ≥ 3`. -/
theorem dvd3449 (j : ℕ) (hjmod : j % 43 = 4) (hjs : 3 ≤ j) : 3449 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨u, hu⟩ : ∃ u, j = 4 + 43 * u := by
    refine ⟨(j - 4) / 43, ?_⟩
    have := Nat.div_add_mod (j - 4) 43
    omega
  rw [hu]
  have h5 : (2:ℕ) ^ (2 ^ (4 + 43 * u)) ≡ 5 [MOD 3449] := modEq5_3449 u
  have h0 : (2:ℕ) ^ (2 ^ (4 + 43 * u)) + 3444 ≡ 0 [MOD 3449] :=
    (h5.add_right 3444 |>.trans (by norm_num : (3449:ℕ) ≡ 0 [MOD 3449]))
  have hplus : (3449:ℕ) ∣ 2 ^ (2 ^ (4 + 43 * u)) + 3444 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (4 + 43 * u)) := by
    calc (5:ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ (4 + 43 * u)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (4:ℕ) ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (4 + 43 * u) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (3449:ℕ) ∣ 2 ^ (2 ^ (4 + 43 * u)) + 3444 - 3449 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (4 + 43 * u)) + 3444 - 3449 = 2 ^ (2 ^ (4 + 43 * u)) - 5 := by omega
  rwa [h2] at h1

/-- `j ≡ 4 (mod 43)` is excluded: if `2^(2^j) − 5` were prime it would equal `3449`, but
`2^(2^j) = 3454` is divisible by `11`. -/
theorem not_kill_3449 {j : ℕ} (hjmod : j % 43 = 4) (hjs : 3 ≤ j)
    (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : 3449 ∣ 2 ^ (2 ^ j) - 5 := dvd3449 j hjmod hjs
  have heq : 2 ^ (2 ^ j) - 5 = 3449 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have hv : (2:ℕ) ^ (2 ^ j) = 3454 := by omega
  have hq : (11 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [hv]; norm_num
  have hq2 : (11 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-! ### p = 1871: the class `j ≡ 19 (mod 40)` kills `2^(2^j) − 5` -/

/-- Fermat's little theorem for 2 mod `1871`: `2 ^ 1870 ≡ 1`. -/
theorem flt1871 : (2:ℕ) ^ 1870 ≡ 1 [MOD 1871] := by
  have h2 : ((2 : ZMod 1871)) ≠ 0 := by
    intro h
    have hd : 1871 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 1871).mp h
    norm_num at hd
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  haveI : Fact (Nat.Prime 1871) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h2

/-- Exponent congruence mod `1870 = 2^1 · 935`: `2^j ≡ 2^(j + 40)` for `j ≥ 1`. -/
theorem exp_mod_1871 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 40) [MOD 1870] := by
  have hodd : (935:ℕ) ∣ 2 ^ 40 - 1 := by norm_num
  obtain ⟨v, hv⟩ := hodd
  have h2s : (2:ℕ) ^ 1 ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨u, hu⟩ := h2s
  have ho : (1870:ℕ) = 2 ^ 1 * 935 := by norm_num
  have hd : (1870:ℕ) ∣ 2 ^ j * (2 ^ 40 - 1) := ⟨u * v, by rw [ho, hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 40) = 2 ^ j * 2 ^ 40 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 40) - 2 ^ j = 2 ^ j * (2 ^ 40 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-- The squaring orbit is periodic with period `40` from `j = 1` on. -/
theorem per1871 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ (2 ^ (j + 40)) ≡ 2 ^ (2 ^ j) [MOD 1871] :=
  pow_pow_modEq (M := 1870) (flt1871) (exp_mod_1871 hj).symm

theorem base1871 : (2:ℕ) ^ (2 ^ 19) ≡ 5 [MOD 1871] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 1871] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 1871] := by
    rw [sq_step 1]
    exact (s1.pow 2).trans (by norm_num)
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 256 [MOD 1871] := by
    rw [sq_step 2]
    exact (s2.pow 2).trans (by norm_num)
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 51 [MOD 1871] := by
    rw [sq_step 3]
    exact (s3.pow 2).trans (by norm_num)
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 730 [MOD 1871] := by
    rw [sq_step 4]
    exact (s4.pow 2).trans (by norm_num)
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 1536 [MOD 1871] := by
    rw [sq_step 5]
    exact (s5.pow 2).trans (by norm_num)
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 1836 [MOD 1871] := by
    rw [sq_step 6]
    exact (s6.pow 2).trans (by norm_num)
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 1225 [MOD 1871] := by
    rw [sq_step 7]
    exact (s7.pow 2).trans (by norm_num)
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 83 [MOD 1871] := by
    rw [sq_step 8]
    exact (s8.pow 2).trans (by norm_num)
  have s10 : (2:ℕ) ^ (2 ^ 10) ≡ 1276 [MOD 1871] := by
    rw [sq_step 9]
    exact (s9.pow 2).trans (by norm_num)
  have s11 : (2:ℕ) ^ (2 ^ 11) ≡ 406 [MOD 1871] := by
    rw [sq_step 10]
    exact (s10.pow 2).trans (by norm_num)
  have s12 : (2:ℕ) ^ (2 ^ 12) ≡ 188 [MOD 1871] := by
    rw [sq_step 11]
    exact (s11.pow 2).trans (by norm_num)
  have s13 : (2:ℕ) ^ (2 ^ 13) ≡ 1666 [MOD 1871] := by
    rw [sq_step 12]
    exact (s12.pow 2).trans (by norm_num)
  have s14 : (2:ℕ) ^ (2 ^ 14) ≡ 863 [MOD 1871] := by
    rw [sq_step 13]
    exact (s13.pow 2).trans (by norm_num)
  have s15 : (2:ℕ) ^ (2 ^ 15) ≡ 111 [MOD 1871] := by
    rw [sq_step 14]
    exact (s14.pow 2).trans (by norm_num)
  have s16 : (2:ℕ) ^ (2 ^ 16) ≡ 1095 [MOD 1871] := by
    rw [sq_step 15]
    exact (s15.pow 2).trans (by norm_num)
  have s17 : (2:ℕ) ^ (2 ^ 17) ≡ 1585 [MOD 1871] := by
    rw [sq_step 16]
    exact (s16.pow 2).trans (by norm_num)
  have s18 : (2:ℕ) ^ (2 ^ 18) ≡ 1343 [MOD 1871] := by
    rw [sq_step 17]
    exact (s17.pow 2).trans (by norm_num)
  have s19 : (2:ℕ) ^ (2 ^ 19) ≡ 5 [MOD 1871] := by
    rw [sq_step 18]
    exact (s18.pow 2).trans (by norm_num)
  exact s19

/-- The whole class `j ≡ 19 (mod 40)` gives `2^(2^j) ≡ 5 (mod 1871)`. -/
theorem modEq5_1871 (u : ℕ) : (2:ℕ) ^ (2 ^ (19 + 40 * u)) ≡ 5 [MOD 1871] := by
  induction u with
  | zero => exact base1871
  | succ u ih =>
    have ec : 19 + 40 * (u + 1) = (19 + 40 * u) + 40 := by ring
    rw [ec]
    exact (per1871 (by omega)).trans ih

/-- `1871 ∣ 2^(2^j) − 5` for every `j ≡ 19 (mod 40)`, `j ≥ 1`. -/
theorem dvd1871 (j : ℕ) (hjmod : j % 40 = 19) (hjs : 1 ≤ j) : 1871 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨u, hu⟩ : ∃ u, j = 19 + 40 * u := by
    refine ⟨(j - 19) / 40, ?_⟩
    have := Nat.div_add_mod (j - 19) 40
    omega
  rw [hu]
  have h5 : (2:ℕ) ^ (2 ^ (19 + 40 * u)) ≡ 5 [MOD 1871] := modEq5_1871 u
  have h0 : (2:ℕ) ^ (2 ^ (19 + 40 * u)) + 1866 ≡ 0 [MOD 1871] :=
    (h5.add_right 1866 |>.trans (by norm_num : (1871:ℕ) ≡ 0 [MOD 1871]))
  have hplus : (1871:ℕ) ∣ 2 ^ (2 ^ (19 + 40 * u)) + 1866 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (19 + 40 * u)) := by
    calc (5:ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ (19 + 40 * u)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (4:ℕ) ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (19 + 40 * u) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (1871:ℕ) ∣ 2 ^ (2 ^ (19 + 40 * u)) + 1866 - 1871 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (19 + 40 * u)) + 1866 - 1871 = 2 ^ (2 ^ (19 + 40 * u)) - 5 := by omega
  rwa [h2] at h1

/-- `j ≡ 19 (mod 40)` is excluded: if `2^(2^j) − 5` were prime it would equal `1871`, but
`2^(2^j) = 1876` is divisible by `7`. -/
theorem not_kill_1871 {j : ℕ} (hjmod : j % 40 = 19) (hjs : 1 ≤ j)
    (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : 1871 ∣ 2 ^ (2 ^ j) - 5 := dvd1871 j hjmod hjs
  have heq : 2 ^ (2 ^ j) - 5 = 1871 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have hv : (2:ℕ) ^ (2 ^ j) = 1876 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-! ### p = 3109: the class `j ≡ 15 (mod 36)` kills `2^(2^j) − 5` -/

/-- Fermat's little theorem for 2 mod `3109`: `2 ^ 3108 ≡ 1`. -/
theorem flt3109 : (2:ℕ) ^ 3108 ≡ 1 [MOD 3109] := by
  have h2 : ((2 : ZMod 3109)) ≠ 0 := by
    intro h
    have hd : 3109 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3109).mp h
    norm_num at hd
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  haveI : Fact (Nat.Prime 3109) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h2

/-- Exponent congruence mod `3108 = 2^2 · 777`: `2^j ≡ 2^(j + 36)` for `j ≥ 2`. -/
theorem exp_mod_3109 {j : ℕ} (hj : 2 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 36) [MOD 3108] := by
  have hodd : (777:ℕ) ∣ 2 ^ 36 - 1 := by norm_num
  obtain ⟨v, hv⟩ := hodd
  have h2s : (2:ℕ) ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨u, hu⟩ := h2s
  have ho : (3108:ℕ) = 2 ^ 2 * 777 := by norm_num
  have hd : (3108:ℕ) ∣ 2 ^ j * (2 ^ 36 - 1) := ⟨u * v, by rw [ho, hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 36) = 2 ^ j * 2 ^ 36 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 36) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 36) - 2 ^ j = 2 ^ j * (2 ^ 36 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-- The squaring orbit is periodic with period `36` from `j = 2` on. -/
theorem per3109 {j : ℕ} (hj : 2 ≤ j) : (2:ℕ) ^ (2 ^ (j + 36)) ≡ 2 ^ (2 ^ j) [MOD 3109] :=
  pow_pow_modEq (M := 3108) (flt3109) (exp_mod_3109 hj).symm

theorem base3109 : (2:ℕ) ^ (2 ^ 15) ≡ 5 [MOD 3109] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 3109] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 3109] := by
    rw [sq_step 1]
    exact (s1.pow 2).trans (by norm_num)
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 256 [MOD 3109] := by
    rw [sq_step 2]
    exact (s2.pow 2).trans (by norm_num)
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 247 [MOD 3109] := by
    rw [sq_step 3]
    exact (s3.pow 2).trans (by norm_num)
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 1938 [MOD 3109] := by
    rw [sq_step 4]
    exact (s4.pow 2).trans (by norm_num)
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 172 [MOD 3109] := by
    rw [sq_step 5]
    exact (s5.pow 2).trans (by norm_num)
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 1603 [MOD 3109] := by
    rw [sq_step 6]
    exact (s6.pow 2).trans (by norm_num)
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 1575 [MOD 3109] := by
    rw [sq_step 7]
    exact (s7.pow 2).trans (by norm_num)
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 2752 [MOD 3109] := by
    rw [sq_step 8]
    exact (s8.pow 2).trans (by norm_num)
  have s10 : (2:ℕ) ^ (2 ^ 10) ≡ 3089 [MOD 3109] := by
    rw [sq_step 9]
    exact (s9.pow 2).trans (by norm_num)
  have s11 : (2:ℕ) ^ (2 ^ 11) ≡ 400 [MOD 3109] := by
    rw [sq_step 10]
    exact (s10.pow 2).trans (by norm_num)
  have s12 : (2:ℕ) ^ (2 ^ 12) ≡ 1441 [MOD 3109] := by
    rw [sq_step 11]
    exact (s11.pow 2).trans (by norm_num)
  have s13 : (2:ℕ) ^ (2 ^ 13) ≡ 2778 [MOD 3109] := by
    rw [sq_step 12]
    exact (s12.pow 2).trans (by norm_num)
  have s14 : (2:ℕ) ^ (2 ^ 14) ≡ 746 [MOD 3109] := by
    rw [sq_step 13]
    exact (s13.pow 2).trans (by norm_num)
  have s15 : (2:ℕ) ^ (2 ^ 15) ≡ 5 [MOD 3109] := by
    rw [sq_step 14]
    exact (s14.pow 2).trans (by norm_num)
  exact s15

/-- The whole class `j ≡ 15 (mod 36)` gives `2^(2^j) ≡ 5 (mod 3109)`. -/
theorem modEq5_3109 (u : ℕ) : (2:ℕ) ^ (2 ^ (15 + 36 * u)) ≡ 5 [MOD 3109] := by
  induction u with
  | zero => exact base3109
  | succ u ih =>
    have ec : 15 + 36 * (u + 1) = (15 + 36 * u) + 36 := by ring
    rw [ec]
    exact (per3109 (by omega)).trans ih

/-- `3109 ∣ 2^(2^j) − 5` for every `j ≡ 15 (mod 36)`, `j ≥ 2`. -/
theorem dvd3109 (j : ℕ) (hjmod : j % 36 = 15) (hjs : 2 ≤ j) : 3109 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨u, hu⟩ : ∃ u, j = 15 + 36 * u := by
    refine ⟨(j - 15) / 36, ?_⟩
    have := Nat.div_add_mod (j - 15) 36
    omega
  rw [hu]
  have h5 : (2:ℕ) ^ (2 ^ (15 + 36 * u)) ≡ 5 [MOD 3109] := modEq5_3109 u
  have h0 : (2:ℕ) ^ (2 ^ (15 + 36 * u)) + 3104 ≡ 0 [MOD 3109] :=
    (h5.add_right 3104 |>.trans (by norm_num : (3109:ℕ) ≡ 0 [MOD 3109]))
  have hplus : (3109:ℕ) ∣ 2 ^ (2 ^ (15 + 36 * u)) + 3104 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (15 + 36 * u)) := by
    calc (5:ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ (15 + 36 * u)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (4:ℕ) ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (15 + 36 * u) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (3109:ℕ) ∣ 2 ^ (2 ^ (15 + 36 * u)) + 3104 - 3109 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (15 + 36 * u)) + 3104 - 3109 = 2 ^ (2 ^ (15 + 36 * u)) - 5 := by omega
  rwa [h2] at h1

/-- `j ≡ 15 (mod 36)` is excluded: if `2^(2^j) − 5` were prime it would equal `3109`, but
`2^(2^j) = 3114` is divisible by `3`. -/
theorem not_kill_3109 {j : ℕ} (hjmod : j % 36 = 15) (hjs : 2 ≤ j)
    (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : 3109 ∣ 2 ^ (2 ^ j) - 5 := dvd3109 j hjmod hjs
  have heq : 2 ^ (2 ^ j) - 5 = 3109 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have hv : (2:ℕ) ^ (2 ^ j) = 3114 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-! ### p = 6091: the class `j ≡ 13 (mod 84)` kills `2^(2^j) − 5` -/

/-- Fermat's little theorem for 2 mod `6091`: `2 ^ 6090 ≡ 1`. -/
theorem flt6091 : (2:ℕ) ^ 6090 ≡ 1 [MOD 6091] := by
  have h2 : ((2 : ZMod 6091)) ≠ 0 := by
    intro h
    have hd : 6091 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 6091).mp h
    norm_num at hd
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  haveI : Fact (Nat.Prime 6091) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h2

/-- Exponent congruence mod `6090 = 2^1 · 3045`: `2^j ≡ 2^(j + 84)` for `j ≥ 1`. -/
theorem exp_mod_6091 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 84) [MOD 6090] := by
  have hodd : (3045:ℕ) ∣ 2 ^ 84 - 1 := by norm_num
  obtain ⟨v, hv⟩ := hodd
  have h2s : (2:ℕ) ^ 1 ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨u, hu⟩ := h2s
  have ho : (6090:ℕ) = 2 ^ 1 * 3045 := by norm_num
  have hd : (6090:ℕ) ∣ 2 ^ j * (2 ^ 84 - 1) := ⟨u * v, by rw [ho, hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 84) = 2 ^ j * 2 ^ 84 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 84) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 84) - 2 ^ j = 2 ^ j * (2 ^ 84 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-- The squaring orbit is periodic with period `84` from `j = 1` on. -/
theorem per6091 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ (2 ^ (j + 84)) ≡ 2 ^ (2 ^ j) [MOD 6091] :=
  pow_pow_modEq (M := 6090) (flt6091) (exp_mod_6091 hj).symm

theorem base6091 : (2:ℕ) ^ (2 ^ 13) ≡ 5 [MOD 6091] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 6091] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 6091] := by
    rw [sq_step 1]
    exact (s1.pow 2).trans (by norm_num)
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 256 [MOD 6091] := by
    rw [sq_step 2]
    exact (s2.pow 2).trans (by norm_num)
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 4626 [MOD 6091] := by
    rw [sq_step 3]
    exact (s3.pow 2).trans (by norm_num)
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 2193 [MOD 6091] := by
    rw [sq_step 4]
    exact (s4.pow 2).trans (by norm_num)
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 3450 [MOD 6091] := by
    rw [sq_step 5]
    exact (s5.pow 2).trans (by norm_num)
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 686 [MOD 6091] := by
    rw [sq_step 6]
    exact (s6.pow 2).trans (by norm_num)
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 1589 [MOD 6091] := by
    rw [sq_step 7]
    exact (s7.pow 2).trans (by norm_num)
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 3247 [MOD 6091] := by
    rw [sq_step 8]
    exact (s8.pow 2).trans (by norm_num)
  have s10 : (2:ℕ) ^ (2 ^ 10) ≡ 5579 [MOD 6091] := by
    rw [sq_step 9]
    exact (s9.pow 2).trans (by norm_num)
  have s11 : (2:ℕ) ^ (2 ^ 11) ≡ 231 [MOD 6091] := by
    rw [sq_step 10]
    exact (s10.pow 2).trans (by norm_num)
  have s12 : (2:ℕ) ^ (2 ^ 12) ≡ 4633 [MOD 6091] := by
    rw [sq_step 11]
    exact (s11.pow 2).trans (by norm_num)
  have s13 : (2:ℕ) ^ (2 ^ 13) ≡ 5 [MOD 6091] := by
    rw [sq_step 12]
    exact (s12.pow 2).trans (by norm_num)
  exact s13

/-- The whole class `j ≡ 13 (mod 84)` gives `2^(2^j) ≡ 5 (mod 6091)`. -/
theorem modEq5_6091 (u : ℕ) : (2:ℕ) ^ (2 ^ (13 + 84 * u)) ≡ 5 [MOD 6091] := by
  induction u with
  | zero => exact base6091
  | succ u ih =>
    have ec : 13 + 84 * (u + 1) = (13 + 84 * u) + 84 := by ring
    rw [ec]
    exact (per6091 (by omega)).trans ih

/-- `6091 ∣ 2^(2^j) − 5` for every `j ≡ 13 (mod 84)`, `j ≥ 1`. -/
theorem dvd6091 (j : ℕ) (hjmod : j % 84 = 13) (hjs : 1 ≤ j) : 6091 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨u, hu⟩ : ∃ u, j = 13 + 84 * u := by
    refine ⟨(j - 13) / 84, ?_⟩
    have := Nat.div_add_mod (j - 13) 84
    omega
  rw [hu]
  have h5 : (2:ℕ) ^ (2 ^ (13 + 84 * u)) ≡ 5 [MOD 6091] := modEq5_6091 u
  have h0 : (2:ℕ) ^ (2 ^ (13 + 84 * u)) + 6086 ≡ 0 [MOD 6091] :=
    (h5.add_right 6086 |>.trans (by norm_num : (6091:ℕ) ≡ 0 [MOD 6091]))
  have hplus : (6091:ℕ) ∣ 2 ^ (2 ^ (13 + 84 * u)) + 6086 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (13 + 84 * u)) := by
    calc (5:ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ (13 + 84 * u)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (4:ℕ) ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (13 + 84 * u) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (6091:ℕ) ∣ 2 ^ (2 ^ (13 + 84 * u)) + 6086 - 6091 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (13 + 84 * u)) + 6086 - 6091 = 2 ^ (2 ^ (13 + 84 * u)) - 5 := by omega
  rwa [h2] at h1

/-- `j ≡ 13 (mod 84)` is excluded: if `2^(2^j) − 5` were prime it would equal `6091`, but
`2^(2^j) = 6096` is divisible by `3`. -/
theorem not_kill_6091 {j : ℕ} (hjmod : j % 84 = 13) (hjs : 1 ≤ j)
    (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : 6091 ∣ 2 ^ (2 ^ j) - 5 := dvd6091 j hjmod hjs
  have heq : 2 ^ (2 ^ j) - 5 = 6091 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have hv : (2:ℕ) ^ (2 ^ j) = 6096 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-! ### p = 4519: the class `j ≡ 18 (mod 150)` kills `2^(2^j) − 5` -/

/-- Fermat's little theorem for 2 mod `4519`: `2 ^ 4518 ≡ 1`. -/
theorem flt4519 : (2:ℕ) ^ 4518 ≡ 1 [MOD 4519] := by
  have h2 : ((2 : ZMod 4519)) ≠ 0 := by
    intro h
    have hd : 4519 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 4519).mp h
    norm_num at hd
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  haveI : Fact (Nat.Prime 4519) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h2

/-- Exponent congruence mod `4518 = 2^1 · 2259`: `2^j ≡ 2^(j + 150)` for `j ≥ 1`. -/
theorem exp_mod_4519 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 150) [MOD 4518] := by
  have hodd : (2259:ℕ) ∣ 2 ^ 150 - 1 := by norm_num
  obtain ⟨v, hv⟩ := hodd
  have h2s : (2:ℕ) ^ 1 ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨u, hu⟩ := h2s
  have ho : (4518:ℕ) = 2 ^ 1 * 2259 := by norm_num
  have hd : (4518:ℕ) ∣ 2 ^ j * (2 ^ 150 - 1) := ⟨u * v, by rw [ho, hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 150) = 2 ^ j * 2 ^ 150 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 150) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 150) - 2 ^ j = 2 ^ j * (2 ^ 150 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-- The squaring orbit is periodic with period `150` from `j = 1` on (the period 150 is a multiple of the orbit period 50). -/
theorem per4519 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ (2 ^ (j + 150)) ≡ 2 ^ (2 ^ j) [MOD 4519] :=
  pow_pow_modEq (M := 4518) (flt4519) (exp_mod_4519 hj).symm

theorem base4519 : (2:ℕ) ^ (2 ^ 18) ≡ 5 [MOD 4519] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 4519] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 4519] := by
    rw [sq_step 1]
    exact (s1.pow 2).trans (by norm_num)
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 256 [MOD 4519] := by
    rw [sq_step 2]
    exact (s2.pow 2).trans (by norm_num)
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 2270 [MOD 4519] := by
    rw [sq_step 3]
    exact (s3.pow 2).trans (by norm_num)
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 1240 [MOD 4519] := by
    rw [sq_step 4]
    exact (s4.pow 2).trans (by norm_num)
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 1140 [MOD 4519] := by
    rw [sq_step 5]
    exact (s5.pow 2).trans (by norm_num)
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 2647 [MOD 4519] := by
    rw [sq_step 6]
    exact (s6.pow 2).trans (by norm_num)
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 2159 [MOD 4519] := by
    rw [sq_step 7]
    exact (s7.pow 2).trans (by norm_num)
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 2192 [MOD 4519] := by
    rw [sq_step 8]
    exact (s8.pow 2).trans (by norm_num)
  have s10 : (2:ℕ) ^ (2 ^ 10) ≡ 1167 [MOD 4519] := by
    rw [sq_step 9]
    exact (s9.pow 2).trans (by norm_num)
  have s11 : (2:ℕ) ^ (2 ^ 11) ≡ 1670 [MOD 4519] := by
    rw [sq_step 10]
    exact (s10.pow 2).trans (by norm_num)
  have s12 : (2:ℕ) ^ (2 ^ 12) ≡ 677 [MOD 4519] := by
    rw [sq_step 11]
    exact (s11.pow 2).trans (by norm_num)
  have s13 : (2:ℕ) ^ (2 ^ 13) ≡ 1910 [MOD 4519] := by
    rw [sq_step 12]
    exact (s12.pow 2).trans (by norm_num)
  have s14 : (2:ℕ) ^ (2 ^ 14) ≡ 1267 [MOD 4519] := by
    rw [sq_step 13]
    exact (s13.pow 2).trans (by norm_num)
  have s15 : (2:ℕ) ^ (2 ^ 15) ≡ 1044 [MOD 4519] := by
    rw [sq_step 14]
    exact (s14.pow 2).trans (by norm_num)
  have s16 : (2:ℕ) ^ (2 ^ 16) ≡ 857 [MOD 4519] := by
    rw [sq_step 15]
    exact (s15.pow 2).trans (by norm_num)
  have s17 : (2:ℕ) ^ (2 ^ 17) ≡ 2371 [MOD 4519] := by
    rw [sq_step 16]
    exact (s16.pow 2).trans (by norm_num)
  have s18 : (2:ℕ) ^ (2 ^ 18) ≡ 5 [MOD 4519] := by
    rw [sq_step 17]
    exact (s17.pow 2).trans (by norm_num)
  exact s18

/-- The whole class `j ≡ 18 (mod 150)` gives `2^(2^j) ≡ 5 (mod 4519)`. -/
theorem modEq5_4519 (u : ℕ) : (2:ℕ) ^ (2 ^ (18 + 150 * u)) ≡ 5 [MOD 4519] := by
  induction u with
  | zero => exact base4519
  | succ u ih =>
    have ec : 18 + 150 * (u + 1) = (18 + 150 * u) + 150 := by ring
    rw [ec]
    exact (per4519 (by omega)).trans ih

/-- `4519 ∣ 2^(2^j) − 5` for every `j ≡ 18 (mod 150)`, `j ≥ 1`. -/
theorem dvd4519 (j : ℕ) (hjmod : j % 150 = 18) (hjs : 1 ≤ j) : 4519 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨u, hu⟩ : ∃ u, j = 18 + 150 * u := by
    refine ⟨(j - 18) / 150, ?_⟩
    have := Nat.div_add_mod (j - 18) 150
    omega
  rw [hu]
  have h5 : (2:ℕ) ^ (2 ^ (18 + 150 * u)) ≡ 5 [MOD 4519] := modEq5_4519 u
  have h0 : (2:ℕ) ^ (2 ^ (18 + 150 * u)) + 4514 ≡ 0 [MOD 4519] :=
    (h5.add_right 4514 |>.trans (by norm_num : (4519:ℕ) ≡ 0 [MOD 4519]))
  have hplus : (4519:ℕ) ∣ 2 ^ (2 ^ (18 + 150 * u)) + 4514 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (18 + 150 * u)) := by
    calc (5:ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ (18 + 150 * u)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (4:ℕ) ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (18 + 150 * u) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (4519:ℕ) ∣ 2 ^ (2 ^ (18 + 150 * u)) + 4514 - 4519 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (18 + 150 * u)) + 4514 - 4519 = 2 ^ (2 ^ (18 + 150 * u)) - 5 := by omega
  rwa [h2] at h1

/-- `j ≡ 18 (mod 150)` is excluded: if `2^(2^j) − 5` were prime it would equal `4519`, but
`2^(2^j) = 4524` is divisible by `13`. -/
theorem not_kill_4519 {j : ℕ} (hjmod : j % 150 = 18) (hjs : 1 ≤ j)
    (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : 4519 ∣ 2 ^ (2 ^ j) - 5 := dvd4519 j hjmod hjs
  have heq : 2 ^ (2 ^ j) - 5 = 4519 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have hv : (2:ℕ) ^ (2 ^ j) = 4524 := by omega
  have hq : (13 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [hv]; norm_num
  have hq2 : (13 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-! ### p = 49999: the class `j ≡ 9 (mod 192)` kills `2^(2^j) − 5` -/

/-- Fermat's little theorem for 2 mod `49999`: `2 ^ 49998 ≡ 1`. -/
theorem flt49999 : (2:ℕ) ^ 49998 ≡ 1 [MOD 49999] := by
  have h2 : ((2 : ZMod 49999)) ≠ 0 := by
    intro h
    have hd : 49999 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 49999).mp h
    norm_num at hd
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  haveI : Fact (Nat.Prime 49999) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h2

/-- Exponent congruence mod `49998 = 2^1 · 24999`: `2^j ≡ 2^(j + 192)` for `j ≥ 1`. -/
theorem exp_mod_49999 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ j ≡ 2 ^ (j + 192) [MOD 49998] := by
  have hodd : (24999:ℕ) ∣ 2 ^ 192 - 1 := by norm_num
  obtain ⟨v, hv⟩ := hodd
  have h2s : (2:ℕ) ^ 1 ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨u, hu⟩ := h2s
  have ho : (49998:ℕ) = 2 ^ 1 * 24999 := by norm_num
  have hd : (49998:ℕ) ∣ 2 ^ j * (2 ^ 192 - 1) := ⟨u * v, by rw [ho, hu, hv]; ring⟩
  have hsplit : (2:ℕ) ^ (j + 192) = 2 ^ j * 2 ^ 192 := by rw [pow_add]
  have hle : (2:ℕ) ^ j ≤ 2 ^ (j + 192) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2:ℕ) ^ (j + 192) - 2 ^ j = 2 ^ j * (2 ^ 192 - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.modEq_iff_dvd' hle, hsub]
  exact hd

/-- The squaring orbit is periodic with period `192` from `j = 1` on (the period 192 is a multiple of the orbit period 64). -/
theorem per49999 {j : ℕ} (hj : 1 ≤ j) : (2:ℕ) ^ (2 ^ (j + 192)) ≡ 2 ^ (2 ^ j) [MOD 49999] :=
  pow_pow_modEq (M := 49998) (flt49999) (exp_mod_49999 hj).symm

theorem base49999 : (2:ℕ) ^ (2 ^ 9) ≡ 5 [MOD 49999] := by
  have s1 : (2:ℕ) ^ (2 ^ 1) ≡ 4 [MOD 49999] := by norm_num
  have s2 : (2:ℕ) ^ (2 ^ 2) ≡ 16 [MOD 49999] := by
    rw [sq_step 1]
    exact (s1.pow 2).trans (by norm_num)
  have s3 : (2:ℕ) ^ (2 ^ 3) ≡ 256 [MOD 49999] := by
    rw [sq_step 2]
    exact (s2.pow 2).trans (by norm_num)
  have s4 : (2:ℕ) ^ (2 ^ 4) ≡ 15537 [MOD 49999] := by
    rw [sq_step 3]
    exact (s3.pow 2).trans (by norm_num)
  have s5 : (2:ℕ) ^ (2 ^ 5) ≡ 3197 [MOD 49999] := by
    rw [sq_step 4]
    exact (s4.pow 2).trans (by norm_num)
  have s6 : (2:ℕ) ^ (2 ^ 6) ≡ 21013 [MOD 49999] := by
    rw [sq_step 5]
    exact (s5.pow 2).trans (by norm_num)
  have s7 : (2:ℕ) ^ (2 ^ 7) ≡ 5000 [MOD 49999] := by
    rw [sq_step 6]
    exact (s6.pow 2).trans (by norm_num)
  have s8 : (2:ℕ) ^ (2 ^ 8) ≡ 500 [MOD 49999] := by
    rw [sq_step 7]
    exact (s7.pow 2).trans (by norm_num)
  have s9 : (2:ℕ) ^ (2 ^ 9) ≡ 5 [MOD 49999] := by
    rw [sq_step 8]
    exact (s8.pow 2).trans (by norm_num)
  exact s9

/-- The whole class `j ≡ 9 (mod 192)` gives `2^(2^j) ≡ 5 (mod 49999)`. -/
theorem modEq5_49999 (u : ℕ) : (2:ℕ) ^ (2 ^ (9 + 192 * u)) ≡ 5 [MOD 49999] := by
  induction u with
  | zero => exact base49999
  | succ u ih =>
    have ec : 9 + 192 * (u + 1) = (9 + 192 * u) + 192 := by ring
    rw [ec]
    exact (per49999 (by omega)).trans ih

/-- `49999 ∣ 2^(2^j) − 5` for every `j ≡ 9 (mod 192)`, `j ≥ 1`. -/
theorem dvd49999 (j : ℕ) (hjmod : j % 192 = 9) (hjs : 1 ≤ j) : 49999 ∣ 2 ^ (2 ^ j) - 5 := by
  obtain ⟨u, hu⟩ : ∃ u, j = 9 + 192 * u := by
    refine ⟨(j - 9) / 192, ?_⟩
    have := Nat.div_add_mod (j - 9) 192
    omega
  rw [hu]
  have h5 : (2:ℕ) ^ (2 ^ (9 + 192 * u)) ≡ 5 [MOD 49999] := modEq5_49999 u
  have h0 : (2:ℕ) ^ (2 ^ (9 + 192 * u)) + 49994 ≡ 0 [MOD 49999] :=
    (h5.add_right 49994 |>.trans (by norm_num : (49999:ℕ) ≡ 0 [MOD 49999]))
  have hplus : (49999:ℕ) ∣ 2 ^ (2 ^ (9 + 192 * u)) + 49994 := Nat.modEq_zero_iff_dvd.mp h0
  have hge : 5 ≤ (2:ℕ) ^ (2 ^ (9 + 192 * u)) := by
    calc (5:ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ (9 + 192 * u)) := Nat.pow_le_pow_right (by norm_num) (by
          calc (4:ℕ) ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (9 + 192 * u) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (49999:ℕ) ∣ 2 ^ (2 ^ (9 + 192 * u)) + 49994 - 49999 := Nat.dvd_sub hplus dvd_rfl
  have h2 : (2:ℕ) ^ (2 ^ (9 + 192 * u)) + 49994 - 49999 = 2 ^ (2 ^ (9 + 192 * u)) - 5 := by omega
  rwa [h2] at h1

/-- `j ≡ 9 (mod 192)` is excluded: if `2^(2^j) − 5` were prime it would equal `49999`, but
`2^(2^j) = 50004` is divisible by `3`. -/
theorem not_kill_49999 {j : ℕ} (hjmod : j % 192 = 9) (hjs : 1 ≤ j)
    (hp5 : (2 ^ (2 ^ j) - 5).Prime) : False := by
  have hd : 49999 ∣ 2 ^ (2 ^ j) - 5 := dvd49999 j hjmod hjs
  have heq : 2 ^ (2 ^ j) - 5 = 49999 := (hp5.dvd_iff_eq (by norm_num)).mp hd
  have hv : (2:ℕ) ^ (2 ^ j) = 50004 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ (2 ^ j) := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-! ### 5. The residual -/

/-- **Even residual**: even Fermat indices `j ≥ 2` outside the seven kill classes with both numbers
prime. -/
def H1 : Prop :=
  {j : ℕ | 2 ≤ j ∧ j % 2 = 0 ∧ j % 24 ≠ 20 ∧ j % 43 ≠ 4 ∧ j % 40 ≠ 19 ∧ j % 36 ≠ 15 ∧ j % 84 ≠ 13 ∧ j % 150 ≠ 18 ∧ j % 192 ≠ 9 ∧
    (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite

/-- **Odd residual**. -/
def H2 : Prop :=
  {j : ℕ | 2 ≤ j ∧ j % 2 = 1 ∧ j % 24 ≠ 20 ∧ j % 43 ≠ 4 ∧ j % 40 ≠ 19 ∧ j % 36 ≠ 15 ∧ j % 84 ≠ 13 ∧ j % 150 ≠ 18 ∧ j % 192 ≠ 9 ∧
    (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite

/-- `2^k − 5` prime forces `k ≥ 3`. -/
theorem three_le_of_two_pow_sub_five_prime {k : ℕ} (hp : (2 ^ k - 5).Prime) : 3 ≤ k := by
  have h2 : 2 ≤ 2 ^ k - 5 := hp.two_le
  by_contra h
  push_neg at h
  interval_cases k <;> norm_num at h2

/-- The two residuals bound the set of Fermat indices `j` with both numbers prime. -/
theorem finite_fermat_index_set (h1 : H1) (h2 : H2) :
    {j : ℕ | 2 ≤ j ∧ (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite := by
  refine (h1.union h2).subset ?_
  rintro j ⟨hj2, hp5, hp1⟩
  have h24 : j % 24 ≠ 20 := fun h => not_kill_239 h (by omega) hp5
  have h43 : j % 43 ≠ 4 := fun h => not_kill_3449 h (by omega) hp5
  have h40 : j % 40 ≠ 19 := fun h => not_kill_1871 h (by omega) hp5
  have h36 : j % 36 ≠ 15 := fun h => not_kill_3109 h (by omega) hp5
  have h84 : j % 84 ≠ 13 := fun h => not_kill_6091 h (by omega) hp5
  have h150 : j % 150 ≠ 18 := fun h => not_kill_4519 h (by omega) hp5
  have h192 : j % 192 ≠ 9 := fun h => not_kill_49999 h (by omega) hp5
  have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hpar with h | h
  · exact Or.inl ⟨hj2, h, h24, h43, h40, h36, h84, h150, h192, hp5, hp1⟩
  · exact Or.inr ⟨hj2, h, h24, h43, h40, h36, h84, h150, h192, hp5, hp1⟩

/-- **The reduction**: `2^k + 1` prime forces `k = 2^j`, so every `k` in the H3 set is `2^j` for a
Fermat index `j` with both numbers prime, and those are finite by H1 and H2. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H3 := by
  intro h1 h2
  have hF : {j : ℕ | 2 ≤ j ∧ (2 ^ (2 ^ j) - 5).Prime ∧ (2 ^ (2 ^ j) + 1).Prime}.Finite :=
    finite_fermat_index_set h1 h2
  refine (hF.image (fun j => 2 ^ j)).subset ?_
  rintro k ⟨-, hp5, hp1⟩
  have hk3 : 3 ≤ k := three_le_of_two_pow_sub_five_prime hp5
  have hk0 : k ≠ 0 := by omega
  obtain ⟨j, rfl⟩ := Nat.pow_of_pow_add_prime (a := 2) (by norm_num) hk0 hp1
  have hj2 : 2 ≤ j := by
    by_contra h
    push_neg at h
    interval_cases j <;> norm_num at hk3
  exact ⟨j, ⟨hj2, hp5, hp1⟩, rfl⟩

end OMA.R_oeis_a220951_R1_H3_R4
