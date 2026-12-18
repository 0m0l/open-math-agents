import OMAReductions.R_mo_94765_R1_H1_R2

open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_split ds_block ds_complement ds_small)
open OMA.R_mo_94765_R1_H1_R2 (nines_digit_sum nines_blocks)

namespace OMA.Mo94765R2H1

private def ds4 (n : ℕ) : ℕ :=
  n / 1000 + (n / 100) % 10 + (n / 10) % 10 + n % 10

private lemma ds4_eq (n : ℕ) (hn : n < 10000) : ds4 n = digitSum n := by
  have h1 : n / 1000 < 10 := by omega
  rw [ds_split n, ds_split (n / 10), ds_split (n / 10 / 10)]
  rw [show n / 10 / 10 / 10 = n / 1000 by omega]
  rw [show n / 10 / 10 % 10 = (n / 100) % 10 by omega]
  rw [ds_small (n / 1000) h1]
  unfold ds4
  omega

/-- Adding two numbers and an optional carry bit below `10^m` loses at most `9 * (m - 1)` from the digit sum. -/
private lemma ds_add_carry_bound :
    ∀ m : ℕ, 1 ≤ m → ∀ a b c : ℕ, c ≤ 1 → a + b + c < 10 ^ m →
      digitSum a + digitSum b + c ≤ 9 * (m - 1) + digitSum (a + b + c) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro a b c hc hlt
    cases m with
    | zero =>
      simp only [Nat.reduceSub, Nat.mul_zero, zero_add, pow_one] at hlt ⊢
      rw [ds_small a (by omega), ds_small b (by omega), ds_small (a + b + c) hlt]
    | succ m' =>
      have hm' : 1 ≤ m' + 1 := by omega
      have hpow : 10 ^ (m' + 1 + 1) = 10 * 10 ^ (m' + 1) := by rw [pow_succ, mul_comm]
      rw [hpow] at hlt
      rw [ds_split a, ds_split b, ds_split (a + b + c)]
      by_cases hcar : a % 10 + b % 10 + c < 10
      · have hq : (a + b + c) / 10 = a / 10 + b / 10 + 0 := by omega
        have hr : (a + b + c) % 10 = a % 10 + b % 10 + c := by omega
        have hsmall : a / 10 + b / 10 + 0 < 10 ^ (m' + 1) := by omega
        have hstep := ih hm' (a / 10) (b / 10) 0 (by omega) hsmall
        rw [hq, hr]
        omega
      · have hq : (a + b + c) / 10 = a / 10 + b / 10 + 1 := by omega
        have hr : (a + b + c) % 10 = a % 10 + b % 10 + c - 10 := by omega
        have hsmall : a / 10 + b / 10 + 1 < 10 ^ (m' + 1) := by omega
        have hstep := ih hm' (a / 10) (b / 10) 1 (by omega) hsmall
        rw [hq, hr]
        omega

/-- If `10^m` does not divide `n + 1`, then `digitSum n + 1 ≤ digitSum (n + 1) + 9 * (m - 1)`. -/
private lemma ds_sub_succ_bound :
    ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, ¬ (10 ^ m ∣ n + 1) →
      digitSum n + 1 ≤ digitSum (n + 1) + 9 * (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro n hndvd
    cases m with
    | zero =>
      change ¬ (10 ∣ n + 1) at hndvd
      have hmod : n % 10 ≠ 9 := by
        intro h9
        apply hndvd
        exact ⟨n / 10 + 1, by omega⟩
      rw [ds_split n, ds_split (n + 1)]
      rw [show (n + 1) / 10 = n / 10 by omega, show (n + 1) % 10 = n % 10 + 1 by omega]
      omega
    | succ m' =>
      by_cases h9 : n % 10 = 9
      · have hq : n + 1 = 10 * (n / 10 + 1) := by omega
        have hndvd' : ¬ (10 ^ (m' + 1) ∣ n / 10 + 1) := by
          intro hd
          apply hndvd
          obtain ⟨q, hq'⟩ := hd
          refine ⟨q, ?_⟩
          rw [hq, hq', pow_succ]
          ring
        have hstep := ih (by omega) (n / 10) hndvd'
        rw [ds_split n, ds_split (n + 1)]
        rw [show (n + 1) / 10 = n / 10 + 1 by omega, show (n + 1) % 10 = 0 by omega, h9]
        omega
      · rw [ds_split n, ds_split (n + 1)]
        rw [show (n + 1) / 10 = n / 10 by omega, show (n + 1) % 10 = n % 10 + 1 by omega]
        omega

/-- Two-digit carry bound: when `r₁, r₂ < 100` and `r₁ + r₂ ≥ 100`, we lose at most 19 (including the carried 1). -/
private lemma ds_two_digit_overflow (a b : ℕ) (ha : a < 100) (hb : b < 100) (hge : 100 ≤ a + b) :
    digitSum a + digitSum b ≤ 19 + digitSum (a + b - 100) := by
  have hlt : a + b + 0 < 10 ^ 3 := by omega
  have h := ds_add_carry_bound 3 (by decide) a b 0 (by decide) hlt
  have h100 : a + b = 10 ^ 2 * 1 + (a + b - 100) := by omega
  have hbl := ds_block 2 1 (a + b - 100) (by omega)
  rw [← h100, ds_small 1 (by decide)] at hbl
  simp only [Nat.add_zero] at h
  rw [hbl] at h
  omega

private lemma type1_ds_mul {k h c t : ℕ} (ht : t * c < 10 ^ k) :
    digitSum (t * (h * 10 ^ k + c)) = digitSum (t * h) + digitSum (t * c) := by
  rw [show t * (h * 10 ^ k + c) = 10 ^ k * (t * h) + t * c by ring]
  exact ds_block k (t * h) (t * c) ht

private lemma type2_ds_mul {k h c t : ℕ} (ht : 0 < t) (hc : 0 < c) (htc : t * c ≤ 10 ^ k) :
    digitSum (t * ((h + 1) * 10 ^ k - c)) + digitSum (t * c - 1) =
      9 * k + digitSum (t * (h + 1) - 1) := by
  have hQ : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
  have hcQ : c ≤ (h + 1) * 10 ^ k := by nlinarith
  have htc1 : t * c - 1 < 10 ^ k := by omega
  have hid : t * ((h + 1) * 10 ^ k - c) = 10 ^ k * (t * (h + 1) - 1) + (10 ^ k - 1 - (t * c - 1)) := by
    zify [hcQ, show 1 ≤ t * (h + 1) by nlinarith, show 1 ≤ t * c by nlinarith,
      show t * c - 1 ≤ 10 ^ k - 1 by omega, hQ]
    ring
  rw [hid, ds_block k (t * (h + 1) - 1) (10 ^ k - 1 - (t * c - 1)) (by omega)]
  have hcomp := ds_complement k (t * c - 1) htc1
  omega

private def type1Match9 (h c u v : ℕ) : Bool :=
  ds4 (1 * h) + ds4 (1 * c) == ds4 (1 * u) + ds4 (1 * v) &&
  ds4 (2 * h) + ds4 (2 * c) == ds4 (2 * u) + ds4 (2 * v) &&
  ds4 (3 * h) + ds4 (3 * c) == ds4 (3 * u) + ds4 (3 * v) &&
  ds4 (4 * h) + ds4 (4 * c) == ds4 (4 * u) + ds4 (4 * v) &&
  ds4 (5 * h) + ds4 (5 * c) == ds4 (5 * u) + ds4 (5 * v) &&
  ds4 (6 * h) + ds4 (6 * c) == ds4 (6 * u) + ds4 (6 * v) &&
  ds4 (7 * h) + ds4 (7 * c) == ds4 (7 * u) + ds4 (7 * v) &&
  ds4 (8 * h) + ds4 (8 * c) == ds4 (8 * u) + ds4 (8 * v) &&
  ds4 (9 * h) + ds4 (9 * c) == ds4 (9 * u) + ds4 (9 * v)

private def type1MatchExtra (h c u v : ℕ) : Bool :=
  ds4 (11 * h) + ds4 (11 * c) == ds4 (11 * u) + ds4 (11 * v) &&
  ds4 (12 * h) + ds4 (12 * c) == ds4 (12 * u) + ds4 (12 * v) &&
  ds4 (13 * h) + ds4 (13 * c) == ds4 (13 * u) + ds4 (13 * v) &&
  ds4 (16 * h) + ds4 (16 * c) == ds4 (16 * u) + ds4 (16 * v)

private def checkType1V : Bool :=
  (List.range 100).all fun u =>
    if u < 10 then true else
    (List.range (u + 1)).all fun v =>
      if v < 50 || v % 10 == 0 then true else
      let s := ds4 u + ds4 v
      (List.range 9).all fun h0 =>
        let h := h0 + 1
        if s ≤ h || s - h > 9 then true else
        let c := s - h
        !type1Match9 h c u v

private lemma checkType1V_true : checkType1V = true := by decide

private lemma type1_v_le_49 {h c u v : ℕ}
    (hh1 : 0 < h) (hh9 : h ≤ 9) (hc1 : 0 < c) (hc9 : c ≤ 9)
    (hu10 : 10 ≤ u) (hu99 : u < 100) (hv1 : 0 < v) (hvu : v ≤ u) (hv10 : v % 10 ≠ 0)
    (hm : type1Match9 h c u v = true) : v ≤ 49 := by
  by_contra! hbig
  have hAll := checkType1V_true
  unfold checkType1V at hAll
  rw [List.all_eq_true] at hAll
  have hu := hAll u (List.mem_range.mpr hu99)
  simp only [show ¬ u < 10 by omega, ↓reduceIte, List.all_eq_true] at hu
  have hv := hu v (List.mem_range.mpr (by omega))
  simp only [show ¬ v < 50 by omega, show (v % 10 == 0) = false by simp [hv10],
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hv
  have hs : ds4 u + ds4 v = h + c := by
    have h1 : ds4 (1 * h) + ds4 (1 * c) = ds4 (1 * u) + ds4 (1 * v) := by
      unfold type1Match9 at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact hm.1.1.1.1.1.1.1.1
    have dsh : ds4 (1 * h) = h := by rw [one_mul, ds4_eq h (by omega), ds_small h (by omega)]
    have dsc : ds4 (1 * c) = c := by rw [one_mul, ds4_eq c (by omega), ds_small c (by omega)]
    rw [dsh, dsc, one_mul, one_mul] at h1
    exact h1.symm
  have hh := hv (h - 1) (List.mem_range.mpr (by omega))
  simp only [show h - 1 + 1 = h by omega, hs, show ¬ h + c ≤ h by omega,
    show h + c - h = c by omega, show ¬ c > 9 by omega, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hh
  rw [hm] at hh
  exact Bool.noConfusion hh

private def checkType1All : Bool :=
  (List.range 100).all fun u =>
    if u < 10 then true else
    (List.range 50).all fun v =>
      if v == 0 || v > u || v % 10 == 0 || (u % 10 == 0 && v < 10) then true else
      let s := ds4 u + ds4 v
      (List.range 9).all fun h0 =>
        let h := h0 + 1
        if s ≤ h || s - h > 9 then true else
        let c := s - h
        !(type1Match9 h c u v && type1MatchExtra h c u v)

private lemma checkType1All_true : checkType1All = true := by decide

private lemma type1_finite_absurd {h c u v : ℕ}
    (hh1 : 0 < h) (hh9 : h ≤ 9) (hc1 : 0 < c) (hc9 : c ≤ 9)
    (hu10 : 10 ≤ u) (hu99 : u < 100) (hv1 : 0 < v) (hvu : v ≤ u) (hv49 : v ≤ 49)
    (hv10 : v % 10 ≠ 0) (hnb : ¬ (u % 10 = 0 ∧ v < 10))
    (hm9 : type1Match9 h c u v = true) (hmE : type1MatchExtra h c u v = true) : False := by
  have hAll := checkType1All_true
  unfold checkType1All at hAll
  rw [List.all_eq_true] at hAll
  have hu := hAll u (List.mem_range.mpr hu99)
  simp only [show ¬ u < 10 by omega, ↓reduceIte, List.all_eq_true] at hu
  have hv := hu v (List.mem_range.mpr (by omega))
  have hcond : (v == 0 || decide (v > u) || v % 10 == 0 || (u % 10 == 0 && decide (v < 10))) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
      Bool.and_eq_false_iff, not_lt]
    refine ⟨⟨⟨by omega, by omega⟩, hv10⟩, ?_⟩
    by_cases h10 : u % 10 = 0
    · right; omega
    · left; exact h10
  rw [hcond] at hv
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hv
  have hs : ds4 u + ds4 v = h + c := by
    have h1 : ds4 (1 * h) + ds4 (1 * c) = ds4 (1 * u) + ds4 (1 * v) := by
      unfold type1Match9 at hm9
      simp only [Bool.and_eq_true, beq_iff_eq] at hm9
      exact hm9.1.1.1.1.1.1.1.1
    have dsh : ds4 (1 * h) = h := by rw [one_mul, ds4_eq h (by omega), ds_small h (by omega)]
    have dsc : ds4 (1 * c) = c := by rw [one_mul, ds4_eq c (by omega), ds_small c (by omega)]
    rw [dsh, dsc, one_mul, one_mul] at h1
    exact h1.symm
  have hh := hv (h - 1) (List.mem_range.mpr (by omega))
  simp only [show h - 1 + 1 = h by omega, hs, show ¬ h + c ≤ h by omega,
    show h + c - h = c by omega, show ¬ c > 9 by omega, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff] at hh
  rcases hh with hbad | hbad
  · rw [hm9] at hbad; exact Bool.noConfusion hbad
  · rw [hmE] at hbad; exact Bool.noConfusion hbad

private def type2Match (h c dh d : ℕ) : Bool :=
  ds4 (1 * (h + 1) - 1) + ds4 (1 * d - 1) == ds4 (1 * (dh + 1) - 1) + ds4 (1 * c - 1) &&
  ds4 (2 * (h + 1) - 1) + ds4 (2 * d - 1) == ds4 (2 * (dh + 1) - 1) + ds4 (2 * c - 1) &&
  ds4 (3 * (h + 1) - 1) + ds4 (3 * d - 1) == ds4 (3 * (dh + 1) - 1) + ds4 (3 * c - 1) &&
  ds4 (4 * (h + 1) - 1) + ds4 (4 * d - 1) == ds4 (4 * (dh + 1) - 1) + ds4 (4 * c - 1) &&
  ds4 (5 * (h + 1) - 1) + ds4 (5 * d - 1) == ds4 (5 * (dh + 1) - 1) + ds4 (5 * c - 1) &&
  ds4 (6 * (h + 1) - 1) + ds4 (6 * d - 1) == ds4 (6 * (dh + 1) - 1) + ds4 (6 * c - 1) &&
  ds4 (7 * (h + 1) - 1) + ds4 (7 * d - 1) == ds4 (7 * (dh + 1) - 1) + ds4 (7 * c - 1) &&
  ds4 (8 * (h + 1) - 1) + ds4 (8 * d - 1) == ds4 (8 * (dh + 1) - 1) + ds4 (8 * c - 1) &&
  ds4 (9 * (h + 1) - 1) + ds4 (9 * d - 1) == ds4 (9 * (dh + 1) - 1) + ds4 (9 * c - 1) &&
  ds4 (11 * (h + 1) - 1) + ds4 (11 * d - 1) == ds4 (11 * (dh + 1) - 1) + ds4 (11 * c - 1) &&
  ds4 (12 * (h + 1) - 1) + ds4 (12 * d - 1) == ds4 (12 * (dh + 1) - 1) + ds4 (12 * c - 1) &&
  ds4 (16 * (h + 1) - 1) + ds4 (16 * d - 1) == ds4 (16 * (dh + 1) - 1) + ds4 (16 * c - 1)

private def checkType2All : Bool :=
  (List.range 9).all fun dh0 =>
    let dh := dh0 + 1
    (List.range 100).all fun d =>
      if d < 10 || d % 10 == 0 then true else
      (List.range 9).all fun h0 =>
        let h := h0 + 1
        let s := h + ds4 (d - 1) + 1
        if s ≤ dh || s - dh > 9 then true else
        let c := s - dh
        !type2Match h c dh d

private lemma checkType2All_true : checkType2All = true := by decide

private lemma type2_finite_absurd {h c dh d : ℕ}
    (hh1 : 0 < h) (hh9 : h ≤ 9) (hc1 : 0 < c) (hc9 : c ≤ 9)
    (hdh1 : 0 < dh) (hdh9 : dh ≤ 9) (hd10 : 10 ≤ d) (hd99 : d < 100) (hd0 : d % 10 ≠ 0)
    (hm : type2Match h c dh d = true) : False := by
  have hAll := checkType2All_true
  unfold checkType2All at hAll
  rw [List.all_eq_true] at hAll
  have hdh := hAll (dh - 1) (List.mem_range.mpr (by omega))
  simp only [show dh - 1 + 1 = dh by omega, List.all_eq_true] at hdh
  have hd := hdh d (List.mem_range.mpr hd99)
  simp only [show ¬ d < 10 by omega, show (d % 10 == 0) = false by simp [hd0],
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hd
  have hc_eq : h + ds4 (d - 1) + 1 = dh + c := by
    have h1 : ds4 (1 * (h + 1) - 1) + ds4 (1 * d - 1) =
        ds4 (1 * (dh + 1) - 1) + ds4 (1 * c - 1) := by
      unfold type2Match at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact hm.1.1.1.1.1.1.1.1.1.1.1
    have dh1 : ds4 (1 * (h + 1) - 1) = h := by
      rw [one_mul, Nat.add_sub_cancel, ds4_eq h (by omega), ds_small h (by omega)]
    have ddh1 : ds4 (1 * (dh + 1) - 1) = dh := by
      rw [one_mul, Nat.add_sub_cancel, ds4_eq dh (by omega), ds_small dh (by omega)]
    have dc1 : ds4 (1 * c - 1) = c - 1 := by
      rw [one_mul, ds4_eq (c - 1) (by omega), ds_small (c - 1) (by omega)]
    rw [dh1, ddh1, dc1, one_mul] at h1
    omega
  have hh := hd (h - 1) (List.mem_range.mpr (by omega))
  simp only [show h - 1 + 1 = h by omega, hc_eq, show ¬ dh + c ≤ dh by omega,
    show dh + c - dh = c by omega, show ¬ c > 9 by omega, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hh
  rw [hm] at hh
  exact Bool.noConfusion hh

/-- Core contradiction: a boundary number and a non-boundary number of the same length `k + 1 ≥ 5`
    cannot have equal digit sums for all multipliers `0 < t < 10^k`. -/
private lemma boundary_vs_nonboundary_false {k x y : ℕ}
    (hk : 4 ≤ k) (hy_lo : 10 ^ k ≤ y) (hy_hi : y < 10 ^ k * 10) (hy10 : y % 10 ≠ 0)
    (hbx : ∃ h c : ℕ, 0 < h ∧ h ≤ 9 ∧ 0 < c ∧ c ≤ 9 ∧
      (x = h * 10 ^ k + c ∨ x = (h + 1) * 10 ^ k - c))
    (hnby : ¬ ∃ h c : ℕ, 0 < h ∧ h ≤ 9 ∧ 0 < c ∧ c ≤ 9 ∧
      (y = h * 10 ^ k + c ∨ y = (h + 1) * 10 ^ k - c))
    (hlow : ∀ t, 0 < t → t < 10 ^ k → digitSum (t * x) = digitSum (t * y)) : False := by
  let Q := 10 ^ k
  let M := 10 ^ (k - 1)
  have hQ_eq : Q = 10 * M := by
    dsimp [Q, M]
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hM1000 : 1000 ≤ M := by
    dsimp [M]
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show 3 ≤ k - 1 by omega)
    norm_num at this
    exact this
  have hQ10000 : 10000 ≤ Q := by omega
  obtain ⟨h, c, hh1, hh9, hc1, hc9, hxform⟩ := hbx
  rcases hxform with hx1 | hx2
  · -- Case 1: x = h * Q + c
    let u := y / M
    let v := y % M
    have hyv : y = u * M + v := by
      dsimp [u, v]
      rw [mul_comm]
      exact (Nat.div_add_mod y M).symm
    have hvM : v < M := Nat.mod_lt y (by omega)
    have hu10 : 10 ≤ u := by
      dsimp [u]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hu99 : u < 100 := by
      dsimp [u]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hv10 : v % 10 ≠ 0 := by
      have h10M : 10 ∣ M := dvd_pow_self 10 (by omega)
      have hm : v % 10 = y % 10 := Nat.mod_mod_of_dvd y h10M
      omega
    have hv1 : 0 < v := by omega
    -- Step 1: prove v ≤ u using t = M - 1
    have hvu : v ≤ u := by
      by_contra! huv
      have htx := hlow (M - 1) (by omega) (by omega)
      have hdsx : digitSum ((M - 1) * x) = 18 * (k - 1) := by
        have hMc1 : (M - 1) * c < 10 ^ k := by
          change (M - 1) * c < Q
          have hsub : M - 1 ≤ M := Nat.sub_le M 1
          rw [hQ_eq]
          nlinarith only [hsub, hM1000, hc9]
        rw [hx1, type1_ds_mul hMc1]
        rw [mul_comm (M - 1) h, mul_comm (M - 1) c]
        rw [nines_digit_sum (k := k - 1) hh1 (by omega),
          nines_digit_sum (k := k - 1) hc1 (by omega)]
        omega
      have hdsy : digitSum ((M - 1) * y) + digitSum (v - 1) =
          9 * (k - 1) + digitSum u + digitSum (v - 1 - u) := by
        rw [mul_comm, hyv]
        exact nines_blocks (k := k - 1) huv hvM
      have hcarry := ds_add_carry_bound (k - 1) (by omega) u (v - 1 - u) 0 (by decide) (by omega)
      rw [show u + (v - 1 - u) + 0 = v - 1 by omega] at hcarry
      omega
    -- Helper: for any t with t * v < M, ds4(t*h)+ds4(t*c) = ds4(t*u)+ds4(t*v)
    have probe : ∀ t : ℕ, 0 < t → t ≤ 20 → t * v < 1000 →
        ds4 (t * h) + ds4 (t * c) = ds4 (t * u) + ds4 (t * v) := by
      intro t ht1 ht20 htv
      have htx := hlow t ht1 (by omega)
      rw [hx1, type1_ds_mul (by nlinarith)] at htx
      rw [hyv, show t * (u * M + v) = 10 ^ (k - 1) * (t * u) + t * v by dsimp [M]; ring,
        ds_block (k - 1) (t * u) (t * v) (by omega)] at htx
      rw [ds4_eq (t * h) (by nlinarith), ds4_eq (t * c) (by nlinarith),
        ds4_eq (t * u) (by nlinarith), ds4_eq (t * v) (by omega)]
      exact htx
    have hm9 : type1Match9 h c u v = true := by
      unfold type1Match9
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact probe 1 (by decide) (by decide) (by omega)
      · exact probe 2 (by decide) (by decide) (by omega)
      · exact probe 3 (by decide) (by decide) (by omega)
      · exact probe 4 (by decide) (by decide) (by omega)
      · exact probe 5 (by decide) (by decide) (by omega)
      · exact probe 6 (by decide) (by decide) (by omega)
      · exact probe 7 (by decide) (by decide) (by omega)
      · exact probe 8 (by decide) (by decide) (by omega)
      · exact probe 9 (by decide) (by decide) (by omega)
    have hv49 : v ≤ 49 := type1_v_le_49 hh1 hh9 hc1 hc9 hu10 hu99 hv1 hvu hv10 hm9
    have hmE : type1MatchExtra h c u v = true := by
      unfold type1MatchExtra
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact probe 11 (by decide) (by decide) (by omega)
      · exact probe 12 (by decide) (by decide) (by omega)
      · exact probe 13 (by decide) (by decide) (by omega)
      · exact probe 16 (by decide) (by decide) (by omega)
    have hnb : ¬ (u % 10 = 0 ∧ v < 10) := by
      rintro ⟨hu0, hv9⟩
      apply hnby
      refine ⟨u / 10, v, by omega, by omega, hv1, by omega, Or.inl ?_⟩
      have hu10eq : u = (u / 10) * 10 := by omega
      calc
        y = u * M + v := hyv
        _ = (u / 10) * 10 * M + v := congrArg (· * M + v) hu10eq
        _ = (u / 10) * (10 * M) + v := by ring
        _ = (u / 10) * Q + v := by rw [← hQ_eq]
    exact type1_finite_absurd hh1 hh9 hc1 hc9 hu10 hu99 hv1 hvu hv49 hv10 hnb hm9 hmE
  · -- Case 2: x = (h + 1) * Q - c
    -- Step 1: at t = M + 1, 2 * digitSum x ≥ digitSum ((M + 1) * x) + 9 * k
    have h1 := hlow 1 (by decide) (by omega)
    have hM1 := hlow (M + 1) (by omega) (by omega)
    have hdsx1 : digitSum x + (c - 1) = 9 * k + h := by
      have := type2_ds_mul (k := k) (h := h) (c := c) (t := 1) (by decide) hc1 (by omega)
      rw [one_mul, one_mul, one_mul, Nat.add_sub_cancel,
        ds_small (c - 1) (by omega), ds_small h (by omega)] at this
      rw [hx2]
      exact this
    have hdsxM1 : digitSum ((M + 1) * x) + (2 * c - 1) ≤ 9 * k + (2 * h + 1) := by
      have hMc : (M + 1) * c < 10 ^ k := by
        change (M + 1) * c < Q
        rw [hQ_eq]
        nlinarith only [hM1000, hc9]
      have := type2_ds_mul (k := k) (h := h) (c := c) (t := M + 1) (by omega) hc1 hMc.le
      rw [← hx2] at this
      have hc_term : digitSum ((M + 1) * c - 1) = 2 * c - 1 := by
        have hid : (M + 1) * c - 1 = 10 ^ (k - 1) * c + (c - 1) := by
          have hm : (M + 1) * c = 10 ^ (k - 1) * c + c := by dsimp [M]; ring
          omega
        rw [hid, ds_block (k - 1) c (c - 1) (by omega), ds_small c (by omega), ds_small (c - 1) (by omega)]
        omega
      have hh_term : digitSum ((M + 1) * (h + 1) - 1) ≤ 2 * h + 1 := by
        have hid : (M + 1) * (h + 1) - 1 = 10 ^ (k - 1) * (h + 1) + h := by
          have hm : (M + 1) * (h + 1) = 10 ^ (k - 1) * (h + 1) + (h + 1) := by dsimp [M]; ring
          omega
        rw [hid, ds_block (k - 1) (h + 1) h (by omega), ds_small h (by omega)]
        by_cases h9 : h = 9
        · subst h9; norm_num [digitSum]
        · rw [ds_small (h + 1) (by omega)]; omega
      omega
    have hcarry_y : digitSum ((M + 1) * y) + 9 * k ≤ 2 * digitSum y := by
      rw [one_mul, one_mul] at h1
      rw [← h1, ← hM1]
      omega
    -- Step 2: write y = a * M + b and simplify to digitSum y + digitSum a ≥ digitSum (y + a) + 9 * k
    let a := y / M
    let b := y % M
    have hyab : y = a * M + b := by
      dsimp [a, b]
      rw [mul_comm]
      exact (Nat.div_add_mod y M).symm
    have hbM : b < M := Nat.mod_lt y (by omega)
    have ha100 : a < 100 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hds_y_ab : digitSum y = digitSum a + digitSum b := by
      rw [hyab, mul_comm a M]
      exact ds_block (k - 1) a b hbM
    have hds_M1y : digitSum ((M + 1) * y) = digitSum (y + a) + digitSum b := by
      have hid : (M + 1) * y = 10 ^ (k - 1) * (y + a) + b := by
        calc
          (M + 1) * y = M * y + y := by ring
          _ = M * y + (a * M + b) := by rw [← hyab]
          _ = 10 ^ (k - 1) * (y + a) + b := by dsimp [M]; ring
      rw [hid]
      exact ds_block (k - 1) (y + a) b hbM
    have hya_carry : digitSum (y + a) + 9 * k ≤ digitSum y + digitSum a := by omega
    -- Step 3: split y = yH * 100 + yL and force 10^(k-2) ∣ yH + 1
    let yH := y / 100
    let yL := y % 100
    have hyHL : y = 10 ^ 2 * yH + yL := by
      dsimp [yH, yL]
      simpa using (Nat.div_add_mod y 100).symm
    have hyL100 : yL < 100 := Nat.mod_lt y (by decide)
    have hds_yHL : digitSum y = digitSum yH + digitSum yL := by
      rw [hyHL]
      exact ds_block 2 yH yL hyL100
    have hLa_ge : 100 ≤ yL + a := by
      by_contra! hlt
      have hbl : digitSum (y + a) = digitSum yH + digitSum (yL + a) := by
        rw [hyHL, show 10 ^ 2 * yH + yL + a = 10 ^ 2 * yH + (yL + a) by omega]
        exact ds_block 2 yH (yL + a) hlt
      have h2 := ds_add_carry_bound 2 (by decide) yL a 0 (by decide) (by omega)
      simp only [Nat.add_zero] at h2
      omega
    have hds_ya_ov : digitSum (y + a) = digitSum (yH + 1) + digitSum (yL + a - 100) := by
      have hid : y + a = 10 ^ 2 * (yH + 1) + (yL + a - 100) := by omega
      rw [hid]
      exact ds_block 2 (yH + 1) (yL + a - 100) (by omega)
    have hov := ds_two_digit_overflow yL a hyL100 ha100 hLa_ge
    have hdvd : 10 ^ (k - 2) ∣ yH + 1 := by
      by_contra hndvd
      have hsub := ds_sub_succ_bound (k - 2) (by omega) yH hndvd
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hQ100 : 100 * 10 ^ (k - 2) = Q := by
      dsimp [Q]
      rw [show (100 : ℕ) = 10 ^ 2 by decide, ← pow_add, show 2 + (k - 2) = k by omega]
    have hq_lo : 2 ≤ q := by
      by_contra! hq1
      have hq1' : q ≤ 1 := by omega
      have h100le : 100 * (yH + 1) ≤ Q := by
        rw [hq, ← hQ100]
        calc
          100 * (10 ^ (k - 2) * q) ≤ 100 * (10 ^ (k - 2) * 1) := by gcongr
          _ = 100 * 10 ^ (k - 2) := by ring
      omega
    have hq_hi : q ≤ 10 := by
      by_contra! hq11
      have hq11' : 11 ≤ q := by omega
      have h100ge : 11 * Q ≤ 100 * (yH + 1) := by
        rw [hq, ← hQ100]
        calc
          11 * (100 * 10 ^ (k - 2)) = 100 * (10 ^ (k - 2) * 11) := by ring
          _ ≤ 100 * (10 ^ (k - 2) * q) := by gcongr
      omega
    let dh := q - 1
    let d := 100 - yL
    have hyL_pos : 0 < yL := by
      have : yL % 10 = y % 10 := Nat.mod_mod_of_dvd y (by decide : 10 ∣ 100)
      omega
    have hd1 : 0 < d := by omega
    have hd99 : d < 100 := by omega
    have hd0 : d % 10 ≠ 0 := by
      have : yL % 10 = y % 10 := Nat.mod_mod_of_dvd y (by decide : 10 ∣ 100)
      omega
    have hy_form : y = (dh + 1) * Q - d := by
      have h100q : 100 * (yH + 1) = (dh + 1) * Q := by
        dsimp [dh]
        rw [show q - 1 + 1 = q by omega, hq]
        calc
          100 * (10 ^ (k - 2) * q) = q * (100 * 10 ^ (k - 2)) := by ring
          _ = q * Q := by rw [hQ100]
      omega
    have hd10 : 10 ≤ d := by
      by_contra! hd9
      exact hnby ⟨dh, d, by omega, by omega, hd1, by omega, Or.inr hy_form⟩
    -- Step 4: finite check on t ∈ {1..9, 11, 12, 16}
    have probe2 : ∀ t : ℕ, 0 < t → t ≤ 16 →
        ds4 (t * (h + 1) - 1) + ds4 (t * d - 1) =
          ds4 (t * (dh + 1) - 1) + ds4 (t * c - 1) := by
      intro t ht1 ht16
      have htx := hlow t ht1 (by omega)
      have htc : t * c < 10 ^ k := by
        change t * c < Q
        nlinarith only [ht16, hc9, hQ10000]
      have htd : t * d < 10 ^ k := by
        change t * d < Q
        nlinarith only [ht16, hd99, hQ10000]
      have ex := type2_ds_mul (k := k) (h := h) (c := c) (t := t) ht1 hc1 htc.le
      have ey := type2_ds_mul (k := k) (h := dh) (c := d) (t := t) ht1 hd1 htd.le
      rw [← hx2] at ex
      rw [← hy_form] at ey
      have hdh9 : dh ≤ 9 := by omega
      rw [ds4_eq (t * (h + 1) - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith only [ht16, hh9])),
        ds4_eq (t * d - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith only [ht16, hd99])),
        ds4_eq (t * (dh + 1) - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith only [ht16, hdh9])),
        ds4_eq (t * c - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith only [ht16, hc9]))]
      omega
    have hm2 : type2Match h c dh d = true := by
      unfold type2Match
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact probe2 1 (by decide) (by decide)
      · exact probe2 2 (by decide) (by decide)
      · exact probe2 3 (by decide) (by decide)
      · exact probe2 4 (by decide) (by decide)
      · exact probe2 5 (by decide) (by decide)
      · exact probe2 6 (by decide) (by decide)
      · exact probe2 7 (by decide) (by decide)
      · exact probe2 8 (by decide) (by decide)
      · exact probe2 9 (by decide) (by decide)
      · exact probe2 11 (by decide) (by decide)
      · exact probe2 12 (by decide) (by decide)
      · exact probe2 16 (by decide) (by decide)
    exact type2_finite_absurd hh1 hh9 hc1 hc9 (by omega) (by omega) hd10 hd99 hd0 hm2

end OMA.Mo94765R2H1

theorem OMA.solution : OMA.R_mo_94765_R1_H1_R2.H1 := by
  unfold OMA.R_mo_94765_R1_H1_R2.H1
  intro k a b hk qa ab bt ua ub Q boundary hbd _ hlow
  exfalso
  dsimp only [Q, boundary] at hbd hlow
  rcases hbd with ⟨hba, hnbb⟩ | ⟨hnba, hbb⟩
  · exact OMA.Mo94765R2H1.boundary_vs_nonboundary_false hk (qa.trans ab.le) bt ub hba hnbb hlow
  · exact OMA.Mo94765R2H1.boundary_vs_nonboundary_false hk qa (ab.trans bt) ua hbb hnba
      (fun t ht1 htQ => (hlow t ht1 htQ).symm)
