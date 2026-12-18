import OMAReductions.R_oeis_a093811_R1_H3_R1_H1_R1

-- Credit: @huynd2210
-- Builds on @IbnouT's lower bound Digit93811.two_main and reduction framework.

namespace H3Core
open Finset OMA.S_oeis_a093811
private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
noncomputable def cnat (b : Bool) (x y : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) y x b
noncomputable def letNat (v : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.casesOn (Nat.add v 1) (f 0) f
noncomputable def letNatB (v : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.casesOn (Nat.add v 1) (f 0) f
private theorem letNat_eq (v : ℕ) (f : ℕ → ℕ) : letNat v f = f v := rfl
private theorem letNatB_eq (v : ℕ) (f : ℕ → Bool) : letNatB v f = f v := rfl
def larger (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)
def smaller (a b : ℕ) : ℕ := Nat.sub a (Nat.sub a b)
theorem larger_eq (a b : ℕ) : larger a b = max a b := by
  change a + (b - a) = max a b; omega
theorem smaller_eq (a b : ℕ) : smaller a b = min a b := by
  change a - (a - b) = min a b; omega
theorem cnat_eq (b : Bool) (x y : ℕ) : cnat b x y = if b = true then x else y := by
  cases b <;> rfl
theorem cnat_beq (a b x y : ℕ) : cnat (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · rw [if_pos h, show Nat.beq a b = true from Nat.beq_eq.mpr h]; rfl
  · have hf : Nat.beq a b = false := Bool.eq_false_iff.mpr fun p => h (Nat.beq_eq.mp p)
    rw [if_neg h, hf]; rfl
theorem cnat_blt (a b x y : ℕ) : cnat (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · rw [if_pos h, show Nat.blt a b = true from Nat.blt_eq.mpr h]; rfl
  · have hf : Nat.blt a b = false := Bool.eq_false_iff.mpr fun p => h (Nat.blt_eq.mp p)
    rw [if_neg h, hf]; rfl
theorem cnat_ble (a b x y : ℕ) : cnat (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h, show Nat.ble a b = true from Nat.ble_eq.mpr h]; rfl
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr fun p => h (Nat.ble_eq.mp p)
    rw [if_neg h, hf]; rfl
def dp (n : ℕ) : ℕ := (Nat.digits 10 n).prod
theorem dp_zero : dp 0 = 1 := rfl
theorem dp_step {n : ℕ} (h : 0 < n) : dp n = n % 10 * dp (n / 10) := by
  simp only [dp, Nat.digits_def' (by decide : 1 < 10) h, List.prod_cons]
theorem dp_le_self {n : ℕ} (h : 0 < n) : dp n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · simp only [dp, Nat.digits_of_lt 10 n h.ne' small, List.prod_singleton, le_refl]
    have qp : 0 < n / 10 := Nat.div_pos (by omega) (by decide)
    rw [dp_step h]
    have le := Nat.mul_le_mul (by omega : n % 10 ≤ 9) (ih _ (Nat.div_lt_self h (by decide)) qp)
    omega
theorem dp_le_succ (n : ℕ) : dp n ≤ n + 1 := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [dp]
  · exact (dp_le_self (Nat.pos_of_ne_zero h)).trans (Nat.le_succ _)
theorem dp_suffix_bound (n s : ℕ) : dp n ≤ dp (n / 10 ^ s) * 9 ^ s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : dp n ≤ dp (n / 10) * 9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [dp]
      rw [dp_step (Nat.pos_of_ne_zero hn), Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ _ := h.trans (Nat.mul_le_mul_right 9 (ih (n / 10)))
      _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ' 10, pow_succ 9, Nat.mul_assoc]
theorem dp_same_block {n hi : ℕ} (u : n ≤ hi) (eq : n / 10 = hi / 10) : dp n ≤ dp hi := by
  by_cases z : n = 0
  · subst n
    have lt : hi < 10 := by omega
    by_cases hz : hi = 0
    · simp [hz]
    simp [dp, Nat.digits_of_lt 10 hi hz lt]
    omega
  have pos := Nat.pos_of_ne_zero z
  rw [dp_step pos, dp_step (by omega : 0 < hi), eq]
  exact Nat.mul_le_mul_right _ (by omega)
def dp2 (n : ℕ) : ℕ := Nat.mul (Nat.div n 10) (Nat.mod n 10)
theorem dp2_eq {n : ℕ} (h1 : 10 ≤ n) (h2 : n < 100) : dp2 n = dp n := by
  rw [dp_step (by omega : 0 < n), dp_step (by omega : 0 < n / 10)]
  have h0 : n / 10 / 10 = 0 := by omega
  have hm : n / 10 % 10 = n / 10 := by omega
  rw [h0, dp_zero, mul_one, hm]
  simp only [dp2, nat_mul_eq, nat_div_eq, nat_mod_eq, Nat.mul_comm]
theorem dp_mod100 {n : ℕ} (h : 100 ≤ n) : dp n = dp2 (n % 100) * dp (n / 100) := by
  rw [dp_step (by omega : 0 < n), dp_step (by omega : 0 < n / 10)]
  have h1 : n / 10 / 10 = n / 100 := by omega
  have h2 : n % 100 / 10 = n / 10 % 10 := by omega
  have h3 : n % 100 % 10 = n % 10 := by omega
  simp only [dp2, nat_mul_eq, nat_div_eq, nat_mod_eq, h1, h2, h3]
  ring
theorem dp_lt10_pos {n : ℕ} (h1 : 0 < n) (h2 : n < 10) : n = dp n := by
  simp [dp, Nat.digits_of_lt 10 n (by omega) h2]
noncomputable def dpFast (n : ℕ) : ℕ :=
  cnat (Nat.blt n 10) (cnat (Nat.beq n 0) 1 n) <|
  cnat (Nat.blt n 100) (dp2 n) <|
    let n1 := Nat.div n 100
    let p1 := dp2 (Nat.mod n 100)
    cnat (Nat.blt n1 10) (Nat.mul p1 n1) <|
    cnat (Nat.blt n1 100) (Nat.mul p1 (dp2 n1)) <|
      let n2 := Nat.div n1 100
      let p2 := Nat.mul p1 (dp2 (Nat.mod n1 100))
      cnat (Nat.blt n2 10) (Nat.mul p2 n2) <|
      cnat (Nat.blt n2 100) (Nat.mul p2 (dp2 n2)) <|
        let n3 := Nat.div n2 100
        let p3 := Nat.mul p2 (dp2 (Nat.mod n2 100))
        cnat (Nat.blt n3 10) (Nat.mul p3 n3) <|
        cnat (Nat.blt n3 100) (Nat.mul p3 (dp2 n3)) <|
          let n4 := Nat.div n3 100
          let p4 := Nat.mul p3 (dp2 (Nat.mod n3 100))
          cnat (Nat.blt n4 10) (Nat.mul p4 n4) <|
          cnat (Nat.blt n4 100) (Nat.mul p4 (dp2 n4)) (Nat.mul p4 (dp n4))
private theorem dpFast_branch {m p rest : ℕ} (hm : 0 < m)
    (hrest : 100 ≤ m → rest = p * dp2 (m % 100) * dp (m / 100)) :
    cnat (Nat.blt m 10) (Nat.mul p m) (cnat (Nat.blt m 100) (Nat.mul p (dp2 m)) rest) = p * dp m := by
  rw [cnat_blt]
  by_cases h1 : m < 10
  · rw [if_pos h1, nat_mul_eq, ← dp_lt10_pos hm h1]
  · rw [if_neg h1, cnat_blt]
    by_cases h2 : m < 100
    · rw [if_pos h2, nat_mul_eq, dp2_eq (by omega) h2]
    · rw [if_neg h2, hrest (by omega)]
      have hm100 : 100 ≤ m := by omega
      conv_rhs => rw [dp_mod100 hm100]
      ring
private theorem dpFast_branch_end {m p : ℕ} (hm : 0 < m) :
    cnat (Nat.blt m 10) (Nat.mul p m) (cnat (Nat.blt m 100) (Nat.mul p (dp2 m)) (Nat.mul p (dp m))) =
      p * dp m := by
  rw [cnat_blt]
  by_cases h1 : m < 10
  · rw [if_pos h1, nat_mul_eq, ← dp_lt10_pos hm h1]
  · rw [if_neg h1, cnat_blt]
    by_cases h2 : m < 100
    · rw [if_pos h2, nat_mul_eq, dp2_eq (by omega) h2]
    · rw [if_neg h2, nat_mul_eq]
theorem dpFast_eq (n : ℕ) : dpFast n = dp n := by
  unfold dpFast
  dsimp only
  simp only [nat_div_eq, nat_mod_eq]
  rw [cnat_blt]
  by_cases h0 : n < 10
  · rw [if_pos h0, cnat_beq]
    by_cases hz : n = 0
    · rw [if_pos hz, hz]; rfl
    · rw [if_neg hz]; exact dp_lt10_pos (by omega) h0
  · rw [if_neg h0, cnat_blt]
    by_cases h1 : n < 100
    · rw [if_pos h1]; exact dp2_eq (by omega) h1
    · rw [if_neg h1]
      have hn100 : 100 ≤ n := by omega
      conv_rhs => rw [dp_mod100 hn100]
      refine dpFast_branch (Nat.div_pos hn100 (by decide)) fun hm1 => ?_
      rw [nat_mul_eq]
      refine dpFast_branch (Nat.div_pos hm1 (by decide)) fun hm2 => ?_
      rw [nat_mul_eq]
      refine dpFast_branch (Nat.div_pos hm2 (by decide)) fun hm3 => ?_
      rw [nat_mul_eq]
      exact dpFast_branch_end (Nat.div_pos hm3 (by decide))
noncomputable def ub2 (lo hi : ℕ) : ℕ :=
  let lo1 := Nat.div lo 10; let hi1 := Nat.div hi 10
  cnat (Nat.beq lo1 hi1) (dpFast hi) <|
  let lo2 := Nat.div lo1 10; let hi2 := Nat.div hi1 10
  cnat (Nat.beq lo2 hi2) (larger (dpFast hi) (Nat.mul 9 (dpFast (Nat.sub hi1 1)))) <|
  let lo3 := Nat.div lo2 10; let hi3 := Nat.div hi2 10
  cnat (Nat.beq lo3 hi3) (larger (Nat.mul 9 (dpFast hi1)) (Nat.mul 81 (dpFast (Nat.sub hi2 1)))) <|
  let lo4 := Nat.div lo3 10; let hi4 := Nat.div hi3 10
  cnat (Nat.beq lo4 hi4) (larger (Nat.mul 81 (dpFast hi2)) (Nat.mul 729 (dpFast (Nat.sub hi3 1)))) <|
  let lo5 := Nat.div lo4 10; let hi5 := Nat.div hi4 10
  cnat (Nat.beq lo5 hi5) (larger (Nat.mul 729 (dpFast hi3)) (Nat.mul 6561 (dpFast (Nat.sub hi4 1)))) <|
  let lo6 := Nat.div lo5 10; let hi6 := Nat.div hi5 10
  cnat (Nat.beq lo6 hi6) (larger (Nat.mul 6561 (dpFast hi4)) (Nat.mul 59049 (dpFast (Nat.sub hi5 1)))) <|
  let lo7 := Nat.div lo6 10; let hi7 := Nat.div hi6 10
  cnat (Nat.beq lo7 hi7) (larger (Nat.mul 59049 (dpFast hi5)) (Nat.mul 531441 (dpFast (Nat.sub hi6 1)))) <|
  let lo8 := Nat.div lo7 10; let hi8 := Nat.div hi7 10
  cnat (Nat.beq lo8 hi8) (larger (Nat.mul 531441 (dpFast hi6)) (Nat.mul 4782969 (dpFast (Nat.sub hi7 1)))) <|
  let lo9 := Nat.div lo8 10; let hi9 := Nat.div hi8 10
  cnat (Nat.beq lo9 hi9) (larger (Nat.mul 4782969 (dpFast hi7)) (Nat.mul 43046721 (dpFast (Nat.sub hi8 1)))) <|
  let lo10 := Nat.div lo9 10; let hi10 := Nat.div hi9 10
  cnat (Nat.beq lo10 hi10) (larger (Nat.mul 43046721 (dpFast hi8)) (Nat.mul 387420489 (dpFast (Nat.sub hi9 1)))) <|
  Nat.add hi 1
private theorem ub2_level {n lo hi r : ℕ} (hr : 1 ≤ r) (hl : lo ≤ n) (hh : n ≤ hi)
    (hne : lo / 10 ^ r ≠ hi / 10 ^ r) (heq : lo / 10 ^ (r + 1) = hi / 10 ^ (r + 1)) :
    dp n ≤ max (9 ^ (r - 1) * dp (hi / 10 ^ (r - 1))) (9 ^ r * dp (hi / 10 ^ r - 1)) := by
  have hlo_lt : lo / 10 ^ r < hi / 10 ^ r :=
    lt_of_le_of_ne (Nat.div_le_div_right (hl.trans hh)) hne
  have hq_lo : lo / 10 ^ r ≤ n / 10 ^ r := Nat.div_le_div_right hl
  have hq_hi : n / 10 ^ r ≤ hi / 10 ^ r := Nat.div_le_div_right hh
  by_cases htop : n / 10 ^ r = hi / 10 ^ r
  · apply le_trans _ (le_max_left _ _)
    have hdiv : (n / 10 ^ (r - 1)) / 10 = (hi / 10 ^ (r - 1)) / 10 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hr, htop]
    have hle := dp_same_block (Nat.div_le_div_right hh) hdiv
    calc
      dp n ≤ dp (n / 10 ^ (r - 1)) * 9 ^ (r - 1) := dp_suffix_bound n (r - 1)
      _ ≤ dp (hi / 10 ^ (r - 1)) * 9 ^ (r - 1) := Nat.mul_le_mul_right _ hle
      _ = 9 ^ (r - 1) * dp (hi / 10 ^ (r - 1)) := Nat.mul_comm _ _
  · apply le_trans _ (le_max_right _ _)
    have hq_le : n / 10 ^ r ≤ hi / 10 ^ r - 1 := by omega
    have hblock : (n / 10 ^ r) / 10 = (hi / 10 ^ r - 1) / 10 := by
      have h1 : (lo / 10 ^ r) / 10 = (hi / 10 ^ r) / 10 := by
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ] using heq
      have h2 : (lo / 10 ^ r) / 10 ≤ (n / 10 ^ r) / 10 := Nat.div_le_div_right hq_lo
      have h3 : (n / 10 ^ r) / 10 ≤ (hi / 10 ^ r - 1) / 10 := Nat.div_le_div_right hq_le
      have h4 : (hi / 10 ^ r - 1) / 10 ≤ (hi / 10 ^ r) / 10 := Nat.div_le_div_right (Nat.sub_le _ _)
      omega
    have hle := dp_same_block hq_le hblock
    calc
      dp n ≤ dp (n / 10 ^ r) * 9 ^ r := dp_suffix_bound n r
      _ ≤ dp (hi / 10 ^ r - 1) * 9 ^ r := Nat.mul_le_mul_right _ hle
      _ = 9 ^ r * dp (hi / 10 ^ r - 1) := Nat.mul_comm _ _
private theorem ub2_level_le {hi r : ℕ} (hpos : 0 < hi / 10 ^ r) :
    max (9 ^ (r - 1) * dp (hi / 10 ^ (r - 1))) (9 ^ r * dp (hi / 10 ^ r - 1)) ≤ hi + 1 := by
  have h10 : 10 ^ r ≤ hi := by
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ r)).mp hpos
    simpa using this
  have h9le (k : ℕ) : 9 ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) k
  apply max_le
  · have hpos' : 0 < hi / 10 ^ (r - 1) := by
      have : 10 ^ (r - 1) ≤ 10 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1)
      exact Nat.div_pos (this.trans h10) (by positivity)
    calc
      9 ^ (r - 1) * dp (hi / 10 ^ (r - 1))
          ≤ 10 ^ (r - 1) * (hi / 10 ^ (r - 1)) := Nat.mul_le_mul (h9le _) (dp_le_self hpos')
      _ ≤ hi := Nat.mul_div_le hi _
      _ ≤ hi + 1 := Nat.le_succ _
  · calc
      9 ^ r * dp (hi / 10 ^ r - 1)
          ≤ 10 ^ r * (hi / 10 ^ r) := by
            apply Nat.mul_le_mul (h9le r)
            have := dp_le_succ (hi / 10 ^ r - 1)
            omega
      _ ≤ hi := Nat.mul_div_le hi _
      _ ≤ hi + 1 := Nat.le_succ _
private theorem div10_eq (a : ℕ) : a / 10 = a / 10 ^ 1 := by simp
private theorem div_ten_pow1 (a k : ℕ) : a / 10 ^ k / 10 ^ 1 = a / 10 ^ (k + 1) := by
  rw [pow_one, Nat.div_div_eq_div_mul, pow_succ]
private theorem ub2_branch_sound {n lo hi r m1 m2 rest : ℕ} (hr : 1 ≤ r) (hl : lo ≤ n) (hh : n ≤ hi)
    (hm1 : m1 = 9 ^ (r - 1)) (hm2 : m2 = 9 ^ r)
    (hne : lo / 10 ^ r ≠ hi / 10 ^ r)
    (hrest : lo / 10 ^ (r + 1) ≠ hi / 10 ^ (r + 1) → dp n ≤ rest) :
    dp n ≤ cnat (Nat.beq (lo / 10 ^ (r + 1)) (hi / 10 ^ (r + 1)))
      (max (m1 * dp (hi / 10 ^ (r - 1))) (m2 * dp (hi / 10 ^ r - 1))) rest := by
  rw [cnat_beq, hm1, hm2]
  by_cases heq : lo / 10 ^ (r + 1) = hi / 10 ^ (r + 1)
  · rw [if_pos heq]; exact ub2_level hr hl hh hne heq
  · rw [if_neg heq]; exact hrest heq
private theorem ub2_branch1_sound {n lo hi rest : ℕ} (hl : lo ≤ n) (hh : n ≤ hi)
    (hne : lo / 10 ^ 1 ≠ hi / 10 ^ 1)
    (hrest : lo / 10 ^ 2 ≠ hi / 10 ^ 2 → dp n ≤ rest) :
    dp n ≤ cnat (Nat.beq (lo / 10 ^ 2) (hi / 10 ^ 2))
      (max (dp hi) (9 * dp (hi / 10 ^ 1 - 1))) rest := by
  have := ub2_branch_sound (r := 1) (m1 := 1) (m2 := 9) (by decide) hl hh rfl rfl hne hrest
  simpa using this
private theorem ub2_branch_le {lo hi r m1 m2 rest : ℕ} (hlh : lo ≤ hi)
    (hm1 : m1 = 9 ^ (r - 1)) (hm2 : m2 = 9 ^ r)
    (hne : lo / 10 ^ r ≠ hi / 10 ^ r)
    (hrest : lo / 10 ^ (r + 1) ≠ hi / 10 ^ (r + 1) → rest ≤ hi + 1) :
    cnat (Nat.beq (lo / 10 ^ (r + 1)) (hi / 10 ^ (r + 1)))
      (max (m1 * dp (hi / 10 ^ (r - 1))) (m2 * dp (hi / 10 ^ r - 1))) rest ≤ hi + 1 := by
  rw [cnat_beq, hm1, hm2]
  by_cases heq : lo / 10 ^ (r + 1) = hi / 10 ^ (r + 1)
  · rw [if_pos heq]
    have hlt : lo / 10 ^ r < hi / 10 ^ r := lt_of_le_of_ne (Nat.div_le_div_right hlh) hne
    exact ub2_level_le ((Nat.zero_le _).trans_lt hlt)
  · rw [if_neg heq]; exact hrest heq
private theorem ub2_branch1_le {lo hi rest : ℕ} (hlh : lo ≤ hi)
    (hne : lo / 10 ^ 1 ≠ hi / 10 ^ 1)
    (hrest : lo / 10 ^ 2 ≠ hi / 10 ^ 2 → rest ≤ hi + 1) :
    cnat (Nat.beq (lo / 10 ^ 2) (hi / 10 ^ 2))
      (max (dp hi) (9 * dp (hi / 10 ^ 1 - 1))) rest ≤ hi + 1 := by
  have := ub2_branch_le (r := 1) (m1 := 1) (m2 := 9) hlh rfl rfl hne hrest
  simpa using this
theorem ub2_sound {n lo hi : ℕ} (hl : lo ≤ n) (hh : n ≤ hi) : dp n ≤ ub2 lo hi := by
  unfold ub2
  dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, larger_eq, dpFast_eq]
  rw [cnat_beq]
  by_cases h1 : lo / 10 = hi / 10
  · rw [if_pos h1]
    have a : lo / 10 ≤ n / 10 := Nat.div_le_div_right hl
    have b : n / 10 ≤ hi / 10 := Nat.div_le_div_right hh
    exact dp_same_block hh (by omega)
  · rw [if_neg h1]
    simp only [div10_eq, div_ten_pow1] at h1 ⊢
    refine ub2_branch1_sound hl hh h1 fun h2 => ?_
    refine ub2_branch_sound (r := 2) (by decide) hl hh rfl rfl h2 fun h3 => ?_
    refine ub2_branch_sound (r := 3) (by decide) hl hh rfl rfl h3 fun h4 => ?_
    refine ub2_branch_sound (r := 4) (by decide) hl hh rfl rfl h4 fun h5 => ?_
    refine ub2_branch_sound (r := 5) (by decide) hl hh rfl rfl h5 fun h6 => ?_
    refine ub2_branch_sound (r := 6) (by decide) hl hh rfl rfl h6 fun h7 => ?_
    refine ub2_branch_sound (r := 7) (by decide) hl hh rfl rfl h7 fun h8 => ?_
    refine ub2_branch_sound (r := 8) (by decide) hl hh rfl rfl h8 fun h9 => ?_
    refine ub2_branch_sound (r := 9) (by decide) hl hh rfl rfl h9 fun _ => ?_
    exact (dp_le_succ n).trans (Nat.add_le_add_right hh 1)
theorem ub2_le {lo hi : ℕ} (h : lo ≤ hi) : ub2 lo hi ≤ hi + 1 := by
  unfold ub2
  dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, larger_eq, dpFast_eq]
  rw [cnat_beq]
  by_cases h1 : lo / 10 = hi / 10
  · rw [if_pos h1]; exact dp_le_succ hi
  · rw [if_neg h1]
    simp only [div10_eq, div_ten_pow1] at h1 ⊢
    refine ub2_branch1_le h h1 fun h2 => ?_
    refine ub2_branch_le (r := 2) h rfl rfl h2 fun h3 => ?_
    refine ub2_branch_le (r := 3) h rfl rfl h3 fun h4 => ?_
    refine ub2_branch_le (r := 4) h rfl rfl h4 fun h5 => ?_
    refine ub2_branch_le (r := 5) h rfl rfl h5 fun h6 => ?_
    refine ub2_branch_le (r := 6) h rfl rfl h6 fun h7 => ?_
    refine ub2_branch_le (r := 7) h rfl rfl h7 fun h8 => ?_
    refine ub2_branch_le (r := 8) h rfl rfl h8 fun h9 => ?_
    refine ub2_branch_le (r := 9) h rfl rfl h9 fun _ => le_rfl
def lowDigits : ℕ → ℕ
  | 0 => 0
  | k + 1 => lowDigits k + dp (k + 1)
theorem lowDigits_eq (k : ℕ) : lowDigits k = ∑ d ∈ Ico 1 (k + 1), dp d := by
  induction k with
  | zero => simp [lowDigits]
  | succ k ih => rw [lowDigits, ih, sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
def bandTriangle : ℕ → ℕ
  | 0 => 0
  | r + 1 => bandTriangle r + (r + 1)
private theorem low_block {a : ℕ} (pos : 0 < a) {b : ℕ} (small : b < 10) :
    lowDigits (10 * a + b) = lowDigits (10 * a - 1) + bandTriangle b * dp a := by
  induction b with
  | zero =>
    rw [Nat.add_zero, show 10 * a = (10 * a - 1) + 1 by omega, lowDigits]
    rw [show 10 * a - 1 + 1 = 10 * a by omega, dp_step (by omega : 0 < 10 * a)]
    simp [bandTriangle]
  | succ b ih =>
    have step : 10 * a + (b + 1) = (10 * a + b) + 1 := by omega
    rw [step, lowDigits, ih (by omega), dp_step (by omega : 0 < 10 * a + b + 1)]
    rw [show (10 * a + b + 1) % 10 = b + 1 by omega, show (10 * a + b + 1) / 10 = a by omega,
      bandTriangle]
    ring
private theorem low_nines (a : ℕ) : lowDigits (10 * (a + 1) - 1) = 45 * (1 + lowDigits a) := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [show 10 * (a + 1 + 1) - 1 = 10 * (a + 1) + 9 by omega, low_block (by omega) (by decide),
      ih, show lowDigits (a + 1) = lowDigits a + dp (a + 1) by rfl]
    change 45 * (1 + lowDigits a) + 45 * dp (a + 1) = _
    ring
noncomputable def fastLow : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) lowDigits
    (fun _ prev n =>
      letNat (Nat.div n 10) fun a =>
      letNat (Nat.mod n 10) fun b =>
      cnat (Nat.beq a 0) (bandTriangle b)
        (Nat.add (Nat.mul 45 (Nat.add 1 (prev (Nat.sub a 1))))
          (Nat.mul (bandTriangle b) (dpFast a))))
private theorem fastLow_succ (k n : ℕ) :
    fastLow (k + 1) n =
      cnat (Nat.beq (Nat.div n 10) 0) (bandTriangle (Nat.mod n 10))
        (Nat.add (Nat.mul 45 (Nat.add 1 (fastLow k (Nat.sub (Nat.div n 10) 1))))
          (Nat.mul (bandTriangle (Nat.mod n 10)) (dpFast (Nat.div n 10)))) := by
  unfold fastLow
  dsimp only
  rw [letNat_eq, letNat_eq]
theorem fastLow_eq (k n : ℕ) : fastLow k n = lowDigits n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [fastLow_succ]
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq, dpFast_eq, ih]
    by_cases h : n / 10 = 0
    · rw [if_pos h]
      have lt : n < 10 := by omega
      rw [Nat.mod_eq_of_lt lt]
      interval_cases n <;> decide +kernel
    · rw [if_neg h]
      have pos : 0 < n / 10 := by omega
      have e := low_block pos (Nat.mod_lt n (by decide : 0 < 10))
      rw [Nat.div_add_mod] at e
      have nines := low_nines (n / 10 - 1)
      rw [Nat.sub_add_cancel pos] at nines
      rw [e, nines]
theorem quotient_value_inj {n : ℕ} {B : Finset ℕ} (hn : 0 < n) (hd : ∀ q ∈ B, q ∣ n) :
    Set.InjOn (fun q => n / q) ↑B := by
  intro q hq r hr eq
  dsimp only at eq
  have hrp : 0 < n / r :=
    Nat.div_pos (Nat.le_of_dvd hn (hd r hr)) (Nat.pos_of_dvd_of_pos (hd r hr) hn)
  have hqr := Nat.mul_div_cancel' (hd q hq)
  have hrr := Nat.mul_div_cancel' (hd r hr)
  rw [eq] at hqr
  exact Nat.eq_of_mul_eq_mul_right hrp (hqr.trans hrr.symm)
theorem finite_tail_bound {n r : ℕ} (np : 0 < n) (right : n ≤ r) (a : ℕ) (ap : 0 < a) :
    (∑ q ∈ n.divisors with a ≤ q, dp (n / q)) ≤ lowDigits (r / a) := by
  let B := n.divisors.filter (fun q => a ≤ q)
  change (∑ q ∈ B, dp (n / q)) ≤ _
  rw [lowDigits_eq]
  have inj : Set.InjOn (fun q => n / q) ↑B :=
    quotient_value_inj np (fun d hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
  rw [← sum_image inj]
  apply sum_le_sum_of_subset
  intro d hd
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
  obtain ⟨dv, ha⟩ := mem_filter.mp hq
  apply mem_Ico.mpr
  constructor
  · exact Nat.div_pos (Nat.le_of_dvd np (Nat.dvd_of_mem_divisors dv)) (Nat.pos_of_mem_divisors dv)
  · exact Nat.lt_succ_of_le ((Nat.div_le_div_right right).trans (Nat.div_le_div_left ha ap))
theorem quotient_gap {n q r w : ℕ} (hn : 0 < n) (hq : q ∣ n) (hr : r ∣ n)
    (hlt : q < r) (hsize : (q * r) * w ≤ n) : n / r + w ≤ n / q := by
  have qp := Nat.pos_of_dvd_of_pos hq hn
  have rp := Nat.pos_of_dvd_of_pos hr hn
  have hleft : (q * r) * (n / r) = q * n := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hr]
  have hright : (q * r) * (n / q) = r * n := by
    rw [Nat.mul_comm q r, Nat.mul_assoc, Nat.mul_div_cancel' hq]
  apply Nat.le_of_mul_le_mul_left (c := q * r) _ (by positivity)
  rw [Nat.mul_add, hleft, hright]
  calc
    _ ≤ q * n + n := Nat.add_le_add_left hsize _
    _ = (q + 1) * n := (Nat.succ_mul q n).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hlt
def gapSum : ℕ → ℕ
  | 1 => 45
  | 2 => 25
  | 3 => 18
  | 4 => 15
  | 5 => 13
  | 6 => 12
  | 7 => 11
  | 8 => 10
  | _ => 9
private def bestGapFuel (g0 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, M =>
    if M = 0 then 0
    else M + if M ≤ g0 then 0 else bestGapFuel g0 fuel (M - g0 - 1)
private theorem sum_spaced_le (g0 : ℕ) : ∀ fuel M, M ≤ fuel → ∀ S : Finset ℕ,
    (∀ d ∈ S, d ≤ M) → (∀ a ∈ S, ∀ b ∈ S, a < b → a + (g0 + 1) ≤ b) →
    ∑ d ∈ S, d ≤ bestGapFuel g0 fuel M := by
  intro fuel
  induction fuel with
  | zero =>
    intro M hM S hS _
    have hM0 : M = 0 := by omega
    have h0 : ∀ d ∈ S, d = 0 := fun d hd => by have := hS d hd; omega
    rw [sum_eq_zero h0]; exact Nat.zero_le _
  | succ fuel ih =>
    intro M hM S hS hgap
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    let m := S.max' hne
    have hm : m ∈ S := S.max'_mem hne
    have hmM : m ≤ M := hS m hm
    rw [← Finset.add_sum_erase S _ hm, bestGapFuel]
    by_cases hM0 : M = 0
    · have hm0 : m = 0 := by omega
      have hemp : S.erase m = ∅ := by
        ext x; simp only [mem_erase, notMem_empty, iff_false, not_and]
        intro hne' hx; have := hS x hx; omega
      rw [hemp, sum_empty, hm0]; simp
    · rw [if_neg hM0]
      by_cases hle : M ≤ g0
      · rw [if_pos hle]
        have hemp : S.erase m = ∅ := by
          ext x; simp only [mem_erase, notMem_empty, iff_false, not_and]
          intro hne' hx
          have hxm : x < m := lt_of_le_of_ne (S.le_max' x hx) hne'
          have := hgap x hx m hm hxm
          omega
        rw [hemp, sum_empty]; omega
      · rw [if_neg hle]
        have hbound : ∀ x ∈ S.erase m, x ≤ M - g0 - 1 := by
          intro x hx
          obtain ⟨hne', hxS⟩ := mem_erase.mp hx
          have hxm : x < m := lt_of_le_of_ne (S.le_max' x hxS) hne'
          have := hgap x hxS m hm hxm
          omega
        have hgap' : ∀ a ∈ S.erase m, ∀ b ∈ S.erase m, a < b → a + (g0 + 1) ≤ b :=
          fun a ha b hb => hgap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
        have hsub := ih (M - g0 - 1) (by omega) (S.erase m) hbound hgap'
        omega
theorem gapSum_max {g : ℕ} (hg1 : 1 ≤ g) (hg9 : g ≤ 9) (S : Finset ℕ)
    (hS : ∀ d ∈ S, d < 10) (hgap : ∀ a ∈ S, ∀ b ∈ S, a < b → a + g ≤ b) :
    ∑ d ∈ S, d ≤ gapSum g := by
  obtain ⟨g0, rfl⟩ : ∃ g0, g = g0 + 1 := ⟨g - 1, by omega⟩
  have h1 := sum_spaced_le g0 9 9 le_rfl S (fun d hd => by have := hS d hd; omega) hgap
  have h2 : bestGapFuel g0 9 9 = gapSum (g0 + 1) := by
    have hg0 : g0 ≤ 8 := by omega
    interval_cases g0 <;> decide
  omega
theorem sum_Icc_dp (v_lo v_hi : ℕ) :
    ∑ v ∈ Icc v_lo v_hi, dp v =
      if v_hi < v_lo then 0
      else if v_lo = 0 then 1 + lowDigits v_hi
      else lowDigits v_hi - lowDigits (v_lo - 1) := by
  by_cases h1 : v_hi < v_lo
  · rw [if_pos h1, Icc_eq_empty (by omega), sum_empty]
  · rw [if_neg h1]
    by_cases h2 : v_lo = 0
    · rw [if_pos h2, h2]
      rw [show Icc 0 v_hi = insert 0 (Ico 1 (v_hi + 1)) by ext x; simp; omega]
      rw [sum_insert (by simp), dp_zero, lowDigits_eq]
    · rw [if_neg h2]
      have hsub : Ico 1 v_lo ⊆ Ico 1 (v_hi + 1) := Ico_subset_Ico_right (by omega)
      have hsdiff : Ico 1 (v_hi + 1) \ Ico 1 v_lo = Icc v_lo v_hi := by ext x; simp; omega
      have htot := sum_sdiff hsub (f := dp)
      have hlo_sum : ∑ x ∈ Ico 1 v_lo, dp x = lowDigits (v_lo - 1) := by
        rw [lowDigits_eq, Nat.sub_add_cancel (by omega)]
      rw [hsdiff, ← lowDigits_eq, hlo_sum] at htot
      omega
theorem spaced_band_bound {n lo_n hi_n a b s g : ℕ}
    (hn : 0 < n) (hl : lo_n ≤ n) (hh : n ≤ hi_n)
    (ha : 0 < a) (hab : a < b) (hg1 : 1 ≤ g) (hg9 : g ≤ 9)
    (hsize : (b - 1) * (b - 1) * (g * 10 ^ s) ≤ lo_n) :
    (∑ q ∈ n.divisors with a ≤ q ∧ q < b, dp (n / q)) ≤
      9 ^ s * gapSum g * (∑ v ∈ Icc (lo_n / ((b - 1) * 10 ^ (s + 1))) (hi_n / (a * 10 ^ (s + 1))), dp v) := by
  let B := n.divisors.filter (fun q => a ≤ q ∧ q < b)
  change (∑ q ∈ B, dp (n / q)) ≤ _
  let u (q : ℕ) := (n / q) / 10 ^ s
  have hdvd : ∀ q ∈ B, q ∣ n := fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
  have hrange : ∀ q ∈ B, a ≤ q ∧ q ≤ b - 1 := fun q hq => by
    have := (mem_filter.mp hq).2; omega
  have hgap_u : ∀ q ∈ B, ∀ r ∈ B, q < r → u r + g ≤ u q := by
    intro q hq r hr hlt
    have hqr : q * r * (g * 10 ^ s) ≤ n := by
      have h1 := (hrange q hq).2; have h2 := (hrange r hr).2
      exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)).trans hsize).trans hl
    have hgap := quotient_gap hn (hdvd q hq) (hdvd r hr) hlt hqr
    have hdiv := Nat.div_le_div_right (c := 10 ^ s) hgap
    rwa [Nat.add_mul_div_right _ _ (by positivity)] at hdiv
  have hu_pos : ∀ q ∈ B, 0 < u q := by
    intro q hq
    have h1 := (hrange q hq).2
    have hq_le : q * 10 ^ s ≤ n := by
      have hb1 : 1 ≤ b - 1 := by omega
      calc
        q * 10 ^ s ≤ (b - 1) * 1 * (1 * 10 ^ s) := by
          simpa using Nat.mul_le_mul_right (10 ^ s) h1
        _ ≤ (b - 1) * (b - 1) * (g * 10 ^ s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hb1) (Nat.mul_le_mul_right _ hg1)
        _ ≤ n := hsize.trans hl
    exact Nat.div_pos ((Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos (hdvd q hq) hn)).mpr
      (by simpa [Nat.mul_comm] using hq_le)) (by positivity)
  have hu_inj : Set.InjOn u ↑B := by
    intro q hq r hr heq
    rcases lt_trichotomy q r with h | h | h
    · have := hgap_u q hq r hr h; omega
    · exact h
    · have := hgap_u r hr q hq h; omega
  have h1 : (∑ q ∈ B, dp (n / q)) ≤ 9 ^ s * (∑ q ∈ B, dp (u q)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    rw [Nat.mul_comm]
    exact dp_suffix_bound (n / q) s
  refine h1.trans ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  let I := Icc (lo_n / ((b - 1) * 10 ^ (s + 1))) (hi_n / (a * 10 ^ (s + 1)))
  have hmap : ∀ q ∈ B, u q / 10 ∈ I := by
    intro q hq
    have hq_eq : u q / 10 = n / (q * 10 ^ (s + 1)) := by
      dsimp [u]
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hq_eq, mem_Icc]
    obtain ⟨hqa, hqb⟩ := hrange q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hqa
    constructor
    · exact (Nat.div_le_div_left (Nat.mul_le_mul_right _ hqb) (by positivity)).trans
        (Nat.div_le_div_right hl)
    · exact (Nat.div_le_div_right hh).trans
        (Nat.div_le_div_left (Nat.mul_le_mul_right _ hqa) (by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to hmap, mul_sum]
  apply sum_le_sum
  intro v _
  let F := B.filter (fun q => u q / 10 = v)
  have hF_inj : Set.InjOn (fun q => u q % 10) ↑F := by
    intro q hq r hr heq
    dsimp only at heq
    have hqF := mem_filter.mp hq; have hrF := mem_filter.mp hr
    apply hu_inj hqF.1 hrF.1
    have hqv : u q / 10 = v := hqF.2
    have hrv : u r / 10 = v := hrF.2
    have eq1 : 10 * (u q / 10) + u q % 10 = u q := Nat.div_add_mod (u q) 10
    have eq2 : 10 * (u r / 10) + u r % 10 = u r := Nat.div_add_mod (u r) 10
    omega
  have hF_dp : ∀ q ∈ F, dp (u q) = (u q % 10) * dp v := by
    intro q hq
    obtain ⟨hqB, hqv⟩ := mem_filter.mp hq
    rw [dp_step (hu_pos q hqB), hqv]
  calc
    (∑ q ∈ F, dp (u q)) = (∑ q ∈ F, u q % 10) * dp v := by
      rw [sum_mul]; exact sum_congr rfl hF_dp
    _ = (∑ d ∈ F.image (fun q => u q % 10), d) * dp v := by rw [sum_image hF_inj]
    _ ≤ gapSum g * dp v := by
      apply Nat.mul_le_mul_right
      apply gapSum_max hg1 hg9
      · intro d hd
        obtain ⟨q, _, rfl⟩ := mem_image.mp hd
        exact Nat.mod_lt _ (by decide)
      · intro d1 hd1 d2 hd2 hlt
        obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hd1
        obtain ⟨q2, hq2, rfl⟩ := mem_image.mp hd2
        obtain ⟨hq1B, hq1v⟩ := mem_filter.mp hq1
        obtain ⟨hq2B, hq2v⟩ := mem_filter.mp hq2
        have eq1 : 10 * (u q1 / 10) + u q1 % 10 = u q1 := Nat.div_add_mod (u q1) 10
        have eq2 : 10 * (u q2 / 10) + u q2 % 10 = u q2 := Nat.div_add_mod (u q2) 10
        have hu12 : u q1 < u q2 := by omega
        have hq21 : q2 < q1 := by
          rcases lt_trichotomy q2 q1 with h | rfl | h
          · exact h
          · omega
          · have := hgap_u q1 hq1B q2 hq2B h; omega
        have hgu := hgap_u q2 hq2B q1 hq1B hq21
        omega
noncomputable def newtonStep (m x : ℕ) : ℕ :=
  cnat (Nat.beq x 0) 0 (Nat.div (Nat.add x (Nat.div m x)) 2)
noncomputable def newtonLoop (m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ prev x => letNat (newtonStep m x) prev)
noncomputable def isqrtFast (m : ℕ) : ℕ :=
  letNat m fun n =>
  cnat (Nat.beq n 0) 0 <|
  letNat
    (cnat (Nat.blt n 100) 10 <|
     cnat (Nat.blt n 10000) 100 <|
     cnat (Nat.blt n 1000000) 1000 <|
     cnat (Nat.blt n 100000000) 10000 <|
     cnat (Nat.blt n 10000000000) 100000 1000000) fun x0 =>
  letNat (newtonLoop n 7 x0) fun x10 =>
  cnat (Nat.ble (Nat.mul x10 x10) n) x10 (Nat.sub x10 1)
noncomputable def lowRange (v_lo v_hi : ℕ) : ℕ :=
  letNat v_lo fun l => letNat v_hi fun h =>
  cnat (Nat.blt h l) 0 <|
  cnat (Nat.beq l 0) (Nat.add 1 (fastLow 16 h))
    (Nat.sub (fastLow 16 h) (fastLow 16 (Nat.sub l 1)))
theorem lowRange_eq (v_lo v_hi : ℕ) : lowRange v_lo v_hi = ∑ v ∈ Icc v_lo v_hi, dp v := by
  rw [sum_Icc_dp]
  unfold lowRange
  rw [letNat_eq, letNat_eq]
  simp only [nat_add_eq, nat_sub_eq, cnat_blt, cnat_beq, fastLow_eq]
structure SpacedEntry where
  s : ℕ
  g : ℕ
  gp10 : ℕ
  p10s : ℕ
  coef : ℕ
def spacedEntries : List SpacedEntry := [
  ⟨7,9,90000000,100000000,43046721⟩, ⟨7,8,80000000,100000000,47829690⟩, ⟨7,7,70000000,100000000,52612659⟩, ⟨7,6,60000000,100000000,57395628⟩, ⟨7,5,50000000,100000000,62178597⟩, ⟨7,4,40000000,100000000,71744535⟩, ⟨7,3,30000000,100000000,86093442⟩, ⟨7,2,20000000,100000000,119574225⟩, ⟨7,1,10000000,100000000,215233605⟩,
  ⟨6,9,9000000,10000000,4782969⟩, ⟨6,8,8000000,10000000,5314410⟩, ⟨6,7,7000000,10000000,5845851⟩, ⟨6,6,6000000,10000000,6377292⟩, ⟨6,5,5000000,10000000,6908733⟩, ⟨6,4,4000000,10000000,7971615⟩, ⟨6,3,3000000,10000000,9565938⟩, ⟨6,2,2000000,10000000,13286025⟩, ⟨6,1,1000000,10000000,23914845⟩,
  ⟨5,9,900000,1000000,531441⟩, ⟨5,8,800000,1000000,590490⟩, ⟨5,7,700000,1000000,649539⟩, ⟨5,6,600000,1000000,708588⟩, ⟨5,5,500000,1000000,767637⟩, ⟨5,4,400000,1000000,885735⟩, ⟨5,3,300000,1000000,1062882⟩, ⟨5,2,200000,1000000,1476225⟩, ⟨5,1,100000,1000000,2657205⟩,
  ⟨4,9,90000,100000,59049⟩, ⟨4,8,80000,100000,65610⟩, ⟨4,7,70000,100000,72171⟩, ⟨4,6,60000,100000,78732⟩, ⟨4,5,50000,100000,85293⟩, ⟨4,4,40000,100000,98415⟩, ⟨4,3,30000,100000,118098⟩, ⟨4,2,20000,100000,164025⟩, ⟨4,1,10000,100000,295245⟩,
  ⟨3,9,9000,10000,6561⟩, ⟨3,8,8000,10000,7290⟩, ⟨3,7,7000,10000,8019⟩, ⟨3,6,6000,10000,8748⟩, ⟨3,5,5000,10000,9477⟩, ⟨3,4,4000,10000,10935⟩, ⟨3,3,3000,10000,13122⟩, ⟨3,2,2000,10000,18225⟩, ⟨3,1,1000,10000,32805⟩,
  ⟨2,9,900,1000,729⟩, ⟨2,8,800,1000,810⟩, ⟨2,7,700,1000,891⟩, ⟨2,6,600,1000,972⟩, ⟨2,5,500,1000,1053⟩, ⟨2,4,400,1000,1215⟩, ⟨2,3,300,1000,1458⟩, ⟨2,2,200,1000,2025⟩, ⟨2,1,100,1000,3645⟩,
  ⟨1,9,90,100,81⟩, ⟨1,8,80,100,90⟩, ⟨1,7,70,100,99⟩, ⟨1,6,60,100,108⟩, ⟨1,5,50,100,117⟩, ⟨1,4,40,100,135⟩, ⟨1,3,30,100,162⟩, ⟨1,2,20,100,225⟩, ⟨1,1,10,100,405⟩,
  ⟨0,9,9,10,9⟩, ⟨0,8,8,10,10⟩, ⟨0,7,7,10,11⟩, ⟨0,6,6,10,12⟩, ⟨0,5,5,10,13⟩, ⟨0,4,4,10,15⟩, ⟨0,3,3,10,18⟩, ⟨0,2,2,10,25⟩, ⟨0,1,1,10,45⟩
]
noncomputable def spacedLoop (lo_n hi_n : ℕ) : List SpacedEntry → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun a _ acc => Nat.add acc (fastLow 16 (Nat.div hi_n a)))
    (fun e _ prev a a2 acc =>
      cnat (Nat.ble (Nat.mul a2 e.gp10) lo_n)
        (letNat (Nat.div lo_n e.gp10) fun qm =>
         letNat (isqrtFast qm) fun r =>
         letNat (Nat.add r 1) fun b =>
         cnat (Nat.blt a b && Nat.ble (Nat.mul r r) qm)
           (letNat (Nat.add acc (Nat.mul e.coef
              (lowRange (Nat.div lo_n (Nat.mul r e.p10s)) (Nat.div hi_n (Nat.mul a e.p10s))))) fun acc' =>
            letNat (Nat.mul b b) fun b2 =>
            prev b b2 acc')
           (prev a a2 acc))
        (prev a a2 acc))
noncomputable def spacedTail (lo_n hi_n q_start : ℕ) : ℕ :=
  letNat lo_n fun l => letNat hi_n fun h => letNat q_start fun q =>
  letNat (Nat.mul q q) fun q2 =>
  spacedLoop l h spacedEntries q q2 0
private theorem spacedLoop_nil (lo_n hi_n a a2 acc : ℕ) :
    spacedLoop lo_n hi_n [] a a2 acc = Nat.add acc (fastLow 16 (Nat.div hi_n a)) := rfl
private theorem spacedLoop_cons (lo_n hi_n : ℕ) (e : SpacedEntry) (rest : List SpacedEntry) (a a2 acc : ℕ) :
    spacedLoop lo_n hi_n (e :: rest) a a2 acc =
      cnat (Nat.ble (Nat.mul a2 e.gp10) lo_n)
        (let qm := Nat.div lo_n e.gp10
         let r := isqrtFast qm
         let b := Nat.add r 1
         cnat (Nat.blt a b && Nat.ble (Nat.mul r r) qm)
           (spacedLoop lo_n hi_n rest b (Nat.mul b b)
              (Nat.add acc (Nat.mul e.coef
                (lowRange (Nat.div lo_n (Nat.mul r e.p10s)) (Nat.div hi_n (Nat.mul a e.p10s))))))
           (spacedLoop lo_n hi_n rest a a2 acc))
        (spacedLoop lo_n hi_n rest a a2 acc) := by
  unfold spacedLoop
  dsimp only
  rw [letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq]
private theorem spacedLoop_sound {n lo_n hi_n : ℕ}
    (hn : 0 < n) (hl : lo_n ≤ n) (hh : n ≤ hi_n)
    (ps : List SpacedEntry)
    (hps : ∀ e ∈ ps, 1 ≤ e.g ∧ e.g ≤ 9 ∧ e.gp10 = e.g * 10 ^ e.s ∧
      e.p10s = 10 ^ (e.s + 1) ∧ e.coef = 9 ^ e.s * gapSum e.g) :
    ∀ a a2 acc, 0 < a →
      acc + (∑ q ∈ n.divisors with a ≤ q, dp (n / q)) ≤ spacedLoop lo_n hi_n ps a a2 acc := by
  induction ps with
  | nil =>
    intro a a2 acc ha
    rw [spacedLoop_nil]
    simp only [nat_add_eq, nat_div_eq, fastLow_eq]
    exact Nat.add_le_add_left (finite_tail_bound hn hh a ha) acc
  | cons e rest ih =>
    obtain ⟨hg1, hg9, hgp10, hp10s, hcoef⟩ := hps e (by simp)
    have hrest : ∀ e' ∈ rest, 1 ≤ e'.g ∧ e'.g ≤ 9 ∧ e'.gp10 = e'.g * 10 ^ e'.s ∧
      e'.p10s = 10 ^ (e'.s + 1) ∧ e'.coef = 9 ^ e'.s * gapSum e'.g := fun e' he' => hps e' (by simp [he'])
    intro a a2 acc ha
    rw [spacedLoop_cons]
    dsimp only
    simp only [nat_add_eq, nat_mul_eq, nat_div_eq, cnat_eq]
    by_cases hskip : (a2 * e.gp10).ble lo_n = true
    · rw [if_pos hskip]
      set r := isqrtFast (lo_n / e.gp10)
      by_cases hcond : (a.blt (r + 1) && (r * r).ble (lo_n / e.gp10)) = true
      · rw [if_pos hcond]
        rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcond
        obtain ⟨hab, hsq⟩ := hcond
        have hb : 0 < r + 1 := Nat.succ_pos r
        have hsplit : (∑ q ∈ n.divisors with a ≤ q, dp (n / q)) =
            (∑ q ∈ n.divisors with a ≤ q ∧ q < r + 1, dp (n / q)) +
            (∑ q ∈ n.divisors with r + 1 ≤ q, dp (n / q)) := by
          rw [← sum_union]
          · congr 1; ext q; by_cases hq : q ∈ n.divisors <;> (simp [hq]; try omega)
          · rw [disjoint_left]; intro q h1 h2
            simp only [mem_filter] at h1 h2; omega
        have hsize : (r + 1 - 1) * (r + 1 - 1) * (e.g * 10 ^ e.s) ≤ lo_n := by
          simp only [Nat.add_sub_cancel, ← hgp10]
          exact (Nat.mul_le_mul_right _ hsq).trans (Nat.div_mul_le_self _ _)
        have hband := spaced_band_bound hn hl hh ha hab hg1 hg9 hsize
        simp only [Nat.add_sub_cancel] at hband
        rw [← hp10s, ← hcoef] at hband
        rw [hsplit, ← Nat.add_assoc]
        refine (Nat.add_le_add_right (Nat.add_le_add_left hband acc) _).trans ?_
        rw [← lowRange_eq]
        exact ih hrest (r + 1) ((r + 1) * (r + 1)) _ hb
      · rw [if_neg hcond]
        exact ih hrest a a2 acc ha
    · rw [if_neg hskip]
      exact ih hrest a a2 acc ha
private theorem spacedEntries_ok :
    ∀ e ∈ spacedEntries, 1 ≤ e.g ∧ e.g ≤ 9 ∧ e.gp10 = e.g * 10 ^ e.s ∧
      e.p10s = 10 ^ (e.s + 1) ∧ e.coef = 9 ^ e.s * gapSum e.g := by decide
theorem spacedTail_sound {n lo_n hi_n q_start : ℕ}
    (hn : 0 < n) (hl : lo_n ≤ n) (hh : n ≤ hi_n) (hq : 0 < q_start) :
    (∑ q ∈ n.divisors with q_start ≤ q, dp (n / q)) ≤ spacedTail lo_n hi_n q_start := by
  unfold spacedTail
  rw [letNat_eq, letNat_eq, letNat_eq, letNat_eq]
  have := spacedLoop_sound hn hl hh spacedEntries spacedEntries_ok q_start (q_start * q_start) 0 hq
  rw [zero_add] at this
  exact this
def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w + 1, n => n % 10 * lowProduct w (n / 10)
theorem split_low_full (w n : ℕ) (long : 0 < w → 10 ^ (w - 1) ≤ n) :
    dp n = lowProduct w n * dp (n / 10 ^ w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have hn : 10 ^ w ≤ n := by simpa using long (by omega)
    have pos : 0 < n := (by positivity : 0 < (10 : ℕ) ^ w).trans_le hn
    have tail : 0 < w → 10 ^ (w - 1) ≤ n / 10 := by
      intro wp
      obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
      rw [pow_succ] at hn
      simpa using (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr hn
    rw [dp_step pos, lowProduct, ih _ tail, Nat.div_div_eq_div_mul, pow_succ' 10 w, mul_assoc]
theorem low_product_mod (w d : ℕ) : lowProduct w (d % 10 ^ w) = lowProduct w d := by
  induction w generalizing d with
  | zero => simp [lowProduct]
  | succ w ih =>
    rw [lowProduct, lowProduct, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right ..), ih]
def packDigits (B : ℕ) (c : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => c start + B * packDigits B c (start + 1) n
theorem unpack_digit {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (j start n : ℕ) (hj : j < n)
    (small : ∀ i < n, c (start + i) < B) : packDigits B c start n / B ^ j % B = c (start + j) := by
  induction j generalizing start n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (Nat.zero_lt_succ n)
      simp [packDigits, Nat.mod_eq_of_lt (by simpa using h : c start < B)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (Nat.zero_lt_succ n)
      rw [packDigits, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (by simpa using h : c start < B), zero_add]
      rw [show start + (j + 1) = start + 1 + j by omega]
      exact ih (start + 1) n (by omega) (fun i hi => by
        rw [show start + 1 + i = start + (i + 1) by omega]; exact small _ (by omega))
theorem packDigits_sum (B : ℕ) (c : ℕ → ℕ) (start n : ℕ) :
    packDigits B c start n = ∑ i ∈ range n, c (start + i) * B ^ i := by
  induction n generalizing start with
  | zero => simp [packDigits]
  | succ n ih =>
    rw [packDigits, sum_range_succ', ih, mul_sum]
    simp only [pow_zero, mul_one, Nat.add_zero]
    rw [add_comm (c start)]
    apply congrArg (· + c start)
    apply sum_congr rfl
    intro i _
    rw [show start + 1 + i = start + (i + 1) by omega, pow_succ]; ring
def B48 : ℕ := 0x1000000000000
theorem B48_eq : B48 = 2 ^ 48 := by decide
def lane (v i : ℕ) : ℕ := Nat.mod (Nat.div v (B48 ^ i)) B48
noncomputable def stopFast (n a b : ℕ) : ℕ :=
  letNat (Nat.div n a) fun v =>
  cnat (Nat.beq v 0) b (letNat (Nat.add (Nat.div n v) 1) fun q1 => smaller b q1)
theorem stopFast_range {n a b : ℕ} (hlt : a < b) : a < stopFast n a b ∧ stopFast n a b ≤ b := by
  unfold stopFast; rw [letNat_eq]
  simp only [cnat_beq, nat_div_eq]
  by_cases h : n / a = 0
  · rw [if_pos h]; exact ⟨hlt, le_rfl⟩
  · rw [if_neg h, letNat_eq]
    simp only [nat_add_eq, smaller_eq]
    refine ⟨lt_min hlt (Nat.lt_succ_of_le ?_), min_le_left ..⟩
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)).mpr
    simpa only [Nat.mul_comm a] using Nat.div_mul_le_self n a
theorem stopFast_const {n a b q : ℕ} (hap : 0 < a) (ha : a ≤ q) (hq : q < stopFast n a b) :
    n / q = n / a := by
  unfold stopFast at hq; rw [letNat_eq] at hq
  simp only [cnat_beq, nat_div_eq] at hq
  by_cases h : n / a = 0
  · have hle : n / q ≤ n / a := Nat.div_le_div_left ha hap
    rw [h] at hle ⊢; exact Nat.eq_zero_of_le_zero hle
  · rw [if_neg h, letNat_eq] at hq
    simp only [nat_add_eq, smaller_eq] at hq
    have hq_le : q ≤ n / (n / a) := by
      have : q < n / (n / a) + 1 := lt_of_lt_of_le hq (min_le_right ..)
      omega
    have hge : n / a ≤ n / q := by
      have h1 : q * (n / a) ≤ n :=
        (Nat.mul_le_mul_right (n / a) hq_le).trans (Nat.div_mul_le_self n (n / a))
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using h1)
    have hle : n / q ≤ n / a := Nat.div_le_div_left ha hap
    omega
structure KnotTier where
  w : ℕ
  R : ℕ
  L : ℕ
  xs : List ℕ
  knot : ℕ → ℕ
  ceilKnot : ℕ → ℕ
  cum : ℕ → ℕ
  cap : ℕ → ℕ → ℕ
def KnotTier.M (T : KnotTier) : ℕ := 10 ^ T.w
def KnotTier.pos (T : KnotTier) (idx : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.div idx T.R) T.M) (T.knot (Nat.mod idx T.R))
def KnotTier.mass (T : KnotTier) (idx : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.div idx T.R) (T.cum T.R)) (T.cum (Nat.mod idx T.R))
def KnotTier.ceilIdx (T : KnotTier) (target : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.div target T.M) T.R) (T.ceilKnot (Nat.mod target T.M))
noncomputable def KnotTier.nextIdx (T : KnotTier) (lo hi g ia ib bLim : ℕ) : ℕ :=
  letNat (T.pos ia) fun a =>
  letNat (larger (smaller (stopFast lo a bLim) (stopFast hi a bLim))
    (smaller bLim (Nat.add a (Nat.div a g)))) fun rawB =>
  letNat (T.ceilIdx rawB) fun c =>
  smaller ib (larger (Nat.add ia 1) c)
noncomputable def KnotTier.nextIdxA (T : KnotTier) (M lo hi g ia a ib bLim : ℕ) : ℕ :=
  letNat (stopFast lo a bLim) fun s1 =>
  letNat (stopFast hi a bLim) fun s2 =>
  letNat (smaller s1 s2) fun s12 =>
  letNat (smaller bLim (Nat.add a (Nat.div a g))) fun s3 =>
  letNat (larger s12 s3) fun rawB =>
  letNat (Nat.mod rawB M) fun rm =>
  letNat (Nat.add (Nat.mul (Nat.div rawB M) T.R) (T.ceilKnot rm)) fun c =>
  smaller ib (larger (Nat.add ia 1) c)
private theorem nextIdxA_eq (T : KnotTier) (lo hi g ia ib bLim : ℕ) :
    T.nextIdxA T.M lo hi g ia (T.pos ia) ib bLim = T.nextIdx lo hi g ia ib bLim := by
  unfold KnotTier.nextIdxA KnotTier.nextIdx KnotTier.ceilIdx
  rw [letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq,
      letNat_eq, letNat_eq, letNat_eq]
noncomputable def KnotTier.chunkLoop (T : KnotTier) (M cumR lo hi g ib bLim : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ acc => acc)
    (fun _ prev ia a mIa acc =>
      cnat (Nat.blt ia ib)
        (letNat (T.nextIdxA M lo hi g ia a ib bLim) fun ie =>
         letNat (Nat.mod ie T.R) fun rIe =>
         letNat (Nat.add (Nat.mul (Nat.div ie T.R) M) (T.knot rIe)) fun b =>
         letNat (Nat.add (Nat.mul (Nat.div ie T.R) cumR) (T.cum rIe)) fun mIe =>
         letNat (ub2 (Nat.div lo (Nat.sub b 1)) (Nat.div hi a)) fun wt =>
         letNat (Nat.add acc (Nat.mul wt (Nat.sub mIe mIa))) fun acc' =>
         prev ie b mIe acc')
        acc)
private theorem chunkLoop_zero (T : KnotTier) (M cumR lo hi g ib bLim ia a mIa acc : ℕ) :
    T.chunkLoop M cumR lo hi g ib bLim 0 ia a mIa acc = acc := rfl
private theorem chunkLoop_succ (T : KnotTier) (lo hi g ib bLim d ia acc : ℕ) :
    T.chunkLoop T.M (T.cum T.R) lo hi g ib bLim (d + 1) ia (T.pos ia) (T.mass ia) acc =
      if ia < ib then
        let ie := T.nextIdx lo hi g ia ib bLim
        let a := T.pos ia
        let b := T.pos ie
        let wt := ub2 (lo / (b - 1)) (hi / a)
        T.chunkLoop T.M (T.cum T.R) lo hi g ib bLim d ie (T.pos ie) (T.mass ie) (acc + wt * (T.mass ie - T.mass ia))
      else acc := by
  change cnat (Nat.blt ia ib)
    (letNat _ fun _ => letNat _ fun _ => letNat _ fun _ => letNat _ fun _ => letNat _ fun _ =>
     letNat _ fun _ => _) acc = _
  rw [cnat_blt, letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq, nextIdxA_eq]
  rfl
noncomputable def KnotTier.chunk (T : KnotTier) (lo hi g ia ib : ℕ) : ℕ :=
  letNat T.M fun M =>
  letNat (T.cum T.R) fun cumR =>
  letNat (Nat.mod ib T.R) fun rIb =>
  letNat (Nat.add (Nat.mul (Nat.div ib T.R) M) (T.knot rIb)) fun bLim =>
  letNat (Nat.div ia T.R) fun qIa =>
  letNat (Nat.mod ia T.R) fun rIa =>
  letNat (Nat.add (Nat.mul qIa M) (T.knot rIa)) fun a0 =>
  letNat (Nat.add (Nat.mul qIa cumR) (T.cum rIa)) fun m0 =>
  T.chunkLoop M cumR lo hi g ib bLim ib ia a0 m0 0
structure ValidTier (T : KnotTier) : Prop where
  hR : 0 < T.R
  hL : T.xs.length = T.L
  hk0 : T.knot 0 = 0
  hk1 : T.knot 1 = 1
  hkR : T.knot T.R = T.M
  hk_strict : ∀ i < T.R, T.knot i < T.knot (i + 1)
  hk_dbl : ∀ i < T.R, 0 < i → T.knot (i + 1) ≤ 2 * T.knot i
  hceil : ∀ r < T.M, T.ceilKnot r ≤ T.R ∧ r ≤ T.knot (T.ceilKnot r) ∧
    (0 < r → T.knot (T.ceilKnot r) ≤ 2 * r)
  hcap_le : ∀ u < T.M, ∀ j < T.L, T.cap u (T.xs.getD j 0) ≤ 9 ^ T.w
  henv : ∀ u < T.M, ∀ y < T.M, ∀ j < T.L,
    (u * y) % T.M = T.xs.getD j 0 → lowProduct T.w y ≤ T.cap u (T.xs.getD j 0)
  hcum : ∀ i ≤ T.R,
    T.cum i = packDigits B48 (fun j => ∑ u ∈ range (T.knot i), T.cap u (T.xs.getD j 0)) 0 T.L
private theorem knot_mono {T : KnotTier} (V : ValidTier T) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ T.R) : T.knot i ≤ T.knot j := by
  induction j with
  | zero =>
    have h0 : i = 0 := by omega
    rw [h0]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (V.hk_strict j (by omega)).le
private theorem knot_lt {T : KnotTier} (V : ValidTier T) {i j : ℕ}
    (hij : i < j) (hj : j ≤ T.R) : T.knot i < T.knot j := by
  have h1 := knot_mono V (show i ≤ j - 1 by omega) (by omega)
  have h2 := V.hk_strict (j - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h2
  exact h1.trans_lt h2
theorem pos_eq (T : KnotTier) (idx : ℕ) : T.pos idx = (idx / T.R) * T.M + T.knot (idx % T.R) := rfl
theorem mass_eq (T : KnotTier) (idx : ℕ) : T.mass idx = (idx / T.R) * T.cum T.R + T.cum (idx % T.R) := rfl
theorem ceilIdx_eq (T : KnotTier) (t : ℕ) : T.ceilIdx t = (t / T.M) * T.R + T.ceilKnot (t % T.M) := rfl
theorem pos_strict {T : KnotTier} (V : ValidTier T) {i j : ℕ} (hij : i < j) :
    T.pos i < T.pos j := by
  rw [pos_eq, pos_eq]
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  rcases lt_or_eq_of_le (Nat.div_le_div_right (c := T.R) hij.le) with hdiv | hdiv
  · have hm : T.knot (i % T.R) < T.M := by
      rw [← V.hkR]; exact knot_lt V (Nat.mod_lt i V.hR) le_rfl
    have h1 : (i / T.R + 1) * T.M ≤ (j / T.R) * T.M := Nat.mul_le_mul_right _ hdiv
    rw [Nat.add_mul, one_mul] at h1
    omega
  · have hmod : i % T.R < j % T.R := by
      have e1 := Nat.div_add_mod i T.R; have e2 := Nat.div_add_mod j T.R
      rw [hdiv] at e1; omega
    have := knot_lt V hmod (Nat.mod_lt j V.hR).le
    rw [hdiv]; omega
theorem pos_mono {T : KnotTier} (V : ValidTier T) {i j : ℕ} (hij : i ≤ j) :
    T.pos i ≤ T.pos j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (pos_strict V hlt).le
theorem pos_one {T : KnotTier} (V : ValidTier T) : T.pos 1 = 1 := by
  rw [pos_eq]
  by_cases hR1 : T.R = 1
  · have hM1 : T.M = 1 := by rw [← V.hkR, hR1, V.hk1]
    rw [hR1, hM1]; simp [V.hk0]
  · have hlt : 1 < T.R := by have := V.hR; omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; simp [V.hk1]
theorem pos_ge_1 {T : KnotTier} (V : ValidTier T) {i : ℕ} (hi : 1 ≤ i) : 1 ≤ T.pos i := by
  rw [← pos_one V]; exact pos_mono V hi
theorem pos_succ_le_dbl {T : KnotTier} (V : ValidTier T) {i : ℕ} (hi : 1 ≤ i) :
    T.pos (i + 1) ≤ 2 * T.pos i := by
  rw [pos_eq, pos_eq]
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  by_cases hwrap : i % T.R + 1 < T.R
  · have heq : i + 1 = T.R * (i / T.R) + (i % T.R + 1) := by
      have := Nat.div_add_mod i T.R; omega
    have hd : (i + 1) / T.R = i / T.R := by
      rw [heq, Nat.mul_add_div V.hR, Nat.div_eq_of_lt hwrap, add_zero]
    have hm : (i + 1) % T.R = i % T.R + 1 := by
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
    rw [hd, hm]
    by_cases hz : i % T.R = 0
    · rw [hz, V.hk0, V.hk1]
      have hdiv_pos : 1 ≤ i / T.R := by
        have hdm := Nat.div_add_mod i T.R
        rw [hz, add_zero] at hdm
        exact Nat.div_pos (by
          by_contra hlt; have : i / T.R = 0 := Nat.div_eq_of_lt (by omega)
          rw [this, mul_zero] at hdm; omega) V.hR
      have hmul : 1 ≤ (i / T.R) * T.M := Nat.mul_pos hdiv_pos hM
      omega
    · have := V.hk_dbl (i % T.R) (Nat.mod_lt i V.hR) (by omega)
      omega
  · have hrm : i % T.R = T.R - 1 := by have := Nat.mod_lt i V.hR; omega
    have heq : i + 1 = T.R * (i / T.R + 1) := by
      have := Nat.div_add_mod i T.R
      have hR1 : 1 ≤ T.R := V.hR
      rw [Nat.mul_add, mul_one]; omega
    have hdiv : (i + 1) / T.R = i / T.R + 1 := by rw [heq, Nat.mul_div_right _ V.hR]
    have hmod : (i + 1) % T.R = 0 := by rw [heq, Nat.mul_mod_right]
    rw [hdiv, hmod, V.hk0, Nat.add_zero, Nat.add_mul, one_mul]
    by_cases hR1 : T.R = 1
    · have hM1 : T.M = 1 := by rw [← V.hkR, hR1, V.hk1]
      rw [hR1, hM1, Nat.div_one]; omega
    · have hR2 : 2 ≤ T.R := by have := V.hR; omega
      have := V.hk_dbl (T.R - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel V.hR, V.hkR] at this
      rw [hrm]; omega
theorem pos_ceilIdx_bounds {T : KnotTier} (V : ValidTier T) {t : ℕ} (ht : 0 < t) :
    t ≤ T.pos (T.ceilIdx t) ∧ T.pos (T.ceilIdx t) ≤ 2 * t := by
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  obtain ⟨hcR, hcr, hcdbl⟩ := V.hceil (t % T.M) (Nat.mod_lt t hM)
  rw [pos_eq, ceilIdx_eq]
  have hdivmod : (t / T.M) * T.M + t % T.M = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t T.M
  have hmodlt : t % T.M < T.M := Nat.mod_lt t hM
  by_cases htop : T.ceilKnot (t % T.M) = T.R
  · have heq : t / T.M * T.R + T.R = T.R * (t / T.M + 1) := by ring
    have hdiv : (t / T.M * T.R + T.R) / T.R = t / T.M + 1 := by rw [heq, Nat.mul_div_right _ V.hR]
    have hmod : (t / T.M * T.R + T.R) % T.R = 0 := by rw [heq, Nat.mul_mod_right]
    rw [htop, hdiv, hmod, V.hk0, Nat.add_zero, Nat.add_mul, one_mul]
    by_cases hz : t % T.M = 0
    · have h1 : 1 ≤ t / T.M := by
        rw [hz, add_zero] at hdivmod
        by_contra h0
        have h0' : t / T.M = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [h0', zero_mul] at hdivmod; omega
      have hmul : T.M ≤ (t / T.M) * T.M := Nat.le_mul_of_pos_left T.M h1
      omega
    · have hrem : T.M ≤ 2 * (t % T.M) := by
        have := hcdbl (by omega); rwa [htop, V.hkR] at this
      omega
  · have hlt : T.ceilKnot (t % T.M) < T.R := by omega
    have hdiv : (t / T.M * T.R + T.ceilKnot (t % T.M)) / T.R = t / T.M := by
      rw [Nat.mul_comm (t / T.M), Nat.mul_add_div V.hR, Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (t / T.M * T.R + T.ceilKnot (t % T.M)) % T.R = T.ceilKnot (t % T.M) := by
      rw [Nat.mul_comm (t / T.M), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, hmod]
    constructor
    · omega
    · by_cases hz : t % T.M = 0
      · have hle : T.knot (T.ceilKnot (t % T.M)) ≤ T.M :=
          (knot_mono V hcR le_rfl).trans V.hkR.le
        have h1 : 1 ≤ t / T.M := by
          rw [hz, add_zero] at hdivmod
          by_contra h0
          have h0' : t / T.M = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
          rw [h0', zero_mul] at hdivmod; omega
        have hmul : T.M ≤ (t / T.M) * T.M := Nat.le_mul_of_pos_left T.M h1
        omega
      · have := hcdbl (by omega)
        omega
private theorem period_cap_sum {T : KnotTier} (V : ValidTier T) (j : ℕ) (idx : ℕ) :
    (idx / T.R) * (∑ u ∈ range T.M, T.cap u (T.xs.getD j 0)) +
      (∑ u ∈ range (T.knot (idx % T.R)), T.cap u (T.xs.getD j 0)) =
    ∑ q ∈ range (T.pos idx), T.cap (q % T.M) (T.xs.getD j 0) := by
  have shift (k n : ℕ) (hn : n ≤ T.M) :
      (∑ u ∈ range n, T.cap ((k * T.M + u) % T.M) (T.xs.getD j 0)) =
        ∑ u ∈ range n, T.cap u (T.xs.getD j 0) := by
    apply sum_congr rfl
    intro u hu
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt ((mem_range.mp hu).trans_le hn)]
  have whole (k : ℕ) :
      (∑ q ∈ range (k * T.M), T.cap (q % T.M) (T.xs.getD j 0)) =
        k * ∑ u ∈ range T.M, T.cap u (T.xs.getD j 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, sum_range_add, shift k T.M le_rfl, ih, Nat.succ_mul]
  rw [pos_eq, sum_range_add, whole, shift _ _ (by rw [← V.hkR]; exact knot_mono V (Nat.mod_lt idx V.hR).le le_rfl)]
private theorem mass_pack {T : KnotTier} (V : ValidTier T) (idx : ℕ) :
    T.mass idx = packDigits B48
      (fun j => ∑ q ∈ range (T.pos idx), T.cap (q % T.M) (T.xs.getD j 0)) 0 T.L := by
  rw [mass_eq, V.hcum T.R le_rfl, V.hcum (idx % T.R) (Nat.mod_lt idx V.hR).le, V.hkR]
  simp only [packDigits_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [zero_add]
  rw [← period_cap_sum V j idx]
  ring
private theorem packDigits_sub {B : ℕ} (c1 c2 : ℕ → ℕ) (n : ℕ)
    (hle : ∀ i < n, c1 i ≤ c2 i) :
    packDigits B c2 0 n - packDigits B c1 0 n = packDigits B (fun i => c2 i - c1 i) 0 n := by
  have h : packDigits B c1 0 n + packDigits B (fun i => c2 i - c1 i) 0 n = packDigits B c2 0 n := by
    simp only [packDigits_sum, ← sum_add_distrib, zero_add]
    apply sum_congr rfl
    intro i hi
    rw [← Nat.add_mul, Nat.add_sub_cancel' (hle i (mem_range.mp hi))]
  omega
theorem mass_diff_pack {T : KnotTier} (V : ValidTier T) {ia ib : ℕ} (hle : ia ≤ ib) :
    T.mass ib - T.mass ia = packDigits B48
      (fun j => ∑ q ∈ Ico (T.pos ia) (T.pos ib), T.cap (q % T.M) (T.xs.getD j 0)) 0 T.L := by
  rw [mass_pack V ib, mass_pack V ia]
  have hp := pos_mono V hle
  have hsub (j : ℕ) : (∑ q ∈ range (T.pos ia), T.cap (q % T.M) (T.xs.getD j 0)) ≤
      ∑ q ∈ range (T.pos ib), T.cap (q % T.M) (T.xs.getD j 0) :=
    sum_le_sum_of_subset (Finset.range_mono hp)
  rw [packDigits_sub _ _ _ (fun j _ => hsub j)]
  simp only [packDigits_sum, zero_add]
  apply sum_congr rfl
  intro j _
  congr 1
  have hsplit := sum_Ico_consecutive (fun q => T.cap (q % T.M) (T.xs.getD j 0)) (Nat.zero_le (T.pos ia)) hp
  simp only [Nat.Ico_zero_eq_range] at hsplit
  omega
theorem dyadic_harmonic (hi k : ℕ) : ∑ q ∈ Ico 1 (2 ^ k), hi / q ≤ k * hi := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hle2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    rw [← sum_Ico_consecutive _ hle hle2]
    have hblk : ∑ q ∈ Ico (2 ^ k) (2 ^ (k + 1)), hi / q ≤ hi := by
      calc
        _ ≤ ∑ _q ∈ Ico (2 ^ k) (2 ^ (k + 1)), hi / 2 ^ k :=
          sum_le_sum fun q hq => Nat.div_le_div_left (mem_Ico.mp hq).1 (by positivity)
        _ = (2 ^ (k + 1) - 2 ^ k) * (hi / 2 ^ k) := by simp
        _ = 2 ^ k * (hi / 2 ^ k) := by rw [pow_succ]; congr 1; omega
        _ ≤ hi := Nat.mul_div_le hi _
    calc
      _ ≤ k * hi + hi := Nat.add_le_add ih hblk
      _ = (k + 1) * hi := by ring
private theorem step_weight_bound {T : KnotTier} (V : ValidTier T)
    {lo hi g ia ib bLim q : ℕ} (hlh : lo ≤ hi) (_hg : 1 ≤ g)
    (hia : 1 ≤ ia) (hiab : ia < ib) (hbLim : bLim = T.pos ib)
    (hqa : T.pos ia ≤ q) (hqb : q < T.pos (T.nextIdx lo hi g ia ib bLim)) :
    ub2 (lo / (T.pos (T.nextIdx lo hi g ia ib bLim) - 1)) (hi / T.pos ia) ≤ 4 * (hi / q) + 5 := by
  set ie := T.nextIdx lo hi g ia ib bLim
  set a := T.pos ia
  set b := T.pos ie
  have ha1 : 1 ≤ a := pos_ge_1 V hia
  have hia_lt_ie : ia < ie := by
    dsimp [ie, KnotTier.nextIdx]; rw [letNat_eq, letNat_eq, letNat_eq]; simp only [smaller_eq, larger_eq]; omega
  have hab : a < b := pos_strict V hia_lt_ie
  have hlo_hi : lo / (b - 1) ≤ hi / a :=
    (Nat.div_le_div_right hlh).trans (Nat.div_le_div_left (by omega) ha1)
  have hub : ub2 (lo / (b - 1)) (hi / a) ≤ hi / a + 1 := ub2_le hlo_hi
  set rawB := max (min (stopFast lo a bLim) (stopFast hi a bLim)) (min bLim (a + a / g))
  have habLim : a < bLim := by rw [hbLim]; exact pos_strict V hiab
  have hraw_gt : a < rawB := by
    have s1 := (stopFast_range (n := lo) habLim).1
    have s2 := (stopFast_range (n := hi) habLim).1
    exact lt_of_lt_of_le (lt_min s1 s2) (le_max_left ..)
  have hb_le : b ≤ max (2 * a) (2 * rawB) := by
    have hie_le : ie ≤ max (ia + 1) (T.ceilIdx rawB) := by
      dsimp only [ie, KnotTier.nextIdx]
      rw [letNat_eq, letNat_eq, letNat_eq]
      simp only [larger_eq, smaller_eq, nat_add_eq, nat_div_eq]
      exact min_le_right ..
    have hp1 := pos_mono V hie_le
    rcases le_or_gt (ia + 1) (T.ceilIdx rawB) with h | h
    · rw [max_eq_right h] at hp1
      exact hp1.trans ((pos_ceilIdx_bounds V (by omega)).2.trans (le_max_right ..))
    · rw [max_eq_left h.le] at hp1
      exact hp1.trans ((pos_succ_le_dbl V hia).trans (le_max_left ..))
  have hdiv_step : ∀ m, 0 < m → hi / m = hi / a → q < 4 * m → hi / a ≤ 4 * (hi / q) + 4 := by
    intro m hm heq hqm
    rw [← heq]
    have hq_pos : 0 < q := lt_of_lt_of_le ha1 hqa
    have h1 : hi < (hi / q + 1) * q := by
      have hdm := Nat.div_add_mod hi q
      have hml := Nat.mod_lt hi hq_pos
      rw [Nat.add_mul, one_mul, Nat.mul_comm (hi / q) q]
      omega
    have h2 : hi < (hi / q + 1) * (4 * m) := h1.trans (Nat.mul_lt_mul_of_pos_left hqm (Nat.succ_pos _))
    have h3 : hi / m < 4 * (hi / q + 1) := by
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2
    omega
  by_cases hraw_small : rawB ≤ 2 * a
  · have hq4 : q < 4 * a := by omega
    have := hdiv_step a ha1 rfl hq4; omega
  · have hraw_stop : rawB ≤ stopFast hi a bLim := by
      have hag : a + a / g ≤ 2 * a := by
        have : a / g ≤ a := Nat.div_le_self a g; omega
      have hmin : min bLim (a + a / g) ≤ 2 * a := (min_le_right ..).trans hag
      have hleft : min (stopFast lo a bLim) (stopFast hi a bLim) = rawB := by
        dsimp [rawB]; omega
      rw [← hleft]; exact min_le_right ..
    let m := rawB - 1
    have hma : a ≤ m := by omega
    have hm_lt : m < stopFast hi a bLim := by omega
    have hmeq : hi / m = hi / a := stopFast_const ha1 hma hm_lt
    have hq4 : q < 4 * m := by omega
    have := hdiv_step m (by omega) hmeq hq4; omega
theorem chunkLoop_spec {T : KnotTier} (V : ValidTier T)
    {lo hi g ib bLim : ℕ} (hlh : lo ≤ hi) (hg : 1 ≤ g) (hbLim : bLim = T.pos ib)
    (d ia acc : ℕ) (hia : 1 ≤ ia) (hfuel : ib - ia ≤ d) :
    ∃ f : ℕ → ℕ,
      T.chunkLoop T.M (T.cum T.R) lo hi g ib bLim d ia (T.pos ia) (T.mass ia) acc = acc + packDigits B48 f 0 T.L ∧
      (∀ z, lo ≤ z → z ≤ hi → ∀ j < T.L,
        (∑ q ∈ Ico (T.pos ia) (T.pos ib), dp (z / q) * T.cap (q % T.M) (T.xs.getD j 0)) ≤ f j) ∧
      (∀ j < T.L, f j ≤ ∑ q ∈ Ico (T.pos ia) (T.pos ib), (4 * (hi / q) + 5) * T.cap (q % T.M) (T.xs.getD j 0)) := by
  induction d generalizing ia acc with
  | zero =>
    have hge : ib ≤ ia := by omega
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · rw [chunkLoop_zero]; simp only [packDigits_sum, zero_mul, sum_const_zero, add_zero]
    · intro z _ _ j _
      have : T.pos ib ≤ T.pos ia := pos_mono V hge
      rw [Ico_eq_empty (by omega), sum_empty]
    · intro j _; exact Nat.zero_le _
  | succ d ih =>
    rw [chunkLoop_succ]
    by_cases hlt : ia < ib
    · rw [if_pos hlt]
      set ie := T.nextIdx lo hi g ia ib bLim
      have hie_gt : ia < ie := by
        dsimp [ie, KnotTier.nextIdx]; rw [letNat_eq, letNat_eq, letNat_eq]; simp only [smaller_eq, larger_eq]; omega
      have hie_le : ie ≤ ib := by
        dsimp [ie, KnotTier.nextIdx]; rw [letNat_eq, letNat_eq, letNat_eq]; simp only [smaller_eq]; exact min_le_left ..
      set a := T.pos ia
      set b := T.pos ie
      set wt := ub2 (lo / (b - 1)) (hi / a)
      have ha1 : 1 ≤ a := pos_ge_1 V hia
      have hab : a < b := pos_strict V hie_gt
      have hbc : b ≤ T.pos ib := pos_mono V hie_le
      obtain ⟨frest, hloop, hlow, hup⟩ :=
        ih ie (acc + wt * (T.mass ie - T.mass ia)) (by omega) (by omega)
      refine ⟨fun j => wt * (∑ q ∈ Ico a b, T.cap (q % T.M) (T.xs.getD j 0)) + frest j, ?_, ?_, ?_⟩
      · rw [hloop, mass_diff_pack V hie_gt.le, Nat.add_assoc]
        congr 1
        simp only [packDigits_sum, mul_sum, ← sum_add_distrib, zero_add]
        apply sum_congr rfl
        intro j _
        rw [← mul_sum]
        dsimp only [a, b]
        ring
      · intro z hlz hzh j hj
        rw [← sum_Ico_consecutive _ hab.le hbc]
        apply Nat.add_le_add _ (hlow z hlz hzh j hj)
        rw [mul_sum]
        apply sum_le_sum
        intro q hq
        obtain ⟨hqa, hqb⟩ := mem_Ico.mp hq
        apply Nat.mul_le_mul_right
        apply ub2_sound
        · exact (Nat.div_le_div_left (by omega : q ≤ b - 1) (by omega)).trans (Nat.div_le_div_right hlz)
        · exact (Nat.div_le_div_right hzh).trans (Nat.div_le_div_left hqa ha1)
      · intro j hj
        rw [← sum_Ico_consecutive _ hab.le hbc]
        apply Nat.add_le_add _ (hup j hj)
        rw [mul_sum]
        apply sum_le_sum
        intro q hq
        obtain ⟨hqa, hqb⟩ := mem_Ico.mp hq
        apply Nat.mul_le_mul_right
        exact step_weight_bound V hlh hg hia hlt hbLim hqa hqb
    · rw [if_neg hlt]
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · simp only [packDigits_sum, zero_mul, sum_const_zero, add_zero]
      · intro z _ _ j _
        have : T.pos ib ≤ T.pos ia := pos_mono V (by omega)
        rw [Ico_eq_empty (by omega), sum_empty]
      · intro j _; exact Nat.zero_le _
theorem chunk_lane_upper {T : KnotTier} (V : ValidTier T)
    {lo hi g ia ib z j : ℕ} (hlz : lo ≤ z) (hzh : z ≤ hi)
    (hg : 1 ≤ g) (hia : 1 ≤ ia) (hj : j < T.L)
    (hQ : T.pos ib ≤ 2 ^ 20) (hhi : 9 ^ T.w * (80 * hi + 5 * 2 ^ 20) < B48) :
    (∑ q ∈ Ico (T.pos ia) (T.pos ib), dp (z / q) * T.cap (q % T.M) (T.xs.getD j 0)) ≤
      lane (T.chunk lo hi g ia ib) j := by
  obtain ⟨f, hval, hlow, hup⟩ :=
    chunkLoop_spec V (hlz.trans hzh) hg rfl ib ia 0 hia (Nat.sub_le ib ia)
  have hsmall : ∀ i < T.L, f i < B48 := by
    intro i hiL
    have h1 := hup i hiL
    have hM : 0 < T.M := by unfold KnotTier.M; positivity
    have h2 : ∑ q ∈ Ico (T.pos ia) (T.pos ib), (4 * (hi / q) + 5) * T.cap (q % T.M) (T.xs.getD i 0) ≤
        9 ^ T.w * (80 * hi + 5 * 2 ^ 20) := by
      have hsub : Ico (T.pos ia) (T.pos ib) ⊆ Ico 1 (2 ^ 20) :=
        Ico_subset_Ico (pos_ge_1 V hia) hQ
      calc
        _ ≤ ∑ q ∈ Ico (T.pos ia) (T.pos ib), (4 * (hi / q) + 5) * 9 ^ T.w :=
          sum_le_sum fun q _ => Nat.mul_le_mul_left _ (V.hcap_le _ (Nat.mod_lt q hM) i hiL)
        _ ≤ ∑ q ∈ Ico 1 (2 ^ 20), (4 * (hi / q) + 5) * 9 ^ T.w := sum_le_sum_of_subset hsub
        _ = 9 ^ T.w * (4 * (∑ q ∈ Ico 1 (2 ^ 20), hi / q) + ∑ _q ∈ Ico 1 (2 ^ 20), 5) := by
          rw [← sum_mul, Nat.mul_comm, sum_add_distrib, ← mul_sum]
        _ ≤ 9 ^ T.w * (4 * (20 * hi) + 5 * 2 ^ 20) := by
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add (Nat.mul_le_mul_left 4 (dyadic_harmonic hi 20))
          simp
        _ = 9 ^ T.w * (80 * hi + 5 * 2 ^ 20) := by ring
    exact (h1.trans h2).trans_lt hhi
  have hunpack : lane (T.chunk lo hi g ia ib) j = f j := by
    unfold lane KnotTier.chunk
    rw [letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq]
    change (T.chunkLoop T.M (T.cum T.R) lo hi g ib (T.pos ib) ib ia (T.pos ia) (T.mass ia) 0 / B48 ^ j) % B48 = f j
    rw [hval, zero_add]
    simpa only [zero_add] using unpack_digit (B := B48) (by decide) f j 0 T.L hj (by simpa using hsmall)
  rw [hunpack]
  exact hlow z hlz hzh j hj
theorem tier_window_bound {T : KnotTier} (V : ValidTier T)
    {n lo hi g ib j : ℕ} (hn : 0 < n) (hg : 1 ≤ g) (hj : j < T.L)
    (hx : n % T.M = T.xs.getD j 0)
    (hlo : lo ≤ n / T.M) (hhi_n : n / T.M ≤ hi)
    (hib : 1 ≤ ib) (hlong : 10 ^ (T.w - 1) * T.pos ib ≤ n)
    (hQ : T.pos ib ≤ 2 ^ 20) (hroom : 9 ^ T.w * (80 * hi + 5 * 2 ^ 20) < B48) :
    digitProductSum n ≤ lane (T.chunk lo hi g 1 ib) j +
      spacedTail (lo * T.M) ((hi + 1) * T.M - 1) (T.pos ib) := by
  let Q := T.pos ib
  have hQp : 0 < Q := pos_ge_1 V hib
  have htotal : digitProductSum n = ∑ q ∈ n.divisors, dp (n / q) :=
    (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
  have hsplit := sum_filter_add_sum_filter_not n.divisors (fun q => q < Q) (fun q => dp (n / q))
  have hnot : (n.divisors.filter fun q => ¬ q < Q) = n.divisors.filter fun q => Q ≤ q := by
    ext q; simp only [mem_filter, not_lt]
  rw [htotal, ← hsplit, hnot]
  apply Nat.add_le_add
  · have hM : 0 < T.M := by unfold KnotTier.M; positivity
    have hsub : n.divisors.filter (fun q => q < Q) ⊆ Ico 1 Q := by
      intro q hq
      obtain ⟨dv, hlt⟩ := mem_filter.mp hq
      exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors dv, hlt⟩
    calc
      (∑ q ∈ n.divisors with q < Q, dp (n / q))
          ≤ ∑ q ∈ n.divisors with q < Q, dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨dv, hlt⟩ := mem_filter.mp hq
        have hdvd := Nat.dvd_of_mem_divisors dv
        have hqp := Nat.pos_of_mem_divisors dv
        have hlarge : 10 ^ (T.w - 1) ≤ n / q :=
          (Nat.le_div_iff_mul_le hqp).mpr ((Nat.mul_le_mul_left _ hlt.le).trans hlong)
        rw [split_low_full T.w (n / q) (fun _ => hlarge), Nat.mul_comm (lowProduct T.w _)]
        have heq : (n / q) / 10 ^ T.w = (n / T.M) / q := by
          unfold KnotTier.M; rw [Nat.div_div_eq_div_mul, Nat.mul_comm q, ← Nat.div_div_eq_div_mul]
        rw [heq]
        apply Nat.mul_le_mul_left
        rw [← low_product_mod T.w (n / q)]
        exact V.henv (q % T.M) (Nat.mod_lt q hM) ((n / q) % T.M) (Nat.mod_lt _ hM) j hj (by
          rw [← Nat.mul_mod, Nat.mul_div_cancel' hdvd, hx])
      _ ≤ ∑ q ∈ Ico 1 Q, dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0) :=
        sum_le_sum_of_subset hsub
      _ = ∑ q ∈ Ico (T.pos 1) (T.pos ib), dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0) := by
        rw [pos_one V]
      _ ≤ lane (T.chunk lo hi g 1 ib) j :=
        chunk_lane_upper V hlo hhi_n hg le_rfl hj hQ hroom
  · have hM : 0 < T.M := by unfold KnotTier.M; positivity
    have hlow_n : lo * T.M ≤ n := by
      have := Nat.div_add_mod n T.M; nlinarith
    have hhi_n' : n ≤ (hi + 1) * T.M - 1 := by
      have hlt : n < (hi + 1) * T.M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le hhi_n)
      omega
    exact spacedTail_sound hn hlow_n hhi_n' hQp
theorem tier_shared_bound {T : KnotTier} (V : ValidTier T)
    {n lo hi s t m g ib j : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hmib : m ≤ ib) (hg : 1 ≤ g)
    (hj : j < T.L) (hx : n % T.M = T.xs.getD j 0)
    (hls : lo ≤ s) (hsn : s ≤ n / T.M) (hnt : n / T.M ≤ t) (hth : t ≤ hi)
    (hlong : 10 ^ (T.w - 1) * T.pos ib ≤ n)
    (hQ : T.pos ib ≤ 2 ^ 20) (hroom : 9 ^ T.w * (80 * hi + 5 * 2 ^ 20) < B48) :
    digitProductSum n ≤ lane (T.chunk s t m 1 m) j + lane (T.chunk lo hi g m ib) j +
      spacedTail (lo * T.M) ((hi + 1) * T.M - 1) (T.pos ib) := by
  let Q := T.pos ib
  have hQp : 0 < Q := pos_ge_1 V (hm.trans hmib)
  have htotal : digitProductSum n = ∑ q ∈ n.divisors, dp (n / q) :=
    (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
  have hsplit := sum_filter_add_sum_filter_not n.divisors (fun q => q < Q) (fun q => dp (n / q))
  have hnot : (n.divisors.filter fun q => ¬ q < Q) = n.divisors.filter fun q => Q ≤ q := by
    ext q; simp only [mem_filter, not_lt]
  rw [htotal, ← hsplit, hnot]
  apply Nat.add_le_add
  · have hM : 0 < T.M := by unfold KnotTier.M; positivity
    have hsub : n.divisors.filter (fun q => q < Q) ⊆ Ico 1 Q := by
      intro q hq
      obtain ⟨dv, hlt⟩ := mem_filter.mp hq
      exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors dv, hlt⟩
    have hhead : (∑ q ∈ n.divisors with q < Q, dp (n / q)) ≤
        ∑ q ∈ Ico (T.pos 1) (T.pos ib), dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0) := by
      rw [pos_one V]
      calc
        _ ≤ ∑ q ∈ n.divisors with q < Q, dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0) := by
          apply sum_le_sum; intro q hq
          obtain ⟨dv, hlt⟩ := mem_filter.mp hq
          have hdvd := Nat.dvd_of_mem_divisors dv
          have hqp := Nat.pos_of_mem_divisors dv
          have hlarge : 10 ^ (T.w - 1) ≤ n / q :=
            (Nat.le_div_iff_mul_le hqp).mpr ((Nat.mul_le_mul_left _ hlt.le).trans hlong)
          rw [split_low_full T.w (n / q) (fun _ => hlarge), Nat.mul_comm (lowProduct T.w _)]
          have heq : (n / q) / 10 ^ T.w = (n / T.M) / q := by
            unfold KnotTier.M; rw [Nat.div_div_eq_div_mul, Nat.mul_comm q, ← Nat.div_div_eq_div_mul]
          rw [heq]
          apply Nat.mul_le_mul_left
          rw [← low_product_mod T.w (n / q)]
          exact V.henv (q % T.M) (Nat.mod_lt q hM) ((n / q) % T.M) (Nat.mod_lt _ hM) j hj (by
            rw [← Nat.mul_mod, Nat.mul_div_cancel' hdvd, hx])
        _ ≤ _ := sum_le_sum_of_subset hsub
    refine hhead.trans ?_
    rw [← sum_Ico_consecutive _ (pos_mono V hm) (pos_mono V hmib)]
    apply Nat.add_le_add
    · exact chunk_lane_upper V hsn hnt hm le_rfl hj ((pos_mono V hmib).trans hQ)
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 80 hth) _)) hroom)
    · exact chunk_lane_upper V (hls.trans hsn) (hnt.trans hth) hg hm hj hQ hroom
  · have hM : 0 < T.M := by unfold KnotTier.M; positivity
    have hlow_n : lo * T.M ≤ n := by
      have := Nat.div_add_mod n T.M; nlinarith
    have hhi_n' : n ≤ (hi + 1) * T.M - 1 := by
      have hlt : n < (hi + 1) * T.M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le (hnt.trans hth))
      omega
    exact spacedTail_sound hn hlow_n hhi_n' hQp
noncomputable def modPowLoop (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | d + 1, base, e, acc =>
    cnat (Nat.beq e 0) acc
      (let acc' := cnat (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc base) m) acc
       modPowLoop m d (Nat.mod (Nat.mul base base) m) (Nat.div e 2) acc')
noncomputable def modPow (a e m : ℕ) : ℕ :=
  modPowLoop m 48 (Nat.mod a m) e (Nat.mod 1 m)
private theorem modPowLoop_eq (m : ℕ) :
    ∀ d base e acc, e < 2 ^ d →
      modPowLoop m d (base % m) e (acc % m) = (acc * base ^ e) % m
  | 0, base, e, acc, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowLoop]
  | d + 1, base, e, acc, he => by
    unfold modPowLoop
    simp only [cnat_beq, nat_mod_eq, nat_mul_eq, nat_div_eq]
    by_cases he0 : e = 0
    · rw [if_pos he0, he0, pow_zero, mul_one]
    rw [if_neg he0]
    have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at he; omega
    have hbase : base % m * (base % m) % m = (base * base) % m := (Nat.mul_mod base base m).symm
    rw [hbase]
    by_cases hodd : e % 2 = 1
    · rw [if_pos hodd]
      have hacc : acc % m * (base % m) % m = (acc * base) % m := (Nat.mul_mod acc base m).symm
      rw [hacc, modPowLoop_eq m d (base * base) (e / 2) (acc * base) hdiv]
      have hexp : acc * base * (base * base) ^ (e / 2) = acc * base ^ e := by
        rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      rw [hexp]
    · rw [if_neg hodd, modPowLoop_eq m d (base * base) (e / 2) acc hdiv]
      have hexp : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
      rw [hexp]
theorem modPow_eq {a e m : ℕ} (he : e < 2 ^ 48) : modPow a e m = a ^ e % m := by
  unfold modPow
  simp only [nat_mod_eq]
  simpa using modPowLoop_eq m 48 a e 1 he
private theorem lucas_prime {p a : ℕ} (hp : 2 ≤ p)
    (hpow : a ^ (p - 1) % p = 1)
    (hord : ∀ q, q.Prime → q ∣ (p - 1) → a ^ ((p - 1) / q) % p ≠ 1) :
    p.Prime := by
  have h1 : ∃ d, 0 < d ∧ a ^ d % p = 1 := ⟨p - 1, by omega, hpow⟩
  classical
  let d := Nat.find h1
  have hd_pos : 0 < d := (Nat.find_spec h1).1
  have hd_pow : a ^ d % p = 1 := (Nat.find_spec h1).2
  have hd_min : ∀ k, 0 < k → k < d → a ^ k % p ≠ 1 := fun k hk hlt =>
    fun h => Nat.find_min h1 hlt ⟨hk, h⟩
  have hd_dvd : d ∣ (p - 1) := by
    have hrem : a ^ ((p - 1) % d) % p = 1 := by
      have hmul : a ^ (d * ((p - 1) / d)) % p = 1 := by
        rw [pow_mul, Nat.pow_mod, hd_pow, one_pow, Nat.mod_eq_of_lt (by omega)]
      have hdiv := Nat.div_add_mod (p - 1) d
      have hsplit : a ^ (p - 1) % p = (a ^ (d * ((p - 1) / d)) % p * (a ^ ((p - 1) % d) % p)) % p := by
        rw [← Nat.mul_mod, ← pow_add, hdiv]
      rw [hpow, hmul, one_mul, Nat.mod_mod] at hsplit
      exact hsplit.symm
    by_contra hndvd
    have hr_pos : 0 < (p - 1) % d := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    exact hd_min _ hr_pos (Nat.mod_lt _ hd_pos) hrem
  have hd_eq : d = p - 1 := by
    rcases hd_dvd with ⟨k, hk⟩
    by_cases hk1 : k = 1
    · rw [hk1, mul_one] at hk; exact hk.symm
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
      have hq_p1 : q ∣ (p - 1) := hqdvd.trans ⟨d, by rw [hk, mul_comm]⟩
      obtain ⟨t, ht⟩ := hqdvd
      have hdiv_eq : (p - 1) / q = d * t := by
        rw [hk, ht, show d * (q * t) = q * (d * t) by ring, Nat.mul_div_right _ hqp.pos]
      have hcontr : a ^ ((p - 1) / q) % p = 1 := by
        rw [hdiv_eq, pow_mul, Nat.pow_mod, hd_pow, one_pow, Nat.mod_eq_of_lt (by omega)]
      exact absurd hcontr (hord q hqp hq_p1)
  have hnz : ∀ k, a ^ k % p ≠ 0 := by
    intro k hk
    by_cases hkp : k ≤ p - 1
    · have : a ^ (p - 1) % p = 0 := by
        rw [show p - 1 = k + (p - 1 - k) by omega, pow_add, Nat.mul_mod, hk, zero_mul, Nat.zero_mod]
      omega
    · have hmul : a ^ (k * (p - 1)) % p = 1 := by
        rw [mul_comm, pow_mul, Nat.pow_mod, hpow, one_pow, Nat.mod_eq_of_lt (by omega)]
      have hzero : a ^ (k * (p - 1)) % p = 0 := by
        rw [pow_mul, Nat.pow_mod, hk, zero_pow (by omega), Nat.zero_mod]
      omega
  have hinj : Set.InjOn (fun k => a ^ k % p) ↑(range (p - 1)) := by
    intro i hi j hj heq
    dsimp only at heq
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    wlog hle : i ≤ j generalizing i j
    · exact (this hj hi heq.symm hj' hi' (by omega)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso
      have h1 : a ^ (j - i) % p = 1 := by
        have hstep : a ^ (p - 1 - i) % p * (a ^ i % p) % p = a ^ (p - 1 - i) % p * (a ^ j % p) % p := by
          rw [heq]
        rw [← Nat.mul_mod, ← pow_add, show p - 1 - i + i = p - 1 by omega, hpow] at hstep
        rw [← Nat.mul_mod, ← pow_add, show p - 1 - i + j = (p - 1) + (j - i) by omega,
          pow_add, Nat.mul_mod, hpow, one_mul, Nat.mod_mod] at hstep
        exact hstep.symm
      exact hd_min (j - i) (by omega) (by omega) h1
  have hsub : (range (p - 1)).image (fun k => a ^ k % p) ⊆ Ico 1 p := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (hnz k), Nat.mod_lt _ (by omega)⟩
  have hcard : ((range (p - 1)).image (fun k => a ^ k % p)).card = (Ico 1 p).card := by
    rw [card_image_of_injOn hinj, card_range, Nat.card_Ico]
  have hsurj : (range (p - 1)).image (fun k => a ^ k % p) = Ico 1 p :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [Nat.prime_def_lt]
  refine ⟨hp, fun m hmlt hmdvd => ?_⟩
  by_contra hm1
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd (by omega)
  have hmem : m ∈ (range (p - 1)).image (fun k => a ^ k % p) := by
    rw [hsurj, mem_Ico]; omega
  obtain ⟨k, _, hk⟩ := mem_image.mp hmem
  have hmdvd_ak : m ∣ a ^ k := by
    have := Nat.div_add_mod (a ^ k) p
    rw [hk] at this
    have h1 : m ∣ p * (a ^ k / p) := hmdvd.trans (dvd_mul_right p _)
    have h2 : m ∣ p * (a ^ k / p) + m := dvd_add h1 dvd_rfl
    rwa [this] at h2
  have hmdvd_ap : m ∣ a ^ (k * (p - 1)) := by
    rw [pow_mul]; exact hmdvd_ak.trans (dvd_pow_self _ (by omega))
  have h1 : a ^ (k * (p - 1)) % p = 1 := by
    rw [mul_comm, pow_mul, Nat.pow_mod, hpow, one_pow, Nat.mod_eq_of_lt (by omega)]
  have h2 : a ^ (k * (p - 1)) = p * (a ^ (k * (p - 1)) / p) + 1 := by
    have := Nat.div_add_mod (a ^ (k * (p - 1))) p; omega
  have hmdvd_1 : m ∣ 1 := by
    have hpq : m ∣ p * (a ^ (k * (p - 1)) / p) := hmdvd.trans (dvd_mul_right p _)
    rw [h2] at hmdvd_ap
    exact (Nat.dvd_add_right hpq).mp hmdvd_ap
  have := Nat.le_of_dvd (by decide) hmdvd_1
  omega
inductive PrimeCert
  | small (p : ℕ)
  | lucas (p a : ℕ) (qs : List (PrimeCert × ℕ))
def PrimeCert.val : PrimeCert → ℕ
  | .small p => p
  | .lucas p _ _ => p
def checkTrialDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | d + 1, k =>
    Nat.blt p (Nat.mul k k) ||
    (!Nat.beq (Nat.mod p k) 0 && checkTrialDiv p d (Nat.add k 1))
private theorem checkTrialDiv_sound {p : ℕ} (hp : 2 ≤ p) :
    ∀ d k, 2 ≤ k → (∀ m, 2 ≤ m → m < k → ¬ m ∣ p) →
      p < (k + d) * (k + d) → checkTrialDiv p d k = true → p.Prime := by
  intro d
  induction d with
  | zero =>
    intro k hk hprev hbound _
    rw [Nat.prime_def_lt]
    refine ⟨hp, fun m hmlt hmdvd => ?_⟩
    by_contra hm1
    have hm2 : 2 ≤ m := by have := Nat.pos_of_dvd_of_pos hmdvd (by omega); omega
    by_cases hmk : m < k
    · exact hprev m hm2 hmk hmdvd
    · obtain ⟨q, hq⟩ := hmdvd
      have hq2 : 2 ≤ q := by
        by_contra h; have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hqk : q < k := by nlinarith
      exact hprev q hq2 hqk ⟨m, by rw [hq, mul_comm]⟩
  | succ d ih =>
    intro k hk hprev hbound hchk
    simp only [checkTrialDiv, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, Nat.blt_eq, nat_mul_eq, nat_mod_eq, nat_add_eq] at hchk
    rcases hchk with hgt | ⟨hndvd, hnext⟩
    · rw [Nat.prime_def_lt]
      refine ⟨hp, fun m hmlt hmdvd => ?_⟩
      by_contra hm1
      have hm2 : 2 ≤ m := by have := Nat.pos_of_dvd_of_pos hmdvd (by omega); omega
      by_cases hmk : m < k
      · exact hprev m hm2 hmk hmdvd
      · obtain ⟨q, hq⟩ := hmdvd
        have hq2 : 2 ≤ q := by
          by_contra h; have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have hqk : q < k := by nlinarith
        exact hprev q hq2 hqk ⟨m, by rw [hq, mul_comm]⟩
    · apply ih (k + 1) (by omega)
      · intro m hm2 hmlt hmdvd
        rcases lt_or_eq_of_le (show m ≤ k by omega) with hlt | rfl
        · exact hprev m hm2 hlt hmdvd
        · exact hndvd (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hmdvd))
      · simpa [show k + 1 + d = k + (d + 1) by omega] using hbound
      · exact hnext
def certProd : List (PrimeCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * certProd rest
mutual
noncomputable def checkPrimeCert : PrimeCert → Bool
  | .small p => Nat.ble 2 p && Nat.ble p 10000 && checkTrialDiv p 100 2
  | .lucas p a qs =>
    Nat.ble 2 p &&
    Nat.blt p (2 ^ 48) &&
    Nat.beq (certProd qs) (p - 1) &&
    Nat.beq (modPow a (p - 1) p) 1 &&
    checkLucasList p a qs
noncomputable def checkLucasList (p a : ℕ) : List (PrimeCert × ℕ) → Bool
  | [] => true
  | (c, _) :: rest =>
    checkPrimeCert c &&
    !Nat.beq (modPow a ((p - 1) / c.val) p) 1 &&
    checkLucasList p a rest
end
private theorem dvd_certProd_of_prime {q : ℕ} (hq : q.Prime) :
    ∀ qs : List (PrimeCert × ℕ),
      (∀ p ∈ qs, p.1.val.Prime) → q ∣ certProd qs → ∃ c ∈ qs, c.1.val = q := by
  intro qs
  induction qs with
  | nil =>
    intro _ hdvd
    simp only [certProd] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hq.two_le; omega)
  | cons x rest ih =>
    rcases x with ⟨c, e⟩
    intro hall hdvd
    simp only [certProd] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqp := hall (c, e) (by simp)
      have hqc : q ∣ c.val := hq.dvd_of_dvd_pow h1
      rcases hqp.eq_one_or_self_of_dvd q hqc with hq1 | hqeq
      · exact absurd hq1 hq.ne_one
      · exact ⟨(c, e), by simp, hqeq.symm⟩
    · obtain ⟨y, hy, heq⟩ := ih (fun p hp => hall p (by simp [hp])) h2
      exact ⟨y, by simp [hy], heq⟩
mutual
theorem checkPrimeCert_sound : ∀ c : PrimeCert, checkPrimeCert c = true → c.val.Prime
  | .small p, h => by
    simp only [checkPrimeCert, Bool.and_eq_true, Nat.ble_eq] at h
    exact checkTrialDiv_sound h.1.1 100 2 le_rfl (fun _ _ _ => by omega)
      (show p < (2 + 100) * (2 + 100) by omega) h.2
  | .lucas p a qs, h => by
    simp only [checkPrimeCert, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hp, hp48⟩, hprod⟩, hpow⟩, hlist⟩ := h
    have hall := checkLucasList_sound p a qs hlist
    have hprimes : ∀ x ∈ qs, x.1.val.Prime := fun x hx => (hall x hx).1
    apply lucas_prime hp (by rwa [modPow_eq (by omega)] at hpow)
    intro q hqp hqdvd
    rw [← hprod] at hqdvd
    obtain ⟨⟨c, e⟩, hmem, rfl⟩ := dvd_certProd_of_prime hqp qs hprimes hqdvd
    have hne := (hall (c, e) hmem).2
    have hdiv48 : (p - 1) / c.val < 2 ^ 48 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rwa [modPow_eq hdiv48] at hne
theorem checkLucasList_sound (p a : ℕ) :
    ∀ qs : List (PrimeCert × ℕ), checkLucasList p a qs = true →
      ∀ x ∈ qs, x.1.val.Prime ∧ modPow a ((p - 1) / x.1.val) p ≠ 1
  | [], _, x, hx => by simp at hx
  | (c, e) :: rest, h, x, hx => by
    simp only [checkLucasList, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      Nat.beq_eq, ne_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨checkPrimeCert_sound c h.1.1, h.1.2⟩
    · exact checkLucasList_sound p a rest h.2 x hmem
end
def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * factorValue xs
def goodFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, _) :: xs => p.Prime ∧ p.Coprime (factorValue xs) ∧ goodFactors xs
def factorScore : List (ℕ × ℕ) → ℕ → ℕ
  | [], r => dp r
  | (p, e) :: xs, r => ((List.range (e + 1)).map fun j => factorScore xs (r * p ^ j)).sum
theorem factorScore_eq (xs : List (ℕ × ℕ)) (h : goodFactors xs) (r : ℕ) :
    factorScore xs r = ∑ d ∈ (factorValue xs).divisors, dp (r * d) := by
  induction xs generalizing r with
  | nil => simp [factorValue, factorScore]
  | cons entry xs ih =>
    rcases entry with ⟨p, e⟩
    obtain ⟨prime, cop, tail⟩ := h
    have unique : (p ^ e).Coprime (factorValue xs) := cop.pow_left e
    simp only [factorScore, factorValue, Nat.divisors_mul, Finset.mul_def,
      sum_image (by exact unique.mul_injOn_divisors),
      sum_product' (f := fun a b => dp (r * (a * b))), Nat.sum_divisors_prime_pow prime,
      ih tail, mul_assoc]
    rw [← List.sum_toFinset _ (List.nodup_range (n := e + 1))]
    rw [show (List.range (e + 1)).toFinset = Finset.range (e + 1) by ext; simp]
noncomputable def fastFactorScore : List (ℕ × ℕ) → ℕ → ℕ
  | [], r => dpFast r
  | (p, e) :: xs, r => ((List.range (e + 1)).map fun j => fastFactorScore xs (r * p ^ j)).sum
theorem fastFactorScore_eq (xs : List (ℕ × ℕ)) (r : ℕ) :
    fastFactorScore xs r = factorScore xs r := by
  induction xs generalizing r with
  | nil => exact dpFast_eq r
  | cons entry xs ih => rcases entry with ⟨p, e⟩; simp only [fastFactorScore, factorScore, ih]
private theorem factorValue_map_eq (cs : List (PrimeCert × ℕ)) :
    factorValue (cs.map fun p => (p.1.val, p.2)) = certProd cs := by
  induction cs with
  | nil => rfl
  | cons y ys ih => rcases y with ⟨cy, ey⟩; simp [factorValue, certProd, ih]
noncomputable def checkGoodCerts : List (PrimeCert × ℕ) → Bool
  | [] => true
  | (c, _) :: rest =>
    checkPrimeCert c &&
    !Nat.beq (Nat.mod (certProd rest) c.val) 0 &&
    checkGoodCerts rest
theorem checkGoodCerts_sound (cs : List (PrimeCert × ℕ)) (h : checkGoodCerts cs = true) :
    goodFactors (cs.map fun p => (p.1.val, p.2)) := by
  induction cs with
  | nil => trivial
  | cons x rest ih =>
    rcases x with ⟨c, e⟩
    simp only [checkGoodCerts, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      nat_mod_eq] at h
    have hp := checkPrimeCert_sound c h.1.1
    refine ⟨hp, ?_, ih h.2⟩
    rw [factorValue_map_eq]
    exact hp.coprime_iff_not_dvd.mpr fun hdvd => h.1.2 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
noncomputable def checkFactored (k n : ℕ) (cs : List (PrimeCert × ℕ)) : Bool :=
  Nat.beq (certProd cs) n &&
  checkGoodCerts cs &&
  Nat.blt (fastFactorScore (cs.map fun p => (p.1.val, p.2)) 1) (12 * 9 ^ (k - 1))
theorem checkFactored_sound {k n : ℕ} (cs : List (PrimeCert × ℕ))
    (h : checkFactored k n cs = true) : digitProductSum n < 12 * 9 ^ (k - 1) := by
  simp only [checkFactored, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨hprod, hgood⟩, hscore⟩ := h
  let xs := cs.map fun p => (p.1.val, p.2)
  have hval : factorValue xs = n := (factorValue_map_eq cs).trans hprod
  rw [← hval]
  have h1 := factorScore_eq xs (checkGoodCerts_sound cs hgood) 1
  simp only [one_mul] at h1
  rw [fastFactorScore_eq] at hscore
  change (∑ d ∈ (factorValue xs).divisors, dp d) < _
  rw [← h1]
  exact hscore
def tierCovered (T : KnotTier) (k lo stop : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n / T.M → n / T.M < stop → n < 10 ^ k - 2 →
    n % T.M ∈ T.xs → digitProductSum n < 12 * 9 ^ (k - 1)
theorem tierCovered.join {T : KnotTier} {k a b c : ℕ}
    (u : tierCovered T k a b) (v : tierCovered T k b c) : tierCovered T k a c := by
  intro n hl hr hlt hmem
  rcases lt_or_ge (n / T.M) b with h | h
  · exact u n hl h hlt hmem
  · exact v n h hr hlt hmem
noncomputable def allLanesLt (L v budget : ℕ) : Bool :=
  letNatB budget fun b =>
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ prev rem =>
      letNatB rem fun r =>
      Nat.blt (Nat.mod r B48) b && prev (Nat.div r B48)) L v
private theorem allLanesLt_succ (L v budget : ℕ) :
    allLanesLt (L + 1) v budget = (Nat.blt (Nat.mod v B48) budget && allLanesLt L (Nat.div v B48) budget) := by
  unfold allLanesLt
  rw [letNatB_eq, letNatB_eq]
  dsimp only
  rw [letNatB_eq]
private theorem allLanesLt_spec (L v budget : ℕ) (h : allLanesLt L v budget = true) :
    ∀ j < L, lane v j < budget := by
  induction L generalizing v with
  | zero => intro j hj; omega
  | succ L ih =>
    rw [allLanesLt_succ, Bool.and_eq_true, Nat.blt_eq] at h
    intro j hj
    cases j with
    | zero =>
      unfold lane; simp only [nat_div_eq, nat_mod_eq, pow_zero, Nat.div_one]; exact h.1
    | succ j =>
      have := ih (v / B48) h.2 j (by omega)
      unfold lane at this ⊢
      simp only [nat_div_eq, nat_mod_eq] at this ⊢
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]
noncomputable def allLanesAddLt (L v1 v2 budget : ℕ) : Bool :=
  letNatB budget fun b =>
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ prev r1 r2 =>
      letNatB r1 fun a1 => letNatB r2 fun a2 =>
      Nat.blt (Nat.add (Nat.mod a1 B48) (Nat.mod a2 B48)) b &&
      prev (Nat.div a1 B48) (Nat.div a2 B48)) L v1 v2
private theorem allLanesAddLt_succ (L v1 v2 budget : ℕ) :
    allLanesAddLt (L + 1) v1 v2 budget =
      (Nat.blt (Nat.add (Nat.mod v1 B48) (Nat.mod v2 B48)) budget &&
       allLanesAddLt L (Nat.div v1 B48) (Nat.div v2 B48) budget) := by
  unfold allLanesAddLt
  rw [letNatB_eq, letNatB_eq]
  dsimp only
  rw [letNatB_eq, letNatB_eq]
private theorem allLanesAddLt_spec (L v1 v2 budget : ℕ) (h : allLanesAddLt L v1 v2 budget = true) :
    ∀ j < L, lane v1 j + lane v2 j < budget := by
  induction L generalizing v1 v2 with
  | zero => intro j hj; omega
  | succ L ih =>
    rw [allLanesAddLt_succ, Bool.and_eq_true, Nat.blt_eq] at h
    intro j hj
    cases j with
    | zero =>
      unfold lane; simp only [nat_div_eq, nat_mod_eq, pow_zero, Nat.div_one]; exact h.1
    | succ j =>
      have := ih (v1 / B48) (v2 / B48) h.2 j (by omega)
      unfold lane at this ⊢
      simp only [nat_div_eq, nat_mod_eq] at this ⊢
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
private theorem mem_xs_idx {T : KnotTier} (V : ValidTier T) {x : ℕ} (hx : x ∈ T.xs) :
    ∃ j < T.L, x = T.xs.getD j 0 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  refine ⟨j, by have := V.hL; omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl
theorem certBox {T : KnotTier} (V : ValidTier T) {k lo stop : ℕ} (ib g : ℕ)
    (hbounds : 1 ≤ lo ∧ lo < stop ∧ 1 ≤ g ∧ 1 ≤ ib ∧
      10 ^ (T.w - 1) * T.pos ib ≤ lo * T.M ∧
      T.pos ib ≤ 2 ^ 20 ∧ 9 ^ T.w * (80 * (stop - 1) + 5 * 2 ^ 20) < B48)
    (hpass : allLanesLt T.L (T.chunk lo (stop - 1) g 1 ib)
      (12 * 9 ^ (k - 1) - spacedTail (lo * T.M) (stop * T.M - 1) (T.pos ib)) = true) :
    tierCovered T k lo stop := by
  obtain ⟨hlo1, hlos, hg, hib, hlong, hQ, hroom⟩ := hbounds
  intro n hln hns _ hmem
  obtain ⟨j, hj, hxj⟩ := mem_xs_idx V hmem
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  have hn_pos : 0 < n := by have := Nat.div_add_mod n T.M; nlinarith
  have hlong_n : 10 ^ (T.w - 1) * T.pos ib ≤ n := by have := Nat.div_add_mod n T.M; nlinarith
  have h1 := tier_window_bound V hn_pos hg hj hxj hln (by omega) hib hlong_n hQ hroom
  have h2 := allLanesLt_spec T.L _ _ hpass j hj
  rw [show stop - 1 + 1 = stop by omega] at h1
  omega
noncomputable def sweepCheck (T : KnotTier) (m tail budget stop : ℕ) : ℕ → List ℕ → Bool
  | s, [] => allLanesAddLt T.L (T.chunk s (stop - 1) m 1 m) tail budget
  | s, dt :: dts =>
    let t := s + dt
    Nat.ble 1 dt && Nat.blt t stop &&
    allLanesAddLt T.L (T.chunk s (t - 1) m 1 m) tail budget &&
    sweepCheck T m tail budget stop t dts
private theorem findSweep {T : KnotTier} {m tail budget stop s z : ℕ} (dts : List ℕ)
    (hpass : sweepCheck T m tail budget stop s dts = true) (hlo : s ≤ z) (hhi : z < stop) :
    ∃ a b, s ≤ a ∧ a ≤ z ∧ z < b ∧ b ≤ stop ∧
      allLanesAddLt T.L (T.chunk a (b - 1) m 1 m) tail budget = true := by
  induction dts generalizing s with
  | nil => exact ⟨s, stop, le_rfl, hlo, hhi, le_rfl, hpass⟩
  | cons dt dts ih =>
    simp only [sweepCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hpass
    rcases lt_or_ge z (s + dt) with h | h
    · exact ⟨s, s + dt, le_rfl, hlo, h, hpass.1.1.2.le, hpass.1.2⟩
    · obtain ⟨a, b, ha, rest⟩ := ih hpass.2 h
      exact ⟨a, b, (by omega : s ≤ s + dt).trans ha, rest⟩
theorem certSweep {T : KnotTier} (V : ValidTier T) {k lo stop : ℕ} (m ib g : ℕ) (ts : List ℕ)
    (hbounds : 1 ≤ lo ∧ lo < stop ∧ 1 ≤ m ∧ m ≤ ib ∧ 1 ≤ g ∧
      10 ^ (T.w - 1) * T.pos ib ≤ lo * T.M ∧
      T.pos ib ≤ 2 ^ 20 ∧ 9 ^ T.w * (80 * (stop - 1) + 5 * 2 ^ 20) < B48)
    (hpass : sweepCheck T m (T.chunk lo (stop - 1) g m ib)
      (12 * 9 ^ (k - 1) - spacedTail (lo * T.M) (stop * T.M - 1) (T.pos ib)) stop lo ts = true) :
    tierCovered T k lo stop := by
  obtain ⟨hlo1, hlos, hm, hmib, hg, hlong, hQ, hroom⟩ := hbounds
  intro n hln hns _ hmem
  obtain ⟨j, hj, hxj⟩ := mem_xs_idx V hmem
  obtain ⟨a, b, hla, han, hnb, hbs, htest⟩ := findSweep ts hpass hln hns
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  have hn_pos : 0 < n := by have := Nat.div_add_mod n T.M; nlinarith
  have hlong_n : 10 ^ (T.w - 1) * T.pos ib ≤ n := by have := Nat.div_add_mod n T.M; nlinarith
  have h1 := tier_shared_bound V (lo := lo) (hi := stop - 1) (s := a) (t := b - 1)
    hn_pos hm hmib hg hj hxj hla han (by omega) (by omega) hlong_n hQ hroom
  have h2 := allLanesAddLt_spec T.L _ _ _ htest j hj
  rw [show stop - 1 + 1 = stop by omega] at h1
  omega
inductive CertItem
  | box (w ib g : ℕ)
  | sweep (w m ib g : ℕ) (dts : List ℕ)
  | single (ib g : ℕ) (excs : List (ℕ × List (PrimeCert × ℕ)))
noncomputable def checkSingle (T : KnotTier) (k lo ib g : ℕ)
    (excs : List (ℕ × List (PrimeCert × ℕ))) : Bool :=
  letNatB (T.chunk lo lo g 1 ib) fun v =>
  letNatB (12 * 9 ^ (k - 1) - spacedTail (lo * T.M) ((lo + 1) * T.M - 1) (T.pos ib)) fun budget =>
  letNatB (10 ^ k - 2) fun limitN =>
  (List.range T.L).all (fun j =>
    let x := T.xs.getD j 0
    Nat.blt (lane v j) budget ||
    Nat.ble limitN (lo * T.M + x) ||
    excs.any fun p => Nat.beq p.1 x) &&
  excs.all fun p => checkFactored k (lo * T.M + p.1) p.2
theorem certSingle {T : KnotTier} (V : ValidTier T) {k lo : ℕ} (ib g : ℕ)
    (excs : List (ℕ × List (PrimeCert × ℕ)))
    (hbounds : 1 ≤ lo ∧ 1 ≤ g ∧ 1 ≤ ib ∧
      10 ^ (T.w - 1) * T.pos ib ≤ lo * T.M ∧
      T.pos ib ≤ 2 ^ 20 ∧ 9 ^ T.w * (80 * lo + 5 * 2 ^ 20) < B48)
    (hpass : checkSingle T k lo ib g excs = true) :
    tierCovered T k lo (lo + 1) := by
  obtain ⟨hlo1, hg, hib, hlong, hQ, hroom⟩ := hbounds
  unfold checkSingle at hpass
  rw [letNatB_eq, letNatB_eq, letNatB_eq] at hpass
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hpass
  obtain ⟨hlanes, hfacts⟩ := hpass
  intro n hln hns hlt hmem
  obtain ⟨j, hj, hxj⟩ := mem_xs_idx V hmem
  have hchk := hlanes j hj
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, List.any_eq_true, Nat.beq_eq] at hchk
  have hdiv : n / T.M = lo := by omega
  have heq : lo * T.M + T.xs.getD j 0 = n := by
    rw [← hxj, ← hdiv, Nat.mul_comm]; exact Nat.div_add_mod n T.M
  rcases hchk with (hok | hge) | ⟨p, hp_mem, hp_eq⟩
  · have hM : 0 < T.M := by unfold KnotTier.M; positivity
    have hn_pos : 0 < n := by have := Nat.div_add_mod n T.M; nlinarith
    have hlong_n : 10 ^ (T.w - 1) * T.pos ib ≤ n := by have := Nat.div_add_mod n T.M; nlinarith
    have h1 := tier_window_bound V hn_pos hg hj hxj hln (by omega) hib hlong_n hQ hroom
    omega
  · omega
  · have hf := hfacts p hp_mem
    have hpeq : lo * T.M + p.1 = n := by rw [hp_eq, heq]
    rw [hpeq] at hf
    exact checkFactored_sound p.2 hf
noncomputable def checkCertList (T : KnotTier) (k : ℕ) : ℕ → List CertItem → Bool
  | _, [] => true
  | lo, CertItem.box w ib g :: rest =>
    let stop := lo + w
    Nat.ble 1 lo && Nat.ble 1 w && Nat.ble 1 g && Nat.ble 1 ib &&
    Nat.ble (10 ^ (T.w - 1) * T.pos ib) (lo * T.M) &&
    Nat.ble (T.pos ib) (2 ^ 20) &&
    Nat.blt (9 ^ T.w * (80 * (stop - 1) + 5 * 2 ^ 20)) B48 &&
    allLanesLt T.L (T.chunk lo (stop - 1) g 1 ib)
      (12 * 9 ^ (k - 1) - spacedTail (lo * T.M) (stop * T.M - 1) (T.pos ib)) &&
    checkCertList T k stop rest
  | lo, CertItem.sweep w m ib g dts :: rest =>
    let stop := lo + w
    Nat.ble 1 lo && Nat.ble 1 w && Nat.ble 1 m && Nat.ble m ib && Nat.ble 1 g &&
    Nat.ble (10 ^ (T.w - 1) * T.pos ib) (lo * T.M) &&
    Nat.ble (T.pos ib) (2 ^ 20) &&
    Nat.blt (9 ^ T.w * (80 * (stop - 1) + 5 * 2 ^ 20)) B48 &&
    (letNatB (T.chunk lo (stop - 1) g m ib) fun tail =>
     letNatB (12 * 9 ^ (k - 1) - spacedTail (lo * T.M) (stop * T.M - 1) (T.pos ib)) fun budget =>
     sweepCheck T m tail budget stop lo dts) &&
    checkCertList T k stop rest
  | lo, CertItem.single ib g excs :: rest =>
    Nat.ble 1 lo && Nat.ble 1 g && Nat.ble 1 ib &&
    Nat.ble (10 ^ (T.w - 1) * T.pos ib) (lo * T.M) &&
    Nat.ble (T.pos ib) (2 ^ 20) &&
    Nat.blt (9 ^ T.w * (80 * lo + 5 * 2 ^ 20)) B48 &&
    checkSingle T k lo ib g excs &&
    checkCertList T k (lo + 1) rest
def certListEnd : ℕ → List CertItem → ℕ
  | lo, [] => lo
  | lo, CertItem.box w _ _ :: rest => certListEnd (lo + w) rest
  | lo, CertItem.sweep w _ _ _ _ :: rest => certListEnd (lo + w) rest
  | lo, CertItem.single _ _ _ :: rest => certListEnd (lo + 1) rest
theorem checkCertList_sound {T : KnotTier} (V : ValidTier T) {k : ℕ}
    (lo : ℕ) (cs : List CertItem) (hpass : checkCertList T k lo cs = true) :
    tierCovered T k lo (certListEnd lo cs) := by
  induction cs generalizing lo with
  | nil =>
    intro n h1 h2; simp [certListEnd] at h2; omega
  | cons item rest ih =>
    cases item with
    | box w ib g =>
      simp only [checkCertList, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hpass
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hpass
      exact (certBox V ib g ⟨h1, by omega, h3, h4, h5, h6, h7⟩ h8).join (ih (lo + w) h9)
    | sweep w m ib g dts =>
      simp only [checkCertList] at hpass
      rw [letNatB_eq, letNatB_eq] at hpass
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hpass
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hpass
      exact (certSweep V m ib g dts ⟨h1, by omega, h3, h4, h5, h6, h7, h8⟩ h9).join (ih (lo + w) h10)
    | single ib g excs =>
      simp only [checkCertList, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hpass
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hpass
      exact (certSingle V ib g excs ⟨h1, h2, h3, h4, h5, h6⟩ h7).join (ih (lo + 1) h8)
theorem tiny_bound {k n : ℕ} (hk : 9 ≤ k) (np : 0 < n) (hsmall : n < 10 ^ 5) :
    digitProductSum n < 12 * 9 ^ (k - 1) := by
  have htot : digitProductSum n = ∑ q ∈ n.divisors with 1 ≤ q, dp (n / q) := by
    have h1 : digitProductSum n = ∑ q ∈ n.divisors, dp (n / q) :=
      (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
    rw [h1]
    congr 1; ext q; simp only [mem_filter, iff_self_and]
    exact fun hq => Nat.pos_of_mem_divisors hq
  rw [htot]
  have h1 := finite_tail_bound np (show n ≤ 99999 by omega) 1 (by decide)
  rw [Nat.div_one, ← fastLow_eq 16] at h1
  have h2 : fastLow 16 99999 < 12 * 9 ^ 8 := by decide +kernel
  have h3 : 12 * 9 ^ 8 ≤ 12 * 9 ^ (k - 1) :=
    Nat.mul_le_mul_left 12 (Nat.pow_le_pow_right (by decide) (by omega))
  omega
def dp3 (y : ℕ) : ℕ :=
  Nat.mul (Nat.div y 100) (Nat.mul (Nat.mod (Nat.div y 10) 10) (Nat.mod y 10))
theorem dp3_eq (y : ℕ) (hy : y < 1000) : lowProduct 3 y = dp3 y := by
  simp only [lowProduct, dp3, nat_mul_eq, nat_div_eq, nat_mod_eq, mul_one]
  have h1 : y / 10 / 10 = y / 100 := by omega
  have h2 : y / 100 % 10 = y / 100 := by omega
  rw [h1, h2]; ring
theorem dp3_add500 {y : ℕ} : dp3 y ≤ dp3 (y + 500) := by
  simp only [dp3, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have h1 : (y + 500) / 100 = y / 100 + 5 := by omega
  have h2 : (y + 500) / 10 % 10 = y / 10 % 10 := by omega
  have h3 : (y + 500) % 10 = y % 10 := by omega
  rw [h1, h2, h3]
  exact Nat.mul_le_mul_right _ (by omega)
noncomputable def cap3WithInv (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) : ℕ :=
  cnat (Nat.beq (Nat.mod u 5) 0) 0 <|
  cnat (Nat.beq (Nat.mod u 2) 1)
    (dp3 (Nat.mod (Nat.mul (inv1000 u) x) 1000)) <|
  cnat (Nat.beq (Nat.mod u 4) 2)
    (dp3 (Nat.add (Nat.mod (Nat.mul (inv1000 (Nat.div u 2)) (Nat.div x 2)) 500) 500)) <|
  cnat (Nat.beq (Nat.mod u 8) 4)
    (cnat (Nat.beq (Nat.mod x 4) 0)
      (let y0 := Nat.mod (Nat.mul (inv1000 (Nat.div u 4)) (Nat.div x 4)) 250
       larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 750))) 0)
    (cnat (Nat.beq (Nat.mod x 8) 0)
      (let y0 := Nat.mod (Nat.mul (inv125 (Nat.mod (Nat.div u 8) 125)) (Nat.div x 8)) 125
       larger (larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 625)))
              (larger (dp3 (Nat.add y0 750)) (dp3 (Nat.add y0 875)))) 0)
theorem dp3_le_729 {y : ℕ} (hy : y < 1000) : dp3 y ≤ 729 := by
  simp only [dp3, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have a : y / 100 ≤ 9 := by omega
  have b : y / 10 % 10 ≤ 9 := by omega
  have c : y % 10 ≤ 9 := by omega
  have h1 := Nat.mul_le_mul b c
  have h2 := Nat.mul_le_mul a h1
  omega
theorem cap3WithInv_le (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) :
    cap3WithInv inv1000 inv125 u x ≤ 9 ^ 3 := by
  unfold cap3WithInv
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq, larger_eq]
  by_cases h5 : u % 5 = 0
  · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h2 : u % 2 = 1
  · rw [if_pos h2]; exact dp3_le_729 (Nat.mod_lt _ (by decide))
  rw [if_neg h2]
  by_cases h4 : u % 4 = 2
  · rw [if_pos h4]
    exact dp3_le_729 (by have := Nat.mod_lt (inv1000 (u / 2) * (x / 2)) (by decide : 0 < 500); omega)
  rw [if_neg h4]
  by_cases h8 : u % 8 = 4
  · rw [if_pos h8]
    by_cases hx4 : x % 4 = 0
    · rw [if_pos hx4]
      have hlt := Nat.mod_lt (inv1000 (u / 4) * (x / 4)) (by decide : 0 < 250)
      exact max_le (dp3_le_729 (by omega)) (dp3_le_729 (by omega))
    · rw [if_neg hx4]; omega
  · rw [if_neg h8]
    by_cases hx8 : x % 8 = 0
    · rw [if_pos hx8]
      have hlt := Nat.mod_lt (inv125 (u / 8 % 125) * (x / 8)) (by decide : 0 < 125)
      exact max_le (max_le (dp3_le_729 (by omega)) (dp3_le_729 (by omega)))
                   (max_le (dp3_le_729 (by omega)) (dp3_le_729 (by omega)))
    · rw [if_neg hx8]; omega
private theorem mod_mul_cancel_inv {v inv y x m : ℕ}
    (hinv : (v * inv) % m = 1) (hvy : (v * y) % m = x % m) :
    y % m = (inv * x) % m := by
  have h1 : ((inv * v) * y) % m = (inv * x) % m := by
    calc
      ((inv * v) * y) % m = (inv * (v * y)) % m := by rw [Nat.mul_assoc]
      _ = (inv % m * ((v * y) % m)) % m := Nat.mul_mod inv (v * y) m
      _ = (inv % m * (x % m)) % m := by rw [hvy]
      _ = (inv * x) % m := (Nat.mul_mod inv x m).symm
  have h2 : ((inv * v) * y) % m = y % m := by
    rw [Nat.mul_mod, Nat.mul_comm inv v, hinv, one_mul, Nat.mod_mod]
  exact h2.symm.trans h1
theorem cap3WithInv_sound (inv1000 inv125 : ℕ → ℕ)
    (hinv1000 : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1)
    (hinv125 : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1)
    {u x y : ℕ} (hu : u < 1000) (hy : y < 1000)
    (hx2 : x % 2 = 0) (hx5 : x % 5 ≠ 0) (hxy : (u * y) % 1000 = x) :
    lowProduct 3 y ≤ cap3WithInv inv1000 inv125 u x := by
  rw [dp3_eq y hy]
  unfold cap3WithInv
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq, larger_eq]
  have hx1000 : x < 1000 := by rw [← hxy]; exact Nat.mod_lt _ (by decide)
  by_cases h5 : u % 5 = 0
  · exfalso
    have h1 : (u * y) % 5 = 0 := by rw [Nat.mul_mod, h5, zero_mul, Nat.zero_mod]
    have h2 : ((u * y) % 1000) % 5 = (u * y) % 5 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  rw [if_neg h5]
  by_cases h2 : u % 2 = 1
  · rw [if_pos h2]
    have hi := hinv1000 u hu h2 h5
    have hyeq := mod_mul_cancel_inv hi (hxy.trans (Nat.mod_eq_of_lt hx1000).symm)
    rw [Nat.mod_eq_of_lt hy] at hyeq; rw [hyeq]
  rw [if_neg h2]
  by_cases h4 : u % 4 = 2
  · rw [if_pos h4]
    have hi1000 := hinv1000 (u / 2) (by omega) (by omega) (by omega)
    have hi500 : ((u / 2) * inv1000 (u / 2)) % 500 = 1 := by
      have := Nat.mod_mod_of_dvd ((u / 2) * inv1000 (u / 2)) (show 500 ∣ 1000 by decide)
      omega
    have hvy : ((u / 2) * y) % 500 = (x / 2) % 500 := by
      have hu2 : 2 * (u / 2) = u := by omega
      have h1 : 2 * ((u / 2) * y) = u * y := by rw [← Nat.mul_assoc, hu2]
      have h2 := Nat.mul_mod_mul_left 2 ((u / 2) * y) 500
      rw [h1] at h2; omega
    have hy500 := mod_mul_cancel_inv hi500 hvy
    set y0 := (inv1000 (u / 2) * (x / 2)) % 500
    have hy0_lt : y0 < 500 := Nat.mod_lt _ (by decide)
    have hcases : y = y0 ∨ y = y0 + 500 := by omega
    rcases hcases with rfl | rfl
    · exact dp3_add500
    · exact le_rfl
  rw [if_neg h4]
  by_cases h8 : u % 8 = 4
  · rw [if_pos h8]
    by_cases hx4 : x % 4 = 0
    · rw [if_pos hx4]
      have hi1000 := hinv1000 (u / 4) (by omega) (by omega) (by omega)
      have hi250 : ((u / 4) * inv1000 (u / 4)) % 250 = 1 := by
        have := Nat.mod_mod_of_dvd ((u / 4) * inv1000 (u / 4)) (show 250 ∣ 1000 by decide)
        omega
      have hvy : ((u / 4) * y) % 250 = (x / 4) % 250 := by
        have hu4 : 4 * (u / 4) = u := by omega
        have h1 : 4 * ((u / 4) * y) = u * y := by rw [← Nat.mul_assoc, hu4]
        have h2 := Nat.mul_mod_mul_left 4 ((u / 4) * y) 250
        rw [h1] at h2; omega
      have hy250 := mod_mul_cancel_inv hi250 hvy
      set y0 := (inv1000 (u / 4) * (x / 4)) % 250
      have hy0_lt : y0 < 250 := Nat.mod_lt _ (by decide)
      have hcases : y = y0 ∨ y = y0 + 250 ∨ y = y0 + 500 ∨ y = y0 + 750 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact dp3_add500.trans (le_max_left _ _)
      · exact dp3_add500.trans (by rw [show y0 + 250 + 500 = y0 + 750 by omega]; exact le_max_right _ _)
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exfalso
      have h1 : (u * y) % 4 = 0 := by rw [Nat.mul_mod, show u % 4 = 0 by omega, zero_mul, Nat.zero_mod]
      have h2 : ((u * y) % 1000) % 4 = (u * y) % 4 := Nat.mod_mod_of_dvd _ (by decide)
      omega
  · rw [if_neg h8]
    by_cases hx8 : x % 8 = 0
    · rw [if_pos hx8]
      have hu8 : u % 8 = 0 := by omega
      have hv5 : (u / 8 % 125) % 5 ≠ 0 := by omega
      have hi125_m := hinv125 (u / 8 % 125) (Nat.mod_lt _ (by decide)) hv5
      have hi125 : ((u / 8) * inv125 (u / 8 % 125)) % 125 = 1 := by
        calc
          ((u / 8) * inv125 (u / 8 % 125)) % 125
              = ((u / 8 % 125) * (inv125 (u / 8 % 125) % 125)) % 125 := Nat.mul_mod _ _ _
          _ = ((u / 8 % 125) % 125 * (inv125 (u / 8 % 125) % 125)) % 125 := by rw [Nat.mod_mod]
          _ = ((u / 8 % 125) * inv125 (u / 8 % 125)) % 125 := (Nat.mul_mod _ _ _).symm
          _ = 1 := hi125_m
      have hvy : ((u / 8) * y) % 125 = (x / 8) % 125 := by
        have hu8' : 8 * (u / 8) = u := by omega
        have h1 : 8 * ((u / 8) * y) = u * y := by rw [← Nat.mul_assoc, hu8']
        have h2 := Nat.mul_mod_mul_left 8 ((u / 8) * y) 125
        rw [h1] at h2; omega
      have hy125 := mod_mul_cancel_inv hi125 hvy
      set y0 := (inv125 (u / 8 % 125) * (x / 8)) % 125
      have hy0_lt : y0 < 125 := Nat.mod_lt _ (by decide)
      have hcases : y = y0 ∨ y = y0 + 125 ∨ y = y0 + 250 ∨ y = y0 + 375 ∨
                    y = y0 + 500 ∨ y = y0 + 625 ∨ y = y0 + 750 ∨ y = y0 + 875 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (dp3_add500.trans (le_max_left _ _)).trans (le_max_left _ _)
      · exact (dp3_add500.trans (by rw [show y0 + 125 + 500 = y0 + 625 by omega]; exact le_max_right _ _)).trans (le_max_left _ _)
      · exact (dp3_add500.trans (by rw [show y0 + 250 + 500 = y0 + 750 by omega]; exact le_max_left _ _)).trans (le_max_right _ _)
      · exact (dp3_add500.trans (by rw [show y0 + 375 + 500 = y0 + 875 by omega]; exact le_max_right _ _)).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · exfalso
      have h1 : (u * y) % 8 = 0 := by rw [Nat.mul_mod, show u % 8 = 0 by omega, zero_mul, Nat.zero_mod]
      have h2 : ((u * y) % 1000) % 8 = (u * y) % 8 := Nat.mod_mod_of_dvd _ (by decide)
      omega
noncomputable def sumCapLoop (cap : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ prev u acc => prev (Nat.add u 1) (Nat.add acc (cap u x)))
private theorem sumCapLoop_zero (cap : ℕ → ℕ → ℕ) (x a acc : ℕ) :
    sumCapLoop cap x 0 a acc = acc := rfl
private theorem sumCapLoop_succ (cap : ℕ → ℕ → ℕ) (x d a acc : ℕ) :
    sumCapLoop cap x (d + 1) a acc = sumCapLoop cap x d (a + 1) (acc + cap a x) := rfl
noncomputable def sumCapRange (cap : ℕ → ℕ → ℕ) (x a b : ℕ) : ℕ :=
  sumCapLoop cap x (Nat.sub b a) a 0
theorem sumCapRange_eq (cap : ℕ → ℕ → ℕ) (x a b : ℕ) (hab : a ≤ b) :
    sumCapRange cap x a b = ∑ u ∈ Ico a b, cap u x := by
  unfold sumCapRange
  suffices h : ∀ d a acc, sumCapLoop cap x d a acc = acc + ∑ u ∈ Ico a (a + d), cap u x by
    have := h (b - a) a 0
    rw [zero_add, Nat.add_sub_cancel' hab] at this
    exact this
  intro d
  induction d with
  | zero => intro a acc; rw [sumCapLoop_zero]; simp
  | succ d ih =>
    intro a acc
    rw [sumCapLoop_succ, ih (a + 1) (acc + cap a x), Nat.add_assoc]
    congr 1
    rw [show a + (d + 1) = (a + 1) + d by omega, sum_eq_sum_Ico_succ_bot (by omega : a < (a + 1) + d)]
def sumG1 (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest => Nat.add (dp3 (Nat.mod (Nat.mul inv x) 1000)) (sumG1 x rest)
def sumG2 (x2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest => Nat.add (dp3 (Nat.add (Nat.mod (Nat.mul inv x2) 500) 500)) (sumG2 x2 rest)
def sumG4 (x4 : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest =>
    let y0 := Nat.mod (Nat.mul inv x4) 250
    Nat.add (larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 750))) (sumG4 x4 rest)
def sumG8 (x8 : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest =>
    let y0 := Nat.mod (Nat.mul inv x8) 125
    let m1 := larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 625))
    let m2 := larger (dp3 (Nat.add y0 750)) (dp3 (Nat.add y0 875))
    Nat.add (larger m1 m2) (sumG8 x8 rest)
def splitUs (inv1000 inv125 : ℕ → ℕ) : ℕ → ℕ → (List ℕ × List ℕ × List ℕ × List ℕ)
  | 0, _ => ([], [], [], [])
  | d + 1, u =>
    let (l1, l2, l4, l8) := splitUs inv1000 inv125 d (u + 1)
    if u % 5 = 0 then (l1, l2, l4, l8)
    else if u % 2 = 1 then (inv1000 u :: l1, l2, l4, l8)
    else if u % 4 = 2 then (l1, inv1000 (u / 2) :: l2, l4, l8)
    else if u % 8 = 4 then (l1, l2, inv1000 (u / 4) :: l4, l8)
    else (l1, l2, l4, inv125 (u / 8 % 125) :: l8)
noncomputable def sumBlock3X (l1 l2 l4 l8 : List ℕ) (x : ℕ) : ℕ :=
  let s12 := Nat.add (sumG1 x l1) (sumG2 (Nat.div x 2) l2)
  let s4 := cnat (Nat.beq (Nat.mod x 4) 0) (sumG4 (Nat.div x 4) l4) 0
  let s8 := cnat (Nat.beq (Nat.mod x 8) 0) (sumG8 (Nat.div x 8) l8) 0
  Nat.add s12 (Nat.add s4 s8)
theorem sumBlock3X_eq (inv1000 inv125 : ℕ → ℕ) (a b x : ℕ) (hab : a ≤ b) :
    let (l1, l2, l4, l8) := splitUs inv1000 inv125 (b - a) a
    sumBlock3X l1 l2 l4 l8 x = ∑ u ∈ Ico a b, cap3WithInv inv1000 inv125 u x := by
  suffices h : ∀ d a,
      let (l1, l2, l4, l8) := splitUs inv1000 inv125 d a
      sumBlock3X l1 l2 l4 l8 x = ∑ u ∈ Ico a (a + d), cap3WithInv inv1000 inv125 u x by
    have := h (b - a) a
    rwa [Nat.add_sub_cancel' hab] at this
  intro d
  induction d with
  | zero =>
    intro a; simp [splitUs, sumBlock3X, sumG1, sumG2, sumG4, sumG8, cnat_beq]
  | succ d ih =>
    intro a
    rw [show a + (d + 1) = (a + 1) + d by omega, sum_eq_sum_Ico_succ_bot (by omega : a < (a + 1) + d)]
    have hih := ih (a + 1)
    dsimp only [splitUs]
    rcases hsp : splitUs inv1000 inv125 d (a + 1) with ⟨l1, l2, l4, l8⟩
    rw [hsp] at hih
    dsimp only at hih ⊢
    rw [← hih]
    unfold cap3WithInv sumBlock3X
    simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq]
    by_cases h5 : a % 5 = 0
    · rw [if_pos h5, if_pos h5, zero_add]
    rw [if_neg h5, if_neg h5]
    by_cases h2 : a % 2 = 1
    · rw [if_pos h2, if_pos h2]
      simp only [sumG1, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
    rw [if_neg h2, if_neg h2]
    by_cases h4 : a % 4 = 2
    · rw [if_pos h4, if_pos h4]
      simp only [sumG2, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
    rw [if_neg h4, if_neg h4]
    by_cases h8 : a % 8 = 4
    · rw [if_pos h8, if_pos h8]
      by_cases hx4 : x % 4 = 0
      · simp only [hx4, if_true, sumG4, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
      · simp only [hx4, if_false]; omega
    · rw [if_neg h8, if_neg h8]
      by_cases hx8 : x % 8 = 0
      · simp only [hx8, if_true, sumG8, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
      · simp only [hx8, if_false]; omega
noncomputable def packList48 (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add (f x) (Nat.mul B48 (packList48 f xs))
theorem packList48_eq (f : ℕ → ℕ) (xs : List ℕ) :
    packList48 f xs = packDigits B48 (fun j => f (xs.getD j 0)) 0 xs.length := by
  suffices h : ∀ xs start,
      packList48 f xs = packDigits B48 (fun j => f (xs.getD (j - start) 0)) start xs.length by
    simpa using h xs 0
  intro xs
  induction xs with
  | nil => intro start; simp [packList48, packDigits]
  | cons x xs ih =>
    intro start
    simp only [packList48, nat_add_eq, nat_mul_eq, List.length_cons, packDigits]
    have h0 : (x :: xs).getD (start - start) 0 = x := by simp
    rw [h0, ih (start + 1)]
    congr 2
    simp only [packDigits_sum]
    apply sum_congr rfl
    intro i _
    have h1 : (x :: xs).getD (start + 1 + i - start) 0 = xs.getD (start + 1 + i - (start + 1)) 0 := by
      have : start + 1 + i - start = (start + 1 + i - (start + 1)) + 1 := by omega
      rw [this]; rfl
    rw [h1]
noncomputable def checkCum3 (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ) : Bool :=
  Nat.beq (cum 0) 0 &&
  (List.range R).all fun i =>
    let (l1, l2, l4, l8) := splitUs inv1000 inv125 (Nat.sub (knot (i + 1)) (knot i)) (knot i)
    Nat.beq (cum (i + 1)) (Nat.add (cum i) (packList48 (sumBlock3X l1 l2 l4 l8) xs))
theorem checkCum3_sound (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ)
    (hk0 : knot 0 = 0) (hk_mono : ∀ i < R, knot i ≤ knot (i + 1))
    (hpass : checkCum3 inv1000 inv125 xs knot cum R = true) :
    ∀ i ≤ R, cum i = packDigits B48
      (fun j => ∑ u ∈ range (knot i), cap3WithInv inv1000 inv125 u (xs.getD j 0)) 0 xs.length := by
  simp only [checkCum3, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
    nat_add_eq, nat_sub_eq] at hpass
  obtain ⟨hc0, hstep⟩ := hpass
  intro i hi
  induction i with
  | zero =>
    rw [hc0, hk0]
    simp [packDigits_sum]
  | succ i ih =>
    have h1 := hstep i (by omega)
    have h2 := ih (by omega)
    have hmono := hk_mono i (by omega)
    rw [h1, h2, packList48_eq]
    simp only [packDigits_sum, ← sum_add_distrib, zero_add]
    apply sum_congr rfl
    intro j _
    rw [← Nat.add_mul]
    congr 1
    have hblk := sumBlock3X_eq inv1000 inv125 (knot i) (knot (i + 1)) (xs.getD j 0) hmono
    rcases hsp : splitUs inv1000 inv125 (knot (i + 1) - knot i) (knot i) with ⟨l1, l2, l4, l8⟩
    rw [hsp] at hblk
    dsimp only at hblk ⊢
    rw [hblk]
    have hsplit := sum_Ico_consecutive (fun u => cap3WithInv inv1000 inv125 u (xs.getD j 0))
      (Nat.zero_le (knot i)) hmono
    simpa only [Nat.Ico_zero_eq_range] using hsplit
noncomputable def maxStride2 (y0 m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => larger (dp2 (Nat.add y0 (Nat.mul t m))) (maxStride2 y0 m t)
private theorem dp2_le_81 {y : ℕ} (hy : y < 100) : dp2 y ≤ 81 := by
  simp only [dp2, nat_mul_eq, nat_div_eq, nat_mod_eq]
  exact Nat.mul_le_mul (by omega : y / 10 ≤ 9) (by omega : y % 10 ≤ 9)
private theorem maxStride2_le (y0 m : ℕ) (hy0 : y0 < m) :
    ∀ g, g * m ≤ 100 → maxStride2 y0 m g ≤ 81
  | 0, _ => by simp [maxStride2]
  | g + 1, hgm => by
    simp only [maxStride2, larger_eq, nat_add_eq, nat_mul_eq]
    have hlt : y0 + g * m < 100 := by
      have : (g + 1) * m = g * m + m := Nat.succ_mul g m
      omega
    have hprev : g * m ≤ 100 := by
      have : (g + 1) * m = g * m + m := Nat.succ_mul g m
      omega
    exact max_le (dp2_le_81 hlt) (maxStride2_le y0 m hy0 g hprev)
private theorem le_maxStride2 (y0 m : ℕ) :
    ∀ g t, t < g → dp2 (y0 + t * m) ≤ maxStride2 y0 m g
  | 0, _, ht => by omega
  | g + 1, t, ht => by
    simp only [maxStride2, larger_eq, nat_add_eq, nat_mul_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
    · exact (le_maxStride2 y0 m g t hlt).trans (le_max_right _ _)
    · exact le_max_left _ _
noncomputable def cap2WithInv (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) : ℕ :=
  cnat (Nat.beq (Nat.mod u 100) 0) (cnat (Nat.beq x 0) 81 0) <|
  let g2 := cnat (Nat.beq (Nat.mod u 2) 1) 1 (cnat (Nat.beq (Nat.mod u 4) 2) 2 4)
  let g5 := cnat (Nat.beq (Nat.mod u 5) 0) (cnat (Nat.beq (Nat.mod u 25) 0) 25 5) 1
  let g := Nat.mul g2 g5
  cnat (Nat.beq (Nat.mod x g) 0)
    (let m := Nat.div 100 g
     let v := Nat.div u g
     let iv := cnat (Nat.beq g5 25) v (cnat (Nat.beq g2 4) (inv125 v) (inv1000 v))
     let y0 := Nat.mod (Nat.mul iv (Nat.div x g)) m
     maxStride2 y0 m g) 0
theorem cap2WithInv_le (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) :
    cap2WithInv inv1000 inv125 u x ≤ 9 ^ 2 := by
  unfold cap2WithInv
  simp only [nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq]
  by_cases hu0 : u % 100 = 0
  · rw [if_pos hu0]; split_ifs <;> omega
  rw [if_neg hu0]
  set g2 := if u % 2 = 1 then 1 else if u % 4 = 2 then 2 else 4
  set g5 := if u % 5 = 0 then if u % 25 = 0 then 25 else 5 else 1
  have hg2 : g2 = 1 ∨ g2 = 2 ∨ g2 = 4 := by dsimp [g2]; split_ifs <;> omega
  have hg5 : g5 = 1 ∨ g5 = 5 ∨ g5 = 25 := by dsimp [g5]; split_ifs <;> omega
  have hm_pos : 0 < 100 / (g2 * g5) := by
    rcases hg2 with h2 | h2 | h2 <;> rcases hg5 with h5 | h5 | h5 <;> rw [h2, h5] <;> decide
  have hgm : (g2 * g5) * (100 / (g2 * g5)) ≤ 100 :=
    Nat.mul_div_le 100 (g2 * g5)
  by_cases hx : x % (g2 * g5) = 0
  · rw [if_pos hx]
    exact maxStride2_le _ _ (Nat.mod_lt _ hm_pos) (g2 * g5) hgm
  · rw [if_neg hx]; omega
theorem cap2WithInv_sound (inv1000 inv125 : ℕ → ℕ)
    (hinv1000 : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1)
    (hinv125 : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1)
    {u x y : ℕ} (hu : u < 100) (hy : y < 100) (hxy : (u * y) % 100 = x) :
    lowProduct 2 y ≤ cap2WithInv inv1000 inv125 u x := by
  have hdp2 : lowProduct 2 y = dp2 y := by
    simp only [lowProduct, dp2, nat_mul_eq, nat_div_eq, nat_mod_eq, mul_one]
    have h1 : y / 10 % 10 = y / 10 := by omega
    rw [h1]; ring
  rw [hdp2]
  unfold cap2WithInv
  simp only [nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq]
  by_cases hu0 : u % 100 = 0
  · rw [if_pos hu0]
    have hx0 : x = 0 := by
      have : u = 0 := by omega
      subst this; simpa using hxy.symm
    rw [if_pos hx0]
    exact dp2_le_81 hy
  rw [if_neg hu0]
  set g2 := if u % 2 = 1 then 1 else if u % 4 = 2 then 2 else 4
  set g5 := if u % 5 = 0 then if u % 25 = 0 then 25 else 5 else 1
  set g := g2 * g5
  set m := 100 / g
  set v := u / g
  set iv := if g5 = 25 then v else if g2 = 4 then inv125 v else inv1000 v
  have hg_props : g ∣ u ∧ g * m = 100 ∧ 0 < g ∧ 0 < m ∧ (v * iv) % m = 1 := by
    have hg2_cases : (g2 = 1 ∧ u % 2 = 1) ∨ (g2 = 2 ∧ u % 4 = 2) ∨ (g2 = 4 ∧ u % 4 = 0) := by
      dsimp [g2]; split_ifs <;> omega
    have hg5_cases : (g5 = 1 ∧ u % 5 ≠ 0) ∨ (g5 = 5 ∧ u % 5 = 0 ∧ u % 25 ≠ 0) ∨ (g5 = 25 ∧ u % 25 = 0) := by
      dsimp [g5]; split_ifs <;> omega
    rcases hg2_cases with ⟨h2, hu2⟩ | ⟨h2, hu2⟩ | ⟨h2, hu2⟩ <;>
    rcases hg5_cases with ⟨h5, hu5⟩ | ⟨h5, hu5, hu25⟩ | ⟨h5, hu25⟩
    · have hg1 : g = 1 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 100 := by dsimp [m]; rw [hg1]
      have hv1 : v = u := by dsimp [v]; rw [hg1]; exact Nat.div_one u
      have hiv : iv = inv1000 u := by dsimp [iv]; rw [h5, h2, hv1]; simp
      have hi1 := hinv1000 u (by omega) hu2 hu5
      have hi2 : (u * inv1000 u) % 100 = 1 := by
        have := Nat.mod_mod_of_dvd (u * inv1000 u) (show 100 ∣ 1000 by decide); omega
      refine ⟨by rw [hg1]; exact one_dvd u, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hv1, hiv, hm1]; exact hi2
    · have hg1 : g = 5 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 20 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 5 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv1000 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv1000 v (by omega) (by omega) (by omega)
      have hi2 : (v * inv1000 v) % 20 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv1000 v) (show 20 ∣ 1000 by decide); omega
      refine ⟨⟨u / 5, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 25 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 4 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 25 := by dsimp [v]; rw [hg1]
      have hiv : iv = v := by dsimp [iv]; rw [h5]; simp
      refine ⟨⟨u / 25, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]
      rcases (by omega : v = 1 ∨ v = 3) with hv | hv <;> rw [hv]
    · have hg1 : g = 2 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 50 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 2 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv1000 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv1000 v (by omega) (by omega) (by omega)
      have hi2 : (v * inv1000 v) % 50 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv1000 v) (show 50 ∣ 1000 by decide); omega
      refine ⟨⟨u / 2, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 10 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 10 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 10 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv1000 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv1000 v (by omega) (by omega) (by omega)
      have hi2 : (v * inv1000 v) % 10 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv1000 v) (show 10 ∣ 1000 by decide); omega
      refine ⟨⟨u / 10, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 50 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 2 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 50 := by dsimp [v]; rw [hg1]
      have hiv : iv = v := by dsimp [iv]; rw [h5]; simp
      refine ⟨⟨u / 50, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]
      have hv_eq : v = 1 := by omega
      rw [hv_eq]
    · have hg1 : g = 4 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 25 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 4 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv125 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv125 v (by omega) (by omega)
      have hi2 : (v * inv125 v) % 25 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv125 v) (show 25 ∣ 125 by decide); omega
      refine ⟨⟨u / 4, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 20 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 5 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 20 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv125 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv125 v (by omega) (by omega)
      have hi2 : (v * inv125 v) % 5 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv125 v) (show 5 ∣ 125 by decide); omega
      refine ⟨⟨u / 20, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · omega
  obtain ⟨hdvd, hgm, hgp, hm_pos, hinv⟩ := hg_props
  have hgu : g * v = u := Nat.mul_div_cancel' hdvd
  have hx_dvd : x % g = 0 := by
    have h1 : (u * y) % g = 0 := by
      rw [← hgu, Nat.mul_assoc]; exact Nat.mul_mod_right g (v * y)
    have h2 : ((u * y) % 100) % g = (u * y) % g :=
      Nat.mod_mod_of_dvd (u * y) ⟨m, hgm.symm⟩
    rw [hxy] at h2; omega
  rw [if_pos hx_dvd]
  have hvy : (v * y) % m = (x / g) % m := by
    have h1 : g * (v * y) = u * y := by rw [← Nat.mul_assoc, hgu]
    have h2 := Nat.mul_mod_mul_left g (v * y) m
    rw [h1, hgm, hxy] at h2
    have hgx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx_dvd)
    have hxm : x / g < m := by
      have hx100 : x < 100 := by rw [← hxy]; exact Nat.mod_lt _ (by decide)
      exact (Nat.div_lt_iff_lt_mul hgp).mpr (by rw [Nat.mul_comm, hgm]; exact hx100)
    have h3 : g * ((v * y) % m) = g * (x / g) := by rw [← h2, hgx]
    have h4 : (v * y) % m = x / g := Nat.eq_of_mul_eq_mul_left hgp h3
    rw [h4, Nat.mod_eq_of_lt hxm]
  have hym : y % m = (iv * (x / g)) % m := mod_mul_cancel_inv hinv hvy
  have hy_eq : y = (iv * (x / g)) % m + (y / m) * m := by
    rw [← hym, Nat.add_comm]
    exact (Nat.div_add_mod' y m).symm
  have ht_lt : y / m < g := by
    exact (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [hgm]; exact hy)
  rw [hy_eq]
  exact le_maxStride2 _ m g (y / m) ht_lt
noncomputable def checkCum2 (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ) : Bool :=
  Nat.beq (cum 0) 0 &&
  (List.range R).all fun i =>
    Nat.beq (cum (i + 1)) (Nat.add (cum i) (packList48 (fun x => sumCapRange (cap2WithInv inv1000 inv125) x (knot i) (knot (i + 1))) xs))
theorem checkCum2_sound (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ)
    (hk0 : knot 0 = 0) (hk_mono : ∀ i < R, knot i ≤ knot (i + 1))
    (hpass : checkCum2 inv1000 inv125 xs knot cum R = true) :
    ∀ i ≤ R, cum i = packDigits B48
      (fun j => ∑ u ∈ range (knot i), cap2WithInv inv1000 inv125 u (xs.getD j 0)) 0 xs.length := by
  simp only [checkCum2, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
    nat_add_eq] at hpass
  obtain ⟨hc0, hstep⟩ := hpass
  intro i hi
  induction i with
  | zero =>
    rw [hc0, hk0]
    simp [packDigits_sum]
  | succ i ih =>
    have h1 := hstep i (by omega)
    have h2 := ih (by omega)
    have hmono := hk_mono i (by omega)
    rw [h1, h2, packList48_eq]
    simp only [packDigits_sum, ← sum_add_distrib, zero_add]
    apply sum_congr rfl
    intro j _
    rw [← Nat.add_mul]
    congr 1
    rw [sumCapRange_eq _ _ _ _ hmono]
    have hsplit := sum_Ico_consecutive (fun u => cap2WithInv inv1000 inv125 u (xs.getD j 0))
      (Nat.zero_le (knot i)) hmono
    simpa only [Nat.Ico_zero_eq_range] using hsplit
theorem recordAt_of_tiers {k : ℕ} (hk : 9 ≤ k)
    (T1 T2b T2a T3b T3a : KnotTier)
    (hM1 : T1.M = 100) (hM2b : T2b.M = 1000) (hM2a : T2a.M = 1000)
    (hM3b : T3b.M = 1000) (hM3a : T3a.M = 1000)
    (hpart : ∀ r < 1000, r % 100 ∈ T1.xs ∨ r ∈ T2b.xs ∨ r ∈ T2a.xs ∨ r ∈ T3b.xs ∨ r ∈ T3a.xs)
    (hc1 : tierCovered T1 k 1000 (10 ^ (k - 2)))
    (hc2b : tierCovered T2b k 100 (10 ^ (k - 3)))
    (hc2a : tierCovered T2a k 100 (10 ^ (k - 3)))
    (hc3b : tierCovered T3b k 100 (10 ^ (k - 3)))
    (hc3a : tierCovered T3a k 100 (10 ^ (k - 3))) :
    recordAt (10 ^ k - 2) := by
  have hbig : 10 ^ 5 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hrecord := Digit93811.two_main (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hrecord
  refine ⟨by omega, ?_⟩
  intro n np hlt
  apply lt_of_lt_of_le _ hrecord
  by_cases hsmall : n < 10 ^ 5
  · exact tiny_bound hk np hsmall
  have hge5 : 10 ^ 5 ≤ n := by omega
  have h100_eq : 10 ^ (k - 2) * 100 = 10 ^ k := by
    rw [show (100 : ℕ) = 10 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have h1000_eq : 10 ^ (k - 3) * 1000 = 10 ^ k := by
    rw [show (1000 : ℕ) = 10 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hlt2 : n / 100 < 10 ^ (k - 2) :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr (by omega)
  have hlt3 : n / 1000 < 10 ^ (k - 3) :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).mpr (by omega)
  have hge2 : 1000 ≤ n / 100 := by omega
  have hge3 : 100 ≤ n / 1000 := by omega
  rcases hpart (n % 1000) (Nat.mod_lt n (by decide)) with h1 | h2b | h2a | h3b | h3a
  · have hmod : (n % 1000) % 100 = n % 100 := Nat.mod_mod_of_dvd n (by decide)
    rw [hmod] at h1
    exact hc1 n (by rwa [hM1]) (by rwa [hM1]) hlt (by rwa [hM1])
  · exact hc2b n (by rwa [hM2b]) (by rwa [hM2b]) hlt (by rwa [hM2b])
  · exact hc2a n (by rwa [hM2a]) (by rwa [hM2a]) hlt (by rwa [hM2a])
  · exact hc3b n (by rwa [hM3b]) (by rwa [hM3b]) hlt (by rwa [hM3b])
  · exact hc3a n (by rwa [hM3a]) (by rwa [hM3a]) hlt (by rwa [hM3a])
end H3Core
namespace H3Tables
open H3Core
def inv1000(v:ℕ):ℕ:=match v/32 with
|0=>(match v%32 with|1=>1|3=>667|7=>143|9=>889|11=>91|13=>77|17=>353|19=>579|21=>381|23=>87|27=>963|29=>69|31=>871|_=>0)
|1=>(match v%32 with|1=>697|5=>973|7=>359|9=>561|11=>907|15=>383|17=>449|19=>451|21=>717|25=>193|27=>339|29=>541|31=>127|_=>0)
|2=>(match v%32 with|3=>403|5=>29|7=>831|9=>137|13=>13|15=>519|17=>321|19=>747|23=>23|25=>809|27=>11|29=>957|_=>0)
|3=>(match v%32 with|1=>433|3=>899|5=>901|7=>767|11=>243|13=>789|15=>991|17=>177|21=>453|23=>479|25=>281|27=>187|31=>63|_=>0)
|4=>(match v%32 with|1=>969|3=>771|5=>797|9=>73|11=>259|13=>461|15=>7|19=>483|21=>349|23=>351|25=>817|29=>293|31=>239|_=>0)
|5=>(match v%32 with|1=>441|3=>227|7=>503|9=>929|11=>731|13=>237|17=>113|19=>419|21=>221|23=>847|27=>123|29=>709|31=>911|_=>0)
|6=>(match v%32 with|1=>57|5=>533|7=>799|9=>801|11=>867|15=>343|17=>689|19=>891|21=>277|25=>553|27=>379|29=>181|31=>287|_=>0)
|7=>(match v%32 with|3=>163|5=>869|7=>671|9=>897|13=>173|15=>159|17=>361|19=>107|23=>583|25=>249|27=>251|29=>917|_=>0)
|8=>(match v%32 with|1=>393|3=>139|5=>341|7=>327|11=>603|13=>829|15=>631|17=>337|21=>213|23=>319|25=>121|27=>947|31=>223|_=>0)
|9=>(match v%32 with|1=>609|3=>811|5=>157|9=>633|11=>699|13=>701|15=>967|19=>443|21=>589|23=>791|25=>377|29=>653|31=>279|_=>0)
|10=>(match v%32 with|1=>81|3=>387|7=>263|9=>769|11=>571|13=>997|17=>273|19=>59|21=>261|23=>207|27=>683|29=>149|31=>151|_=>0)
|11=>(match v%32 with|1=>17|5=>493|7=>39|9=>241|11=>427|15=>703|17=>729|19=>531|21=>437|25=>313|27=>219|29=>21|31=>47|_=>0)
|12=>(match v%32 with|3=>323|5=>509|7=>711|9=>257|13=>733|15=>599|17=>601|19=>67|23=>543|25=>489|27=>691|29=>477|_=>0)
|13=>(match v%32 with|1=>753|3=>179|5=>981|7=>487|11=>363|13=>669|15=>471|17=>97|21=>373|23=>959|25=>161|27=>307|31=>783|_=>0)
|14=>(match v%32 with|1=>49|3=>51|5=>117|9=>593|11=>939|13=>141|15=>527|19=>803|21=>629|23=>431|25=>537|29=>413|31=>119|_=>0)
|15=>(match v%32 with|1=>921|3=>147|7=>423|9=>409|11=>611|13=>357|17=>833|19=>499|21=>501|23=>167|27=>643|29=>389|31=>591|_=>0)
|16=>(match v%32 with|1=>577|5=>853|7=>79|9=>881|11=>587|15=>463|17=>569|19=>371|21=>197|25=>473|27=>859|29=>61|31=>407|_=>0)
|17=>(match v%32 with|3=>883|5=>949|7=>951|9=>217|13=>693|15=>839|17=>41|19=>627|23=>903|25=>529|27=>331|29=>637|_=>0)
|18=>(match v%32 with|1=>513|3=>19|5=>821|7=>247|11=>523|13=>309|15=>511|17=>457|21=>933|23=>399|25=>401|27=>267|31=>743|_=>0)
|19=>(match v%32 with|1=>289|3=>491|5=>677|9=>953|11=>979|13=>781|15=>687|19=>563|21=>469|23=>271|25=>297|29=>573|31=>759|_=>0)
|20=>(match v%32 with|1=>961|3=>507|7=>983|9=>849|11=>851|13=>317|17=>793|19=>739|21=>941|23=>727|27=>3|29=>429|31=>231|_=>0)
|21=>(match v%32 with|1=>737|5=>613|7=>919|9=>721|11=>347|15=>623|17=>209|19=>411|21=>557|25=>33|27=>299|29=>301|31=>367|_=>0)
|22=>(match v%32 with|3=>843|5=>189|7=>391|9=>777|13=>53|15=>879|17=>681|19=>787|23=>663|25=>369|27=>171|29=>397|_=>0)
|23=>(match v%32 with|1=>673|3=>659|5=>861|7=>607|11=>83|13=>749|15=>751|17=>417|21=>893|23=>639|25=>841|27=>827|31=>103|_=>0)
|24=>(match v%32 with|1=>329|3=>131|5=>837|9=>713|11=>819|13=>621|15=>447|19=>723|21=>109|23=>311|25=>657|29=>133|31=>199|_=>0)
|25=>(match v%32 with|1=>201|3=>467|7=>943|9=>89|11=>291|13=>877|17=>153|19=>779|21=>581|23=>887|27=>763|29=>269|31=>71|_=>0)
|26=>(match v%32 with|1=>497|5=>773|7=>559|9=>761|11=>707|15=>183|17=>649|19=>651|21=>517|25=>993|27=>539|29=>741|31=>927|_=>0)
|27=>(match v%32 with|3=>203|5=>229|7=>31|9=>937|13=>813|15=>719|17=>521|19=>547|23=>823|25=>9|27=>211|29=>757|_=>0)
|28=>(match v%32 with|1=>233|3=>99|5=>101|7=>567|11=>43|13=>989|15=>191|17=>977|21=>253|23=>679|25=>481|27=>987|31=>863|_=>0)
|29=>(match v%32 with|1=>169|3=>971|5=>597|9=>873|11=>459|13=>661|15=>807|19=>283|21=>549|23=>551|25=>617|29=>93|31=>439|_=>0)
|30=>(match v%32 with|1=>641|3=>27|7=>303|9=>129|11=>931|13=>37|17=>913|19=>619|21=>421|23=>647|27=>923|29=>909|31=>111|_=>0)
|31=>(match v%32 with|1=>857|5=>333|7=>999|_=>0)
|_=>0
def inv125(v:ℕ):ℕ:=match v/16 with
|0=>(match v%16 with|1=>1|2=>63|3=>42|4=>94|6=>21|7=>18|8=>47|9=>14|11=>91|12=>73|13=>77|14=>9|_=>0)
|1=>(match v%16 with|0=>86|1=>103|2=>7|3=>79|5=>6|6=>108|7=>87|8=>99|10=>101|11=>88|12=>67|13=>69|15=>121|_=>0)
|2=>(match v%16 with|0=>43|1=>72|2=>114|4=>66|5=>98|6=>102|7=>109|9=>61|10=>3|11=>32|12=>54|14=>106|15=>8|_=>0)
|3=>(match v%16 with|0=>112|1=>74|3=>76|4=>113|5=>92|6=>44|8=>96|9=>68|10=>97|11=>89|13=>41|14=>123|15=>2|_=>0)
|4=>(match v%16 with|0=>84|2=>36|3=>28|4=>57|5=>29|7=>81|8=>33|9=>12|10=>49|12=>51|13=>13|14=>117|15=>19|_=>0)
|5=>(match v%16 with|1=>71|2=>93|3=>122|4=>64|6=>16|7=>23|8=>27|9=>59|11=>11|12=>53|13=>82|14=>4|_=>0)
|6=>(match v%16 with|0=>56|1=>58|2=>37|3=>24|5=>26|6=>38|7=>17|8=>119|10=>46|11=>118|12=>22|13=>39|15=>116|_=>0)
|7=>(match v%16 with|0=>48|1=>52|2=>34|4=>111|5=>78|6=>107|7=>104|9=>31|10=>83|11=>62|12=>124|_=>0)
|_=>0
noncomputable abbrev I (i k a b : ℕ) : ℕ := cnat (Nat.ble i k) a b
abbrev B := CertItem.box
abbrev W := CertItem.sweep
abbrev S := CertItem.single
abbrev P := PrimeCert.small
abbrev L := PrimeCert.lucas
abbrev Q (p : ℕ) : PrimeCert × ℕ := (PrimeCert.small p, 1)
private noncomputable def e2(x:ℕ):ℕ:=letNat x fun v=>Nat.add (Nat.mod v 0x100000) (Nat.mul (Nat.div v 0x100000) 0x1000000000000)
private noncomputable def e4(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e2 (Nat.mod v 0x10000000000)) (Nat.mul (e2 (Nat.div v 0x10000000000)) 0x1000000000000000000000000)
private noncomputable def e8(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e4 (Nat.mod v 0x100000000000000000000)) (Nat.mul (e4 (Nat.div v 0x100000000000000000000)) 0x1000000000000000000000000000000000000000000000000)
private noncomputable def e16(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e8 (Nat.mod v 0x10000000000000000000000000000000000000000)) (Nat.mul (e8 (Nat.div v 0x10000000000000000000000000000000000000000)) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
private noncomputable def e32(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e16 (Nat.mod v 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (e16 (Nat.div v 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
private noncomputable def e64(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e32 (Nat.mod v 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (e32 (Nat.div v 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
private noncomputable def e128(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e64 (Nat.mod v 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (e64 (Nat.div v 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
private noncomputable def e160(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e128 (Nat.mod v 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (e32 (Nat.div v 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
private noncomputable def e192(x:ℕ):ℕ:=letNat x fun v=>Nat.add (e128 (Nat.mod v 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (e64 (Nat.div v 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
def xs_T1:List ℕ:=[0,1,3,5,7,9,10,11,13,15,17,19,20,21,23,25,27,29,30,31,33,35,37,39,40,41,43,45,47,49,50,51,53,55,57,59,60,61,63,65,67,69,70,71,73,75,77,79,80,81,83,85,87,89,90,91,93,95,97,99]
noncomputable def knot_T1(i:ℕ):ℕ:=I i 35 (I i 17 (I i 8 (I i 4 (I i 2 (I i 1 (I i 0 0 1) 2) (I i 3 3 4)) (I i 6 (I i 5 5 6) (I i 7 7 8))) (I i 13 (I i 11 (I i 10 (I i 9 9 10) 11) (I i 12 12 13)) (I i 15 (I i 14 14 15) (I i 16 16 17)))) (I i 26 (I i 22 (I i 20 (I i 19 (I i 18 18 19) 20) (I i 21 21 22)) (I i 24 (I i 23 23 24) (I i 25 25 26))) (I i 31 (I i 29 (I i 28 (I i 27 27 28) 29) (I i 30 30 31)) (I i 33 (I i 32 32 33) (I i 34 34 35))))) (I i 53 (I i 44 (I i 40 (I i 38 (I i 37 (I i 36 36 37) 38) (I i 39 39 40)) (I i 42 (I i 41 42 44) (I i 43 46 48))) (I i 49 (I i 47 (I i 46 (I i 45 50 52) 54) (I i 48 56 58)) (I i 51 (I i 50 60 62) (I i 52 64 66)))) (I i 62 (I i 58 (I i 56 (I i 55 (I i 54 68 70) 72) (I i 57 74 76)) (I i 60 (I i 59 78 80) (I i 61 82 84))) (I i 66 (I i 64 (I i 63 86 88) (I i 65 90 92)) (I i 68 (I i 67 94 96) (I i 69 98 100)))))
noncomputable def ceilKnot_T1(r:ℕ):ℕ:=I r 35 (I r 17 (I r 8 (I r 4 (I r 2 (I r 1 (I r 0 0 1) 2) (I r 3 3 4)) (I r 6 (I r 5 5 6) (I r 7 7 8))) (I r 13 (I r 11 (I r 10 (I r 9 9 10) 11) (I r 12 12 13)) (I r 15 (I r 14 14 15) (I r 16 16 17)))) (I r 26 (I r 22 (I r 20 (I r 19 (I r 18 18 19) 20) (I r 21 21 22)) (I r 24 (I r 23 23 24) (I r 25 25 26))) (I r 31 (I r 29 (I r 28 (I r 27 27 28) 29) (I r 30 30 31)) (I r 33 (I r 32 32 33) (I r 34 34 35))))) (I r 66 (I r 48 (I r 40 (I r 38 (I r 37 (I r 36 36 37) 38) (I r 39 39 40)) (I r 44 (I r 42 41 42) (I r 46 43 44))) (I r 58 (I r 54 (I r 52 (I r 50 45 46) 47) (I r 56 48 49)) (I r 62 (I r 60 50 51) (I r 64 52 53)))) (I r 84 (I r 76 (I r 72 (I r 70 (I r 68 54 55) 56) (I r 74 57 58)) (I r 80 (I r 78 59 60) (I r 82 61 62))) (I r 92 (I r 88 (I r 86 63 64) (I r 90 65 66)) (I r 96 (I r 94 67 68) (I r 98 69 70)))))
noncomputable def cum_T1(i:ℕ):ℕ:=I i 35 (I i 17 (I i 8 (I i 4 (I i 2 (I i 1 (I i 0 0x0 0x51) 0x5100000000003f00000000002d00000000001b00000000000900000000000000000000004800000000003800000000002800000000001800000000000800000000000000000000003f00000000003100000000002300000000001500000000000700000000000000000000003600000000002a00000000001e00000000001200000000000600000000000000000000002d00000000002300000000001900000000000f00000000000500000000000000000000002400000000001c00000000001400000000000c00000000000400000000000000000000001b00000000001500000000000f00000000000900000000000300000000000000000000001200000000000e00000000000a000000000006000000000002000000000000000000000009000000000007000000000005000000000003000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000051) (I i 3 0x5100000000003f00000000002d00000000001b00000000000900000000002d00000000004800000000003800000000002800000000001800000000000800000000000000000000003f00000000003100000000002300000000001500000000000700000000002800000000003600000000002a00000000001e00000000001200000000000600000000000000000000002d00000000002300000000001900000000000f00000000000500000000002300000000002400000000001c00000000001400000000000c00000000000400000000000000000000001b00000000001500000000000f00000000000900000000000300000000001e00000000001200000000000e00000000000a000000000006000000000002000000000000000000000009000000000007000000000005000000000003000000000001000000000019000000000000000000000000000000000000000000000000000000000000000000000051 0x5a00000000009000000000004b00000000001e00000000004800000000002d00000000005a00000000004a00000000005500000000001e00000000001600000000000000000000005a00000000005e00000000002d00000000001e00000000002a00000000002800000000003c00000000007200000000003700000000001400000000003e00000000000000000000003c00000000002c00000000004100000000001400000000000c00000000002300000000003c00000000004000000000001900000000001400000000002000000000000000000000001e00000000005400000000002300000000000a00000000003400000000001e00000000001e00000000000e00000000002d00000000000a00000000000200000000000000000000001e00000000002200000000000500000000000a00000000001600000000001900000000000000000000003600000000000f00000000000000000000002a000000000051)) (I i 6 (I i 5 0x5a00000000009000000000004b00000000001e00000000004800000000002d00000000005a00000000004a00000000005500000000001e00000000001600000000002d00000000005a00000000005e00000000002d00000000001e00000000002a00000000002800000000003c00000000007200000000003700000000001400000000003e00000000001e00000000003c00000000002c00000000004100000000001400000000000c00000000002300000000003c00000000004000000000001900000000001400000000002000000000002800000000001e00000000005400000000002300000000000a00000000003400000000001e00000000001e00000000000e00000000002d00000000000a00000000000200000000001900000000001e00000000002200000000000500000000000a00000000001600000000001900000000000000000000003600000000000f00000000000000000000002a000000000074 0x5a00000000009000000000009c00000000001e00000000004800000000007500000000005a00000000004a00000000009400000000001e00000000001600000000006300000000005a00000000005e00000000005a00000000001e00000000002a00000000004c00000000003c00000000007200000000005200000000001400000000003e00000000003000000000003c00000000002c00000000004a00000000001400000000000c00000000002300000000003c00000000004000000000006100000000001400000000002000000000006800000000001e00000000005400000000005b00000000000a00000000003400000000004e00000000001e00000000000e00000000005500000000000a00000000000200000000003900000000001e00000000002200000000001d00000000000a00000000001600000000002900000000000000000000003600000000001700000000000000000000002a000000000074) (I i 7 0x5a00000000009000000000009c00000000001e00000000004800000000009300000000005a00000000004a00000000009400000000001e00000000001600000000006300000000005a00000000005e00000000005a00000000001e00000000002a00000000007900000000003c00000000007200000000005200000000001400000000003e00000000003000000000003c00000000002c00000000004a00000000001400000000000c00000000004600000000003c00000000004000000000006100000000001400000000002000000000006800000000001e00000000005400000000005b00000000000a00000000003400000000006700000000001e00000000000e00000000005500000000000a00000000000200000000003900000000001e00000000002200000000001d00000000000a00000000001600000000005100000000000000000000003600000000001700000000000000000000002a000000000074 0x7d0000000000970000000000c400000000006f00000000004b00000000009300000000006800000000004e0000000000ad00000000005400000000002e00000000006300000000009900000000005f00000000006400000000003900000000003900000000007900000000006600000000007a00000000007f00000000001400000000004400000000003000000000005100000000003100000000006800000000005300000000002700000000004600000000003c00000000004200000000007000000000003800000000003200000000006800000000004f00000000005d00000000005b00000000001300000000003d00000000006700000000003a00000000001400000000007800000000005200000000000200000000003900000000002500000000002500000000003100000000003700000000002b00000000005100000000003800000000003600000000001c000000000012000000000036000000000074))) (I i 13 (I i 11 (I i 10 (I i 9 0x7d0000000000970000000000c400000000006f00000000004b00000000009300000000006800000000004e0000000000ad00000000005400000000002e00000000008b00000000009900000000005f00000000006400000000003900000000003900000000007900000000006600000000007a00000000007f00000000001400000000004400000000005d00000000005100000000003100000000006800000000005300000000002700000000004600000000003c00000000004200000000007000000000003800000000003200000000008100000000004f00000000005d00000000005b00000000001300000000003d00000000006700000000003a00000000001400000000007800000000005200000000000200000000005700000000002500000000002500000000003100000000003700000000002b00000000005100000000003800000000003600000000001c000000000012000000000036000000000097 0x7e0000000000a00000000000dd0000000000a000000000009c00000000009300000000006a00000000005a0000000000cb00000000008c00000000002e00000000008b00000000009c00000000006e00000000008700000000007800000000004200000000007900000000006a00000000008c0000000000a700000000001400000000005600000000005d00000000005600000000004600000000009500000000005a00000000004200000000004600000000004200000000005a00000000007000000000004600000000005600000000008100000000005600000000007800000000006000000000002800000000006a00000000006700000000004200000000001400000000008200000000006e00000000003800000000005700000000002e00000000002800000000004000000000005a00000000006a00000000005100000000003800000000003c00000000003000000000003c00000000007e000000000097) 0x7e0000000000a00000000000dd0000000000a000000000009c0000000000e400000000006a00000000005a0000000000cb00000000008c00000000002e0000000000d300000000009c00000000006e0000000000870000000000780000000000420000000000b800000000006a00000000008c0000000000a700000000001400000000005600000000009300000000005600000000004600000000009500000000005a00000000004200000000007300000000004200000000005a0000000000700000000000460000000000560000000000a500000000005600000000007800000000006000000000002800000000006a00000000008200000000004200000000001400000000008200000000006e00000000003800000000006900000000002e00000000002800000000004000000000005a00000000006a00000000005a00000000003800000000003c00000000003000000000003c00000000007e000000000097) (I i 12 0x7e0000000000ae0000000000f10000000000b20000000000a40000000000e40000000000bb0000000000610000000000da00000000009b0000000000350000000000d30000000000e400000000006e0000000000910000000000840000000000480000000000b80000000000a90000000000cb0000000000ac00000000001d00000000005b00000000009300000000008c00000000007e00000000009500000000006000000000004600000000007300000000006f00000000008b00000000009d0000000000490000000000590000000000a500000000007a0000000000a200000000008800000000002800000000006c00000000008200000000005d0000000000370000000000a500000000008900000000003900000000006900000000004000000000004400000000005e00000000007200000000006a00000000005a000000000041000000000051000000000049000000000051000000000087000000000097 0x7e0000000000ae0000000000f10000000000b20000000000a40000000000e40000000000bb0000000000610000000000da00000000009b0000000000350000000000f10000000000e400000000006e0000000000910000000000840000000000480000000000b80000000000a90000000000cb0000000000ac00000000001d00000000005b0000000000ac00000000008c00000000007e00000000009500000000006000000000004600000000007300000000006f00000000008b00000000009d0000000000490000000000590000000000d200000000007a0000000000a200000000008800000000002800000000006c00000000008200000000005d0000000000370000000000a500000000008900000000003900000000009100000000004000000000004400000000005e00000000007200000000006a00000000005a0000000000410000000000510000000000490000000000510000000000870000000000ba)) (I i 15 (I i 14 0x840000000000e40000000000f60000000000b80000000000a40000000000e40000000000ca0000000000b20000000000ee0000000000a400000000004a0000000000f10000000000fc0000000000800000000000b40000000000860000000000720000000000b80000000000ac0000000000f80000000000ac00000000002200000000009a0000000000ac0000000000980000000000c60000000000a40000000000680000000000540000000000730000000000840000000000940000000000bb00000000004a00000000007c0000000000d200000000007a0000000000c60000000000b500000000002c0000000000a40000000000820000000000660000000000760000000000af00000000009000000000004000000000009100000000005200000000004400000000007700000000007200000000008600000000005a00000000005c00000000006c0000000000710000000000540000000000b80000000000ba 0x840000000000e40000000000f60000000000b80000000000a400000000010c0000000000ca0000000000b20000000000ee0000000000a400000000004a0000000000f10000000000fc0000000000800000000000b40000000000860000000000720000000000d10000000000ac0000000000f80000000000ac00000000002200000000009a0000000000ac0000000000980000000000c60000000000a40000000000680000000000540000000000960000000000840000000000940000000000bb00000000004a00000000007c0000000000d200000000007a0000000000c60000000000b500000000002c0000000000a40000000000af0000000000660000000000760000000000af00000000009000000000004000000000009100000000005200000000004400000000007700000000007200000000008600000000007800000000005c00000000006c0000000000710000000000540000000000b80000000000ba) (I i 16 0x840000000000e40000000001110000000000b80000000000a400000000013c0000000000ca0000000000b200000000013f0000000000a400000000004a0000000001030000000000fc0000000000800000000000dc0000000000860000000000720000000001190000000000ac0000000000f80000000000b500000000002200000000009a0000000000cc0000000000980000000000c60000000000e30000000000680000000000540000000000960000000000840000000000940000000000d300000000004a00000000007c00000000010800000000007a0000000000c60000000000fd00000000002c0000000000a40000000000bf0000000000660000000000760000000000dc0000000000900000000000400000000000d100000000005200000000004400000000007f00000000007200000000008600000000009c00000000005c00000000006c0000000000a90000000000540000000000b80000000000ba 0x840000000000e40000000001110000000000b80000000000a400000000013c0000000000ca0000000000b200000000013f0000000000a400000000004a00000000011c0000000000fc0000000000800000000000dc0000000000860000000000720000000001190000000000ac0000000000f80000000000b500000000002200000000009a0000000000f40000000000980000000000c60000000000e30000000000680000000000540000000000960000000000840000000000940000000000d300000000004a00000000007c00000000012600000000007a0000000000c60000000000fd00000000002c0000000000a40000000000bf0000000000660000000000760000000000dc0000000000900000000000400000000000fe00000000005200000000004400000000007f00000000007200000000008600000000009c00000000005c00000000006c0000000000a90000000000540000000000b80000000000dd)))) (I i 26 (I i 22 (I i 20 (I i 19 (I i 18 0xa00000000000e80000000001200000000000ca0000000000aa00000000013c0000000000d10000000000b300000000013f0000000000f500000000006500000000011c0000000001340000000000880000000000ff0000000000bc0000000000840000000001190000000000cf0000000000fd0000000000c900000000003d0000000000a30000000000f40000000000a60000000000c80000000000e80000000000680000000000540000000000960000000000c300000000009d0000000000fb0000000000890000000000910000000001260000000000a40000000000cc0000000001160000000000500000000000b00000000000bf00000000007b0000000000790000000000e60000000000990000000000430000000000fe0000000000520000000000440000000000ac0000000000ba00000000009e00000000009c00000000008d0000000000730000000000c70000000000810000000000c70000000000dd 0xa00000000000e80000000001200000000000ca0000000000aa0000000001550000000000d10000000000b300000000013f0000000000f500000000006500000000011c0000000001340000000000880000000000ff0000000000bc0000000000840000000001370000000000cf0000000000fd0000000000c900000000003d0000000000a30000000000f40000000000a60000000000c80000000000e80000000000680000000000540000000000b90000000000c300000000009d0000000000fb0000000000890000000000910000000001260000000000a40000000000cc0000000001160000000000500000000000b00000000000e700000000007b0000000000790000000000e60000000000990000000000430000000000fe0000000000520000000000440000000000ac0000000000ba00000000009e0000000000c900000000008d0000000000730000000000c70000000000810000000000c70000000000dd) 0xa20000000000fa0000000001200000000000e60000000000f20000000001550000000000d40000000000c80000000001440000000001180000000000b600000000011c0000000001380000000000a00000000001090000000000e60000000000840000000001370000000000d40000000001180000000000d800000000006e0000000000ac0000000000f40000000000ac0000000000c80000000000fc0000000000a00000000000660000000000b90000000000ca0000000000a00000000001140000000000c80000000000ac0000000001260000000000ac0000000000d20000000001340000000000500000000000d40000000000e70000000000840000000000820000000001090000000000a00000000000700000000000fe0000000000520000000000500000000000d40000000000c80000000000d40000000000c900000000008e0000000000820000000000f40000000000960000000001060000000000dd) (I i 21 0xa20000000000fa0000000001200000000000e60000000000f20000000001550000000000d40000000000c80000000001440000000001180000000000b600000000016d0000000001380000000000a00000000001090000000000e60000000000840000000001370000000000d40000000001180000000000d800000000006e0000000000ac00000000013c0000000000ac0000000000c80000000000fc0000000000a00000000000660000000000b90000000000ca0000000000a00000000001140000000000c80000000000ac0000000001650000000000ac0000000000d20000000001340000000000500000000000d40000000000e70000000000840000000000820000000001090000000000a00000000000700000000001340000000000520000000000500000000000d40000000000c80000000000d40000000000c900000000008e0000000000820000000000f400000000009600000000010600000000010a 0xab00000000011d00000000014d0000000000ef0000000000f90000000001550000000000d40000000000e400000000016c00000000011e0000000000bc00000000016d0000000001890000000000b500000000012c0000000000e900000000008900000000013700000000011c0000000001260000000000f600000000006e0000000000b000000000013c0000000000eb0000000000cf0000000001150000000000bb0000000000690000000000b90000000001000000000000a00000000001280000000000e00000000000ae0000000001650000000000d90000000001110000000001430000000000650000000000d50000000000e70000000000a80000000000ba0000000001130000000000b200000000007000000000013400000000006d0000000000810000000000d90000000000d70000000000dd0000000000c90000000000a00000000000ac0000000000f40000000000a200000000010e00000000010a)) (I i 24 (I i 23 0xab00000000011d00000000014d0000000000ef0000000000f90000000001820000000000d40000000000e400000000016c00000000011e0000000000bc00000000016d0000000001890000000000b500000000012c0000000000e900000000008900000000015f00000000011c0000000001260000000000f600000000006e0000000000b000000000013c0000000000eb0000000000cf0000000001150000000000bb0000000000690000000000dc0000000001000000000000a00000000001280000000000e00000000000ae0000000001650000000000d90000000001110000000001430000000000650000000000d50000000001050000000000a80000000000ba0000000001130000000000b200000000007000000000013400000000006d0000000000810000000000d90000000000d70000000000dd0000000000e20000000000a00000000000ac0000000000f40000000000a200000000010e00000000010a 0xae00000000013800000000016b0000000000f80000000001000000000001820000000000e000000000011a0000000001990000000001200000000000d800000000016d00000000019e0000000001060000000001360000000000ee0000000000ba00000000015f00000000011c00000000013800000000010f0000000000760000000000b000000000013c0000000000f40000000000fc00000000013d0000000000bc00000000007e0000000000dc0000000001120000000000e800000000012d0000000000e40000000000d80000000001650000000000f400000000011a00000000015700000000006c0000000001140000000001050000000000ae0000000000de0000000001360000000000b200000000007e00000000013400000000007c0000000000c00000000000d90000000000da0000000001000000000000e20000000000b80000000000ac0000000001030000000000a800000000014600000000010a) (I i 25 0xae00000000013800000000016b0000000000f80000000001000000000001820000000000e000000000011a0000000001990000000001200000000000d800000000019a00000000019e0000000001060000000001360000000000ee0000000000ba00000000015f00000000011c00000000013800000000010f0000000000760000000000b000000000015a0000000000f40000000000fc00000000013d0000000000bc00000000007e0000000000dc0000000001120000000000e800000000012d0000000000e40000000000d800000000018d0000000000f400000000011a00000000015700000000006c0000000001140000000001050000000000ae0000000000de0000000001360000000000b200000000007e00000000014d00000000007c0000000000c00000000000d90000000000da0000000001000000000000e20000000000b80000000000ac0000000001030000000000a800000000014600000000012d 0xae00000000013800000000016b0000000000f80000000001000000000001820000000000e000000000011a0000000001990000000001200000000000d800000000019a00000000019e0000000001060000000001870000000000ee0000000000ba00000000015f00000000011c00000000013800000000010f0000000000760000000000b000000000015a0000000000f40000000000fc00000000013d0000000000bc00000000007e0000000001240000000001120000000000e800000000012d0000000000e40000000000d800000000018d0000000000f400000000011a00000000015700000000006c0000000001140000000001050000000000ae0000000000de00000000017e0000000000b200000000007e00000000014d00000000007c0000000000c00000000000d90000000000da0000000001000000000000e20000000000b80000000000ac0000000001030000000000a800000000014600000000016d))) (I i 31 (I i 29 (I i 28 (I i 27 0xae00000000013800000000016b0000000000f80000000001000000000001a00000000000e000000000011a0000000001990000000001200000000000d800000000019a00000000019e0000000001060000000001870000000000ee0000000000ba00000000018c00000000011c00000000013800000000010f0000000000760000000000b000000000015a0000000000f40000000000fc00000000013d0000000000bc00000000007e0000000001470000000001120000000000e800000000012d0000000000e40000000000d800000000018d0000000000f400000000011a00000000015700000000006c00000000011400000000011e0000000000ae0000000000de00000000017e0000000000b200000000007e00000000014d00000000007c0000000000c00000000000d90000000000da00000000010000000000010a0000000000b80000000000ac0000000001030000000000a800000000014600000000016d 0xc30000000001390000000001930000000001250000000001090000000001a00000000000e00000000001220000000001b20000000001320000000000d800000000019a0000000001cf00000000010b00000000019100000000013f0000000000cf00000000018c00000000013800000000013a00000000013c0000000000ac0000000000bc00000000015a0000000000fb00000000010500000000015b0000000000d700000000008100000000014700000000014a0000000000ee00000000013c0000000000e40000000000f000000000018d00000000011700000000011d0000000001570000000000ab00000000012300000000011e0000000000bc0000000000de0000000001a10000000000d600000000008400000000014d0000000000bb0000000000c70000000000ed0000000000e300000000011b00000000010a0000000000e20000000000b00000000001080000000000f000000000015800000000016d) 0xc30000000001390000000001930000000001250000000001090000000001a00000000000e00000000001220000000001b20000000001320000000000d80000000001c20000000001cf00000000010b00000000019100000000013f0000000000cf00000000018c00000000013800000000013a00000000013c0000000000ac0000000000bc0000000001870000000000fb00000000010500000000015b0000000000d700000000008100000000014700000000014a0000000000ee00000000013c0000000000e40000000000f00000000001a600000000011700000000011d0000000001570000000000ab00000000012300000000011e0000000000bc0000000000de0000000001a10000000000d600000000008400000000016b0000000000bb0000000000c70000000000ed0000000000e300000000011b00000000010a0000000000e20000000000b00000000001080000000000f0000000000158000000000190) (I i 30 0xc60000000001540000000001ac00000000012c0000000001480000000001a00000000000e40000000001220000000001d00000000001400000000001200000000001c20000000001d400000000010e0000000001b400000000015400000000012000000000018c00000000013e0000000001400000000001640000000000c80000000000bc00000000018700000000010200000000010e0000000001880000000000fa00000000008a0000000001470000000001520000000000fa00000000013c00000000010e0000000001020000000001a600000000012000000000012c00000000015c0000000000dc00000000013e00000000011e0000000000bc0000000000f00000000001ab00000000010e0000000000a800000000016b0000000000bc0000000000dc0000000000fc00000000012200000000014800000000010a0000000000e40000000000c800000000011c0000000000f000000000018e000000000190 0xc60000000001540000000001ac00000000012c0000000001480000000001bb0000000000e40000000001220000000001d00000000001400000000001200000000001f80000000001d400000000010e0000000001b40000000001540000000001200000000001dd00000000013e0000000001400000000001640000000000c80000000000bc00000000019900000000010200000000010e0000000001880000000000fa00000000008a0000000001740000000001520000000000fa00000000013c00000000010e0000000001020000000001ee00000000012000000000012c00000000015c0000000000dc00000000013e0000000001270000000000bc0000000000f00000000001ab00000000010e0000000000a800000000018f0000000000bc0000000000dc0000000000fc0000000001220000000001480000000001490000000000e40000000000c800000000011c0000000000f000000000018e000000000190)) (I i 33 (I i 32 0xd800000000018c0000000001c000000000012c00000000014e0000000001bb0000000000ed0000000001530000000001df00000000015b0000000001250000000001f80000000001d40000000001380000000001be00000000016c0000000001240000000001dd00000000018f0000000001630000000001690000000000dd0000000000bf00000000019900000000014a00000000012a00000000018800000000010c00000000008c00000000017400000000019100000000010f00000000016900000000011d0000000001030000000001ee00000000015600000000013a0000000001840000000000e800000000013e0000000001270000000000e90000000000f70000000001ce0000000001170000000000b100000000018f0000000000e00000000000dc00000000011a0000000001280000000001500000000001490000000000ff0000000001070000000001350000000000f3000000000195000000000190 0xd800000000018c0000000001c000000000012c00000000014e0000000001bb0000000000ed0000000001530000000001df00000000015b0000000001250000000002160000000001d40000000001380000000001be00000000016c0000000001240000000001dd00000000018f0000000001630000000001690000000000dd0000000000bf0000000001b200000000014a00000000012a00000000018800000000010c00000000008c00000000017400000000019100000000010f00000000016900000000011d00000000010300000000021b00000000015600000000013a0000000001840000000000e800000000013e0000000001270000000000e90000000000f70000000001ce0000000001170000000000b10000000001b70000000000e00000000000dc00000000011a0000000001280000000001500000000001490000000000ff0000000001070000000001350000000000f30000000001950000000001b3) (I i 34 0xd800000000018c0000000001c500000000012e00000000015c0000000001bb0000000000f600000000016e0000000001f30000000001600000000001480000000002160000000001e600000000016e0000000001e100000000017400000000015c0000000001dd0000000001aa0000000001b40000000001690000000000de0000000000c60000000001b200000000015000000000013c0000000001970000000001100000000000a80000000001740000000001a000000000013c00000000018700000000012400000000013400000000021b00000000016e0000000001820000000001b10000000000e800000000013e0000000001270000000000ec0000000001000000000001d800000000011a0000000000c60000000001b70000000000ec00000000010000000000013300000000012e00000000017a00000000014900000000011400000000014600000000015d0000000000fc0000000001d40000000001b3 0xd800000000018c0000000001c500000000012e00000000015c0000000001e30000000000f600000000016e0000000001f30000000001600000000001480000000002160000000001e600000000016e0000000001e100000000017400000000015c0000000001f60000000001aa0000000001b40000000001690000000000de0000000000c60000000001b200000000015000000000013c0000000001970000000001100000000000a80000000001970000000001a000000000013c00000000018700000000012400000000013400000000021b00000000016e0000000001820000000001b10000000000e800000000013e0000000001540000000000ec0000000001000000000001d800000000011a0000000000c60000000001b70000000000ec00000000010000000000013300000000012e00000000017a00000000016700000000011400000000014600000000015d0000000000fc0000000001d40000000001b3))))) (I i 53 (I i 44 (I i 40 (I i 38 (I i 37 (I i 36 0xd800000000018c00000000020400000000012e00000000015c0000000002070000000000f600000000016e0000000001fc0000000001600000000001480000000002560000000001e600000000016e00000000020900000000017400000000015c0000000002060000000001aa0000000001b40000000001ba0000000000de0000000000c60000000001e800000000015000000000013c0000000001b20000000001100000000000a80000000001970000000001a000000000013c0000000001bf00000000012400000000013400000000023b00000000016e0000000001820000000001b90000000000e800000000013e00000000019c0000000000ec00000000010000000000020500000000011a0000000000c60000000001c90000000000ec00000000010000000000017b00000000012e00000000017a0000000001970000000001140000000001460000000001750000000000fc0000000001d40000000001b3 0xd800000000018c00000000020400000000012e00000000015c0000000002070000000000f600000000016e0000000001fc00000000016000000000014800000000026f0000000001e600000000016e00000000020900000000017400000000015c0000000002060000000001aa0000000001b40000000001ba0000000000de0000000000c600000000021000000000015000000000013c0000000001b20000000001100000000000a80000000001970000000001a000000000013c0000000001bf00000000012400000000013400000000025900000000016e0000000001820000000001b90000000000e800000000013e00000000019c0000000000ec00000000010000000000020500000000011a0000000000c60000000001f60000000000ec00000000010000000000017b00000000012e00000000017a0000000001970000000001140000000001460000000001750000000000fc0000000001d40000000001d6) 0xe60000000001940000000002130000000001760000000001680000000002070000000001350000000001730000000001fc00000000018d00000000014b00000000026f00000000021000000000017000000000022c0000000001860000000001740000000002060000000001bf0000000001bd0000000001ce00000000012f0000000000d50000000002100000000001500000000001420000000001b70000000001460000000000ae0000000001970000000001d100000000013f0000000001e700000000013f00000000014f00000000025900000000018a0000000001820000000001d20000000000e800000000015000000000019c0000000000f300000000010700000000020f0000000001590000000000cf0000000001f60000000001240000000001040000000001a800000000015200000000017a0000000001970000000001370000000001470000000001930000000001050000000001e90000000001d6) (I i 39 0xe60000000001940000000002130000000001760000000001680000000002200000000001350000000001730000000001fc00000000018d00000000014b00000000026f00000000021000000000017000000000022c0000000001860000000001740000000002240000000001bf0000000001bd0000000001ce00000000012f0000000000d50000000002100000000001500000000001420000000001b70000000001460000000000ae0000000001ba0000000001d100000000013f0000000001e700000000013f00000000014f00000000025900000000018a0000000001820000000001d20000000000e80000000001500000000001c40000000000f300000000010700000000020f0000000001590000000000cf0000000001f60000000001240000000001040000000001a800000000015200000000017a0000000001c40000000001370000000001470000000001930000000001050000000001e90000000001d6 0xea00000000019a0000000002130000000001ae00000000019e00000000022000000000013a00000000017c0000000002010000000001cc00000000018a00000000026f00000000021600000000017c0000000002360000000001860000000001bc0000000002240000000001c60000000001cc0000000001dd0000000001360000000001260000000002100000000001580000000001540000000001cb0000000001540000000000ae0000000001ba0000000001da00000000015400000000020000000000015400000000015800000000025900000000018a00000000019a0000000001f00000000001040000000001620000000001c40000000000f400000000012200000000023200000000017c0000000000ea0000000001f60000000001260000000001040000000001d000000000017c00000000019e0000000001c400000000013a00000000014a0000000001c00000000001360000000002160000000001d6)) (I i 42 (I i 41 0x1050000000001a10000000002400000000001c30000000001a300000000022000000000014c00000000017c0000000002290000000001de00000000018e0000000002ae00000000021f0000000001bb0000000002590000000001950000000001bf0000000002240000000001c60000000002040000000001fb0000000001420000000001280000000002610000000001a90000000001850000000001e400000000015d0000000000af0000000001ba00000000022200000000017e00000000021400000000015a00000000015800000000028f0000000001c90000000001bd0000000001ff00000000010700000000016b0000000001c400000000012a00000000013e00000000023c00000000017c0000000000f200000000023e0000000001530000000001190000000001d50000000001970000000001a50000000001c400000000015e0000000001580000000001c000000000014e00000000021c000000000203 0x1200000000001e000000000025e0000000001c80000000001b800000000024d00000000015200000000017c0000000002560000000001e60000000001b80000000002ae00000000022e0000000001d60000000002630000000001960000000001fe00000000024c0000000001de00000000023a0000000002140000000001460000000001360000000002610000000001ac0000000001d600000000020c0000000001640000000000d20000000001dd00000000022e00000000019000000000021900000000015a00000000019000000000028f0000000001de0000000001ea00000000021300000000010a0000000001720000000001e200000000012a00000000018600000000025f00000000018200000000010e00000000023e00000000015c0000000001220000000001d50000000001a00000000001d60000000001dd00000000017000000000017c0000000001cf00000000015000000000021c000000000203) (I i 43 0x1200000000001e00000000002670000000001c80000000001b800000000025d00000000015200000000017c0000000002710000000001e60000000001b80000000002fb00000000022e0000000001d60000000002900000000001960000000001fe00000000027c0000000001de00000000023a0000000002530000000001460000000001360000000002bf0000000001ac0000000001d600000000025d0000000001640000000000d20000000001dd00000000022e00000000019000000000022100000000015a0000000001900000000002c90000000001de0000000001ea00000000022b00000000010a00000000017200000000020600000000012a00000000018600000000028700000000018200000000010e00000000028d00000000015c00000000012200000000020d0000000001a00000000001d600000000022500000000017000000000017c00000000021700000000015000000000021c000000000226 0x1270000000001e500000000028f0000000001d10000000001c700000000027b00000000018a00000000017e00000000028a00000000022e0000000001be0000000002fb0000000002510000000001df00000000029a0000000001c30000000002190000000002a90000000001ec0000000002400000000002800000000001580000000001480000000002bf0000000001eb0000000001d900000000027b0000000001b50000000000db0000000002000000000002580000000001900000000002300000000001900000000001900000000002c90000000001f30000000001f100000000022b00000000012500000000018700000000021f00000000012a00000000018a0000000002aa00000000018200000000011a00000000028d00000000018d0000000001230000000002210000000001df0000000001d900000000024d00000000018c00000000018400000000021c000000000174000000000234000000000226))) (I i 49 (I i 47 (I i 46 (I i 45 0x12c0000000001f40000000002a80000000001f40000000001f400000000027b0000000001900000000001900000000002a80000000002580000000001f40000000003230000000002580000000001f40000000002bd0000000001f40000000002580000000002a90000000001f40000000002580000000002a80000000001900000000001900000000002ec0000000001f40000000001f40000000002a80000000001f400000000012c0000000002000000000002580000000001900000000002300000000001900000000001900000000002e20000000001f40000000001f400000000023000000000012c00000000019000000000021f00000000012c0000000001900000000002b400000000019000000000012c0000000002ab00000000019000000000012c0000000002300000000001f40000000001f400000000024d000000000190000000000190000000000230000000000190000000000258000000000249 0x1500000000002100000000002bc0000000002000000000001f800000000027b0000000001ab0000000001a50000000002b70000000002610000000001f700000000032300000000026a0000000002020000000002c70000000001fa00000000025a0000000002a90000000001fd00000000025f0000000002ad0000000001930000000001910000000002ec0000000001f40000000001f40000000002a80000000001f400000000012c0000000002510000000002a90000000001cf00000000025d0000000001ab0000000001990000000002e200000000023c00000000022c00000000025800000000014400000000019800000000021f00000000016b0000000001c10000000002d70000000001a50000000001330000000002ab0000000001c600000000015600000000024e0000000002060000000001fa00000000024d0000000001bd0000000001b300000000024900000000019f00000000025d000000000291) 0x1680000000002340000000002c100000000020800000000021400000000027b0000000001ae0000000001e40000000002cb0000000002620000000002280000000003410000000002760000000002020000000002ea0000000001fe00000000025a0000000002a900000000021200000000027a0000000002ad00000000019a0000000001a60000000003050000000001f400000000022a0000000002b70000000001f40000000001560000000002510000000002b200000000022000000000027b0000000001ae0000000001d800000000030f00000000024e00000000023e00000000028500000000014a0000000001a600000000021f0000000001860000000001ee0000000002e10000000001ae0000000001560000000002d30000000001cc00000000019e00000000026700000000020800000000023200000000024d0000000001cc0000000001bc0000000002710000000001a40000000002640000000002b4) (I i 48 0x1680000000002340000000003090000000002080000000002140000000002eb0000000001ae0000000001e40000000003030000000002620000000002280000000003770000000002760000000002020000000003120000000001fe00000000025a0000000002e600000000021200000000027a0000000002c500000000019a0000000001a60000000003170000000001f400000000022a0000000002bf0000000001f40000000001560000000002740000000002b20000000002200000000002cc0000000001ae0000000001d800000000034f00000000024e00000000023e0000000002c400000000014a0000000001a600000000027c0000000001860000000001ee00000000030e0000000001ae0000000001560000000002f30000000001cc00000000019e00000000028200000000020800000000023200000000027b0000000001cc0000000001bc00000000027a0000000001a40000000002640000000002b4 0x16800000000023600000000031800000000022c0000000002260000000002eb0000000001df0000000001ed00000000030300000000026b00000000023100000000039000000000029200000000020800000000033500000000024600000000025a0000000002e600000000021900000000027d0000000002d90000000001c70000000001bb00000000033f00000000022c00000000022a0000000002c40000000002060000000001620000000002740000000002d50000000002270000000002f40000000001ff0000000001db00000000036d00000000025c0000000002420000000002dd0000000001800000000001be00000000027c0000000001c50000000001ef0000000003180000000001c90000000001650000000003200000000001f60000000001a60000000002af00000000020800000000023800000000027b0000000001e10000000001c10000000002980000000001e300000000027f0000000002d7)) (I i 51 (I i 50 0x16e00000000024e00000000031800000000023a00000000024a0000000003040000000001e600000000020800000000030800000000028000000000025e00000000039000000000029a00000000020800000000033f0000000002620000000002900000000003040000000002220000000002800000000002e80000000001ea0000000001fa00000000033f00000000022c0000000002300000000002d80000000002300000000001aa0000000002970000000002d600000000023000000000030d00000000023000000000022c00000000036d00000000025e00000000024e0000000002fb0000000001b80000000001be0000000002a40000000001c80000000001fe00000000033b00000000020800000000016e0000000003200000000001fa0000000001b80000000002d700000000020800000000024a0000000002a80000000001e60000000001d60000000002c50000000001ea00000000029a0000000002d7 0x19b00000000027f00000000034500000000023d00000000024d00000000030400000000020a0000000002320000000003300000000002800000000002600000000003d80000000002b500000000022b00000000036200000000027d00000000029100000000030400000000023400000000029c0000000003060000000002020000000001fa0000000003750000000002350000000002450000000002f10000000002450000000001b30000000002970000000002d600000000023e0000000003210000000002420000000002340000000003be0000000002af00000000025500000000030a0000000001c70000000001c50000000002a40000000002100000000001fe00000000034500000000021400000000017400000000035f0000000002390000000001f70000000002dc00000000021100000000024f0000000002a800000000021c00000000020e0000000002c50000000001f000000000029e000000000304) (I i 52 0x1b000000000028800000000036300000000023e00000000027000000000033100000000020a00000000025600000000035d0000000002840000000002980000000003d80000000002be00000000026a00000000036c00000000028400000000029800000000032c00000000024600000000029c00000000031f0000000002020000000002160000000003750000000002500000000002600000000003190000000002480000000001e40000000002ba0000000002dc0000000002740000000003260000000002480000000002340000000003be0000000002be0000000002a600000000031e0000000001d00000000001da0000000002c200000000022800000000021000000000036800000000021600000000019e00000000035f00000000023c0000000002240000000002dc00000000021600000000028e0000000002c10000000002280000000002560000000002d40000000001f80000000002ac000000000304 0x1b000000000028800000000037b00000000023e00000000027000000000036100000000020a0000000002560000000003a50000000002840000000002980000000004170000000002be00000000026a00000000039900000000028400000000029800000000037400000000024600000000029c0000000003270000000002020000000002160000000003b30000000002500000000002600000000003510000000002480000000001e40000000002ba0000000002dc00000000027400000000034100000000024800000000023400000000041c0000000002be0000000002a600000000036f0000000001d00000000001da0000000002d200000000022800000000021000000000039000000000021600000000019e0000000003b800000000023c0000000002240000000002e500000000021600000000028e0000000002e50000000002280000000002560000000003130000000001f80000000002ac000000000327)))) (I i 62 (I i 58 (I i 56 (I i 55 (I i 54 0x1ef0000000002910000000003a300000000027d00000000028500000000037f00000000023400000000025c0000000003be0000000002a80000000002a40000000004170000000002d300000000026d0000000003a300000000028d00000000029b0000000003a100000000024600000000029c00000000035400000000024a00000000022e0000000003b300000000028100000000026700000000036f0000000002750000000001f30000000002dd0000000002f800000000027800000000035000000000025a00000000023a00000000041c0000000002c50000000002a700000000036f0000000002210000000001f50000000002eb0000000002600000000002180000000003b300000000024c0000000001b00000000003b800000000025f0000000002290000000002f900000000023100000000029700000000030d0000000002360000000002580000000003180000000001f80000000002ac000000000327 0x1f60000000002940000000003bc0000000002bc0000000002a000000000037f00000000023c0000000002620000000003dc0000000002a80000000002c800000000043f0000000002dc0000000002760000000003c60000000002940000000002c80000000003a10000000002460000000002a800000000037c0000000002580000000002640000000003e000000000028200000000027600000000039c00000000028a0000000002320000000002dd0000000002fa00000000028a0000000003500000000002760000000002820000000004350000000002c80000000002bc0000000003740000000002440000000002460000000002eb0000000002640000000002300000000003bd0000000002760000000001b00000000003d60000000002640000000002440000000003080000000002620000000002a000000000030d00000000023c00000000025800000000032c0000000002300000000002be00000000034a) 0x22c0000000002940000000003d00000000002d40000000002a20000000003be0000000002690000000002a10000000003eb0000000002bd0000000002c90000000004630000000003000000000002ae0000000003d00000000002a60000000002c80000000003aa0000000002610000000002d900000000038100000000026700000000026d0000000004280000000002940000000002a000000000039c00000000029600000000023a00000000030a0000000003030000000002ad00000000037d00000000027f0000000002890000000004470000000002c80000000002d800000000039c00000000024a00000000024c00000000033c0000000002b50000000002450000000003e00000000002790000000001b500000000040c0000000002ac0000000002520000000003260000000002620000000002a400000000032800000000027b00000000025f00000000034500000000024b0000000002c100000000034a) (I i 57 0x23e0000000002dc0000000003d50000000002d80000000002cc0000000003be0000000002840000000002aa0000000003ff0000000002c40000000003080000000004810000000003060000000002d20000000003f30000000002a60000000002d60000000003aa00000000027000000000031800000000038100000000026a0000000002900000000004410000000002ac0000000002a00000000003ab00000000029c00000000027200000000030a0000000003060000000002c800000000039b0000000002880000000002900000000004740000000002d400000000030e0000000003c900000000024c00000000026800000000033c0000000002ca0000000002960000000003ea00000000027e0000000001e60000000004340000000002ac00000000026400000000033f00000000026a0000000002a400000000032800000000028400000000028c00000000036d00000000024c0000000002d600000000036d 0x23e0000000002dc0000000003d50000000002d80000000002cc0000000003e60000000002840000000002aa0000000003ff0000000002c40000000003080000000004810000000003060000000002d200000000043b0000000002a60000000002d60000000003c300000000027000000000031800000000038100000000026a0000000002900000000004410000000002ac0000000002a00000000003ab00000000029c0000000002720000000003750000000003060000000002c800000000039b0000000002880000000002900000000004740000000002d400000000030e0000000003c900000000024c0000000002680000000003690000000002ca00000000029600000000043b00000000027e0000000001e60000000004340000000002ac00000000026400000000033f00000000026a0000000002a400000000034600000000028400000000028c00000000036d00000000024c0000000002d60000000003ad)) (I i 60 (I i 59 0x2760000000002e20000000003e40000000002d80000000002e40000000003e60000000002a70000000002ad0000000003ff00000000030300000000031700000000049a0000000003140000000002d200000000045e0000000002ca0000000002dc0000000003c30000000002af00000000031f0000000003950000000002730000000002ab0000000004690000000002d60000000002a40000000003b00000000002e400000000028400000000037500000000031b0000000002c90000000003c30000000002b50000000002990000000004920000000002d40000000003160000000003e200000000025e0000000002680000000003690000000002fb00000000029b0000000004450000000002cf0000000001fb0000000004610000000002c800000000026600000000036c0000000002a00000000002b000000000034600000000028b00000000029500000000038b0000000002670000000002d90000000003d0 0x27e0000000002ee0000000003e40000000003020000000002f60000000003ff0000000002b00000000002bc00000000040400000000033400000000033200000000049a0000000003140000000002e40000000004680000000003020000000003000000000003e10000000002b00000000003340000000003a40000000002b20000000002d80000000004690000000002d80000000002bc0000000003c40000000002e40000000002ba00000000039800000000031e0000000002e40000000003dc0000000002bc0000000002d80000000004920000000002d800000000031600000000040000000000026c0000000002b000000000039100000000030000000000029e0000000004680000000002e400000000024c0000000004610000000002ce00000000026c0000000003940000000002bc0000000002b000000000037300000000029200000000029e0000000003b800000000028a0000000002e20000000003d0) (I i 61 0x2bd0000000003030000000004110000000003110000000002f70000000003ff0000000002e60000000002ca00000000042c0000000003400000000003320000000004d00000000003410000000002eb00000000048b00000000030b0000000003090000000003e10000000002d40000000003340000000003c20000000002b80000000002e00000000004a80000000002f30000000002fb0000000003dd0000000002e70000000002c100000000039800000000033000000000031c0000000003f00000000002bc0000000002de0000000004da0000000002e100000000034700000000040f0000000002870000000002b50000000003910000000003000000000002c80000000004720000000002fc0000000002500000000004b200000000031f00000000028f0000000003990000000002d10000000002b30000000003730000000002da0000000002ba0000000003b800000000029c0000000002e40000000003fd 0x2cc00000000033000000000042f00000000031800000000032800000000042c0000000002fe0000000003120000000004590000000003400000000003320000000004d00000000003440000000002f400000000049500000000030e00000000031e0000000004090000000002e00000000003580000000003db0000000002be00000000030a0000000004a800000000030800000000033a0000000004050000000002f00000000003000000000003bb00000000033000000000031c0000000003f50000000002be0000000002ec0000000004da0000000002ea00000000036200000000042300000000028c0000000002d80000000003af0000000003120000000002fe0000000004950000000003040000000002880000000004b200000000033a0000000002e00000000003990000000002d20000000002ba00000000038c0000000002e00000000002cc0000000003c70000000002a00000000003000000000003fd))) (I i 66 (I i 64 (I i 63 0x2cc0000000003300000000004670000000003180000000003280000000004500000000002fe00000000031200000000046100000000034000000000033200000000053d0000000003440000000002f40000000004c200000000030e00000000031e0000000004190000000002e00000000003580000000004230000000002be00000000030a0000000004fc00000000030800000000033a00000000041d0000000002f00000000003000000000003bb00000000033000000000031c0000000004340000000002be0000000002ec0000000005220000000002ea00000000036200000000042c00000000028c0000000002d80000000003f70000000003120000000002fe0000000004bd0000000003040000000002880000000004dd00000000033a0000000002e00000000003ea0000000002d20000000002ba0000000003bc0000000002e00000000002cc0000000003e20000000002a0000000000300000000000420 0x2fd00000000033300000000048f00000000033300000000034300000000046e00000000031a00000000031200000000047a00000000034000000000034400000000053d00000000034b0000000002fb0000000004cc00000000034d00000000032700000000044600000000031800000000035c0000000004500000000002e200000000030a0000000004fc00000000032b00000000033b00000000043b0000000002f90000000003150000000003de00000000033e0000000003240000000004430000000003060000000002f800000000052200000000032900000000036700000000042c0000000002b90000000002db00000000041000000000033c0000000003000000000004e00000000003160000000002a00000000004dd00000000034f0000000002e90000000003fe0000000003230000000002c90000000003e40000000002e00000000002d20000000003e70000000002d6000000000306000000000420) (I i 65 0x3060000000003480000000004a800000000034800000000034c00000000046e00000000031a00000000032a00000000049800000000035c00000000035600000000056500000000034c0000000003160000000004ef00000000037000000000034200000000044600000000031a00000000035c00000000047800000000030c00000000032e00000000052900000000032e00000000033e00000000046800000000032a0000000003420000000003de00000000034200000000032a00000000044300000000033e00000000032e00000000053b00000000032e0000000003700000000004310000000002f800000000031a00000000041000000000034200000000030c0000000004ea0000000003160000000002e80000000004fb0000000003560000000002f800000000040d00000000032a00000000031a0000000003e40000000002e80000000002e40000000003fb0000000002e4000000000306000000000443 0x34e0000000003720000000004bc00000000034e00000000034c00000000047700000000035900000000034d0000000004a700000000035f00000000035f0000000005770000000003820000000003320000000004f900000000037000000000034a00000000046100000000034700000000037100000000047d00000000032700000000033500000000054d00000000035200000000034c00000000046800000000034200000000034800000000040b00000000035d00000000033100000000047000000000035300000000033300000000057100000000034000000000037000000000045900000000030a00000000031e00000000044f00000000034b00000000034b00000000050d0000000003250000000002eb00000000054300000000035600000000033000000000042b00000000033600000000031c0000000004350000000003390000000003150000000004140000000002ed000000000307000000000443)) (I i 68 (I i 67 0x35a0000000003840000000004c100000000034e00000000038400000000047700000000036e00000000037a0000000004bb00000000036200000000036600000000059500000000038200000000037a00000000051c00000000037600000000036600000000046100000000035000000000037a00000000047d00000000033000000000036600000000056600000000036400000000037000000000047700000000034400000000034800000000040b00000000037800000000037000000000048e00000000035800000000034800000000059e00000000034600000000037000000000048600000000031200000000034800000000044f00000000035a00000000036600000000051700000000032600000000032a00000000056b00000000036e00000000036600000000044400000000033a00000000032a00000000043500000000033c00000000036600000000043c0000000002f400000000032a000000000466 0x35a0000000003840000000004c900000000034e0000000003840000000004af00000000036e00000000037a0000000004d30000000003620000000003660000000005b500000000038200000000037a0000000005440000000003760000000003660000000004aa00000000035000000000037a0000000004b50000000003300000000003660000000005a60000000003640000000003700000000004bf00000000034400000000034800000000042e0000000003780000000003700000000004970000000003580000000003480000000005b00000000003460000000003700000000004a10000000003120000000003480000000004a000000000035a00000000036600000000054400000000032600000000032a0000000005a100000000036e00000000036600000000048300000000033a00000000032a00000000049b00000000033c00000000036600000000048d0000000002f400000000032a000000000466) (I i 69 0x3840000000003840000000004d80000000003840000000003840000000004af0000000003830000000003810000000004d300000000037d00000000037b0000000005ce00000000038200000000037e0000000005670000000003760000000003720000000004aa00000000038100000000037b0000000004c900000000036f0000000003690000000005ce0000000003800000000003780000000004c400000000036800000000036000000000042e00000000037f0000000003750000000004bf0000000003610000000003570000000005ce00000000037e0000000003720000000004ba00000000035a00000000034e0000000004a000000000037d00000000036f00000000054e0000000003530000000003450000000005ce00000000037c00000000036c0000000004b000000000034c00000000033c00000000049b00000000037b0000000003690000000004ab000000000345000000000333000000000489 0x3840000000003840000000004d80000000003840000000003840000000004c80000000003840000000003840000000004d80000000003840000000003840000000005ce0000000003840000000003840000000005710000000003840000000003840000000004c80000000003840000000003840000000004d80000000003840000000003840000000005ce0000000003840000000003840000000004d80000000003840000000003840000000004510000000003840000000003840000000004d80000000003840000000003840000000005ce0000000003840000000003840000000004d80000000003840000000003840000000004c80000000003840000000003840000000005710000000003840000000003840000000005ce0000000003840000000003840000000004d80000000003840000000003840000000004c80000000003840000000003840000000004d8000000000384000000000384000000000489)))))
noncomputable def tier_T1:KnotTier:=⟨2,70,60,xs_T1,knot_T1,ceilKnot_T1,cum_T1,cap2WithInv inv1000 inv125⟩
def xs_T2b:List ℕ:=[164,338,718,284,194,524,386,708,474,244,452,508,518,444,228,92,178,926,354,534,158,546,236,466,308,324,252,334,714,654,68,28,914,108,278,124,646,782,174,294,36,258,882,366,638,962,52,138,812,44,286,682,412,154,274,454,514,604,84,438,834,346,12,404,582,4,318,726,446,212,186,862,762,804,612,526,634,662,204,826,118,922,134,266,166,382,942,314,818,114,238,362,626,722,562,482,246,94,146,98,74,254,742,434,326,842,262,622,822,814,542,706,462,322,522,506,426,618,906,58,78,282,226,126,414,614,62,86,422,902,642,82,234,306,182,342,22,802,122,202,218,162,214,34,142,418,38,46,66,502,54,2,102,442,606,242,106,302,222,14,602,702,206,406,6,42,402,26,18,806]
noncomputable def knot_T2b(i:ℕ):ℕ:=I i 12 (I i 6 (I i 3 (I i 1 (I i 0 0 1) (I i 2 2 3)) (I i 5 (I i 4 4 5) 6)) (I i 9 (I i 8 (I i 7 7 8) 9) (I i 11 (I i 10 10 12) 15))) (I i 19 (I i 16 (I i 14 (I i 13 20 30) (I i 15 50 100)) (I i 18 (I i 17 200 300) 400)) (I i 22 (I i 21 (I i 20 500 600) 700) (I i 24 (I i 23 800 900) 1000)))
noncomputable def ceilKnot_T2b(r:ℕ):ℕ:=I r 15 (I r 6 (I r 3 (I r 1 (I r 0 0 1) (I r 2 2 3)) (I r 5 (I r 4 4 5) 6)) (I r 9 (I r 8 (I r 7 7 8) 9) (I r 12 (I r 10 10 11) 12))) (I r 400 (I r 100 (I r 30 (I r 20 13 14) (I r 50 15 16)) (I r 300 (I r 200 17 18) 19)) (I r 700 (I r 600 (I r 500 20 21) 22) (I r 900 (I r 800 23 24) 25)))
noncomputable def cum_T2b(i:ℕ):ℕ:=e192 (I i 12 (I i 6 (I i 3 (I i 1 0x0 (I i 2 0x8000000000000010000000002000000000000000000000000000000000000000200000800000000080000c00010000000000400000000000001800010000000001800000000300000000010000000000000018000100000c0001800020000000000000000000300003000000000140000c0003000000000280002000020000180001800040000240003000038000280000000000000180000000030000400003c0001c00048000240003000004000400000c000480003000024000480000c0002400008000600000000048000480003c0000c000000005400060000300000400060000540001800000000500000000000000480006000060000000000000014000500003800014000080006000060000000001000018000000006c000900006c000800005000000000480001c0007000090000080007000000000240000000000000780001c00024000140001800000000900002400078000280003c0003c0006c0003800000000200004000028000000002800020000700000000090000280002400040000380004800018 0xf000000000a0000000000000000002800000000000000e0001e0004b0001c000000002e000190000000046000230002d0001e0002d000200002b0002300008000340001000000000220000000005000420003d0005a0004200014000400002d000170003c0000f0001800010000660002a00038000870005a000870003000045000690003e000300004500078000590002000029000200002a000520009000061000700007c00069000b4000810008c000540005c000740004c000600005400066000b300040000de00087000660009c0007e000de0005a000e90007b000000006000080000ba0000c00000000940007b000b7000040008a000e400126000000008f0000000000000c60009f0009f000280000000109000b2000b6001090000800080000a80001400010001260003c000b4000d8000fc000a4000bc00028000f000134000b8000c00004400112000640015f000140003c000e800134001200005c0006000078000cf000540010b0016300162001620010e001a000078000380005c001630008c0007c0003800103000a0001320007c0015f00070001a00018c00068)) (I i 5 (I i 4 0x270000c0000a000000000000000000400003c000480000e0004e0004b0002c000000004e000190002400046000830002d0007e00075000200004700173000b0000340001000054000760006c000ad00046000a90005a00042000ec000480007500087000600004b0009000028000660006200038000870017a00087000300004d000690005a000f400059000780006d000f80006100100000b60006a000b000141000940009c000e100120000b10023c00054000ec00114000d800088000a40010e000b3000400013e0009300162000b80008e0018600156000e9000c300000000c400240000fa0000c00060000bc0012f000b700004000ca000f40012600120000b3000c000000001360010f000b70002800180001c9000f2001ce0014100008001a0000fc000740001000126000fc0012c0015000100000ec000bc00028000f0001340016c00140000440014200064001ef0011000096000f800164002a80005c00060000c0000ef0005c0011b001f30019a0016a0013e001f4000c0000380007c001630011c000fc001180012b000c4001620007c00237000b0001a0001ec00128 0x270000c0000a000000000000000000400003c000480000e0004e0004b0002c000000004e000190002400046000830002d0007e00075000200004700173000b0000340001000054000760006c000ad00046000a90005a00042000ec000480007500087000600004b0009000028000660006200038000870017a00087000300004d000690005a000f400059000780006d000f80006100100000b60006a000b000141000940009c000e100120000b10023c00054000ec00114000d800088000a40010e000b3000400013e0009300162000b80008e0018600156000e9000c300019000c400240000fa000660008d000bc0012f000b70004f000ca000f40012600143000b3000e800069001360010f000b7000590019e001c9000f2001ce0014100080001a0000fc0009e00097001260017a0012c0015000100000ec000bc00163000f0001340016c001400007c00142001bb001ef00205001bc000f800164002a8000b600088001b5000ef0013d0011b001f30019a0016a0013e001f400153000e7000ac00163002a40018c001360012b001ea00162000bc00237000d3001a0001ec00167) 0x270000c0000a000000000000000000400003c000480000e0004e0004b0002c000000004e000190002400046000830002d0007e00075000200004700173000b0000340001000054000760006c000ad00046000a90005a00042000ec000480007500087000600004b0009000028000660006200038000870017a00087000300004d000690005a000f400059000780006d000f80006100100000b60006a000b000141000940009c000e100120000b10023c00054000ec00114000d800088000a40010e000b3000400013e0009300162000b80008e0018600156000e9000c300019000c400240000fa000660008d000bc0012f000b70004f000ca000f40012600143000b3000e800069001360010f000b7000590019e001c9000f2001ce0014100080001a0000fc0009e00097001260017a0012c0015000100000ec000bc00163000f0001340016c001400007c00142001bb001ef00205001bc000f800164002a8000b600088001b5000ef0013d0011b001f30019a0016a0013e001f400153000e7000ac00163002a40018c001360012b001ea00162000bc00237000d3001a0001ec00167)) (I i 9 (I i 8 (I i 7 0x51000de0000a0000000000000000006a001620018c000770007f000730002c000000004e0003c0012000046000c2000320009e000f3000200015f0024b002600007a00010001a4001c6001e600155000f50022300073000c9001cc00048000ad0011a00090001710020a00136000700009a000c400096001da000a500030000700008c00172002b40014e000a500162002de000df001bd0023e0006a000be001fe001cf0009c0025b001b0000e70035c00068001b00019200260000b900106001b6000e0000400017d001650035a000e800095003360034e0016100102000550021b003330010c00066000d500110002e8000c60004f000e60010000171001a3001ee0013c000690017e001b1001200006d0020a0021a000f2003c6002a9000800029c0013c001460009700144001ba0019c001e30011e00194000f800163001a40018e00325001640011c00157001e300237002c50030c000f80019a004e8000de000ec001ed000f80013d0014800295003020024b0014e00284001b30015f00138001cc002ec001c400216002660021a00177001480041d000ef00227002160023f 0x500008c000890019e0000a0014000000000a0000fa001620018c0011f000af0009b0002c000f00004e0012c00180000620021200092001b600123000e40015f002ab002600009e0002c0032400226003060016d000f5002230018b000f900220000480025d0016200120002910020a0013600070000b2000e8000aa002220016d00084000b80010400202002b40014e0020d00162002de0015700295002ce0006a000ee001fe001cf000a8002ab001b0002a70037c000a00021c001fe00290000e100202001b6000e00013c0017d00165003a20019000095003420040e002410010a00063002f30037b0011c000840015300254003300022e000610026e00140001e1001e9002060019e000930025e001c9001680006d002340021a00116003d6002a9000b6002d80037c0016a0009d001980020200250001fb00166001a00021800183001a40020e003850020c00146001e30022300237002c5003440010c0019a0053c000de000fe001ed001880021d001480034900326002630016e002d4001d10015f00180001cc0034c00230002a6002d60023a001bf0017e00455000fb002cf0023a00267) 0x500008c000890019e0000a0014000000000a0000fa001620018c0011f000af0009b0002c000f00004e0012c00180000620021200092001b600123000e40015f002ab002600009e0002c0032400226003060016d000f5002230018b000f900220000480025d0016200120002910020a0013600070000b2000e8000aa002220016d00084000b80010400202002b40014e0020d00162002de0015700295002ce0006a000ee001fe001cf000a8002ab001b0002a70037c000a00021c001fe00290000e100202001b6000e00013c0017d00165003a20019000095003420040e002410010a00063002f30037b0011c000840015300254003300022e000610026e00140001e1001e9002060019e000930025e001c9001680006d002340021a00116003d6002a9000b6002d80037c0016a0009d001980020200250001fb00166001a00021800183001a40020e003850020c00146001e30022300237002c5003440010c0019a0053c000de000fe001ed001880021d001480034900326002630016e002d4001d10015f00180001cc0034c00230002a6002d60023a001bf0017e00455000fb002cf0023a00267) (I i 11 (I i 10 0x8c0008c0008d0024600052001640006c000ac000fa0019a001ec001970018f000b30004400144001260027c0030800062002820013a002d600193000e40018f002c3002900009e0002c0043c002c6004fe00235000f50041b0018b000f900460000f00041d0018a0017000299002ca0013600070000d600298000c20025e0019d00084000d40016400202003040018600255002220036e0026f003fd00316000e20010e0025e0025f000a8003fb001b4003a300430001780033c0022e003d0000f50024200206001280013c00195001c50050a0021c001050034e004fe0024100116000bd0031b003c300134000840022500274003480026a00121002fe00150001e10027f002de001bc001b300312001f9001980016900342002f200116004c6002a90011600368003a4001700021d001f800222002600020b001ba001a00023c00183002100032e003cd002540016a001eb00223002af003550036c0010c00242005a8000de000fe001fd001c00021d001b4003790037a0026300176002e400391001cb001aa001cc00358002b0002dc0036600242001d30020e004e5001a3002cf0027a003e1 0xd40011c000f90029600072001dc00144001540017a0020a0022400197001cf00143000440015c0012e0029c0031800086002e20013a0030600233000e4001b3002c300300000d6000ec0046c002c60058e00235000f9004570024b0014100490001000041d0018a001d0002c9003aa001de001000018a002e0000c2002ce001fd000b4001d000164002020030400186002850022e0036e0026f003fd00356000fa001e6002ee00273000ac0044f001fc0040300494002080039c00236003d0002390028a002f60017c0019c00221001e10055e0021c0010500372004fe002e90013a001350032b0049b00254000f00023d0028c00368002d600145003ee00150002b9002c70034a00264001b3003d200319002d8001c90041a003b60012200532002a90015e00368003a400170002ad002c00024c002880020b001ba001b80031c001d70029c0038e003d9003a4001aa0027b002a3002cb003f5003ac001200033e00614001140017e001fd001c0002c5002d4004210042e0026b001be0032c003bb002ab001aa001e400378002b6002dc0037200282001df002ce0055d00223003170039200429) 0x14000334002610039e0008a002ae001b6002320021c00282002240023f0027e0028a0008c002340012e003f900374000de004320017900526002d0002d4002790030e003e0001be003540053c0035c0067a00376001a4004660047f001560052c001300056000298002c0003de0041a0039e001000029800368001b7004060040a002f4003650034a002560041e0023f004e0002eb004be0034a005da003b10015a001e60031d002ca001980063e0027400506004d2003b800442002fe004a8003740042a0033d00322005440028600295005860043c00172003b200678003a60021b0034b0046f004f30025400229004bf0040c003f2005190027500646001500040c005130037c005340035e004bf0033b003640037e006b4004f1002c00055f003ee0032b003fa004e8003d8003bb00458002ae00330002410030e00236005380032e003360048a003fc0058c00490004030040c0039b0055700598001c20054f0068c0016d004cd003a3002880042b0035b005fe00466002c3001be0038e00500004bb0041a003cd005330032e006c4004da0039900390005fa0066d004bb0041f0048e00618))) (I i 19 (I i 16 (I i 14 (I i 13 0x3360038000348006660024600422003480037400343004b2002960049d0047b00328001d2004ac0035c004d1005dc00126005c4002b90069a0032800338002cb004400042c003e6004100089c0046a0097a006d300225007c6004be002250082800360006a30055f004960087f00488003c400294005fb0057000229004fe00507003280059d004b500328005c2004c7005ec003a0005060063e008dd007b6003140027200398003ae001e0007da0037e007b2005ba0058800556004660066a006b1006e20037c003b0005e80032f00330008b50073000445004fc00858004570042d004a10075a0050b00408002c5006ad0060400560008070043900782001fc00460006b5007ba0068e00502006b4004d0003b2004e6008da005ce003f8006c8004bd0045b0073a0075800566004b30049400320006a800276004ca0048200598003ae0044e005a200719006340069c0049e004320045e0073300616002fa005f7007be0028f0062d003ed004460048b005890071700526004eb00392003fa00728005fb00584004b400551003e800886005e800417005650076200710005bf004a9004b6009f6 0x41700692004ec00a1a00591006d60073b005cb0043d0076400553006ed0064300424003bf0080100585006bf007f20062c007d4004490083a005f4005240075700768006e400505006e900c350073500cbf0085f0057b00986007880038900b5f004f80084900747006a100b43006ff006c7004870082f00850004990067f006b5005f3006f9006ff00636008480083d009dc006d8007370083200c65009fc004430045f006d0005ce0054800ae6006d2009b600873009f900730007b30090b0089d00a8a005fc00948008a200787007da00acd009a3005150086500c9400843006a9007ae00b6a00747005900066100a9800842008f200a650076c00ab90027a007fa009910093a009cc008bc008a0007a0007a8007cd00c5d00b3e0094100a8200727009aa0099e009a4007f900930008b100720008d600396006b9007cf007e6009160079a00863008f1007dc00a9e0061a006600077600ba80084c007d100b1700af800712008b30075900636008670089300a43009800085f005ea0073700bd600b330080a0073e0072b0065a00c69008ca007a7006bf00aec00bfa007ff007e5008e100c3a) (I i 15 0xa2400c5900bcb011a500a4e00bac00d0e00d930074500de200b0100de400b560098c00b5700de700bf700aa50101100d3100c020088200b1600a030096c00f5400e8800a2a00af800e82014aa00c4a012d00116c00e0500cf700cbd0074c0101f00b5200e5400e1700e87010e100f7a00d9a00ba90118800ce900d2b0094b00dbd00cb700d7200ecc009ea00c2300d790105e00cc000c7d00d560111f00fa50096800b3a00d9e00bcb009a900f1c00efd00dda00ca100c6b00c6a00dd500b7100e4d0114b00bc400e9600fb200eeb00f4a00eda0102300b0a00bfe0124800e3c00de800e260107500e7d00b4300d71012af00db600e0800fcb00e0d00e9c0076e00f070131a00f28012060113f00cd200e0d00be600bcd015fa0108f012b00101500db50142c00ecf010a8010c10122300e1600d9500fd6009a600c7500ccf00b3f00feb00c0800cc000e1d00aa6013b000d0400f0c00ca70112300fed00f2801161011b500e75011840126d00b4e010f000cab00ff400d8a00f8c00e3e009dd00f9f011ef00da800cc10101000f37013a100d670119b00b43013950126800f6500f67010630152a 0x19010198a01a5501d5e01893017f301ca801b450123e01afc0187101c40019370175b0198301eab018ac018ce01e9e01b47018bf0161201ae301843014ee024e2019af017860178b01e2b027db01b1d0241102181021a4019a001be80128401d360170301cde01a3d01e5201e1a0200f01bcd01c1f01fdc0191201bb4013070205201ab601dde01fa801758018d4017a3021fb01fba01bb901e9d01e9d01d9d0181b0193101770018da0153e019dd01d4a01eb601b040193a0176401e6b018b601d250254601b6801b830203301f1b023ca01ced02134014d70183d0238d01ba30200401f0001b2c01cac01c4701fd1026c90194d0190602024021aa01b920178301bf30256c01e2302708023c0019b10199101bfe0225102a0101f9d01ed5021d001a47028c701e7601cc7025830264e01a3d02134020af0181b0198701b6a01951022510194c0190401c6101930027a601867022ee01b1f025c70244601c1901fde023460243d0214a0251701a63022eb0188501a9201d2901e9801e72013ed01f51027d9020ca01cd9023ee022d70266701b360273901994025570207a0248601f9a01f4702981)) (I i 18 (I i 17 0x35e3033700361002fdd0387f034e903a0703a48031a40342e03525031db038020338603e6003da90346f0398803979036ec037030358e037370319a0325803d160394e0352f033d9039ba040d10385c03e6f03ec40391a02ee3037640319203960035f5042930332a03bf103af003e2103b920389003c8c0356e033ed02ef203ade03a4b036e203ab103442031c7031c203c4b036ae038bd040900386b0407c03b81037a00375002fe7032aa0350702f42039580372d036510323f035cd03d4303831042ca03f32036fb042f703a2503fff037f3039c1034ad02fc10411c0378003b150459703a9603fb1039bc0458004e52032800350003b15049c2039ad0346c031130488503ab904dc60499f0353903ae303af50485304f6003b8803db303bb503502050de0404a03af204a4704fd503b2c0496803dd4033610315603b6d03d93047590367903610037d0038e504bcd03104046c503516049d6048a503b1f03b0603caf04c2e04583048ff03af704aa10347b033cf0344903b1a03e6c02ecf044ae04e9a047c703cc1048eb049b804be10360b04ed1033ae04c0e03b5b04e2503a78038d904e11 0x52bd04a480525904fde0501304fa20541b055bf04d79056eb0504304beb04e1e0508b0553b0581704b8b04fef05b500524704f6304ed40544504db10516905c9e04f8d0534a052f30552405e980545005ef705866054fb04c98054cd04ddf0511904fff05bbb054fb058220574d058ae054f3052f7056ff051f00515e047ee0580b0536c057d105ae005144047a304c21059b90588e05322060ef057c105cfc055cc051bc0510e052c104fb3050a604d8b054b2051e104fea04e3f055b405c660568705da7059aa055760600f05823062c005413056bd04aba050fa05ab3055f805a4c06beb05356057c605667069ce0712504e57050900575b06c8d055a8052c504d880702c05c5b0721806fa2054c605064059aa06cf30767e05a580575105ba0053ef0769805c22052a5070fc0714f05b0906d1105d57049f105447056e605a5e06e47051f0052d4056a20529c073920506406d8b054bd070af06bb9056f20554e05dbb06cd206d4a070b30559606ef00517905618056b8056740567104b8b06a480752306bd505cd8070f706e8c071ae05614072c6051d90709405acc071f805a62054fb0745f) 0x6f9006b3b06d2e069f60703106cf707224073dc070b8070f406df6068980712606c34071350770106d8e06d7f0720706e32070ea06c0c06f6306ca8070130724d072f10705d06cd5072980755906d9d0773e072bb06f2806a28071b606abd06eab0726107941070cc07567073c4076a20738206fb8076d406faf06b1306b81071930722f0707b075760720206a5506aa007495071b20711107a3b0732e0778e07833071e80717a06dc506c2a06e5a069e20709406f6806ebe06f7d06fe1079820714d077b6077d907080079730738c0789c071300707606ea006919076120723e073be08f6b070e0079180740e091e00975406eab072b6071ed095f0073a506d6506b3b0942f077fc09b05094c9070210714807310095f109d35074b807765075a806eaf09bef076760709e097a909aa0074f5094bf076710698306c430753b07adb0951f06f8b06e7306f500717f0978b06fd708ff606efa0967208fc9075b7071ca076c0094ab08e670955f073cd096f506e19070ae06ccf072ce0767506d6608fa609a8c09443075fe095ff096b3094c006f4f09a1e06c61099b6074e00970e074b90719909a74)) (I i 22 (I i 21 (I i 20 0x8c4c08a9708e2c08df808a2208ad008d2808d28087ce092d508ae008b9f0889608d1c08c8e08fa80874d089ef0927b08ce408a49088a408de80899b08b690933308b7408c0c08e7408c72094f608c250942e09090090ea08be3090780871408b690899108ecc08e3808e3c08e5a08ef008e3c08cf40919c08c7208e380874d08f9c08dc108e18091f408c340890a0899b08f9c092a208cfc093ba0909f08ffe08bda08bb4088a40903608a8c08e1808df808f7c08d2808a8c08a9708e6a0912508fd0091f308ffe08dd4090e108fc80957708f03092f40871408e5808e8c08f03091100bbb008e5008e6c08e980b9d40bb5e08cc608ad108fc80bb2b08ce408b2808be30bc130915b0bd410ba2608e50089d008e5a0ba100bf04091e408de80919c08e500baeb090e108c0c0bc7f0bd68091f30bbeb0932908ad108e5808dc108c8e0bb8c08d2808bb40905208d480bd3f08b9f0bada08e880bd0e0ba7f08e74090b8092f40ba670bb250bc7208b740bb3b08edc090ea0915008f7c08eac0890a0ba1c0be350bad70922d0bf860b9a60bc5508e2c0be0808dd40be83090780bad80905208e740bc86 0xa7e40a5e00a5eb0a41e0aacc0a6900ac620accb0a4e10a71b0a6bd0a4cd0aaef0a41f0ad380aeab0a7f70a9730a9fa0aa000aa270a7350aacd0a6530a4c80ae6e0aaa50a8020a4500ad740b1fc0aa4a0af1d0ad100aa6d0a3510a9c90a47e0ab6c0aa3b0b2e20a8dd0adca0af950b0630ac530aba90ad070a80b0a6b20a4280ad5c0ab940aaaa0adcf0a88d0a4d70a4fa0ad390aa450aad70af5e0ac340aec30ac160a7a80aa5a0a1e90a4ce0a64f0a3830aab40ab310a7260a6c60a9b40aced0aa5f0b3410ae190a7f30b29c0acc10b1430aa950ab7c0a5730a12c0b1b10a7890ae510dcc80ab2b0b0810ad750de540e0e20a4eb0a7cf0abb30e0ed0ac4e0a71c0a64e0e2810acb10e5880e11f0a70d0ac4e0ace30e0470e7090ae150aeab0af5f0a6810e6b50b1890aafa0e1370e5a70aa0e0e0ca0b01c0a50e0a3ac0aa860aeff0ddfe0a82f0a9060aa2c0a9f60e5a60a3420dc100a75d0e27d0dcab0aca30ac260ad4d0e1010dbb50e2050aff50df2f0a55f0a4910a8f70ab450ae6a0a2890dbde0e5930de2b0ad470e1a10e0bb0e43e0a8b60e3180a6220e25e0ad340e38a0ad150abe40e628) 0xc1f80be700c5e00bffb0c2d80c2d90c6c60c8830bdd70ca2d0c1e00bf820c2550c4350c8a50c9be0bc5c0c04d0ccc60c2680c07a0be780c3030bf6d0c0690ce280c32d0c2da0c36a0c6220d1620c4e00d0e00cc7a0cab30bcb50c8130bacc0c5820c1a70cf390c5a40c8070ca670caeb0c8ca0c45d0cc980c2620c2110ba040cae30c8b10c5f40c9850c3500bde20bd470cad40c9190c5690d1390c8ab0cca60c6ac0c5890c3af0c2660c0150c6530c1090c8b10c4b90c3620bfec0c31a0cc600c9280d2d30ce6d0c6f50d02c0ca3d0d4d60c9580cc600c0d50c3b90cb660c5de0c9f0101e80c7c90c87d0c6b01025a109d40c31a0c1bb0c9a2106860c84e0c1240c0a2106ce0cb5b10af9104190c5d20c6070c7101029b10b770cb910cb4b0c9ff0c4e7109a70cf3c0c7761079410a6c0cc34104440cf130bf1d0c4fe0c6cc0ca03103c70c30b0c2780c7a00c6501087c0c05e102070c4a210701105530c7fe0ca1f0ce4f105271025210a610c60c108990c5730c6f80c72e0ca280cc1e0bbd5100d110b571051f0ce85106a4103ee1067a0c65d10b8e0c41610aec0ca07108220cad40c96e10b88) (I i 24 (I i 23 0xe1690d95f0decb0dadb0e2b00dfc00e3530e5f10e2560e3dc0df200d9550e0fd0dcc30e58f0e8a30dd3d0dfc20e4fe0e06a0e2790df390e3710def00e20b0e4c20e13c0e38a0df220e4f40e67f0e2ce0e8dc0e2240de960d9cd0e2e50de7b0dfcc0e49f0ed820e39b0e7ae0e7f60e9160e5a10e1730e5790e24c0dba80dcc50e5970e4d10e3490e7860e44a0d7610db120e64b0e2b50e1af0edf50e6070ea850e8f50e2180e4e80df310df660de580da310e2680e1e60df430e0030e1cf0ebc00e4cf0e9630ea440e1d20ede10e65a0edd20e2790e1e10de440da160e8d70e1570e6b4128130e3eb0eb6e0e6b912aa512dd10dd920e1980e40712c8f0e6f00e10f0dc7a12e3f0ea6c12eee12d480e1a50e3030e6f712ae31333f0e83f0e8490e8580e01a1325c0ebb10e1be12ec112f780e7c412b270eb2a0d9fa0dd130e5440ecdd12a250e0790e1af0e30a0e1aa12ef30df811277b0e0d312d98127da0e78b0e1d20e7e012a0a12a7512fdc0e87b12d950df110e1430e1cd0e3df0e7bd0dc34127801317b128c20ea8512c9412d9d12d9f0e30812d7f0dea312fa70e6e11310f0e7560e22e13047 0xfc4a0f89d0fc72100810fa6c0fa7e0febb101bd0fe17104140fb100fa810fcb40fc9d0f84b1035c0f9310f7231042d0fa3a0fb880f5e60fc510fc150fea11029c0fa230feee0fcfc10063104be0fa2b108740fefa101ed0fc91101c00f6e50fb950fed60ff7a10292101a50ffa310330100ce0fc89106090fd2a0f9370f8fa101c00ffd7100cd104b3102870f87d0f954103781043b0fca0108d710364101a1102320feaa0fd1b103730fb020fe520ffe6100ab0fc720fbf20ffeb100c61045d10140104a910377100b610324104c1109bd1020e103330f96a0fbb8101101015a103c014d980fd7d1033d1018e14edc153771015c102871010b15196101b00faf40fe4e15139107d61582514f7e100ab0fb900fe591502b15821104621043f105410fe171563d100d10fce61523615473103be14e96104810f77e1001810121103ea150a80fac90fcc00fe990fe2c155f81040e14e160fe72152e814faa103130fffd1093c14e3914d03154cc0ff9b154a30fdef104a91026110394102e70fe2714b96156bc15142105601533a152be1527a1007d1571b0fcb515769103c315300103b210198156a2) 0x11cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc411cc41799411cc411cc411cc4179941799411cc411cc411cc41799411cc411cc411cc41799411cc4179941799411cc411cc411cc4179941799411cc411cc411cc411cc41799411cc411cc4179941799411cc41799411cc411cc411cc411cc411cc41799411cc411cc411cc411cc41799411cc41799411cc4179941799411cc411cc411cc417994179941799411cc41799411cc411cc411cc411cc411cc411cc417994179941799411cc417994179941799411cc41799411cc41799411cc41799411cc411cc417994))))
noncomputable def tier_T2b:KnotTier:=⟨3,25,170,xs_T2b,knot_T2b,ceilKnot_T2b,cum_T2b,cap3WithInv inv1000 inv125⟩
def xs_T2a:List ℕ:=[544,972,328,448,964,464,712,152,672,136,558,786,678,886,548,892,398,966,512,916,472,168,832,894,256,774,498,938,476,184,128,112,96,858,356,312,344,772,196,594,884,272,824,468,764,632,954,248,904,572,716,264,144,432,932,816,704,88,232,56,348,64,766,516,72,624,378,866,424,692,874,694,504,32,304,738,416,616,684,658,188,104,586,574,946,492,48,686,358,754,836,24,732,844,224,608,934,808,156,532,564,16,216,372,478,394,8,208,316,408,538,674,828,276,116,636,268,852,148,172,298,628,566,364,484,644,734,374,746,554,918,198,332,292,436,494,724,838,458,666,924,428,908,486,76,652,132,846,982,854]
noncomputable def knot_T2a(i:ℕ):ℕ:=I i 33 (I i 16 (I i 8 (I i 4 (I i 2 (I i 1 (I i 0 0 1) 2) (I i 3 3 4)) (I i 6 (I i 5 5 6) (I i 7 7 8))) (I i 12 (I i 10 (I i 9 9 10) (I i 11 11 12)) (I i 14 (I i 13 13 14) (I i 15 15 16)))) (I i 25 (I i 21 (I i 19 (I i 18 (I i 17 17 18) 20) (I i 20 22 24)) (I i 23 (I i 22 26 28) (I i 24 30 35))) (I i 29 (I i 27 (I i 26 40 45) (I i 28 50 60)) (I i 31 (I i 30 75 100) (I i 32 125 150))))) (I i 50 (I i 42 (I i 38 (I i 36 (I i 35 (I i 34 175 200) 225) (I i 37 250 275)) (I i 40 (I i 39 300 325) (I i 41 350 375))) (I i 46 (I i 44 (I i 43 400 425) (I i 45 450 475)) (I i 48 (I i 47 500 525) (I i 49 550 575)))) (I i 59 (I i 55 (I i 53 (I i 52 (I i 51 600 625) 650) (I i 54 675 700)) (I i 57 (I i 56 725 750) (I i 58 775 800))) (I i 63 (I i 61 (I i 60 825 850) (I i 62 875 900)) (I i 65 (I i 64 925 950) (I i 66 975 1000)))))
noncomputable def ceilKnot_T2a(r:ℕ):ℕ:=I r 150 (I r 16 (I r 8 (I r 4 (I r 2 (I r 1 (I r 0 0 1) 2) (I r 3 3 4)) (I r 6 (I r 5 5 6) (I r 7 7 8))) (I r 12 (I r 10 (I r 9 9 10) (I r 11 11 12)) (I r 14 (I r 13 13 14) (I r 15 15 16)))) (I r 35 (I r 24 (I r 20 (I r 18 (I r 17 17 18) 19) (I r 22 20 21)) (I r 28 (I r 26 22 23) (I r 30 24 25))) (I r 60 (I r 45 (I r 40 26 27) (I r 50 28 29)) (I r 100 (I r 75 30 31) (I r 125 32 33))))) (I r 575 (I r 375 (I r 275 (I r 225 (I r 200 (I r 175 34 35) 36) (I r 250 37 38)) (I r 325 (I r 300 39 40) (I r 350 41 42))) (I r 475 (I r 425 (I r 400 43 44) (I r 450 45 46)) (I r 525 (I r 500 47 48) (I r 550 49 50)))) (I r 800 (I r 700 (I r 650 (I r 625 (I r 600 51 52) 53) (I r 675 54 55)) (I r 750 (I r 725 56 57) (I r 775 58 59))) (I r 900 (I r 850 (I r 825 60 61) (I r 875 62 63)) (I r 950 (I r 925 64 65) (I r 975 66 67)))))
noncomputable def cum_T2a(i:ℕ):ℕ:=e160 (I i 33 (I i 16 (I i 8 (I i 4 (I i 2 (I i 1 0x0 0xa000090000c0000060003c00000000c0000000004000048000d8000a0000c00003800090000480002400012000480004800064000a80005400054000600008000048000b400060000900000e0002000050000600006c000060005400080000a800078000000001200000000000006c000e00002a0000c00000000780001e0001e000000006c0000000010000800002a00000000900008c00078001200000000048000d80008c000f00000000040000f0000c00002400018000a8000000000000000000d8000e00006c0002000120000a800030000000001e000fc0000000060000000000c000000000000030000360001800010000300002a000460000000040000b400024000a8000c0000400001c00100000b4000360006200030000060005a0014000000000020001000020000a8000d800120000c40003c00120000300003000038000360000a00144000d800090000a0001800015000150000c800012000540000a0000e00060000d800080000300007e00050) (I i 3 0x11e000e1000f6000ba0009c0007800114000b40005c000b4001200011e00111000980015400080000b4000ea001dd001dd001bb00150001a4001a400080000b8000a80015c0008000168000fe000ac000bc000a8000ac000ce000e4000a400150001f200000001020000000000001e60019d0014a0000c00000000e80011a0013600000001e6000000001c000a40014a0000a000d800214001f20018000028000f00019500214001ad00032000f400180001000002400018002580003c0001e00046001b80019d0012c0002e0017100258000400005a00136001bc0001e0010800050000300005000050000300017a0004200056000540016a001960005a000700026d0005400128001140005200088001480026d0019e001e200084000ba001aa001e2000a000098000880007a00150002be0021c002840009c0021c00066000d0000b60019e000dc0021c002be0016800164001ec00228002280028100102000e4000dc000fe0008a00168000b8000c00022e000b2 0x14e0022500116000ba0019c000e4001200012000104000b400128001de001e90009800274000900015c0012a001dd001dd001e3001a000244002bc00120001380026800170001d00026400136000d6000fc0017a000b0000f8000e4000f800218002b200012001640007e00036003de001fd001520000c00054001280019a00136000a2003de0005a0001c001c40016a0000a000e40025c00342001bc000280010800225003540020d000c20019600300001200009400050002880018c0004e00076003f800305001a40002e0018900264000400005a00144001e00019e0010e0006e000a000194001400004c001da000520005600054001b0001be0020a0008800285000a4002680013200052000a8001a8002b5001c80022a00104000ba001d200242000a00009800106000ea001980034e00240002d4000e2002ac000f6000d0000f60021c000dc002280034e0024000182002580024000240002b100110000f40013c000fe0018a003a8000e8001e600246001b2)) (I i 6 0x14e002250011600162002080025e00120002d90021c000fc00128001de001e9000c800274001f8001c5001a2001dd001dd001e3001a000244002bc00144001700029500170002a200264001f30025e0019e0024c001be002b1001f20023300218002b2000620029f000b00007c003de001fd001d900070000e0001700025a0032e000fc003de00096000b2001fa001fa000dc002790025c00342001bc0007c001b000225003540020d001e80034f003000014a0010c000f0002880025e00166001c6003f800305002220011e0018900264000f4001aa0033c001e00029a002260011600168001f60023c00100002b200192001a6001080032a0029600384000c400285001940029e002820016000198001e7002b5003ff002cc001f4001d20033a0024200164002200017600264003480034e00240002d40015a002ac0025e0014e00276004530029c002280034e002fd00342002580024000240002b1001f000214002fc0024e002aa003f900148002360033900332 (I i 7 0x14e0045c0012e00176002500031e0014800319002c4001740012e00232002a60017c00370001f800245001be0020a002370031e001df002c2004b40020800194003b50019a0037a00324002530039e001ce0040c001be003d10026a002c3003d1002e8001520041f002300019c006660021800215000ca00170002240027e0036a002ac00666001e6000b2002f600212000dc00279003f10041a001f40007c0020000276003f600228002a8004ff0036c00162001ae0016e002ac0035e001ba002660053c0053c002920011e00191002be000f4001b40042c002160031a002ee00212001d8002f60031c0016c002d2001d8001ce001580047a002ea004a4000c400393001f60039a0039a00160001a6002070044a0051f003380022c002040038e0028a0018200270002f600324003f00037e002b800340002aa00384002dc0019e0028800603002e20024c0038d0038d0045a002a0002520025200338002e00022000368002a80031a0053d0014800436003810037a 0x1520048c00326002c6002740049e0026800399002c40017a0015e002c2003060019a003a0002580031700266002160026f003260032f00302005200020800198003b5002720037a0033c00361003b60025e00424002de005110032a002c30040100354001820045f002a0001ac0067e002540024b002ca001f0002600027e0036a002fc006a200276000b2003620030e000f400319004110043e001f40013c0025a002e6003f60042000318005ff0036c00172001ae0026e002e8003960028c002660054c005cc003a00014200251002be0010000220005ec0028e003240039600212002020039600370002ec00326002fe002280019e0053a00464004c000124003a300274003ae003e200190003560020f004920051f003da0023e002280038e00362001f200270002f60032a003f00038a002c0003a0002aa003c4004560019e0036000843002ee00264003b100423004a200450003060032a004340036000220003e6002d8003380058d001480043600567003f8))) (I i 12 (I i 10 (I i 9 0x1520048c00326002c6002740049e0026800399002c40017a0015e002c2003060019a003a0002580031700266002160026f003260032f00302005200020800198003b5002720037a0033c00361003b60025e00424002de005110032a002c300401003540027e0045f003c6002fc0067e002540024b0042100378002600027e0036a00476006a2003480023a003620030e002b400319004110043e001f40020e0025a002e6003f60042000518005ff0036c00172002a300394002e80055600484003e60054c005cc003a00029200251002be002180035b005ec0028e0043c0039600307003bb00516004b0004a50032600478003780028e0053a0046400700001d8003a3003af003ae003e200388004640020f004920051f003da0035e004200038e00362003b2004b0003f20056a003f00038a002c0003a00037c003c40068d0034e00441008430049e00264003b100423004a200450003060032a0043400486003b50056000440004000058d001de0050e00567004e8 0x152007140032600326002d400516002680039d0030c001c20015e002ce0039600206003c4002580045700286002160026f0032600353003c20055c00226001ec004c30028e0039e0036000361003fc0029e00438002de0051900372002c300431003740028c004a7003d8002fe006c60029c0024b0042100388003020039e0042a0047c006c6003520024c00374003ee002ea00319004110045600294002620031a0042a00456004d40059000605003d800172002d3003d4002e80059200504003e6006900077c003e00033400331002be002960035b006240038a005ec003c0003e7003fb00522005a0004c5003c60047800378003d20056200464007b400210003a3004af003e4003e2003e2004640035f004920053f003da0038e004b00040e003b6003e2005a0004700063c004080040a002dc003a00041c004c00074d0036c004410085b004ce00328003d100663004b0004c80033e003b60043400486003b500570005f0004d800773001fa00568005670050c) (I i 11 0x152007140032600326002d400516002680039d0030c001c20015e002ce0039600206003c4002580045700286002160026f0032600353003c20055c00226001ec004c30028e0039e0036000361003fc0029e00438002de0051900372002c300431003740028c004a7003d8002fe006c60029c0024b0042100388003020039e0042a0047c006c6003520024c00374003ee002ea00319004110045600294002620031a0042a00456004d40059000605003d800172002d3003d4002e80059200504003e6006900077c003e00033400331002be002960035b006240038a005ec003c0003e7003fb00522005a0004c5003c60047800378003d20056200464007b400210003a3004af003e4003e2003e2004640035f004920053f003da0038e004b00040e003b6003e2005a0004700063c004080040a002dc003a00041c004c00074d0036c004410085b004ce00328003d100663004b0004c80033e003b60043400486003b500570005f0004d800773001fa00568005670050c 0x16e00738004d600326002e60054c00280003fd0042c001c20015e0041e003e60030600478003540049d0028a00216002e700336004d3003c20065800226001ec004cb0028e003be003680039d004bc002bc004f80042e005af003780032300455004dc0029c00579004680036e00766003bc0029b004d5004000031a003a600460004cc0080a00382002ac00374003fa0030a00319004290056e002c4002f20037c0042a0046e004f8005f0006050059800192002d3004c4003100062200516004a6006a4007b80045e003d40033100396003760038d007320038a0062c004e0003e7003fd00522005a000501003d60047e00378003d20058000464007e400300003c3004b90040c0052200502004aa0039f00492005cf003ee0038e004e6004b0003b600460005b200530006ac0041a00482002f4003d000488004fc0075b003ec0049b008b50052800328003e1006710063000510004ee003f2005bc00504003bf005a00066e004e8007ab0034a006680058f0050c)) (I i 14 (I i 13 0x16e00738004d60035000325005ca002800050b005dc002b70015e0041e003e6004bf00478003db004d3002ba00216002e700336004d3003c200658003e600327006450028e005a400368003cd00636002df006a800479006360040b0043100455004dc0037c0061b005280040e00766003bc002d30062500520004d3003dc004de005ec0080a00482002fc0056c004180035000373004290056e002c40037e003bb0042a0046e004f80064a0079a00598002410048300644003100068e0060600524006a4007b8004a60042e0033100396003a80045f007ef0038a0068000699005270051d005ca00630005f1003fa005ce003cc0043400658004a400886003a0003c300639006040071a0053e0059a00471004920065f00436003ee0060c00540003b600578006ae005e40070c004c200482002f4003d000608004fc0090b00494005a9009a80067800328003e1006c20082800510004ee003f2005bc0065400455006ae007e800558009e2003fe00740005b700578 0x28600750004de00368003250061a0029000541006ea002d70017e00466004220059f00478004210055300332002460040700426004f3005ba00680005260038700645002de005fe00440003ed006d8002df00714004f70066c0041f00503006950050c003940062d0052800432007ae003bc00333006490052c00513004b4004de005f800852004b20033c007ac00460004500039d0042900622002e4004c2004bb0046a004b6004fc0064a0084200670003610049b00644003700068e00666005240070400848004e6004ee0039100396003a8004af008190041a00710008130052d005dd006f00063000621004a2005fe003cc004640065e004a400886003a000463006c9006840071a005be0062a004710053a0065f00476004ee0060c00548003b6005ae006de006d40073c004fe0049a0033c0053800616005bc0090b00536005d9009c6006980035800471007820085e00518004ee00406007000068c004c5006ae00828005c800a02004d60077c0063700778) 0x2a400765007660044000355006860038c00565006ea0038b001b40052a004610069b00488004c900713003da00318004850042c005cb005d6006c80059e0038700681004c4005fe00440005e500728003270075c005f3007680047300503006cb00686003e8006e10059800478007d8004e20049b006d90058c005730052c005560065a0088a005300035a0086c005200047a00461004320075d00398004f80060b0050c004ca00784006ec0088a006fc00361004eb006b4004960070c008260057e0071000899006de0051e003e2003dc003cc0056f0093900594007e2008930052d0071d0076e006c0006a100532007fe00546005b400736006e4008f2003ca0046a00849006cc00786005f40074a00471005790067300626005fc0060c005fc004960066e006de00710007f00053a0056c0033c0055800616005ce00b4b00540006b900b0a0069800466005ac0090a008be00638006a7005ec008f8006c4005650082e00828006c400a6e004f4007d6008bf00928))) (I i 25 (I i 21 (I i 19 (I i 18 (I i 17 0x2a400765007660044000355006860038c00565006ea0038b001b40052a004610069b00488004c900713003da00318004850042c005cb005d6006c80059e0038700681004c4005fe00440005e500728003270075c005f3007680047300503006cb0068600528006e100798005f8007d8004e20049b007ab006dc005730052c005560089a0088a006f00059a0086c005200062a00461004320075d00398006b80060b0050c004ca00784007fa0088a006fc0036100665007da0049600886009ae007640071000899006de00686003e2003dc005c4006410093900594009da00893005e1008120085e008040079d005320095500681006ef00736006e400aa2004e20046a00a02006cc007860087c00870004710057900673006260079100747005fc0049600740007d300828009d60053a0056c0033c0055800712005ce00c71006f00083300b0a0076a00466005ac0090a008be00638006a7005ec008f80080800661009a8009400087d00a6e0067c0093e008bf00a36 0x2d4007f5007f60054e0037300706004540058d006ea00399001b4005d200481006e1004b8004c9007130041000438004850046800613005d6006c8005b0003d7006c9006bc006be004640060f00748003f90075c005f300888004b300543006ef006aa0052800781007b800638007d800536004ad007eb0079c00573006a600556008aa0088a007200059a008a2005c200662004610043e007b1003c00074800707005e4004e2008c400808008d20073400389006e5008da004aa0088c00a1a00776007a0008ad00732006da005920040c005e000659009590066c00a340091300731009c20085e0080e0079d0071800a2d006b100701008160071a00aa400532004be00a020073800786008ec0087000471005d9006b300644007a9007590071c00576009400082d0084800a300053a005700043800560007a20061e00db5006f00085700b6a007e8006ee0063c00a5a008fe00750006cb0068c009f4008080066d00a5c00976008fb00a920068c00a1e008c500a36) 0x36400be6008e200636003930077600506005b7007a2005b7002350060a004d20075700530005090080f004bc0046d004b2005cd007ba006a2008f6008180048b00993007f00075a004c2008030090400415007b200613008dc00513005c3007a6006c200624008c5008de006f20081a005c90060d007f5007d8007b9007a2005ae0098e00a46007f2007ce00a8e0072200932004610054c007e300462008560095f0086f0057200ac500884009d60080c0040100785009ac004be008ec00aa2007f6008d8009a000906009620065f00476007cc007d900a610087800b5400a7b007e100a22008dc008c20080b0083c00a650072f008f1008e2007e600b3c0060a0057500ada008fa0084000a3c00970005d9006720074b008fc007d3008d90075c0062600a3400a0d009fa00c4a0058a0059400480005b4008300072600e6500808008d700bfa00908008ba0066500c5e00a12009040073f0081400a03008d20066d00ad400ad600a8f00d380072e00baa00ae900bb0) (I i 20 0x3b800bee009060065a0039b008840052a006d7007a2005b7002dd0072a00542007d7005380050f0082300504004cd005ca005cd007d2007320096e008600048b00a5300880007ba0053a00821009c400421007b200625009120053100683008a2008ba006a4009670091e006f20081e005d10063700861007d8008b90080e005f600a8e00ae6008b2007fe00b06007b2009420047f00584008bb004ce008d6009870089f0064a00b0d008b400a36009bc00401008c900a84004f60092c00ab4007f6008e800ae400942009b200737004760083c007f100b6f0093800bb400bbb0081700a580092c008d2009bb0083c00abf007ef0099100a5c0081c00b5c0070a005e500b58008fa0084000acc00994005d90067e0084700902007d300949007c80086600b0600a6100b4a00c4a005e40063c00528006d40088a0073e00f07008080090700de000908008ba006f500cae00bd2009b800757008a400b6b009020066d00ae600af200b6f00d78008ae00d5a00afb00be0 0x56000c4e009f9006da004ab009f80055c008dd008c20069f00325008c2005ae00a5f008e9006050097300604004e500864006150083e007cd00ca6008600049f00baf008f9008b2006870095900b68005250089c0070f00a9a005f90072b00a2e00af1007f400b6f009f6008f60090c007bd006eb0095f0087e009010084e007a400ba200d6d00af20096a00b46008720099c00521006ec00acb00543009c000b07008db0074c00c09008de00af400adf004190097300b2600631009dc00ca20092c00a8500c0a00af200c300074f007dc0094c0094700df7009e000cb600c6f0092700b0e009e00093000abd0083c00c130087100b4b00b980090000c40008bc0086d00d4a00a0e0096600cee00b74005f5008140088f009620089f00a9d009f60097d00ca400bdf00b9c00cba006dc007b60065a0074d00966009ec010570088c00a8100f9c00ad2009410073d00d9e00d3a009d000a270095200e2300ab20079f00b2c00d3200c0b00f5800b2800dfc00bc700c56)) (I i 23 (I i 22 0x56000c4e009f9006da004ab009f80055c008dd008c20069f00325008c2005ae00a5f008e9006050097300604004e500864006150083e007cd00ca6008600049f00baf008f9008b2006870095900b68005250089c0070f00a9a005f90072b00a2e00af10091a00b6f00b70009f20090c007bd006eb00a9a00a13009010084e007a400cf200d6d00bc400a6600b460087200aec00521006ec00acb0054300b4800b07008db0074c00c0900a5800af400adf0041900adb00c070063100aea00dc200adc00a8500c0a00af200daa0074f007dc00a7200b0700df7009e000da600c6f00a6b00cbe00af800a7400bcb0083c00d630094300ccb00b980090000e26009e20086d00e3a00a0e0096600dc000cc4005f5008140088f009620093500c9d009f60097d00e9c00d1f00d5500dfe006dc007b60065a0074d00b4c009ec011d70098100c7900f9c00c52009410073d00d9e00d3a009d000a270095200e2300c1a0092700d2400f7200d2b00f5800ce100f3700bc700d46 0x75800d2600bcc00730005fb00aa40056300a4500ad20073b003b5008f80077000b4300932008d5009e10069e005b1008c4006a50092400a6100e210096a004e700be10093800aaa00840009dd00d40005cd008dc0097f00bde008010093300b7200b060091a00c4700b70009f200a60007c90072f00aca00a3700923008f0007c400cf200f2200bc400aa400cec0090800b36006410074600bff0057c00c5800cc900b750093500c3f00a6200b9c00b9f004e500b0500c250072400b3000e1c00afa00ad000d2a00bc400df0008d70082700aac00b9f00f1700b2100ea200eb700baf00d0c00d6800ace00c01008da00d87009e700d6700c4c009a400e5800ac2008eb00e8e00a5c00a4e00e0200de400655009c4009e7009c6009c100d1f00a76009d20106000e1f00e1500eb0007fc0081000764009a800c8c00a610120100c1100d270109800c60009c7007a500fc400eda009e600a4b009c400f3700e48009a900df20103800e1b00f8200de10105700beb00e46) (I i 24 0x7c400e3e00c20009160091c00c3e0059f00ab700b09008b500469008f80079000d1100932009ed00bb10084e005f9008dc006bd0099400a6100eb100a45005d400c650093800ae90087c00de500d83009220094c00c7700dd6009510096100b7200b0a00a1400e0000cae00b7400a900085900a8600b4800a7d009c500a6a0096100eb800f8200dce00c3400d8e00a4c00d2a008c10074600bff005a000da200f5100bad0093500c6f00c3c00c5900b9f005a200b6700c950074800e2a00f3c00d7000c5000d2a00f2c00f1c009630082700b7400ddb0109100bc10107a00eed00cb500e0800f1800cc000c55009e800e5f00cc900ef300d8700c4a00fc600be40094b00f4200ae000aba0105a01030008b300b7400b0400bbb00c3700de700ca7009d2010f000f1b00f170110c009a20082c00788009a800d5800b810134500d3d00ef7012cf00cf400a3f007d5012a400f17009f200abb009dc00f3700f0800afd00fb2010fc00f5b0104200eef011f500ec401050 0x86900eca00dd000b8c00b0400d160079000ddb00d03009a50051d00a00009d000ec1009b800c0300c63009c40079500afa0074900c4000c420103e00ce50071800d0d00d7000d9300a7f0103500db900b6200b0600e3500f2200a39009d700d3000f5d00c7000efc00f7400fee00af000a1500bb600d7c00ce900a5d00cd400b17011ee012460116e00d9300f3a00c4200eea009af0083a00dcb006e3010480107700efb009f100d310100700d9900c6d0077e00e5700f6d00ac501338011bc011d700d4900db400ffe0111400ae30091800dab00f17011a100dd7013ec00fa700fcb010a20113a0112a00e8100cd20102d00e810124a00ed300e76012f300f2e00acf0111600be000b50011db01226009e700be800bee00cdb00edd0105500d0d00aa70137601151012750147e00b2600cb300a9800aa2010c200c70015bf00f3e011930142f0108a00da800989013ea0104100c1200ce300a9a0119b0116600d1301248013760121001132011b1016600101801204))) (I i 29 (I i 27 (I i 26 0x9e0011fa00e5300dc800d0400ebe00b3a0104400e2700dbf0051d00a8500a640119500a5700c8500f1d00ba40081d00b680098900f1a00d1d0114100ff70095e0125f00ee400e2400bf40142400f570105800cfc00f0d0118a00b0600ade00e9800ff800f3c010d40124a012f600bce00a5500f6200eec00f0300e840118c00d490135c0138e0140800fe50131f00f9a010ec00a2400a3200e1b0093601324012a80110300a6f00e650110f00f3d00cde009d400fdb0123100b2b01440013d60135700d9400ece012690135200c3300a2f00f35010dd0127101028016ce0110c0121d0126c0140601322011db010820112f011d301518010a3011a8014370122800c2f014fc00fe500dc6013f10146400c7500d2600c8c00f52011b7011c100e4100b4f01544013a301565016ee00c8500dac00b9600c2b0127e00dc0018a101150012eb015970116a00fbe00a3f016cb011b800e4900df300cca01227013c000ee3015580156e0147a015a10141501a04014810152e 0xc48012c500ecb00ef900e260138f00c42013680109100e4c0060d00c5900b0e0133000a6300fc7010cd00cb30094c0103000bce00f4400e110131d010b500bf0012f700f740110200e06015d4011a30123e00efb013ad0153600e7900e30010ac01404011e4014940153e014ba00cf500bd60119001078011e700f94013140101e015940152001510012070143c011500145c00eb000db4010c100a86014c8013be0111800b7f00f430129f0119200e1600aea012630146d00cff015ea017360152500e5801149014200171400d8000aef012990133d017990110601848013900149701562015b40150a0149b011e90141f0140f016e8015df013fa01599013da00d56018ae0116d0117e017150166e00ead00f280105101060013c7014eb010d000cdb018b4016fb016ad01a5000f3a0106800f0e00d2f0149000f3c01c4d01254015df01ae7014700105400ca7017fc0149200ef10105100de10145e014fe01163018aa01882016a0016610156701c680160d016c2) (I i 28 0xd800133e00f6b0102700f900139700c7a0170401117011040064c00ccf00c610149800ceb013f30115d00d19009be0114500e1b0105d01007014770112300c90013a701114011e800eb4017d4013630132c0105d0163d015ee00ec100ec201144014400144a0163c0181e017c400d9700cab012980148a0145700ff4015960124e0191801614018a0015070157a0130a0176401058010d30116600b4e017ea01406011da00df900ff80167b012ea00e5a00bfa0165d0180500d9b0190a01a270178901008011de0142001a9800f5a00c3b015c501613019910122a01ad001474017c1018440172e016c601857013df0180001735019540170f014fa01a1d017fe010a701bae011cd012e401b290184000fdd010000108d0120c016e5017170136000d3301c8801adf018c501bec00f720109c00fce00ecf017450117c01f3e0135001a3b01c67018b8012aa00cef018680165200f6d011fc00e3b015350164c014bb01b8a01d7401954017610194d01fb401711018fc 0xe6e0187a0140f01398012d50176901084019cb0163b014ba00b3b00ef10108d0187a00f43015f7016d70101f00c5e011ae00f24016ce0125f015d10159900fd20196e0132c015ac012a801932016b8016ee014610193c0185e0125f0132e013c8016b201806019d801bbe01bde010d100f62015600199c01705014b601949014f901cc60181401d680194901a770162501ad6011c30113f014fa00e7601bb601b87017d1011410121b01b6701a02012760112e01c2701b4d00fc901fcf01e9301db6013d40141c018c101ded0149500deb019c201d7301d05015380212c0186a01c9d01dba01d5001e3b01c1b0184701b8d01d3b01d600191b016e801eed01c220111602009019ae015d901f8801fc401663014f4013d4014d801cf301b60015d601033020b80204901d83022a8013c20127c013120112701bc9014e60239f01a7c01f3b01fdb01d110154600f5201d5801a490140b015f3012f60185201a6e01acf021c8021dd01d7c01c6201d3d0239e0192b01deb)) (I i 31 (I i 30 0x13fa01b4c01807019da0189501d800154101d5501ba601a8b00d1b01538014c901e8e0133f01c7601cbb0167c00f2401864014a201ae40183801af3019fb0141001f24016aa01ba40188201fc401d3401c8a01a2701e3601eac017a701733018d601ab3021ba01f220263d02561014d50148a01bcb022320202f0194b01ef901c270266501e1e02610021bb01d6901c7c0242c015d8017f1019dc0121f025750210501b1b0189001671021b401eb50187101666025890252f014800276302603024cf016d101a0001ea1025f3018b9013600215c0244f0237b0199202aae01c7e02476026e402367026b90259d01f4a0229d024470249601f0501d2702628023ae0182a027d901eda018ae02b3e027ec019b10183001c9d019d80278a0241401bb20174f02958027ed025000290201a1b01861018cc0147e024350190a02bf30228a0273302395025a90194b0123e0250c02087016c301ced018180204e0237d021390281402a59025f40210d0257a02ba401e1802424 0x1c190242701ead022690244b0288f0186202dfe02540024b1013880188901fc802c020181102ad30227901ea8014500212f01b14021c201b840235a0245101e5a025c001fa9026ee01ead02913024430265f0226a028f70254501fb30234201e1a0237002eb8024f0033270313d0196801a3d0239102f3502c6e0207e0273502487034cb026de0339a02de3029db024dc03378022f2020d201dee018030327d0265a0228a01bf701bf602e000252101ad7024bd033d80336901b230351d035970315401b040203b024c80332f0210c0196002df4030af02cb6025df0382702530030de0339e02fa50359c0350f029ea02fc50315303134026940265c0333b0308402073034bb024f1022b403aca033e8028be01e090261d022d8035aa02f3a0236301a28035260361502f2a032f80222b01d210213c016bb03049020270385302e5c0364a0296903408022a1018b002b7e026d601c0e0244701dd602393031ee030d203905036330311c028ec03188037a4026ac02e1c) (I i 32 0x223202ba30263502c3802c71032b9022740343202d5302e6b01b960250c0277e0354d021db0325403178028f801abb026fb0203c02941023b40294602ef20254a02f73024530300d026f50339e02fa502e6802b2d030b80314b0293402b7e026b20278f03abf0313503ea703d35022c70240e02d1b03acc0393702c6f0317502f4c03e8e02d0a0415e03b77030760310f03fff02990027490281c0219303fcb0346402b0a025f40239d0395202fb0028e102bc403c9803d8d01f37041090427703c9002539028160326903b9002731021e803aaf03bdd03a5702afd046530323203cf803dcc03b790430c03fea0341903d8b03f6f03de3033980343003cdb03f0d025c80415f0339302c2f0458603da402ff50257b031a702e7a0430203ae202f22024460441d042f303ef403fdd02db0021bb029700226703f41029910439903c7803ffc036e80415e027bb01f3403a5f033340251c030a5025d20300603c9503cbe0456d040af03ec4034f4041a6042f0030b703b28 0x2b6d0343402cd703341037a003c560279603f34036e603842023af02b5302f0503fa7029e003d5c0378b03325022a002ee30291102f6702988030e00382402d5c0366402a32036a502c0a03c67038a0039a1036790395403ab703129032ef02d7c02fae046cf039ef04baa048d8029c1029dd03784047a8045280337203aa20360a04d9f033ea04c6c045ac03805039370498e0347a02efd02b450257504a9103bb402f4a02c7f02b260471e038d702ee6033ea04bd104bfe025a804b3904f230496e02be0030230383a04ac102e3e02811046cb04887045110316f051ab039580486804bc2046b404e9204bae03b3204c0d04c6c04a6303cf603d7804b9104bab02eb804eab03ae4036270526604bbb0381b02b3a039c50381d04df804bb30392102bee0515604c4e04e3c04d83037cc0264702fbd028c304c5002f750513f048f204c8303f4e04e9202dfd027700401403d0d02a70035e602d0b033e704adb0468404f25051f804bc703d6a04cfc0519003b41049e4))))) (I i 50 (I i 42 (I i 38 (I i 36 (I i 35 (I i 34 0x323c03c4a0356703cd2041310462b02dd40475804292042ad02ba003690037910488702fb504602044b303cfc02d270365602eb3037a7031d0038e604055039f30425903234041b4033110451e0419c0421003e74040660441a03dbb03f64035b60377b053b4042e50571a055df03053031100408605690053ec04296045910402305a1c039f50571a050560427a042050564603ddb033380355d02fb7055ba046b1036ee03363032fc0555b0456503a3c03fb9059ad0593e02dce0592505af9057f9034a00382a043a5057db0369903151053e9054af04b6a0393105c4c0442305578059a70569605aab0599004540057790598705625044ea044ea0588f0571d0327705ad2046200401e05e2a0598e042e103412044c003f4905a9a058a304287033f705cba05941059e40593f042b602ddb035950319005a100390405e76052f605a12048ab0598b034d002fbf04a99048620346003f5e0340d03d0a058cc055dc05cc505cd005724049050582b05fa2044d405685 0x3a5c0436503caa0461604b1104f88034850521404ba704b64034e403a0f03da2050d20353e0509b04c1504760033e803cf8035d403d5e037f503e8004c8b0469b047ef037dc04d3703a6e04dcd046de04f350464804db2049a70465f0484603aac041b20626f0498906666064f4034210387a0496d064d1063370482604d91046f50689103d8b06a80061de04f1a04cd30650d0494d03d81038250366a0655804d0003c5a0397b03723062a604a1c03e2e04cc706819068640323f0685a0663e066d9039df03b51049b806689042ae036bd063ff0610c04f2e03e4906a62048c8061340660c062f10685506855051ba0617a063eb0632d0488504e45066ac06337039530676004bff047c406f6706a5d04fba0397104bc304819067c90634104b0503802066ca06765065c10649a049ed034ce03a4b0374b065ee0400106bb60601c0687304eb1065a303b88038e80521904bf703af2045630393a03f8706661062100694f0694a064f404f6f0680006a3f04bfc06409) 0x3e6604b70044f404f3204eff0577e03c0b057c105498052920393e04276042be058eb03db7055e9055e40504603bd8043df03e350469f040ab048e0053e704b57054d1041830556e04266057750563d052da05180052ca0574d04f4c05270045ff0494106e5f05593071b406eba03c54041260531306f4f06ee10555205425052350745304704074ec06d30058b2053e5071170501e045560482b03cf1071b90572304458043c203f9306ee40570a0451f051e307332072a603a09073a4076720720b041bf0424f0551a07349048df0417c0713306d5e05c0d0460c075a7057c60701f0735c06edf073150742c057ec07109070e0071fc055e90576c071ea07102040970756405691054d407945073c60549b043a9055e0051de0726707052055a903f6207306074b70729f074880519203d550434c03cde0713c0486a0789306cb407632059f207304042c003f3e05c26058500438b04c3c0442004e710752f06f840791c078090730b059ba07244078960542f06e85) (I i 37 0x4695050c904ad805c2005a7b05f930416b0620505cbd05dfa040380462c0498306251042fe060bc05f0405b740405f04c28046fe04d32047be0511505d29054bd05d5a04b0505bcc04d9d061b105edc05d9f05c0d06022062d00598705b7b04b580522f07b81061ca07dde07bd6042880489c05dec07be507c2f05d4905df205da0080d104e7f080b807b7505fb405d1e0800205cb804ef204e1f044bd07f8505fa004a0e04bc30440807b4a05e9f0490605a3a07c8207cfe041b20810d082fc07d520464304a3505e0707d2d04ec80454807df007b1e067a90512f0826f0606a07e400801f07be00806307ee0060af07e9b0800a07f8b06162062b007ebf07f12047500809105fcc05ec10823707eb805b61049d305eb405eff07fab07ec005f9d043ca0828f082290824a082aa05c27044f904aa70444707f1d04ed3083ea07b0e07faa065200817e04962044c606353061f804ae4052b1049ee0562b07e4207d540849b081a307f5906114080ca08259060cb07cc7 0x4cf20573505388065b1062f806aa104c08069fe065c3064c304789050ef0517006cd104cdc0674f068e1064b5047070513c04c8c055520506d057740657f05def068f704fb0064ef057720698a0683006594063a50680b069ba061f80642f0519c05a11087560696808b25088d204b890528a064790885b087ed065bc0676f0640f090bb0554508e9f085de06a55067cc08cd20639005445057cd04c9708a0306c4a052c30539004c52088390675504f0a06360089a008c2004a3d08eb508f1308a6404d85052ad069f008ca0053fe04daa08a57088dc0719f057fc08f8506b2108aea08cb6088e008be508d8806b0808a1d08c3e08c01069a006a8008e6a08b0204f7408c9d069ca0673108fa708d1e064fd0506f066c8066fa08a9f08a0e068ae04ad208fc708e2808e7f08fcd0658e04cfc055af04bb908bcb05536091a70873608e0e06f1608d060506204bcf070f606d4004fc4059b20541b05c8c089d30882808f210906208dc306e1408db9090eb06abd08c66)) (I i 40 (I i 39 0x541305e54057dd06ddd0706e072a005133078c30704106f1704e75053ab0595a078070533f0750206e0606ab204be4057420547605caf0539c05bef06fbb06aaa0700305915070c305eed074af06eea073a906d1b0754706fb506a8c06fce0573b05f7d0953a07064099810956c053060597406d660954d0952406c060730306dd009daf05e4c09a85091e40763a070cd09a6c06e0c0596205b1d052870957b072f005a5c056d0053fa0957b06f280521106f7d097c509a5d0501e09d0609bfb097a3054b10586706f3309a820590b05419098210971d077f8061f809c0f071e9096a6099260950a099c009c3a074410970f0996e097c9071720733309a3e098e6059c109aa7070fb0710709f2f09b2d0732e055fe06fc006e3d0975d0962a070e904e9c09b4d09cce0979109b2706ea80525d05c4a0502c097fb0588f0a00b0918c09c90076f90998b05997052970778d075a6055cf05ee2059ea060680973e0958809cf309f940995a075cd0998b09d8107293098a8 0x5b600654305e15077be077ea07cb00595a07db007912079ac056b905ede062130818d05cf307cef07d40073de052ee05b8705a5a0634c05e2206283078830703f07e0c05eb307a140662b07eb507b6b07c0c0774507bf807c01075920782805ee10647c0a0a007da80a69f0a14505c54061f007ae90a02509da50764e07e1307a4e0a898064300a64509dd607e0807ca90a5330745305e510669405f900a3b80812105fb105d4c05c0909f5307d5a05ceb078cb0a4a80a507056660a9da0a7690a36305e6c060ae07d640a53d0607405e3a0a26d0a20f0853f065b20ac2c07abf0a38c0a73c0a1cd0a6b00a77307f090a25f0a39a0a32607e6c07e7f0a46c0a52005e650a68d07ee90777a0ad620a75f07a36060b107e03079370a54d0a31207cd10594f0a8680a8bc0a5200a86807a45058bd0633305bf90a521062b00ac0f0a0420a750083970a5ab05f3c05adc084dd081750600806833060780675d0a45009f9e0a8e30ab3c0a7e007fb40a69c0aa0207c5a0a2b4) (I i 41 0x63ba06af3064f707fe1083230864005f7f08961080320828105edb065a5069d908d88062f5089ee083b807d1d05b85062dc063ca067ff0646406ae508132076c9084ae064820829906bca0892f0839f085420805b0866d0850507cd5080e6068f8069650ae0f0871c0b13c0ad4306317067d10846a0adc10aae207d840853a082e20b62406a2a0b3840a96f08726083890b14807f9a0662d06a4c063440b0e60861a064db063820642c0aaf50839a06479082b10b1680b1fe05c940b7760b7590afcf065d1067cb084fd0b07d067ad064bb0af070ae8308fb9069e40b988085060b0e30b40c0af480b55c0b51e089440afd90b03e0af930887a0884c0af2c0b142066330b44d08541082200b9cb0b284083400669d08625082330b50d0b038083e205ff60b5350b6b90b2ca0b4e80830f05e55069290630e0b322069340b82b0ace50b4b908b3b0b452066b80637f08bfb088570645706ca0066d406baf0b2020af230b80a0b65a0b377087c20b28e0b9020863d0aebf 0x6a12072ca06deb0883b08a4909101067e8093a608b1808c3c064e206f04072850967b06a15091680902208685064d306aa1067920717f06d2a071bb08d4d0841208e9106bda08f67071bb0912608e3908da808bb808f0008ca8087d308b9607205071ac0ba2508f7e0bceb0b9df069eb06d9e08c0c0bce30bab20899708ee308b500bfd90706d0c1f50b81708f0908f300be160874d06c5306fe8069c60bf96090e506e1406b2006c480b83a08d2406da108d610bd1c0bfb4065980c4600c4d00bd6c06d0c06e110911c0b9f7070d506a5b0bc770bc1a097d6071f60c4cb091a60bdd30bd700bc120c4100c36c093650bcf00be2d0bb2f09197092550bc770bf2306bb50c238093f708dda0c4c90bf4108eef06bed090c508bb00c2790bb9f08e1806b440c3e90c3e50c1180bf3408d910654106ca106a470c432071a20c4d30b9e40c15f093ff0c1e606cff06de2098100937e06eec0717906f34071d70bcf40bdc40c66a0c0850be54095920c2700c1a408d080bc16))) (I i 46 (I i 44 (I i 43 0x7210076e407643090f50981609a3806eaf09db6096860942f06f770727f0787409f5106ef509c270967c0926706da70715807076077f607265077510993909105093760726a097cb077e3099560933409af509456097810911e08fed093d90751c077ca0c82b095060ce020c90706e1907437094d80ccd10c7c708f43099330920e0d0640758f0d21c0c65009943099b00cae70936c0759e07289070030cc3b097f3072c40721a070710c80d093ed0725709a970cd850cea206e010cfb00ceac0cc68072fb0711b0978f0cd0d07b98070900ce340c93409dad078460d195095be0c58d0ca380c8f80d0d70d0f509ce90c9890c9660c7e50960a099e20ccb80cd58071f70cd5309a65095e60d53c0ce0709a8d07062098b2094010cd080c957097fe06e560ce250cd170cd7b0c9340973606d2f0729d06fbd0cfab078a50d1f40c7a90cef20994d0ccf40721f075a909d84098d9074d1077ed074c2074cd0cca90c9a70cf330ced90cc9009b960cfec0cede097170ca7e 0x78bb07f0707dbf0994709ddb0a239078500a38f09ed409d9f0743907acc07ba00a5ec076e00a1c20a0d409ae70758c0791f0776d0807307a6f07fca0a0c7097a509e70079220a01807daa0a39d09e9209f0909e2409d0909f9b09a7f09c8e07d5c07fda0d3bd0a27d0d88e0d5f30791507c4209ecd0d7970d30f09d160a07909e880db2807e520db800d1760a08309f940d657099c207cf407ebf0773d0d6770a25907b0207b9707a110d57d0a2ad07ac309ecc0d9630d9b3077140da880dc2f0d89a07b6f07b870a1950da6907e9e078420da6a0d40b0a8700814d0ddbc0a33b0d29f0da2c0d7a80da0d0db520a4c70d7390d47c0d6ec0a2e20a1a50d7c00d8bd078210dbcb0a4310a0100e0420dbe009f4a07b510a47609c490d8240d7630a17a0788f0dc160db780da5a0d8dd0a02b0747f079c7077470dbf0080940e0490d2a80d9f60a4f20da3807a0507cfd0a7c50a5820799007dc107f52080d70db330d6900ddad0dbb40d9040a63d0d9a50df3e0a13d0d55f) (I i 45 0x81c6084b8081b80a3fa0a6f10ac5707deb0aeaa0a6c90a7d007ae707f20080e70af5107d580ad030aa580a55607c8c0806707ee2086c9081d7085520aa1f0a1db0a6e5081680a9ca086f00add70a8110a9890a8940a9e40ac4c0a5a10a5280838c085bf0e0330aef70e6640e2270805c082d00aa800e3770ded50a6a70a7980a7da0e56a085f00e9700df680abbf0ac500e1980a724083cf086c307f530e3d30aab8082010844207f250e18b0a9a007f3e0a73f0e42d0e48b07f9c0e7490e8020e69a0800c080f70aac80e6480846307e370e5f30df750b157089450ea450acc90dfa60e6740e2900e6220e64a0afaf0e22a0e1500e1d50ade50adeb0e4150e509082bd0e8800ac810a9400ec6a0ea1c0a7990821b0ab4b0a9680e6820e37b0ab8f07b5b0e8230ea7c0e75b0e7470a87307f690827e07d160e8a8084f50edeb0df250e5780b1da0e6840815a0804e0b0f00acea0820a08588083f3088210e7960e16a0ead70e9060e55e0ae690e7110eb660ac010e38f 0x855408b03089910af350aecd0b623084b40b3aa0b0c60b00e08404086f7088360b75e084df0b4120b55c0afc9080cf088250871908c8c087e908d380b2ca0aa990b3e20896f0b3a808f140b6020b50c0b1d20b1ce0b0cd0b6260af640b16708c6f08f4c0eea50b7190f4860ed74086ac08bd50b3c60efc90ed2b0b3fe0b1700b17e0f44f08df70f6930ed490b4c60b5240ede90b06708b7608ef2088950f0620b573089f308b0c088460efea0b30b089220b0230f2cb0f159085cc0f4310f58a0f3be08704089e30b79c0f497089490843e0f2b70ee1d0b98d08dce0f53d0b82f0efce0f23d0f0e30f3730f3520b8ab0f0170ef800f06f0b6cf0b55e0f12f0f30f088170f4d10b5ff0b4560f7a80f5700b05d08a430b4db0b21e0f3b80f0260b2e40868e0f3bb0f5f30f38a0f5da0b15b0866508a22086af0f4a108b770f8550ee170f52a0b9700f3cd08715085a60bac90b76f089d308cf4089ed091c70f4ac0f0fc0f7cd0f5c60f2040b87d0f1ac0f88f0b28a0f1f6)) (I i 48 (I i 47 0x8d480922d08e740baeb0b9f30bd6008ae00bf780bb240bc34089d008a2208e500bf0708ad00be000bb8c0b9be088960915b08fe00923808cf4095b00bde10b91b0bc49094200bd13094f60bcd60bd650bc2f0bcc70bd4b0be580ba8d0bcbe09110093290fdc90bcff100260fcac08d1c090900bc810fe7b0fdd00bb940b9a90bd181008f094201020b0fdc90bc7c0bccd0feef0bd0e092380933308cfc0febe0ba0e08fe008eac08e880fcfb0bc2c08bda0bc950ff3b0fddc08cc6101fc10408100db08c4c08fd00bd221006308e6c08c251007d0fe7b0c079095b0101910bfa10fe4e1002f0fdf310073100450bf150fe270febe0fddc0bebc0be700feb70ff3108edc101e70be590bfeb10164101d70bb3c08f9c0be360bb5f100d60ff2c0bbb30899110223103a010084100950bb1108e6a0927b08b281006108fa8103770fd630ffa70bf841032309150089ef0beba0bfee08ef0093ba090b8095770ffea100971033e100440fe5f0be080ff36100430bc860ffce 0x937b09b6e097a80c4890c1650c986094370c76f0c4360c371090330972f096720ca30095950c5960c8950c36a08e0f097ac094a509a32097be09dcd0c6b00c0070c8c7099f90c5ce09c420c82d0c7c20c4880c4700c5b20c9370c2360c3920995909a43107e40c97110b8b108570951409b6d0c5ec108d5107180c5820c53e0c4ce10db609c8c10ebf108000c8160c7c6109e50c3ad096cb09af8094f510b9c0c8cf0989f09792096cd1083d0c6bd099510c27b10a7410a650907e10cf210f1c10b03096dc098dd0cc5610e18097f00939810a7b108e10cefb09bad10f300cac71099410b1110b6410b3510b000c9fe109591093210bb60cac10c8ce10d1f10aca0959a10e310c8460c82410e7710dd70c36e097690c7170c65610aae109760c6ca0961410fab10eb210e0810d880c4c30935209a620949610b5109aa8112c31088510adf0ce1b10ddb0974e0916b0cf290cba1099ff09de10976309f4f10b0c1084b10ed410e9e10c100cd3f10ccd10fde0ca0510d92) (I i 49 0x9bf80a30b09e520cb960cccb0d1c4099a70d5aa0cba90cd3d0950709e4e09ec70d3f309a8e0d2ed0cd6a0c7fb096220a05309d4d0a09709e1e0a5080ce050c83d0cfb009f860cf140a1800d46c0d00b0d1830cd440d2af0d1fb0ca430cbbd0a0dc0a1501132e0d2551188b115460998409dff0cfca11484113da0cc910d0540cdd5119e50a51a11c2c1125a0d1ba0d100116f00ccef0a14509fda099e3118260d0f809f5809c4c09d231156b0ce3a09f020ca9d118761179a0970e11b1611c7e117e309ea00a08b0d28811ac60a10d09a7b11504115510d7b90a28611bb10d2a31185a117ab118ae11681119930d3b41155d1182a118650d4030d2cb118b71181409ea811d550cf8f0d1fc11bcc119f70cd4809d190cdad0cda7118671161b0cf7509b8311cc511e2c1194c11a900cc9009b7c0a05b09a111185a0a253121b5112ef119ed0d91711aa309e9209a020d6c00d42809c770a39b09f940a296117801157411bf911d69119970d3191180711f700d341119f3 0xa4180ab980a6740d5250d6590dbf50a2dd0dda10d7ef0d75b09b8b0a7640a6670df150a17d0dc7e0d86c0d1bc09eaf0a84c0a28d0abfc0a5c80a9730d81a0d1240dc8b0a5620dac70a6920dd060da8b0db020da000db240da4a0d3a80d5f70a7bf0a81d1200f0dac812591121270a1260a4e10d97c122e611fc00d7d20d9840d911125190aae6127b711e200db0c0db70122d00d3080a6590a6d60a227125e90de430a9090a6f70a3ff1214f0dadd0aa520d717128ce1253a09d5812a5512880125140a5af0a9340dd261262c0a9090a38311fa6123e40e1ef0a9df12a250dbb9124ee1254e12346125eb127fd0ddf71213612436122b40dc140dac0124c41247c0a390129df0ddfa0d91b12b7c129770d9f90a5440d9960d628127a6122ab0d8cd0a7191291a12a331243c125880d7db0a26a0a53d0a15f124fe0a97d12e3212091127120e0111269a0a55b0a32c0e2b20df350a56d0abb40a7c70ac49124641219c128cb129da1252a0de691258a12a4a0da69124a4)))) (I i 59 (I i 55 (I i 53 (I i 52 (I i 51 0xac300b1890ae150ded10e3d60e5650a80c0e9ee0dfb20df5c0a6040ab120afef0e9a70a74e0ea510df760db340a5860ae190a91f0b09a0ab770ae240e1960dbe70e2130ab4a0e4bc0ac0c0e5bb0de9f0e6600dfe40e61e0df070da430e03e0aadc0b2241309e0defd1355312ffe0a5c30aac20e1c91305812d740dd6d0e3ae0e051135850b0b81371a12d560e7860e53e133190df200ae060aa630a9381346d0e3950ae920ac490a94212ec30def40ad9c0e48e13837134e50a5361394f13643132330ab0e0ad0c0e435135b20b3ab0a99612e96131110e88f0b207138d70e17e130df130ad1316113594137a60e9cb12cf2131b1130620e2860e30e132b5133730ad611357b0e29f0e06113dd7135800e8760aaa00e2400df08134fe12cc50e05b0aa7713422135ad12efa12fe50dfde0a9000abda0a5f01300d0b0901393112ee6136a20e3a3133d20a9d30abd00e99e0e2e10ac440b26f0ac670af36131f7131fc137fb13468132920e47513369137330e32212f63 0xb15d0baa50b5720e54b0e7ee0ed580aeb90f0cf0e73f0e8930aac50b4120b4730f1c10b1080effd0eb2e0e2720ad290b6160af6a0b6f00b2120b83f0eb7c0e1be0ea940b31e0ed880b47a0edfe0ebec0eb5b0ea640eb030eaa50e3190e86e0b4ff0b88f13bdc0ec3313fc713bce0b0810b27c0ea2d13cd813aad0e82c0ebba0ea8b13e650ba5a143ea13b700ee440eddc13fed0e4470b55a0b8190b0b2140940edd00b5d50b3c60b3e0139af0ebd50b6750ea161411013fad0accc144871449e13d3f0b3fd0b67c0ef4b13de20b6d80b4cb13c4e13de20f5820b9d2147660ef4b13c4f13db413d1f142e0141a60f14313cbf13ed513cc20eefa0ee7c13cf1140910b4e71447b0f0ff0eab11482f13fea0ecec0b25e0ed4e0e91b1410b13aaa0ec470b10d144631436a13fa913d6e0e9a10b0f90b4070af9413f560b89b146f613c07141250f09c143ab0b28a0b3870f3d70f0250b2290bbfd0b7230bddd13ef313f361475c140ae140100f00e141fb143160eb6713b12) 0xba4a0c2890b9dd0ee180f48e0f7130b5ca0fb5e0f1480f3540b1fe0b7330baee0fcbf0b7080fc100f3a40edda0b1ca0bc8a0b81f0bde50ba0b0bf390f5b20e9db0f3270bb5e0f52a0bc2e0f8ae0f4520f5f50f60b0f4e60f6540ec0c0f0650ba210c241148960f6e314ce7147560b8950ba890f6fb147c6144370efa60f7740f26e14cd30c08b14ecc145cc0f6b20f939149aa0f1040bc670bf5d0b6fb14ca40f8410bc9c0ba640b911148b20f63b0b9d10f27814e3a14bff0b57a14e0c14f06149890ba020bc640f76114c930bb700b8fc148c41496c102cb0c15b1527f0f6711468e149c7148b414e9314bf20f9dc14ac814b5b148c00fa400f96214ba514c9f0bcc21505b0f9b30f45a155b214c980f48f0ba220f6a20f4e414b51149a80f8620b49a151ae14c4414e6f14bbc0f5500b7c20bcd50b8f614c200bd65153f5148af14cef0fbab14e9b0bae20b8c00facd0f9940b98a0c3f40bb780c38b14d0c147d8150871506e14de30f83514df3151b70f750148e0) (I i 54 0xbf500c9580c2ba0f7a60fed50ffe80bc20100fd0fb150fce40b95e0c0e70c28f104020bcdd10346100dd0f86c0b80d0c2420befe0c6460c28a0c8f60fcc30f4550fd9c0c2d40feab0c5761016c0fd880fe290fceb0fb880ff5e0f8070fadf0c3870c8dd1568f100c915a0e156d50c0300c3ae0ff80155b6151fb0fca51021a0fb8c1597d0c77b15b6c151df0ff461024f156710f9240c2d40ca360bfb6157f7103bf0c33f0c0b20c282157b4100650c4520fbec15bc41595d0bc6515b3315adf157550c2e00c434102f015a450c44d0c01d156bc1552a109550c79215e83101aa154b715751159d115aa7158721035615670159bb155c8102961008215872157610c22715ca61034c0fb81161b115b240fd930c278100e60fb351599815792101110bbe215c6e1593615ade159670ffc60bfa10c6dd0c25915abb0c5eb16098154cb15a7f1048d159f40c1b00be0b1057d103bf0c2de0ce820c39d0ce2815aee156d815cf515c331595b10309159731613c100bf1567d 0xc8120d27c0c8d50ff75107ab10a7d0c26c10f4c10661106f40bf090c4360c9d110f080c1e410d8e106ce101720bdcd0cbab0c71c0cd110c63d0d20a108ab1019c1044d0cbb610c2e0cf4b109c6105eb10aaa108c710991106661018d104e50cb080d0a3162a710a1716694164a50c4ad0cb80108d1163ad16019104921088d1035a164b90cdf016b761606710bc410c79162af105350ccda0ccc50c4a1164cd1089d0ca7d0c4f30c7d11640d108450c7c9109301695e167aa0bfc81695e1682d164e10c7f70c9cd108e1167c50cbca0c503164ce1620f10eea0cee516a7410926161c31644f164b1167fd165b310ddb161fc164ef1613d1079c109531658d162110c87f16ad010aa4106911702d16b38109df0c8a91086f10471167c016513109d90c0261669c167bb16530164a0109000c5770cd610c5c5167d70cc3916f4e160cf167d710ca11674d0cd370c5d910c0910b080c74e0d5210c97a0d139168821635916ab516a09165da10b4d1673916b52108e51637f)) (I i 57 (I i 56 0xce110d87e0d18110b9610e73114d10cd16113e010f1410ef30c6ba0cfd00d1fc1179c0cab8113d8114a310d740c63d0d0ed0ce230d70d0cf930d90d110e6107f5111890d1bb1151b0d8bc115651140011164111c81109d1149710cc31100a0d3db0d55516f9611634171fd16f410cc620d4db114a516e3816c03112451126310f3f172430d3bc175fe16c4411585115ef16e1510d760d3b40d80d0cd93172ea1166d0d2e60d17e0ce0d17087114530d1981102c173b5171a30c4fb17424175b7170eb0d13b0d02b118781745f0d6100cd15171a316db511ba50d4af175ef1169c16fc916f9517230172b71710d1172d16fc21720316fff114ff113d117113170740ce28176a2115db112251796e173d210fda0d1a01133210fc4173701709d114150cc44172701731d1715f17352112d90cb4e0d5c90ccc51740b0d520179a416f331743b118a4173a90d1bd0cbd8119431159b0d37e0dc630d15f0db2e1758d16fef178d517615173bf116e2172bd178b21133716f1f 0xd5350de9d0d9831161a1192a11b9a0d03711e74116e411a010ced00d6020da9f1200d0d1cd11c4b11b90116bc0cce10d8ca0d6c60db820d5ad0e1c9119f7111eb119720da6c11ba80dfd811e1911bf511ab811c7611c3a11e3311743117e30dbe00dd3c17cad11f5a17e5417d120d04b0da2211dc817c2d17ba1118d811ad3119e017df10dbdc181e617a8211bf411d8717c43119900dd660db710d27b17ffc11c530d70a0d7eb0d47117c8f11b280d841117ca17e9417e490cb9d1815e182ed17c050d6840d90a11e9717e020de320d33817e2617ce7124d70dd3f1835211f1917f2217d93180111803917e3011cfd17ff01810617e6c11edd11cd717e4b17d6a0d58d1832e11dcf11ba2182cd17fe9116c40d6f611b2011b41180d517f5511c6b0d33c1821b1824818087181fa11c4c0d11e0d9ae0d1dc183870ddd4185cc17cf017f2112176182d40d6350d4d611e1f11f3b0d9100e0ae0d9f30df5417fbf17e811842f1820c1802511df81809b1838611d8417e92) (I i 58 0xdd380e47f0e1cd11fd0121ce127020dba7128f512228122160d55e0e2620e2aa12a480db10124421257a11feb0d75f0de040dac20e3b80df650e595123eb11d87126ca0dfbc126810e51412724126ba12357125af124c3124f9120a91221f0e2290e4831866c127b118adb1887e0d8a20e1ec12426189d91889d123ab124c0120e218bee0e1d118ebe185961275f12814187f3121160e09b0e4310db5518bce129670df990e0ad0dac6189c9124770e0371240118c7e18e3f0d41418efb18e38189150de890e079129d518c620e33b0dda01897418aa512e3d0e49318e5812a9518af618a5c18b6f18c9418c52126d118c0218bb6189a31263c124fc18dd418a9d0dc4218f33129421256f18fb918ee4122470dd5b1238e122fd18b7a189d0125ad0db3218ef018d0c18b7f18cae125d60da8e0e1120d8ef18f9d0e4e1194261884718d5b12b9718e0f0dd260df6f12b9712a150de2d0e61c0e35c0e4cc18b521884418f871907818d1312cf918d86191561282418cf6 0xe36c0e9540e7c2128ca130cc12e300e13c134e612b4f12a0c0e0150e6160e8eb133350e2131316e12ac31277b0de550e3640e3170ea1a0e4930e81712e8f12a6612be20e574130270eb201314e12a5f132b612cc1131a5129da128c212bc70e5240eb021965512ccd19bdc1981c0df1b0e88212c5d19862196b9128f9131d012a7a19c090e73619d121948e1329f1334c1980812b830e6730e6cf0e29f1985d130a90e5d80e5e20e132197c7129bf0e3aa1300b19a5119dbc0dc4819e7a1997a197720e5600e4341309519cfe0ed030e45919a6f198d5132f90eb3219baa12e8319641194931999319ba519c40130ef197b3197e51970912b6f12ded19a1019a830e58d19cea12ef312c0319f6519c5912fed0e2bd12b4212afa19876194ca12d090dfae19a2e19970195ec1988512d860e1d40e5c10e03819a560e93e1a0be1952419c8613141199110e3760e896132cf12fdc0e5c90eafd0e7950e855198621969b19bbe19e3419ae71323b19bbe19eca12fbe1987b))) (I i 63 (I i 61 (I i 60 0xe8ab0f1c00ee3d12fe213571136e70e793139d2134aa133690e60b0eda30eee513bd90eabd136fe136c312ead0e67e0e9350eacd0f0740ed520f0e61370d12e2a1392e0edf11390e0f26113a3013784137f81378f1373b136b31310d134760ee320f27a1a1ad139db1a7501a2da0e9280ee7e137e01a35e19fd513392139761371a1a6e30f0541a7e01a0c41397113b201a3fc1303e0ec760f4a20eba81a52a13c300ec2a0eb3c0eb4d1a18d13aa20ea98136af1a7001a8f40e6171aaee1a79a1a2de0ed490ee4213a771a8360f0480ee841a4091a52f13fa10f2661ab16138631a3521a57e1a4491a8a71a79b139051a5381a1861a3151385b137021a4201a52c0eb9a1ab2813b7f134031ad971a9441357a0eeca1390f133e51a58d1a3d21393f0e8051a84b1a7881a4301a74a136e60eac10eb040ea111a7170f2a01ade41a2641a82213cfa1a6e80ec090f07e13bfc13cf30ec430f0c50f0e30f3271a6fa1a1381a8d71ab891a8c013bb01a7271aafe137c61a23c 0xf2150f6320f31a13a0c1403c141520f146145b513c1c13d3e0eb8b0f14e0f4eb1486b0f0631462213ff713a780eb1d0f01f0f33c0f7590f4fb0f7bd1407313483140400f4a5142100fa04146a513ff3140f41405d1433014179139ed13d2d0f5390f9231aedd145aa1b2341aee20f22c0f78d142ef1ae4a1ab3313c381436d1418f1b4410f5c21b5181ac531438a1431b1b05e13d870f4730fa950f24f1b2821441c0f2910f39c0f15e1ad2c141d20ee4213fa51b27a1b3b40ee4b1b8581b5d31afd90f4070f3f81434b1b3970f57f0f3261b0bd1b06114c380f84f1b749141f41b0501b23d1b07c1b6781b357145031b1721adaa1afdd1451f142ae1af841b1d80f3981b7551421c13ef21ba541b2de13edd0f5441411813f481b48f1af26141700ec711b5491b3ca1b1af1b52c13fbc0f1010f4b10f24c1b3760f6e31b7e81af9b1b48e147071b41e0f5280f65a1461c1444a0f24f0f6cb0f5f00f92d1b3861af4a1b97a1b62d1b3e3144951b4031ba56143491aee0) (I i 62 0xf6a90fd8a0fc8d143551476214b290f7b014c9314564146db0f25a0f96a0fdf6150600f7f614d2514d26144250f0f90f5de0f98b100320fc810ffaa14a7213f3d148dc0fb4e14c791025e14e1614b2c149ef1488514a211499f14447145f60fdf6100a21bd1614dd01bf6e1bd660f9460fe34149871bd061ba9f1474014d651491e1bf640fe661c3e71bbc514a4814e671be311442a0fb681024b0f8941c09514ee10fbaa0fb170facf1ba79149370f6951485f1bd241c0580f7bd1c51e1c2781bd670fb470fb7e14f251bd4b0fe930f7921be861be851544a0ffc11c38714d231bdd31bbac1bdd81c4741c0fd14e1f1bfb71bd701bcb114e5d14c411bcbd1bf6e0faac1c47b14f221481f1c6151bf70148490fb3e14a441489d1c3151bbbb14aa20f5a51c3ff1c1c91c1971c0f0149bd0f85b0fc680f9261c4770ff0b1c4621bd411c0741501d1c2780fb650fbcf151f314eac0fbe90fd7d0fe8d100521bf7d1bdea1c6f01c1791c0e9150291c2ca1c41c14a7b1bdb1 0xfe0e1033a1027d14b0c15464154e30fd2715a4315338151050f97e0fd0a10539159e10fd1c159161525b14ef80f8b30ff8e10132107860ff9f107ed1563114cde1509d105541560310a86156521533515551154b8153d4150d614d921508110393105211c8ac154d71cdb61c99c0fe191056c152a61cba51c7a314ec1156e014fb91ce42106b21d0a91c9631550d1572a1c8db150131038a105c10fda91cb9f155a61017d0fee6100f71ca02153460fb20154a41cbe31ce4e0ff271cf9e1cce81cb7b100dc100a51547d1cdb5104870fe271cd201cb0215b3a10a401ce34155491c6731ca4a1c8fe1cfe11cde21554e1ceb91c92c1c85e1550e154541cbb41cc9e101e11d107156a91525f1d39d1cd4b1544f1001c152cb151bb1cd5b1cbea155430f7e21cd9f1ccc11cd5b1cbcb1543d0feaa104050fce81cfa7105691d27e1c8871cf67157431cedd10315101c8156a6156bd10141103f01053e104181ceae1c9361d0651d2111ce45157431ce561d008153cd1cd07)) (I i 65 (I i 64 0x1067c1094f109c51565e15d1615f09108cf15ed015c6d15c14101c91092510b4c161ed1067f160491607f15a8f0ffce104891064310ecf1099310c4115de21561915b5e1091e15dc9110451626115d0a15c6015d1815a7015fe315b06159d010a4810a4f1d53b1632e1d9501d68a107fc10df415df01d6701d34615d1e160e615c2b1d9eb10c5e1daef1d3bc15d6d15f6d1d524158cf108a010d2a108071d68216415109db109c6107371d6a6160c71076e15a721d6cf1d91d105f81daac1d8ba1d7d710992109271611b1da3d109e0102c31d9391d5221658410f911dab0160ff1d4911d89c1d96f1d98f1d7d8160dd1d9691d5ac1d7951621715dee1d7821d9481076a1dd1f1612c15a9b1de4d1d90f15ae81097015fa715c6b1d8db1d90415f99106e81dab21d8ff1dab01db3d15e6a1030910a9b105cb1dccf10e711de501d4e71d9a5162fb1d9d1107c2107fd16407162741089d10be510c9b10cfe1dbbd1d5361dd131dd051da60162bf1d9751dfa115fc01d8db 0x10eea1106b10f0f15f45165201689010c35169f51649a165fd10b0f11004111cc16ad310df8169a0167f9162ee109f410ca510e281131b10e77111ba16634160031635710f26166fc1157f16ad216668166311668a165ed169b7164fc161c01118a10f4b1e23016d9a1e72e1e2fe10edd112da167ac1e48f1dff3165a1166b01641a1e446114421e8221e14716746169371e0381646a110591117210dd91e2dc1698410f9310f5210f2a1e3181677110ebf163581e4301e61510d1f1e6981e59c1e5a9110071111b167271e56c110c610ba51e5681e15816d04115781e7c916a041e3471e7541e5031e5a51e4ee169a71e5511e3431e33d16a2f1687d1e4521e432111ae1ea79168a4163fe1ea411e892163a610fb6166e5167a51e83a1e5b51687110d701e6bd1e9071e7d61e883165ff10be3110c210b3c1ead6113381ed8a1e19c1e6b716dc71e80810e3c10ee216a8816a5d10e2e110a11129a110cd1e94d1e1261e9b31ebe11e78a169a91e6ff1ec1f168711e773) (I i 66 0x11482117081168716b4816d25172f51149e1714c1709416f9c11364118ec1188a1739b116a1170931737316df2111f91146b11419119711150b1182f16f9e16b9d1728511714172a91192d172691746f16e2c1712216de51739f16f351703b119e6117cf1ef1c1757b1f3091ee9511613118e9170e21f1211ef271738f1702e16e4e1f16a119bb1f3271ee79171f0170f81ec8016e5211646118bd117ad1f04b173551182711667118041f2431737f119f516e251f3081f433113e01f2b11f3871f30b116c811985173b91f2701159d113531f2481efa9174f51196b1f2b8174e91f3791f4241f1b31f2de1f2dc172941f3681f1381f0a6173b1170d21f23e1f221115671f65d1740d171461f4411f3e816efa117931715f170a91f4031f23a17134119871f2b41f4041f2ea1f50f17052113b111620115d91f5e6118d41f7591ef031f5841748e1f430115dc117521747c174dc1174c1168411799119121f5ba1f1a31f6bb1f7e81f31c175261f25d1f7b3170351f421 0x11cc411cc411cc417994179941799411cc417994179941799411cc411cc411cc41799411cc417994179941799411cc411cc411cc411cc411cc411cc417994179941799411cc41799411cc4179941799417994179941799417994179941799411cc411cc4200da17994200da200da11cc411cc417994200da200da179941799417994200da11cc4200da200da1799417994200da1799411cc411cc411cc4200da1799411cc411cc411cc4200da1799411cc417994200da200da11cc4200da200da200da11cc411cc417994200da11cc411cc4200da200da1799411cc4200da17994200da200da200da200da200da17994200da200da200da1799417994200da200da11cc4200da1799417994200da200da1799411cc41799417994200da200da1799411cc4200da200da200da200da1799411cc411cc411cc4200da11cc4200da200da200da17994200da11cc411cc4179941799411cc411cc411cc411cc4200da200da200da200da200da17994200da200da17994200da))))))
noncomputable def tier_T2a:KnotTier:=⟨3,67,150,xs_T2a,knot_T2a,ceilKnot_T2a,cum_T2a,cap3WithInv inv1000 inv125⟩
def xs_T3b:List ℕ:=[792,568,956,936,778,958,784,376,856,488,496,592,598,952,994,588,868,736,876,948,928,698,756,584,848,752,656,536,864,944,878,986,648,396,392,368,552,758,728,676,748,456,296,556,872,974,192,176,388,664,578,668,336,794,288,744,528,384,912,352]
noncomputable def knot_T3b(i:ℕ):ℕ:=I i 43 (I i 21 (I i 10 (I i 5 (I i 2 (I i 1 (I i 0 0 1) 2) (I i 4 (I i 3 3 4) 5)) (I i 8 (I i 7 (I i 6 6 7) 8) (I i 9 9 10))) (I i 16 (I i 13 (I i 12 (I i 11 11 12) 13) (I i 15 (I i 14 14 15) 16)) (I i 19 (I i 18 (I i 17 17 18) 19) (I i 20 20 21)))) (I i 32 (I i 27 (I i 24 (I i 23 (I i 22 22 23) 24) (I i 26 (I i 25 25 26) 27)) (I i 30 (I i 29 (I i 28 28 30) 32) (I i 31 34 36))) (I i 38 (I i 35 (I i 34 (I i 33 38 40) 45) (I i 37 (I i 36 50 55) 60)) (I i 41 (I i 40 (I i 39 70 80) 90) (I i 42 100 120))))) (I i 65 (I i 54 (I i 49 (I i 46 (I i 45 (I i 44 140 160) 180) (I i 48 (I i 47 200 220) 240)) (I i 52 (I i 51 (I i 50 260 280) 300) (I i 53 320 340))) (I i 60 (I i 57 (I i 56 (I i 55 360 380) 400) (I i 59 (I i 58 420 440) 460)) (I i 63 (I i 62 (I i 61 480 500) 520) (I i 64 540 560)))) (I i 76 (I i 71 (I i 68 (I i 67 (I i 66 580 600) 620) (I i 70 (I i 69 640 660) 680)) (I i 74 (I i 73 (I i 72 700 720) 740) (I i 75 760 780))) (I i 82 (I i 79 (I i 78 (I i 77 800 820) 840) (I i 81 (I i 80 860 880) 900)) (I i 85 (I i 84 (I i 83 920 940) 960) (I i 86 980 1000)))))
noncomputable def ceilKnot_T3b(r:ℕ):ℕ:=I r 120 (I r 21 (I r 10 (I r 5 (I r 2 (I r 1 (I r 0 0 1) 2) (I r 4 (I r 3 3 4) 5)) (I r 8 (I r 7 (I r 6 6 7) 8) (I r 9 9 10))) (I r 16 (I r 13 (I r 12 (I r 11 11 12) 13) (I r 15 (I r 14 14 15) 16)) (I r 19 (I r 18 (I r 17 17 18) 19) (I r 20 20 21)))) (I r 36 (I r 27 (I r 24 (I r 23 (I r 22 22 23) 24) (I r 26 (I r 25 25 26) 27)) (I r 32 (I r 30 (I r 28 28 29) 30) (I r 34 31 32))) (I r 60 (I r 45 (I r 40 (I r 38 33 34) 35) (I r 55 (I r 50 36 37) 38)) (I r 90 (I r 80 (I r 70 39 40) 41) (I r 100 42 43))))) (I r 560 (I r 340 (I r 240 (I r 180 (I r 160 (I r 140 44 45) 46) (I r 220 (I r 200 47 48) 49)) (I r 300 (I r 280 (I r 260 50 51) 52) (I r 320 53 54))) (I r 460 (I r 400 (I r 380 (I r 360 55 56) 57) (I r 440 (I r 420 58 59) 60)) (I r 520 (I r 500 (I r 480 61 62) 63) (I r 540 64 65)))) (I r 780 (I r 680 (I r 620 (I r 600 (I r 580 66 67) 68) (I r 660 (I r 640 69 70) 71)) (I r 740 (I r 720 (I r 700 72 73) 74) (I r 760 75 76))) (I r 900 (I r 840 (I r 820 (I r 800 77 78) 79) (I r 880 (I r 860 80 81) 82)) (I r 960 (I r 940 (I r 920 83 84) 85) (I r 980 86 87)))))
noncomputable def cum_T3b(i:ℕ):ℕ:=I i 43 (I i 21 (I i 10 (I i 5 (I i 2 (I i 1 0x0 0x1e0000000000120000000000600000000000500000000000700000000000800000000000fc0000000000360000000001200000000001180000000000900000000000c000000000002a0000000000120000000000fc00000000007000000000009600000000006c0000000000780000000000e00000000000fc0000000000700000000001180000000000320000000000900000000000360000000000a20000000000c00000000001b00000000001c00000000000900000000000c000000000005a0000000000b40000000000460000000001000000000000a00000000000d20000000001b000000000009000000000012000000000015000000000007e00000000018000000000014000000000014400000000005a00000000016800000000005a0000000000d80000000001000000000000f000000000007e0000000000e00000000001680000000001880000000000a200000000010e0000000000f000000000007e) (I i 4 (I i 3 0x11a0000000001200000000000cc0000000000f80000000000e00000000000e00000000002f40000000001560000000001800000000003100000000000c000000000019800000000016a0000000001200000000002f400000000011200000000021e00000000012c0000000000e80000000001c00000000001bc00000000013000000000031000000000015800000000015000000000017a0000000002520000000001000000000002a30000000002b300000000010e0000000000f60000000001aa00000000013400000000019600000000014800000000011e0000000002920000000002d000000000016800000000021c0000000002280000000001fe0000000001ec00000000023c00000000037b0000000001d400000000039f0000000001d40000000001b80000000001700000000001800000000001fe00000000017000000000039f0000000003c80000000002520000000003060000000001d000000000022e 0x1fa0000000001200000000000dc0000000001220000000001200000000000e000000000045c00000000015800000000021600000000034c0000000002c00000000003120000000001a00000000001200000000003e400000000014200000000026e0000000001440000000000f20000000001f600000000024c0000000002020000000004000000000001780000000001c80000000001da00000000025800000000010c0000000002eb0000000002fb0000000001ce0000000001760000000001b400000000016600000000023600000000016c00000000016e0000000002a60000000003840000000002e200000000022e00000000024c0000000002100000000002fa0000000002720000000006030000000002f40000000004bf0000000002940000000001e80000000002480000000001da00000000027c00000000020000000000054f0000000004340000000002580000000003420000000002c000000000025e) 0x33a0000000003180000000001ea0000000001a200000000024000000000012600000000045c0000000001f800000000031200000000034c00000000039800000000044d00000000029c0000000003180000000003e40000000002f20000000004ae0000000001d00000000001b20000000003460000000003900000000002620000000004000000000003780000000002220000000003420000000003ed0000000001540000000002eb0000000002fb00000000037e0000000002ba0000000002b40000000001f60000000003b60000000001d800000000031e0000000004560000000003840000000003720000000004260000000004320000000002d000000000047400000000046a0000000006030000000005340000000004bf0000000004d40000000002c80000000002b80000000002b200000000033000000000034400000000054f0000000004340000000003780000000005ca00000000035000000000040e)) (I i 8 (I i 7 (I i 6 0x33a0000000003180000000001ea0000000001a200000000024000000000012600000000045c0000000001f800000000031200000000034c00000000039800000000044d00000000029c0000000003180000000003e40000000002f20000000004ae0000000001d00000000001b20000000003460000000003900000000002620000000004000000000003780000000002220000000003420000000003ed0000000001540000000002eb0000000002fb00000000037e0000000002ba0000000002b40000000001f60000000003b60000000001d800000000031e0000000004560000000003840000000003720000000004260000000004320000000002d000000000047400000000046a0000000006030000000005340000000004bf0000000004d40000000002c80000000002b80000000002b200000000033000000000034400000000054f0000000004340000000003780000000005ca00000000035000000000040e 0x3ca0000000003540000000002620000000002e20000000002700000000001c600000000069300000000028e00000000049a0000000003ca00000000042800000000068d0000000003e000000000033600000000047400000000030200000000051a0000000001fa0000000002840000000004ae0000000004680000000004220000000004bd0000000003d200000000029200000000036c0000000004a10000000001540000000003030000000003130000000003be00000000031a00000000038600000000031c0000000004340000000001d80000000003c600000000049e00000000042c0000000005b20000000005160000000004c20000000003de00000000066c0000000005d20000000008dc0000000005d600000000051000000000050a0000000002fe00000000039800000000042c0000000004e000000000041c0000000006420000000004d600000000042c00000000062a0000000003e0000000000432) 0x40000000000036c0000000002740000000002e20000000002a60000000001e60000000006bb00000000028e0000000004c200000000044200000000048200000000070d0000000004100000000003ae00000000049400000000044600000000051a00000000022a0000000002840000000005860000000005880000000004220000000005290000000004740000000002c200000000036c0000000005010000000001e400000000058b00000000037700000000046000000000034c00000000044600000000031c00000000048e0000000002080000000003d000000000049e00000000044c0000000005b200000000058e00000000052200000000041e0000000006740000000005d20000000008e40000000005e80000000005240000000005be00000000038e00000000047800000000042c00000000063000000000041e0000000007860000000004fe00000000052c00000000062a0000000003f000000000046e) (I i 9 0x5440000000005f400000000046c0000000003960000000004560000000003360000000006bb00000000038a0000000004c20000000004420000000005ea00000000070d0000000006080000000006360000000004940000000005ae00000000051a0000000003b200000000033300000000058600000000058800000000056600000000052900000000058200000000043c0000000005a30000000005010000000002f200000000058b0000000003770000000005e000000000048c0000000005180000000004570000000006740000000002f800000000058000000000049e00000000044c0000000006d200000000058e0000000005220000000005980000000006740000000005d20000000008e40000000007980000000005240000000007a40000000004de0000000005980000000005440000000007e90000000005860000000007860000000004fe00000000067c00000000062a000000000534000000000603 0x5d40000000007440000000004ea0000000003cc00000000046e0000000003360000000007db00000000038a0000000005120000000004820000000006560000000007430000000006680000000007b60000000006140000000005ae00000000055a0000000003c20000000003930000000006040000000006600000000005780000000005890000000005f20000000004460000000006a30000000005010000000002f20000000005ef00000000039f0000000005ec00000000048c0000000005180000000004770000000006c40000000003680000000005aa00000000049e0000000004600000000007740000000005f00000000005ca0000000005980000000006b00000000005fc0000000009bc0000000007c800000000053c00000000082400000000056e0000000005c80000000006640000000008190000000007000000000007ce00000000052e00000000067c00000000072a00000000058e000000000603))) (I i 16 (I i 13 (I i 12 (I i 11 0x5d40000000007440000000004ea0000000003cc00000000046e0000000003360000000007db00000000038a0000000005120000000004820000000006560000000007430000000006680000000007b60000000006140000000005ae00000000055a0000000003c20000000003930000000006040000000006600000000005780000000005890000000005f20000000004460000000006a30000000005010000000002f20000000005ef00000000039f0000000005ec00000000048c0000000005180000000004770000000006c40000000003680000000005aa00000000049e0000000004600000000007740000000005f00000000005ca0000000005980000000006b00000000005fc0000000009bc0000000007c800000000053c00000000082400000000056e0000000005c80000000006640000000008190000000007000000000007ce00000000052e00000000067c00000000072a00000000058e000000000603 0x5d40000000007e600000000057a0000000003cc00000000046e00000000033600000000080300000000045c0000000006d20000000005ea0000000006760000000007430000000006680000000007ee00000000065c0000000005cc00000000066800000000046400000000046b00000000060400000000067e0000000005b80000000007810000000005fe0000000005460000000006f70000000005010000000004a20000000006430000000005df0000000005ec0000000004bc00000000063e0000000005bb0000000006dc0000000003980000000005ba0000000006180000000004880000000007f40000000006500000000005f40000000007120000000008f00000000005fc000000000a0c0000000007ec00000000055c0000000008940000000005800000000005c80000000008140000000008250000000007300000000008060000000007260000000006a600000000091000000000070e000000000603) 0x7180000000008b80000000005ea0000000004c80000000004aa0000000003fa0000000008030000000005e40000000009120000000005ea0000000006f40000000009290000000007d00000000008ea00000000065c00000000068000000000070a0000000005a400000000062b00000000083b00000000073b0000000006d80000000007810000000007780000000006060000000008170000000005a90000000005060000000006430000000005df0000000006340000000005020000000007fe0000000007bb00000000088c00000000041000000000063a00000000067200000000048800000000093800000000078b00000000065d00000000090a000000000b78000000000833000000000a0c0000000009d200000000055c0000000009d80000000006e80000000006a8000000000a540000000009d50000000007c00000000008060000000007260000000007be00000000097c0000000007e60000000006b7) (I i 15 (I i 14 0x7180000000008c80000000006da00000000057c00000000052a00000000042400000000081b00000000065400000000095a0000000005ea000000000704000000000a790000000008020000000009ca0000000008e400000000069000000000071a00000000062200000000062d00000000094900000000073b0000000006d80000000007ed00000000077800000000063c0000000008370000000005f10000000006b60000000006670000000005df0000000007b400000000055200000000081a0000000007c500000000088c00000000047c0000000007ea0000000006760000000005300000000009b000000000097100000000068500000000095e000000000c08000000000887000000000a840000000009d200000000055c000000000a780000000006fa00000000077a000000000a66000000000a2f0000000008500000000009020000000007260000000007be0000000009880000000008640000000007d7 0x8380000000008c80000000007e80000000005c200000000066e00000000047e00000000084c00000000067c0000000009ae00000000065a00000000087e000000000ab10000000008a2000000000a3a0000000008fc0000000007900000000007a60000000006b200000000062d0000000009d900000000079b00000000070a00000000096700000000092800000000064c0000000008870000000006110000000006e600000000094000000000073600000000099a00000000067800000000085a0000000007c50000000009dc0000000004a00000000008bc0000000006da000000000530000000000a000000000009e10000000006cd00000000098e000000000c440000000008af000000000aa7000000000ac2000000000651000000000af80000000007d200000000080a000000000a66000000000b2f0000000008e6000000000b3900000000077a000000000806000000000a28000000000870000000000837) 0x8380000000008c80000000007e80000000005c200000000066e00000000047e00000000084c00000000067c0000000009ae00000000065a00000000087e000000000ab10000000008a2000000000a3a0000000008fc0000000007900000000007a60000000006b200000000062d0000000009d900000000079b00000000070a00000000096700000000092800000000064c0000000008870000000006110000000006e600000000094000000000073600000000099a00000000067800000000085a0000000007c50000000009dc0000000004a00000000008bc0000000006da000000000530000000000a000000000009e10000000006cd00000000098e000000000c440000000008af000000000aa7000000000ac2000000000651000000000af80000000007d200000000080a000000000a66000000000b2f0000000008e6000000000b3900000000077a000000000806000000000a28000000000870000000000837)) (I i 19 (I i 18 (I i 17 0xa30000000000977000000000a700000000006b20000000007d60000000005ce00000000084c00000000082c0000000009ae00000000065a000000000ab5000000000ab1000000000a22000000000bfa0000000008fc0000000008e00000000007a60000000007c00000000007710000000009d900000000079b00000000084a000000000967000000000a6300000000088c00000000099f0000000006110000000008de000000000940000000000736000000000a7b0000000007f200000000096800000000089d000000000b950000000005f0000000000a510000000006da000000000530000000000ac80000000009e10000000006cd000000000b08000000000c440000000008af000000000aa7000000000cf9000000000651000000000c800000000008860000000009ba000000000b86000000000c1f000000000b1d000000000b3900000000077a0000000009ec000000000a280000000009d8000000000a2f 0xa6c000000000a19000000000aa20000000007120000000007fa00000000065e00000000086c00000000082c0000000009ae00000000065a000000000aeb000000000b89000000000a32000000000d2000000000091c0000000009100000000008060000000008c00000000009210000000009d90000000007fb00000000096a0000000009f3000000000b5300000000088c000000000a1d0000000007d100000000094e0000000009400000000007a2000000000a8700000000089400000000096800000000098d000000000c0d000000000620000000000a5b00000000085a00000000059c000000000b68000000000a410000000006ed000000000b08000000000c44000000000927000000000b27000000000cf9000000000651000000000dfa0000000008860000000009ea000000000bb6000000000c8f000000000b63000000000b550000000007c20000000009ec000000000ae80000000009d8000000000b01) 0xb44000000000b19000000000c220000000008560000000007fa00000000067c0000000008bd00000000087c000000000a1a00000000066c000000000bab000000000ccd000000000a5c000000000da000000000098800000000091000000000083600000000090600000000098d000000000b8900000000088b000000000a78000000000a0e000000000c1300000000095e000000000a8d0000000007e50000000009a8000000000a970000000007d3000000000a870000000009340000000009ae0000000009e7000000000cb50000000006c2000000000b9b0000000008820000000005c6000000000d4e000000000bc100000000076d000000000b44000000000ca4000000000a47000000000b6f000000000d89000000000659000000000e5a000000000904000000000a20000000000c58000000000cb3000000000da3000000000b6d0000000007d2000000000a1e000000000b30000000000b52000000000b51) 0xb44000000000b19000000000c580000000008640000000009200000000006c20000000009110000000008cc000000000a7c0000000006b4000000000c23000000000d09000000000a5c000000000dd0000000000a60000000000b1000000000087e00000000096600000000098d000000000b8900000000088b000000000a82000000000a8e000000000c1300000000095e000000000c3d0000000008250000000009ba000000000bb70000000007f7000000000b590000000009700000000009de000000000a27000000000cb5000000000764000000000bad0000000008ba0000000005ce000000000d54000000000c5100000000076d000000000b54000000000cea000000000a6f000000000bab000000000d89000000000669000000000faa000000000924000000000a52000000000c88000000000cb3000000000e45000000000bcd000000000802000000000aae000000000b58000000000bc2000000000c41))) (I i 32 (I i 27 (I i 24 (I i 23 (I i 22 0xb46000000000b51000000000c580000000008940000000009800000000007320000000009250000000008cc000000000a7c0000000006c4000000000d43000000000d89000000000a5c000000000dda000000000a60000000000b1c00000000090e000000000a8c000000000a0b000000000dc9000000000921000000000b12000000000c86000000000c1900000000095e000000000c5b000000000975000000000bba000000000c8f00000000081f000000000be90000000009900000000009ea000000000ac9000000000cbf000000000764000000000bad0000000008ba0000000006a6000000000e44000000000c9100000000083f000000000b6c000000000cea000000000a6f000000000bc7000000000d97000000000729000000000fdc000000000a9e000000000ae2000000000c9a000000000cef000000000e45000000000e55000000000822000000000ad2000000000b7c000000000bc2000000000c87 0xb64000000000d37000000000cd60000000008bc0000000009d0000000000732000000000979000000000a8c000000000b9c0000000008fb000000000d51000000000e01000000000a5c000000000e58000000000a98000000000c18000000000b06000000000c3c000000000aeb000000000e05000000000a39000000000b42000000000f0e000000000c3d0000000009ce000000000ceb00000000099d000000000cda000000000d1f000000000963000000000c430000000009a0000000000bea000000000bc9000000000ce9000000000804000000000bf3000000000afa0000000007e1000000000e7c000000000cd900000000097f000000000dac000000000e2e000000000afb000000000c29000000000dc700000000072900000000107e000000000b8e000000000ae2000000000dba000000000cef000000000e99000000000fbd000000000aaa000000000c12000000000e04000000000c42000000000ce1) 0xb94000000000d67000000000cd600000000095e000000000a40000000000732000000000979000000000a98000000000ba200000000095b000000000ea1000000000ed3000000000a62000000000e58000000000b40000000000cd8000000000b30000000000c82000000000b3f000000000e05000000000a49000000000b78000000000fe6000000000c3d0000000009ce000000000ceb0000000009c5000000000d58000000000d8f0000000009f3000000000c530000000009d0000000000c0e000000000bc9000000000d0900000000092a000000000bf3000000000b5c000000000835000000000efa000000000d81000000000983000000000dac000000000e4c000000000b19000000000d09000000000e0700000000072900000000107e000000000b98000000000b5a000000000df2000000000cfd000000000e99000000001005000000000bca000000000c2a000000000e12000000000c5a000000000ce1) (I i 26 0xcfc000000000f27000000000dd2000000000b56000000000af40000000008f2000000000979000000000cd8000000000ba200000000095b000000001051000000000ed3000000000c99000000000f70000000000b40000000000df0000000000b30000000000dfc000000000cb9000000000e05000000000a49000000000cf2000000000fe6000000000e7d000000000a7d000000000db30000000009c5000000000eaf000000000d8f0000000009f3000000000d61000000000b20000000000dbe000000000cd7000000000eb9000000000a1f000000000ca7000000000b5c000000000835000000001131000000000d81000000000983000000001034000000000e4c000000000b19000000000d0900000000108f0000000007290000000011be000000000dcf000000000caa000000000fa2000000000e92000000000fb9000000001005000000000bca000000000e22000000000e12000000000d72000000000dd1 0xd2e000000000f33000000000eb2000000000bd6000000000b54000000000a32000000000a87000000000d7a000000000bda0000000009c40000000010c9000000000fab000000000dbf000000001000000000000e19000000000e36000000000b30000000000fac000000000d4f000000000ffd000000000a85000000000d42000000001076000000000ec3000000000b9d000000000e0d000000000a6d000000000fcf000000000dc50000000009f3000000000de1000000000bc8000000000e2a000000000da9000000000f13000000000adf000000000dc7000000000b5c0000000008dd0000000011a10000000010090000000009d70000000010c4000000000e94000000000ba9000000000e830000000010cb00000000074700000000123c000000000edd000000000e6a0000000010b000000000100c0000000010790000000010c5000000000c51000000000e7c000000000e12000000000ef2000000000e73)) (I i 30 (I i 29 (I i 28 0xea8000000000f6f000000000f30000000000c36000000000b8c000000000a62000000000a9f000000000e6a000000000c1a0000000009dc0000000010e100000000100b000000000ebf0000000011b0000000000e85000000000eb4000000000b70000000000fac000000000d5f000000001015000000000cc5000000000d4200000000112a000000000f95000000000bfd000000000ee5000000000acd000000000fcf000000000ded000000000a07000000000de1000000000bc8000000000e5a000000000e19000000000f3d000000000b0f000000000dfd000000000b5c0000000008f9000000001231000000001051000000000b17000000001214000000000f94000000000bc9000000000e8b0000000011f100000000082700000000123c000000000f9d000000000efa0000000010e000000000100c00000000111b000000001129000000000c59000000000f0c000000000e72000000001012000000000fb7 0xfc800000000109f000000001200000000000d9e000000000d2a000000000c4c000000000bef000000000ede000000000c5a000000000a5c0000000013510000000010a5000000000f4d0000000012b0000000000e85000000000f8c000000000d4000000000101c000000000df1000000001072000000000e21000000000e7400000000112a0000000010b5000000000ce7000000000f8d000000000bb70000000010b5000000000ded000000000a5700000000107b000000000dec000000000fc2000000000ea300000000123d000000000bcd000000001029000000000ccb00000000090500000000132d0000000010a1000000000c2900000000133000000000105c000000000c40000000000f7b00000000145100000000083f0000000013cc00000000103d0000000010920000000011300000000011080000000012a3000000001129000000000cb90000000010180000000010700000000010ba0000000010ef) 0x10220000000010bd000000001260000000000f9e000000000d2a000000000d4c000000000c7b000000000f92000000000cda000000000abc0000000013810000000011c5000000000fb90000000012bc000000000ec1000000000f96000000000d9400000000104c000000000e1b000000001072000000000f9b000000000e7400000000113a000000001133000000000d37000000000fa5000000000bed0000000010b5000000000ded000000000aff00000000108b000000000e3c0000000010b2000000000f210000000012df000000000bcd0000000010b9000000000d73000000000a6d0000000013ad0000000010a1000000000e0f00000000133000000000105c000000000c6000000000103f00000000146300000000097f0000000013f000000000103d0000000010920000000012020000000011e0000000001363000000001149000000000d4900000000105400000000116c00000000112a00000000111f) (I i 31 0x11d20000000012910000000014e00000000010d9000000000f6a000000000f05000000000c9b000000001154000000000de8000000000bdc0000000014a700000000120d0000000010fd0000000013ce00000000108100000000125c000000000db200000000124a000000000f8b0000000010cc000000000fa900000000100600000000115e000000001353000000000ff50000000010a5000000000bed0000000013f1000000000dfd000000000c430000000013b5000000000f930000000013040000000010950000000013df000000000d350000000012b1000000000da9000000000a6d000000001596000000001173000000000e55000000001612000000001242000000000cf000000000107f0000000015d300000000097f00000000152e00000000116300000000120c0000000012ee0000000013000000000014fb00000000119d000000000d9100000000131200000000117e0000000015110000000011b5 0x1232000000001441000000001606000000001145000000000f9a000000000f35000000000cb3000000001154000000000de8000000000bff0000000015eb00000000129d0000000011750000000015ce00000000108a00000000125c000000000dfa0000000012ba0000000010ab0000000010e0000000000fc90000000010a80000000012e60000000013e300000000104f000000001225000000000d0d000000001461000000000e57000000000dbd0000000013d900000000117900000000130400000000117500000000144f000000000d89000000001383000000000e15000000000be7000000001614000000001193000000000e6d000000001612000000001242000000000d600000000010a3000000001623000000000a0b00000000176e0000000011b300000000123000000000138e0000000013c000000000164b0000000012b5000000000dc90000000013120000000011d2000000001557000000001375))) (I i 38 (I i 35 (I i 34 (I i 33 0x139a00000000152b0000000016de00000000131d00000000104c00000000105d000000000cef0000000012e0000000000f62000000000c6b00000000167700000000139d0000000012d500000000165200000000108a00000000130600000000105d00000000140a0000000013390000000011d30000000010fa0000000012d000000000132200000000144300000000120f0000000012ad000000000d370000000015b1000000000eff000000000e050000000014470000000012910000000014a400000000136f000000001613000000000f3900000000148b000000000f86000000000bfb00000000192c000000001235000000000f030000000016f4000000001326000000000df80000000010af0000000016df000000000aab0000000017b40000000013630000000013d80000000017740000000015740000000017bf0000000012c1000000000f0d0000000014a80000000012510000000018270000000013fb 0x142a0000000015530000000018ee00000000143f00000000124c0000000011e3000000000d7f0000000013720000000010f2000000000c8300000000176500000000142100000000134f00000000178200000000121f0000000013960000000010c90000000014a60000000013430000000012690000000011ba0000000013c000000000134a00000000147300000000126b00000000143d000000000d7f0000000016e30000000010f7000000000e350000000017b700000000131b0000000015180000000013810000000017c300000000113700000000162f000000000fe6000000000c6e0000000019ea00000000131f000000000f8300000000174a000000001482000000000e4c0000000011ed00000000182f000000000b170000000019040000000013bd0000000015100000000017840000000016e40000000019e7000000001305000000000f220000000015260000000012a50000000018db00000000150b) 0x164000000000189d000000001b7a0000000016e30000000013d20000000013d1000000000ecc0000000015b0000000001528000000000d030000000019370000000016900000000014cd0000000019f20000000012db00000000150c0000000013f30000000017fe00000000162d00000000157b0000000015640000000015280000000016020000000016d30000000014810000000016bb000000000fbe0000000018e3000000001157000000001080000000001a010000000014e900000000173e00000000167b000000001a45000000001287000000001975000000001266000000000f6c000000001c6e0000000015b5000000001323000000001a700000000018cd00000000117a000000001415000000001a6f000000000cd8000000001c6c0000000017890000000017ac0000000019b200000000184a000000001b6700000000163e00000000105200000000167c0000000015c0000000001a190000000017e1) (I i 37 (I i 36 0x18b7000000001bd7000000001caa000000001a230000000016040000000014f9000000000f530000000019090000000016a6000000000db3000000001bcf000000001854000000001699000000001c940000000014af000000001904000000001693000000001b350000000019670000000016c300000000158c0000000018480000000016e30000000019db0000000016610000000018b8000000001132000000001baf00000000124b000000001162000000001d9300000000178d0000000019500000000018a0000000001ca8000000001727000000001ac50000000014c6000000001020000000001f8200000000169900000000133b000000001d9d000000001a4f0000000012920000000014d2000000001dfe000000000ce7000000001eaa000000001b310000000018d2000000001d97000000001b72000000001c4b0000000016e80000000011ba0000000019110000000016f0000000001b890000000019ac 0x1cc3000000001cd3000000001f3a000000001bbf000000001798000000001921000000000feb000000001c050000000019ac000000000f33000000001cc9000000001cd0000000001999000000001fe20000000015a7000000001c00000000001844000000001df1000000001c75000000001a0500000000190a000000001ab8000000001a9c000000001e25000000001a0d000000001b900000000013c6000000001d1900000000151200000000148b000000001fb10000000019bb000000001b64000000001c2e000000001f8c000000001843000000001d7b0000000016330000000013c0000000002140000000001aa80000000014c700000000206d000000001d460000000015060000000016d000000000218e0000000010500000000021fc000000001ed1000000001c20000000002065000000001f2e000000001f3b0000000019bf0000000013da000000001b350000000017b0000000001d57000000001d64) 0x1ef1000000001f010000000022ce000000001e0b000000001b55000000001cc70000000010f7000000001e31000000001a94000000001003000000001e83000000001f6e000000001dcf0000000020c1000000001667000000001e24000000001924000000001f17000000001e65000000001a93000000001a02000000001d5a000000001b6e00000000202f000000001caf000000001f6100000000146e000000001fc50000000015ed00000000154a00000000238c000000001cbf000000001d94000000001e2c000000002190000000001acd0000000021730000000016c300000000141c0000000022f8000000001baa0000000015bb0000000021b1000000001e5a0000000016e800000000191100000000242200000000108e00000000253b00000000207d000000001e5000000000219f00000000220a000000002347000000001b4c000000001446000000001d6300000000184000000000204f000000002066)) (I i 41 (I i 40 (I i 39 0x232f0000000023dd00000000282200000000230800000000211700000000212900000000143300000000237a000000001e5700000000130300000000223b0000000021a30000000021570000000025cd000000001ae0000000002410000000001d1000000000244f0000000024ad00000000204b000000001ebe0000000022c1000000001d2200000000254300000000220b0000000024850000000019580000000023fe00000000175d000000001aea00000000299000000000211d0000000024220000000024dd0000000025cc0000000020830000000025a1000000001d770000000017d400000000281f000000002098000000001a8c0000000026b90000000022900000000019d8000000001c3d00000000289e00000000138c0000000029f50000000026ff0000000023800000000027c40000000025e70000000027fd000000001d9400000000177c00000000232e000000001bfe000000002561000000002600 0x28b50000000028df000000002c49000000002a6b0000000025e900000000274100000000163d00000000281e0000000020d300000000158c00000000293500000000237b0000000025110000000029dd000000001c640000000027f6000000001f420000000029ad000000002a410000000023fe000000002324000000002b1700000000220600000000296b0000000027230000000027cd000000001a9f0000000029f3000000001c05000000001c92000000002f470000000026f9000000002948000000002a03000000002aa800000000267b000000002977000000001fd5000000001968000000002dc6000000002555000000001db3000000002cb1000000002496000000001c80000000001e77000000002c08000000001656000000002e37000000002b3b000000002a63000000002c5e000000002b4f000000002dbc000000001f1c000000001b5d0000000028f4000000001e10000000002b0d000000002916) 0x2f59000000002fb200000000311d000000002e0d000000002bf7000000002b0b0000000018f1000000002e960000000026890000000017d8000000002d37000000002886000000002a61000000002e40000000001f38000000002c5c000000002549000000002d05000000002f6d000000002765000000002a4c000000002f5f00000000230d000000002f72000000002cdb000000002c92000000001eeb000000002e8b000000001eac0000000020cd00000000345f000000002c35000000002d4f000000002ef3000000003044000000002ab5000000002dd700000000247e000000001bfc00000000326e0000000027ce0000000021d7000000003338000000002926000000002069000000002108000000003161000000001a19000000003377000000002eed000000002e970000000033380000000031800000000031c6000000002052000000001df7000000002e680000000023ef000000002e73000000002d91) (I i 42 0x33150000000037dc0000000034f7000000003173000000003133000000002ec9000000001b0700000000333e000000002a9c000000001a32000000003154000000002ab8000000002d3d00000000329800000000205200000000337f0000000028520000000030f90000000033d3000000002b5b000000002c9100000000338f000000002479000000003284000000002fd30000000030310000000021730000000033c70000000021b4000000002299000000003a6700000000322c00000000329500000000337f00000000343c00000000307500000000328c00000000271a0000000020100000000035d8000000002afe00000000239c00000000387c000000002e8800000000235700000000224600000000353b000000001c4300000000382e00000000355f0000000031fd0000000037ae0000000033ba0000000035350000000022580000000022430000000032a600000000275e000000003221000000003324 0x3ee7000000004012000000004226000000003e9a000000003b3b000000003d75000000002257000000003efe000000003326000000002169000000003bb30000000033f60000000039af000000003fb200000000263e000000003c330000000031e3000000003a7a0000000040ff0000000032cb0000000032aa000000003fbe00000000292b000000003c1e000000003b5f000000003b4f0000000029ef000000003e6c0000000027a40000000027450000000041a1000000003dff000000003ca9000000003b67000000003e7800000000375c000000003f2c000000002d620000000027c300000000403d0000000032d8000000002a820000000041ed00000000343c000000002d690000000027f8000000003e2500000000237f00000000424a000000004103000000003dc20000000041500000000040ba00000000424a000000002a06000000002a0a000000003b5b000000002c3d000000004057000000003f54))))) (I i 65 (I i 54 (I i 49 (I i 46 (I i 45 (I i 44 0x4777000000004ac2000000004a9600000000469400000000475800000000463500000000272b000000004936000000003acd0000000025ff000000004704000000003b3a00000000435d0000000048ab000000002ba6000000004b150000000039f5000000004353000000004c82000000003b6f000000003a6300000000487c000000002ee40000000047f70000000044f500000000471e0000000030c50000000046fa000000002de6000000002d93000000004c4c0000000049a000000000482100000000468b000000004b420000000040fe000000004a62000000003636000000002b67000000004a91000000003a920000000033b5000000004ca7000000003cea00000000353e000000002d24000000004a50000000002a08000000004db1000000004b4e000000004782000000004c97000000004cca000000004e2a000000002d19000000002fd80000000046650000000033350000000049a3000000004b7a 0x508100000000545e00000000555a0000000050c80000000052c5000000004fe5000000002e470000000051a20000000042a9000000002bce00000000506700000000430d000000004d8800000000532b00000000322400000000542700000000405e0000000050260000000057100000000040640000000040af0000000053640000000031d400000000524b00000000503c0000000051da00000000375500000000538200000000337a000000002fff00000000560a0000000052580000000050a50000000051db000000005460000000004dbd0000000052fa000000003c9200000000323f00000000559700000000411a000000003b3f000000005561000000004238000000003a8b00000000329200000000539600000000338000000000574100000000550f00000000538a0000000056ec0000000056950000000057ca0000000031cb000000003633000000004dbb000000003a470000000055da000000005244) 0x5cd9000000005df1000000005d21000000005be6000000005ca50000000059db0000000032b5000000005d50000000004bf70000000033a4000000005b13000000004b0400000000576f000000005dc5000000003888000000005fc4000000004922000000005ac3000000005ffc000000004b640000000048ac000000005a580000000034eb000000005c86000000005904000000005b1a000000003ff2000000005eb6000000003a4800000000339a0000000060e6000000005e3c000000005b6a000000005d5d000000005f3f000000005a17000000005b7700000000440900000000352f000000005f73000000004b28000000004423000000005f83000000004a1e00000000420c0000000038420000000060db000000003b37000000006305000000005fa4000000005d2a000000006130000000005f4d0000000060a30000000036de000000003b4b0000000058c00000000042c9000000005e56000000005cf4) (I i 48 (I i 47 0x639b0000000067470000000066890000000064540000000066840000000062a60000000036d30000000065850000000052190000000039290000000065df000000004eef0000000061750000000064d1000000003df9000000006aee0000000050d200000000653500000000685f000000004f8a000000004f1f00000000648100000000373500000000651c0000000063f00000000063c8000000004655000000006b2f000000003da40000000039f6000000006a990000000068780000000065f300000000686400000000665700000000651c00000000631e000000004bf5000000003bc7000000006805000000004e6d000000004aa10000000069d10000000050ca000000004738000000003d0400000000687d0000000041e9000000006a850000000069680000000067c90000000068f500000000666b000000006878000000003a1400000000436f000000006530000000004ad30000000069270000000064fe 0x6f1200000000714b0000000072b600000000704c000000006f31000000006e16000000003f6c000000006ef900000000583b00000000414d000000007177000000005ac9000000006e920000000072fa0000000043930000000072d90000000057d2000000006fc30000000070ec0000000058070000000056c1000000006e91000000003f3400000000707c000000006fc80000000070540000000051cd0000000071a10000000045e4000000003df400000000739a0000000071bc000000006fcf0000000072760000000073df000000006d5c00000000712f00000000545300000000401f0000000072170000000058390000000051e80000000073a700000000590a0000000056e5000000004602000000007364000000004a8800000000786c00000000737800000000718300000000722a0000000074cc0000000075cf00000000429e0000000048b3000000006f1e00000000543f000000007353000000007427) 0x7ad2000000007b5f000000007f40000000007c3100000000788b000000007a2e0000000046b4000000007ba1000000005e7b0000000048f5000000007c34000000005f7c0000000079d9000000007cb4000000004a24000000007bdb000000005dcf000000007998000000007c5a000000005f00000000005de2000000007b49000000004458000000007c4c000000007aa4000000007a280000000057b1000000007bf9000000004b540000000044a8000000007d6a000000007d2b000000007bdf000000007aae000000007d7b000000007855000000007db7000000005c4700000000467f000000007f93000000005e350000000059c1000000007e93000000005e28000000005ce5000000004c1c000000007b4e000000004d98000000008066000000007fad000000007bd0000000007b82000000007ed6000000007fd500000000499a000000004ee10000000078aa000000005b28000000007e12000000007c77)) (I i 52 (I i 51 (I i 50 0x85ea0000000085d80000000087100000000084a50000000083ec000000008326000000004b2b00000000844c000000006753000000004c4100000000842a0000000068c500000000823300000000879b000000004e7e00000000877700000000647b00000000853b0000000086ea00000000671d0000000066b4000000008525000000004c040000000086d300000000837a00000000842e000000005ee3000000008521000000005061000000004b9d00000000881800000000849100000000856700000000840900000000894c0000000080dd00000000894300000000641d000000004e0b000000008a050000000066400000000061140000000086e60000000067e500000000656200000000514c0000000088140000000052c50000000089a4000000008a9d0000000085cc00000000860a000000008934000000008bd5000000004fd40000000052a50000000083560000000062e300000000873800000000876d 0x8ebe000000008fd6000000008fcb000000008f7f000000008f5d000000008e1f000000004fdb000000008f64000000006ce7000000005038000000009046000000006f70000000008a200000000091d70000000053d40000000090b7000000006b510000000090230000000092f3000000006e15000000006f66000000008fc20000000050ee000000009055000000008ca2000000008cb600000000675f0000000092140000000056270000000051b70000000092b7000000008e19000000008ffd000000008f360000000093ea000000008aaf000000009159000000006b990000000054890000000096a9000000006eb80000000068dd00000000940b00000000704b00000000698d0000000055fe0000000091b200000000568b0000000093520000000091f70000000091190000000090650000000091ad00000000945400000000561a0000000056ea000000008d79000000006b050000000094600000000091fb) 0x9785000000009c2900000000977c0000000099030000000099030000000096d1000000005441000000009b7c00000000782200000000572000000000994700000000773a0000000090ad000000009c210000000056e4000000009baa0000000074750000000098dd000000009d5b00000000746d0000000077420000000095a200000000541f0000000099a100000000960a000000009564000000006e1d000000009b8e000000005ae40000000057e4000000009f17000000009858000000009b0000000000991a000000009ec900000000962500000000993000000000731a000000005a6f000000009ecb000000007550000000007118000000009f9d000000007a1f000000006fed0000000059eb000000009c0d000000005cc9000000009e33000000009bf900000000998d000000009beb000000009c0c000000009d2d0000000059ec000000005d42000000009666000000007200000000009ede000000009a46) (I i 53 0xa23f00000000a37b00000000a40e00000000a41d00000000a41f00000000a39f000000005b9100000000a556000000007ef6000000005ac200000000a1a00000000080cb000000009e0b00000000a5ab000000005f2b00000000a25a000000007ae400000000a2ab00000000a82f000000007cf6000000007e0c00000000a30c000000005c1900000000a50700000000a34c00000000a31e00000000774900000000a4430000000061b8000000005d6a00000000aa8500000000a34200000000a52700000000a4e000000000a7cf00000000a0e900000000a5fb000000007b9a0000000061b000000000aac0000000007ddf0000000075c100000000a886000000007fc6000000007836000000005f2f00000000a64b0000000060d700000000a87f00000000a71d00000000a55e00000000a51500000000a8f400000000a9dc000000006014000000006205000000009f5b0000000076d300000000a97a00000000a58e 0xae0900000000af3c00000000ae6000000000ada300000000afd800000000acf300000000602e00000000b08600000000893300000000608200000000ae0500000000883000000000a75f00000000b05100000000641900000000ad6d00000000824800000000ae3200000000b2e4000000008695000000008a2a00000000ae1e00000000600b00000000af8300000000ad9a00000000ae7e000000007c5700000000adc100000000683e0000000062c100000000b59e00000000ae1200000000ae4500000000af8600000000b0cb00000000aa4500000000afc10000000082c600000000651400000000b29a0000000086d0000000007d6900000000b424000000008731000000007f4b00000000644700000000b01000000000672000000000b43000000000b09700000000aed600000000af9800000000b46e00000000b53200000000653e0000000065a100000000aa630000000080b500000000b15800000000af65))) (I i 60 (I i 57 (I i 56 (I i 55 0xb86700000000bb1e00000000b9fe00000000b9f300000000baf600000000b8d000000000665a00000000bacc000000008f340000000067f300000000b6b1000000008fd700000000b23a00000000b98f0000000069d700000000b89f0000000089b700000000b85500000000bd68000000008d32000000008fd700000000ba000000000065b700000000b7b100000000b62d00000000b67c0000000083d700000000b9e4000000006ce00000000066ed00000000bfc100000000b9fb00000000b76d00000000b92d00000000b9b700000000b3de00000000bb3b0000000087f300000000698100000000bce2000000008bf90000000084e500000000bce2000000008e1900000000888b000000006b3b00000000b8ac000000006cde00000000bd2800000000bbef00000000b88300000000ba1500000000be9e00000000be4e000000006888000000006b2300000000b2030000000087ec00000000bdb500000000b9bb 0xc3c600000000c62b00000000c17700000000c28d00000000c52600000000c30a000000006d4d00000000c529000000009746000000006d5b00000000c0b900000000972400000000ba8700000000c3bf00000000711f00000000c5ea0000000093c700000000c0aa00000000c84200000000959c0000000098bb00000000c492000000006c0200000000c3eb00000000bf6700000000c132000000008bde00000000c1e40000000071d1000000006cac00000000c70f00000000c65300000000c3d400000000c17500000000c46f00000000bb3800000000c540000000008ec2000000006d1700000000c62e0000000094fc000000008c8f00000000c68a000000009509000000008fad00000000719a00000000c4d500000000725200000000c86400000000c62100000000c23500000000c43f00000000c80a00000000c71a000000006f8a00000000725500000000bd74000000008f7100000000c71100000000c4e7) 0xcb3c00000000cf7900000000c8a300000000ca3800000000d0cd00000000cc72000000006ff900000000ce48000000009e600000000073e700000000ccc7000000009b4000000000c30300000000cb550000000076d900000000d1e0000000009b6900000000cb4600000000d177000000009893000000009ddf00000000cb5a000000006f8c00000000cd7100000000cb5f00000000c9c000000000928b00000000cf5600000000760700000000727a00000000cffb00000000cee300000000ce4800000000cbdc00000000cd6700000000c8df00000000cbf50000000095560000000071d500000000cfc90000000098ca0000000093ee00000000d078000000009ac30000000092df00000000763400000000cc6d0000000078a600000000d03c00000000cea700000000cd0800000000cf2900000000d24400000000d0820000000071f80000000077f700000000c80300000000985d00000000d3e800000000cb87) (I i 59 (I i 58 0xd6ff00000000d97600000000d6ee00000000d65400000000d9fc00000000d5240000000076d500000000d6ac00000000a712000000007a1500000000d81f00000000a6e000000000d21400000000d9e1000000007c0300000000d8f400000000a38900000000d72e00000000d99000000000a40300000000a32b00000000d462000000007a0b00000000d96800000000d54700000000d76d000000009c2900000000d79e000000007cf100000000787e00000000da5a00000000d95400000000d7c800000000d67e00000000d9e200000000d22d00000000da08000000009d0800000000774b00000000d9c300000000a269000000009b2300000000daa600000000a36d000000009ece000000007df700000000d8db000000007dfe00000000df3f00000000d7d700000000d72400000000d8d000000000de5c00000000dc96000000007b63000000007dd900000000d1f900000000a0eb00000000de5e00000000d91f 0xe0a300000000e1d400000000e29a00000000e30100000000e3fc00000000e071000000007ce700000000e1e600000000aca4000000007fa400000000e28e00000000ad5700000000e0ae00000000e2310000000081bb00000000e24000000000abb600000000e2e500000000e1d400000000aa6600000000a7d000000000e0f700000000800b00000000e2ea00000000e08f00000000df5f00000000a26a00000000e335000000008205000000007d3c00000000e3a400000000e53800000000e31400000000e26200000000e2de00000000dfc300000000e5f800000000a4a2000000007f1e00000000e56900000000aae500000000a38200000000e4b000000000a91300000000a5390000000082ef00000000e3590000000080f600000000e85900000000e26a00000000e2f900000000e26e00000000e7ae00000000e74400000000837700000000831000000000de9f00000000a7f700000000e8ad00000000e343) 0xeacc00000000ec9600000000efd000000000ec7500000000ed3c00000000eb0b00000000852800000000e8fa00000000b3a400000000830c00000000ed3200000000b5cd00000000ec4600000000ed2600000000881100000000ec2e00000000b26b00000000edfd00000000eab500000000b15900000000b01900000000ea2f0000000086c200000000ee7100000000ea0900000000ea3100000000a8e500000000ebef0000000087c400000000849800000000ee5200000000ec9000000000ec1d00000000eda100000000ef3200000000e94f00000000ee8400000000ad0800000000867e00000000ef8700000000b16700000000ab7300000000ecb100000000b10200000000b1570000000087c500000000ee9a0000000085f700000000f31c00000000ed2900000000ec5300000000ee1200000000f26600000000f2f600000000892a00000000865000000000e92b00000000af4300000000f21300000000eeab)) (I i 63 (I i 62 (I i 61 0xf51200000000f6e600000000f97400000000f99d00000000f77300000000f6d8000000008a6400000000f4a200000000b86500000000888c00000000f7ac00000000ba3900000000f5e700000000f5da000000008d1000000000f4c800000000b91d00000000f75700000000f4de00000000b98a00000000b6c100000000f657000000008d7800000000f85700000000f60900000000f58700000000b1c200000000f652000000008e96000000008a9200000000f98800000000f88600000000f76600000000f78e00000000f8f400000000f45600000000f8af00000000b438000000008ce400000000fb2700000000b8e800000000b49800000000f8fe00000000b65100000000b7bc000000008d2b00000000f6ee0000000088f100000000fb5600000000f8bd00000000f64900000000f9bc00000000f90500000000fa6f000000008fca000000008c9b00000000f3fc00000000b74100000000fa7f00000000f6c1 0x101220000000102e700000001019f000000010133000000010079000000010096000000008f9c00000000ffeb00000000bfd6000000008e8c0000000100ef00000000bfc000000000ff7600000001004b000000008e9800000001005600000000bebd00000001006700000001010c00000000bf2d00000000be6f00000000ff030000000090360000000101a400000000fef300000000fecf00000000ba9000000000ffb80000000091e400000000909f00000001028c0000000100f000000001027b0000000100040000000101a900000000fd9c0000000102fe00000000bd3f00000000942e00000001025f00000000bda900000000bc550000000102fe00000000bea900000000bea90000000091f400000001021c000000008ecc00000001031100000000ffff00000000fdb700000001021c00000001005d00000001025f0000000092a200000000912500000000ff4900000000bd150000000102b30000000100b4) 0x10a88000000010be9000000010c95000000010a54000000010a65000000010a500000000095f200000001092e00000000c7b00000000093fd000000010c3800000000cacb000000010884000000010aeb0000000098a4000000010a7000000000c5840000000109e7000000010c1200000000c7ee00000000c71b000000010a2e00000000984e000000010cc4000000010b390000000108d100000000c2a0000000010bc8000000009a1e00000000985d000000010f04000000010a7e000000010c2e000000010aa8000000010bc70000000106ed000000010e8700000000c509000000009aa30000000110a700000000c75100000000c362000000010d5300000000c84e00000000c5b5000000009a6c000000010d72000000009312000000011021000000010a08000000010bc9000000010eac000000010cdd000000010f9d000000009ab400000000984300000001099100000000c655000000010f9b000000010ac4) (I i 64 0x114eb0000000118200000000118f100000001141200000001147a0000000113ca000000009a800000000113a800000000cfce0000000098f30000000117e000000000d33c0000000110660000000117ca000000009ea800000001157900000000ce100000000114fc00000001166200000000d0a800000000d1d6000000011122000000009df30000000115bb00000001129d00000001143000000000c89300000001160e00000000a08e000000009e2a000000011b580000000114d2000000011770000000011467000000011785000000010f950000000117b900000000cd53000000009ef3000000011a3500000000d12e00000000ccc200000001189500000000d1d700000000caf700000000a05b000000011931000000009b23000000011c1700000001139200000001152b000000011aa50000000116db000000011aff00000000a06f000000009df900000001134d00000000ce8f000000011a9d00000001165c 0x11da500000001208000000001219f0000000120b2000000011d28000000011fea000000009dfa000000011e4c00000000d72d000000009f2c000000011ef400000000dc7e000000011ba6000000011f4e00000000a2e8000000011df300000000d577000000011e9a00000001224900000000d5d200000000d8f1000000011d6800000000a25f000000011f6f000000011f9d000000011d9e00000000cfa000000001203700000000a54c00000000a2ae000000012699000000011eb5000000011fc0000000011fe4000000012053000000011b0300000001227300000000d3e500000000a3fc0000000126a300000000d6e700000000d32700000001231900000000d89700000000d1ae00000000a7db00000001229500000000a2bd00000001264d000000011f8c00000001202e00000001239200000001217f0000000123e700000000a56700000000a5fe000000011ae700000000d28f0000000123970000000120ce)))) (I i 76 (I i 71 (I i 68 (I i 67 (I i 66 0x1293c000000012c12000000012aaa000000012a1a0000000126fe00000001289200000000a4020000000128bb00000000dfd900000000a5fa000000012a2e00000000e2c200000001231c00000001291e00000000a90200000001290900000000dc7300000001292f000000012dbd00000000e09c00000000e2b700000001284600000000a8f5000000012a560000000128770000000127ea00000000d7160000000129db00000000a9c800000000a95b0000000131930000000128bb000000012aa4000000012aba000000012c9c0000000125e100000001290f00000000ddae00000000a676000000012edd00000000e1b400000000dc94000000012d5a00000000e0d500000000d94d00000000ad45000000012d0700000000aa6c00000001301b000000012a780000000129fc000000012d8e000000012a1e000000012cdd00000000a98500000000acd40000000125e800000000d8c7000000012d3d000000012a6e 0x131840000000137e20000000133550000000131e800000001312f00000001320100000000a8e800000001341300000000e72d00000000abf800000001329200000000e7b4000000012b9e00000001307600000000af9600000001335f00000000e55100000001300300000001365c00000000e4e900000000eb2d0000000132d300000000ab8f0000000130ee000000013387000000012ebe00000000dc5f00000001359e00000000aece00000000af27000000013b4d00000001343100000001344a0000000133d20000000133820000000131a700000001323800000000e4d400000000ab9e0000000137a600000000e4d500000000e2090000000138f500000000e89f00000000dda500000000afcd00000001349f00000000b2ce0000000138af0000000134720000000133e60000000137740000000132a600000001340900000000ac9300000000b42c000000012f4500000000e1eb0000000137510000000132d8) 0x13ef60000000141d800000001422e000000013cf2000000013b80000000013dbd00000000b31100000001402100000000f20100000000b30a000000013bb100000000f4be0000000139a1000000013f3d00000000b590000000013cb200000000efef000000013a5700000001425200000000ef5000000000f062000000013e5700000000b2d5000000013c78000000013d2d000000013d4100000000e734000000013d1400000000b79600000000b3030000000141a1000000014088000000013eae000000013ad1000000013ec30000000136c7000000013fd000000000ebbc00000000b13800000001417400000000ef3700000000e8f50000000141d700000000f04b00000000e99100000000b6c3000000013f2400000000bb0600000001453b000000013f92000000013ce80000000140390000000140d000000001426d00000000b62600000000bc500000000138df00000000e8650000000142cf0000000141d7) (I i 70 (I i 69 0x146f6000000014ac4000000014ba80000000147150000000147ac00000001474a00000000b801000000014a2900000000f68100000000b72500000001460e00000000f95c00000001441300000001464100000000ba8300000001483200000000f82b000000014368000000014d0200000000f5e500000000f6e6000000014a4200000000bbb90000000147a800000001493100000001471b00000000ec8300000001487300000000bc8a00000000b7fb000000014bb9000000014b2400000001494a000000014633000000014a4900000001431c000000014c1800000000f3ba00000000b772000000014d8300000000f52900000000efa0000000014ce900000000f5e300000000ef2c00000000bc5b000000014a9200000000be36000000014d13000000014a5e000000014842000000014b3f000000014e5b000000014eb300000000bbf600000000c1ee00000001440d00000000ef30000000014d03000000014b31 0x153190000000156fb00000001567e00000001500d000000015420000000014e8600000000beb70000000152d500000001008b00000000ba95000000015054000000010357000000014e110000000151d000000000c1d100000001547800000000fec100000001514200000001573100000000fd4d00000000fe0100000001528600000000c06800000001543e0000000153090000000153bd00000000f3aa0000000152d100000000c1f200000000bd200000000154dc0000000153c200000001511100000001515d0000000155a4000000014d3400000001558200000000f9e500000000c12600000001560d00000000fe6e00000000f7b70000000155ab00000000fd4400000000f65300000000c23500000001559800000000c42300000001588400000001551900000001532000000001545800000001584b00000001596d00000000c42e00000000c5ae000000014b7c00000000f76100000001572b000000015427) 0x15c97000000015f59000000015f58000000015cb8000000015e53000000015a2800000000c2bd000000015f3a00000001079e00000000c1fd000000015b840000000108ea0000000157a4000000015af000000000c6dd000000015d3e000000010621000000015cba000000015f840000000106ee00000001058d000000015c3d00000000c462000000015c76000000015d9f000000015c3700000000fb8a000000015e9b00000000c93000000000c174000000016040000000015f7e000000015c4a000000015d9d000000015e30000000015a0b000000015f2900000001001f00000000c71a00000001629300000001066000000000ff72000000015f720000000102c900000000fbaf00000000c7a50000000160e400000000c845000000016364000000015f1f000000015e67000000015f1c0000000160e90000000162e700000000c97000000000c9c70000000157aa00000000ffc700000001612f000000015d3f)) (I i 74 (I i 73 (I i 72 0x1654c000000016bd000000001691500000001644a0000000168df00000001614600000000c705000000016793000000010ee200000000c7c900000001655e000000010fc60000000161ab00000001632b00000000ca6b000000016949000000010dbf00000001671a000000016832000000010cc2000000010c4a0000000165ad00000000c78900000001674f00000001663300000001665500000001031600000001695500000000cc8100000000c874000000016a3400000001699c00000001678000000001697d0000000167f40000000163e700000001667d0000000107e600000000cea60000000169bd000000010c83000000010602000000016911000000010bb70000000102fc00000000cd22000000016b5f00000000cce6000000016ba000000001693700000001674f00000001676c0000000168b9000000016b8d00000000ccb100000000d0d90000000164cb0000000108980000000169cb000000016759 0x16ec60000000173da0000000175940000000170fe000000017303000000016f6c00000000cdab00000001709400000001129f00000000cf7c000000017176000000011840000000016f3d000000016e2d00000000d0f1000000016fd900000001142f0000000172090000000171b20000000113a40000000112e100000001711400000000cd67000000017049000000017349000000017073000000010cc600000001721c00000000d1df00000000cd9c0000000173a600000001733b0000000170e70000000173bd00000001737a000000016f2b00000001734e000000010e8c00000000d3e6000000017576000000011398000000010d9d0000000172b10000000111ee000000010f1f00000000d4b400000001752f00000000d34e00000001778200000001736a0000000173380000000171ea0000000175ad00000001774d00000000d2c500000000d4fd000000016e810000000110b90000000175ad0000000173dd) 0x17bb9000000017fd8000000018152000000017a68000000017cf50000000179fc00000000d40a000000017cb0000000011abf00000000d5ec000000017c8e000000011e52000000017a99000000017b1500000000d7bb000000017b50000000011bbd000000017aa9000000017e2c000000011ccd000000011ae0000000017bce00000000d163000000017cb6000000017bab000000017c6c0000000113e4000000017af000000000d8e300000000d50b000000017e4c000000017ea8000000017cc7000000017ca4000000017dcc000000017783000000017f0200000001169600000000d7f6000000017ff0000000011ccc00000001177a000000017da10000000119e40000000117a200000000da26000000017d8900000000d836000000018219000000017ead000000017be4000000017bee000000017e8900000001801d00000000d73600000000da2f0000000178bd000000011787000000017e33000000017e84) (I i 75 0x184e10000000188ee0000000188500000000185b40000000188240000000183e900000000d98c0000000184a600000001216000000000dcb40000000185390000000125970000000182c900000001845900000000dbef0000000184a000000001217d0000000185110000000188b50000000121b000000001234100000001881e00000000d5570000000185840000000186380000000184d4000000011b2800000001860800000000dec100000000d96f00000001885d000000018603000000018633000000018533000000018726000000018200000000018974000000011d8400000000dcd3000000018c5e00000001228e000000011dbd0000000185c7000000012176000000011e6900000000df300000000187dd00000000dfa4000000018a8100000001895000000001878e00000001870600000001896a000000018c2300000000dbfc00000000e07a000000018439000000011eb80000000188bb00000001876e 0x18f390000000194bf00000001907c000000018d88000000019286000000018c2b00000000dee0000000018f6300000001298e00000000e11e0000000191e1000000012ec4000000018a4900000001905d00000000e1fd0000000190ab00000001296b000000018fc500000001938d000000012a20000000012d12000000018fce00000000dabc000000019210000000018de0000000018ee80000000123fc0000000191c800000000e2b900000000deb200000001939300000001900f0000000190b100000001903f0000000193f7000000018a6800000001909e0000000125c900000000e0c5000000019700000000012c4100000001267c00000001920e000000012bf20000000124b900000000e5210000000193fe00000000e5ab0000000195070000000190d70000000191be00000001918800000001921d00000001935e00000000e15500000000e4ba000000018dc10000000128b70000000193190000000192f2))) (I i 82 (I i 79 (I i 78 (I i 77 0x195ab000000019de90000000198c1000000019867000000019aec00000001979000000000e27c000000019afb00000001323400000000e99a000000019b5500000001341400000001917300000001984900000000e6b4000000019b190000000131cd000000019885000000019cd1000000012d6600000001341100000001967d00000000de640000000198da00000001997a00000001965a000000012a34000000019d3f00000000e79f00000000e468000000019fa6000000019a79000000019be6000000019911000000019da300000001978b000000019876000000012db300000000e4c2000000019fce00000001302c000000012dc7000000019dad00000001337e0000000128b600000000e7db000000019b8200000000ece7000000019e6b000000019a01000000019b37000000019cef000000019cdb000000019c0900000000e44500000000eae9000000019678000000012f4d000000019f60000000019a74 0x1a22400000001a6b600000001a62500000001a2c300000001a4ca00000001a16a00000000ea2500000001a5c7000000013b7e00000000edbc00000001a38a000000014003000000019f9900000001a50c00000000ed6000000001a35400000001392b00000001a13b00000001a6f50000000138f4000000013b6e00000001a33d00000000e96a00000001a64f00000001a4be00000001a77000000001344700000001a40100000000eff200000000ea5900000001a9c400000001a56400000001a5c600000001a38400000001a81300000001a02500000001a61a00000001379b00000000e9d600000001aa7e000000013b790000000132fd00000001a6f1000000013b6c00000001343b00000000eed100000001a88800000000f20500000001ab5a00000001a56300000001a48700000001a51300000001aa3800000001a90200000000ec4800000000efd7000000019fca00000001351b00000001a78600000001a882) 0x1ad5800000001b0d000000001b0c900000001afa700000001afa800000001ac8400000000efe700000001b07300000001425c00000000f33d00000001af380000000144bc00000001a9c600000001adee00000000f2e700000001ac08000000013fbe00000001adb900000001b17300000001405b00000001457000000001b03b00000000f0aa00000001aeeb00000001b00700000001af7200000001388600000001b05900000000f3b800000000ef8b00000001b3c400000001b04300000001afd000000001ad4200000001b06500000001ac3d00000001afc2000000013e2700000000f03900000001b42b00000001427900000001397f00000001b22f00000001411e0000000139f100000000f45f00000001b18a00000000f4eb00000001b4b600000001af9100000001af7a00000001aeb100000001b69300000001b55000000000f43400000000f45600000001ab2e000000013e5200000001b1a900000001af8c) (I i 81 (I i 80 0x1b9e000000001bdb900000001bcaf00000001b92700000001b9c900000001b71000000000f6bb00000001b9d6000000014aac00000000f7f500000001b7a4000000014e3400000001b58600000001b9ae00000000f80300000001ba6a00000001478400000001b85600000001bc640000000149be000000014ab300000001b97500000000f8b000000001b93e00000001b79500000001b93e00000001409500000001b96300000000f8d800000000f67000000001bdaf00000001bbad00000001b98900000001b68600000001bbcb00000001b4a700000001bc9e0000000144fb00000000f77300000001bc2f000000014a210000000141ad00000001bb3f000000014a0d00000001461200000000fb1500000001bb3d00000000f81d00000001bf7700000001bc0a00000001b84400000001b90400000001c09700000001bf2600000000fb0400000000f6ca00000001b2d700000001459700000001bb7b00000001bb47 0x1c26e00000001c69100000001c5b400000001c3b600000001c4cf00000001c30900000000fd5500000001c52700000001517d00000000fcb300000001c1dc00000001543a00000001bd3000000001c33000000000fe5700000001c4d80000000150c800000001c07e00000001c82c0000000150b00000000152ab00000001c6d800000000ff8400000001c34c00000001c28300000001c3280000000148a900000001c1f300000000ffec00000000fc1600000001c63000000001c6e900000001c52000000001bf7e00000001c4b100000001bd2700000001c66b000000014b4d00000000fdc700000001c8330000000151b200000001490c00000001c569000000014f0f000000014b4b00000000fff900000001c50300000000fb3700000001c86100000001c6d000000001c48200000001c3a500000001c9a900000001c8f800000001021200000000fc3000000001be87000000014b8b00000001c64500000001c589) 0x1cd1300000001d13500000001cd0200000001ca9000000001d09100000001caa700000001017f00000001cf86000000015aec00000001028700000001cd9c0000000159c300000001c61000000001cc0f00000001026f00000001d1b00000000158ca00000001cb3e00000001d2be00000001555700000001584a00000001ccf200000001034100000001cf5200000001cc1f00000001cd40000000014f9300000001cdc50000000104530000000101a700000001cffc00000001ceec00000001cfbe00000001cb3000000001d05600000001c7d500000001cd7100000001532d00000001038d00000001d02b0000000158600000000151ee00000001cfa600000001572b0000000150cd0000000104d100000001ce5d00000000ff6600000001d22200000001cf8600000001ccd200000001cf8700000001d2e600000001d1a500000001043100000001008400000001c8b300000001541100000001d11500000001cdb3)) (I i 85 (I i 84 (I i 83 0x1d6e700000001d95500000001da3300000001d76700000001dac500000001d5b90000000106a900000001d7a50000000161a300000001080800000001d8bc0000000161be00000001d41600000001d89500000001098e00000001d830000000015ee300000001d7a100000001da7c000000015e06000000015d5d00000001d7b4000000010ba900000001d97800000001d7d500000001d9140000000158b300000001d8250000000109a500000001091100000001dad200000001da3b00000001d86600000001d6e200000001dab000000001d42600000001da13000000015945000000010b6200000001dabd000000015f850000000158f000000001d954000000015da0000000015992000000010a9700000001d94f0000000102f000000001dd9400000001d8a300000001d9ad00000001d9f100000001de0000000001dd4a000000010b3f00000001063600000001d308000000015c4e00000001dd5900000001d873 0x1e11500000001e38a00000001e4b300000001e19f00000001e51100000001defd000000010c0900000001e257000000016975000000010c3200000001e2a90000000169bd00000001e15200000001e414000000010e3000000001e35700000001679900000001e29f00000001e2ef0000000167b700000001641200000001e11600000001101300000001e39d00000001e0d100000001e372000000015fda00000001e1e900000001101b000000010ec600000001e43d00000001e66c00000001e35e00000001e3e700000001e4b800000001df1200000001e58d000000016137000000010fbe00000001e3670000000169a000000001621e00000001e37a0000000165fc00000001620e000000010eb000000001e52400000001079d00000001e8d400000001e32400000001e3c900000001e39f00000001e71800000001e73e00000001108c000000010bca00000001dfae0000000164b200000001e54d00000001e51c) 0x1e9f700000001ecd400000001f0ff00000001edef00000001ee5c00000001eb6c00000001137f00000001e975000000016df00000000111f900000001ed6800000001701d00000001ece900000001ed7e0000000114e200000001eb75000000016cde00000001edb800000001ebac000000016d43000000016be800000001ec760000000114a700000001ecc500000001ebde00000001ecd200000001663300000001ecb000000001159300000001130a00000001eebd00000001ed1a00000001ec6000000001ef2300000001eeb200000001eb8200000001eea900000001687200000001146f00000001effd000000016d9f0000000169bb00000001ebc2000000016bcc000000016c6400000001137e00000001edb6000000010fcf00000001f19e00000001ed8300000001ef7000000001ef0700000001f1a500000001f1ee0000000114620000000111a500000001ea0c000000016b7c00000001efab00000001ee90) (I i 86 0x1f72000000001f7fe00000001f95500000001f80300000001f8aa00000001f60400000001195000000001f4b70000000174d800000001176500000001f80e0000000176cf00000001f69e00000001f74c00000001197c00000001f6e000000001741000000001f81800000001f52a00000001770500000001736700000001f76a000000011af200000001f9ac00000001f60000000001f8e80000000170ba00000001f596000000011a2e00000001185a00000001f8f900000001f80800000001f64b00000001f90700000001fad000000001f60600000001f72e00000001710e00000001184900000001f9010000000176740000000172f800000001f7e900000001735e0000000175390000000118a200000001f88400000001165e00000001fab600000001f8e400000001f7d200000001f9ab00000001f90e00000001f8e5000000011a7e00000001182700000001f58600000001742e00000001f67500000001f7fc 0x200da0000000200da0000000200da0000000200da0000000200da0000000200da000000011cc40000000200da000000017994000000011cc40000000200da0000000179940000000200da0000000200da000000011cc40000000200da0000000179940000000200da0000000200da0000000179940000000179940000000200da000000011cc40000000200da0000000200da0000000200da0000000179940000000200da000000011cc4000000011cc40000000200da0000000200da0000000200da0000000200da0000000200da0000000200da0000000200da000000017994000000011cc40000000200da0000000179940000000179940000000200da000000017994000000017994000000011cc40000000200da000000011cc40000000200da0000000200da0000000200da0000000200da0000000200da0000000200da000000011cc4000000011cc40000000200da0000000179940000000200da0000000200da)))))
noncomputable def tier_T3b:KnotTier:=⟨3,87,60,xs_T3b,knot_T3b,ceilKnot_T3b,cum_T3b,cap3WithInv inv1000 inv125⟩
def xs_T3a:List ℕ:=[976,996,998,988,896,888,776,968,796,688,798,788,978,768,576,696,992,898,984,596]
noncomputable def knot_T3a(i:ℕ):ℕ:=I i 86 (I i 43 (I i 21 (I i 10 (I i 5 (I i 2 (I i 1 (I i 0 0 1) 2) (I i 4 (I i 3 3 4) 5)) (I i 8 (I i 7 (I i 6 6 7) 8) (I i 9 9 10))) (I i 16 (I i 13 (I i 12 (I i 11 11 12) 13) (I i 15 (I i 14 14 15) 16)) (I i 19 (I i 18 (I i 17 17 18) 19) (I i 20 20 21)))) (I i 32 (I i 27 (I i 24 (I i 23 (I i 22 22 23) 24) (I i 26 (I i 25 25 26) 27)) (I i 30 (I i 29 (I i 28 28 29) 30) (I i 31 31 32))) (I i 38 (I i 35 (I i 34 (I i 33 33 34) 35) (I i 37 (I i 36 36 37) 38)) (I i 41 (I i 40 (I i 39 39 40) 41) (I i 42 42 43))))) (I i 65 (I i 54 (I i 49 (I i 46 (I i 45 (I i 44 44 45) 46) (I i 48 (I i 47 47 48) 49)) (I i 52 (I i 51 (I i 50 50 51) 52) (I i 53 53 54))) (I i 60 (I i 57 (I i 56 (I i 55 55 56) 57) (I i 59 (I i 58 58 59) 60)) (I i 63 (I i 62 (I i 61 61 62) 63) (I i 64 64 65)))) (I i 76 (I i 71 (I i 68 (I i 67 (I i 66 66 67) 68) (I i 70 (I i 69 69 70) 71)) (I i 74 (I i 73 (I i 72 72 73) 74) (I i 75 75 76))) (I i 81 (I i 79 (I i 78 (I i 77 77 78) 79) (I i 80 80 90)) (I i 84 (I i 83 (I i 82 100 110) 120) (I i 85 130 140)))))) (I i 129 (I i 108 (I i 97 (I i 92 (I i 89 (I i 88 (I i 87 150 160) 170) (I i 91 (I i 90 180 190) 200)) (I i 95 (I i 94 (I i 93 210 220) 230) (I i 96 240 250))) (I i 103 (I i 100 (I i 99 (I i 98 260 270) 280) (I i 102 (I i 101 290 300) 310)) (I i 106 (I i 105 (I i 104 320 330) 340) (I i 107 350 360)))) (I i 119 (I i 114 (I i 111 (I i 110 (I i 109 370 380) 390) (I i 113 (I i 112 400 410) 420)) (I i 117 (I i 116 (I i 115 430 440) 450) (I i 118 460 470))) (I i 124 (I i 122 (I i 121 (I i 120 480 490) 500) (I i 123 510 520)) (I i 127 (I i 126 (I i 125 530 540) 550) (I i 128 560 570))))) (I i 151 (I i 140 (I i 135 (I i 132 (I i 131 (I i 130 580 590) 600) (I i 134 (I i 133 610 620) 630)) (I i 138 (I i 137 (I i 136 640 650) 660) (I i 139 670 680))) (I i 146 (I i 143 (I i 142 (I i 141 690 700) 710) (I i 145 (I i 144 720 730) 740)) (I i 149 (I i 148 (I i 147 750 760) 770) (I i 150 780 790)))) (I i 162 (I i 157 (I i 154 (I i 153 (I i 152 800 810) 820) (I i 156 (I i 155 830 840) 850)) (I i 160 (I i 159 (I i 158 860 870) 880) (I i 161 890 900))) (I i 167 (I i 165 (I i 164 (I i 163 910 920) 930) (I i 166 940 950)) (I i 170 (I i 169 (I i 168 960 970) 980) (I i 171 990 1000))))))
noncomputable def ceilKnot_T3a(r:ℕ):ℕ:=I r 140 (I r 43 (I r 21 (I r 10 (I r 5 (I r 2 (I r 1 (I r 0 0 1) 2) (I r 4 (I r 3 3 4) 5)) (I r 8 (I r 7 (I r 6 6 7) 8) (I r 9 9 10))) (I r 16 (I r 13 (I r 12 (I r 11 11 12) 13) (I r 15 (I r 14 14 15) 16)) (I r 19 (I r 18 (I r 17 17 18) 19) (I r 20 20 21)))) (I r 32 (I r 27 (I r 24 (I r 23 (I r 22 22 23) 24) (I r 26 (I r 25 25 26) 27)) (I r 30 (I r 29 (I r 28 28 29) 30) (I r 31 31 32))) (I r 38 (I r 35 (I r 34 (I r 33 33 34) 35) (I r 37 (I r 36 36 37) 38)) (I r 41 (I r 40 (I r 39 39 40) 41) (I r 42 42 43))))) (I r 65 (I r 54 (I r 49 (I r 46 (I r 45 (I r 44 44 45) 46) (I r 48 (I r 47 47 48) 49)) (I r 52 (I r 51 (I r 50 50 51) 52) (I r 53 53 54))) (I r 60 (I r 57 (I r 56 (I r 55 55 56) 57) (I r 59 (I r 58 58 59) 60)) (I r 63 (I r 62 (I r 61 61 62) 63) (I r 64 64 65)))) (I r 76 (I r 71 (I r 68 (I r 67 (I r 66 66 67) 68) (I r 70 (I r 69 69 70) 71)) (I r 74 (I r 73 (I r 72 72 73) 74) (I r 75 75 76))) (I r 90 (I r 79 (I r 78 (I r 77 77 78) 79) (I r 80 80 81)) (I r 120 (I r 110 (I r 100 82 83) 84) (I r 130 85 86)))))) (I r 570 (I r 360 (I r 250 (I r 200 (I r 170 (I r 160 (I r 150 87 88) 89) (I r 190 (I r 180 90 91) 92)) (I r 230 (I r 220 (I r 210 93 94) 95) (I r 240 96 97))) (I r 310 (I r 280 (I r 270 (I r 260 98 99) 100) (I r 300 (I r 290 101 102) 103)) (I r 340 (I r 330 (I r 320 104 105) 106) (I r 350 107 108)))) (I r 470 (I r 420 (I r 390 (I r 380 (I r 370 109 110) 111) (I r 410 (I r 400 112 113) 114)) (I r 450 (I r 440 (I r 430 115 116) 117) (I r 460 118 119))) (I r 520 (I r 500 (I r 490 (I r 480 120 121) 122) (I r 510 123 124)) (I r 550 (I r 540 (I r 530 125 126) 127) (I r 560 128 129))))) (I r 790 (I r 680 (I r 630 (I r 600 (I r 590 (I r 580 130 131) 132) (I r 620 (I r 610 133 134) 135)) (I r 660 (I r 650 (I r 640 136 137) 138) (I r 670 139 140))) (I r 740 (I r 710 (I r 700 (I r 690 141 142) 143) (I r 730 (I r 720 144 145) 146)) (I r 770 (I r 760 (I r 750 147 148) 149) (I r 780 150 151)))) (I r 900 (I r 850 (I r 820 (I r 810 (I r 800 152 153) 154) (I r 840 (I r 830 155 156) 157)) (I r 880 (I r 870 (I r 860 158 159) 160) (I r 890 161 162))) (I r 950 (I r 930 (I r 920 (I r 910 163 164) 165) (I r 940 166 167)) (I r 980 (I r 970 (I r 960 168 169) 170) (I r 990 171 172))))))
noncomputable def cum_T3a(i:ℕ):ℕ:=I i 86 (I i 43 (I i 21 (I i 10 (I i 5 (I i 2 (I i 1 0x0 0x10e0000000001200000000002400000000000a20000000001440000000000d20000000001500000000001f80000000001c00000000001f800000000018000000000017a0000000001b00000000001260000000002000000000001b00000000002400000000002880000000001e600000000017a) (I i 4 (I i 3 0x3060000000001c20000000003840000000002880000000002440000000002920000000002500000000004800000000002e00000000004800000000002000000000003ba0000000002d00000000003260000000002900000000002d000000000038400000000056100000000046e0000000003ba 0x3240000000001f20000000004c80000000003180000000002500000000002a400000000028c0000000004a40000000003ee0000000004c80000000003b00000000003f00000000003840000000003800000000002fc0000000002f400000000056a00000000063900000000048000000000045c) 0x5ac0000000003d80000000004c80000000005a00000000002f80000000003c40000000002f80000000004a40000000005680000000004c80000000004040000000005d600000000042600000000045800000000037a0000000003f00000000007a10000000006390000000007590000000005a0)) (I i 8 (I i 7 (I i 6 0x5ac0000000003d80000000004c80000000005a00000000002f80000000003c40000000002f80000000004a40000000005680000000004c80000000004040000000005d600000000042600000000045800000000037a0000000003f00000000007a10000000006390000000007590000000005a0 0x6a80000000004680000000005a00000000005d000000000031c0000000004d20000000003580000000005100000000007600000000004fe00000000052400000000071a0000000004a60000000005d200000000043a000000000420000000000a29000000000681000000000831000000000786) 0x6c80000000004760000000005b00000000006c000000000036c0000000005620000000003980000000005b000000000082000000000050200000000058400000000079a0000000004c600000000078200000000055a000000000430000000000a6900000000069d000000000871000000000876) (I i 9 0x6c80000000006fe0000000005b00000000009990000000004840000000006dc0000000004a60000000005b000000000082000000000050200000000067400000000079a0000000006ac0000000008bd00000000070a000000000628000000000a6900000000069d000000000871000000000aad 0x7480000000008240000000005bc000000000b990000000004f40000000006dc0000000004ec0000000005d000000000083e0000000005120000000006980000000007fa0000000006de00000000097d000000000722000000000678000000000a7b0000000006a50000000008b1000000000b3d))) (I i 16 (I i 13 (I i 12 (I i 11 0x7480000000008240000000005bc000000000b990000000004f40000000006dc0000000004ec0000000005d000000000083e0000000005120000000006980000000007fa0000000006de00000000097d000000000722000000000678000000000a7b0000000006a50000000008b1000000000b3d 0x76c0000000008740000000005f4000000000bb500000000052a0000000006f40000000006ec00000000085800000000083e0000000005420000000006980000000008420000000006de0000000009a10000000007220000000006d2000000000a7b0000000006e500000000091d000000000b6d) 0x82c0000000008c40000000005f4000000000c8d0000000005f20000000008ec000000000764000000000858000000000ac600000000054200000000079400000000091a00000000076e000000000be10000000007ae0000000007c2000000000d540000000006e5000000000995000000000df5) (I i 15 (I i 14 0x8bc000000000a1400000000060c000000000ced00000000064c00000000090a000000000776000000000858000000000bc20000000005a200000000090e00000000093e0000000007c8000000000c2700000000082c000000000864000000000d540000000007a5000000000a01000000000dff 0x8d4000000000b0400000000060c000000000d7d0000000006f40000000009ca0000000007880000000008d6000000000c0200000000065100000000097a0000000009620000000007d6000000000d470000000008ce0000000008dc000000000d840000000008bd000000000a1d000000000edf) 0x8d4000000000b0400000000060c000000000d7d0000000006f40000000009ca0000000007880000000008d6000000000c0200000000065100000000097a0000000009620000000007d6000000000d470000000008ce0000000008dc000000000d840000000008bd000000000a1d000000000edf)) (I i 19 (I i 18 (I i 17 0x8d4000000000ddd00000000060c000000000ecd0000000007e4000000000b1a0000000009800000000008d6000000000c02000000000651000000000a9a000000000962000000000a5e000000000ef7000000000a4e000000000972000000000d840000000008bd000000000a1d000000000fff 0x994000000000dfb000000000750000000000ef7000000000964000000000b4a0000000009800000000008ee000000000c1a000000000729000000000b5a000000000ba2000000000a5e000000000f87000000000aae0000000009f2000000000e2c000000000905000000000b5d00000000104f) 0x9b8000000000ffb000000000774000000000f870000000009d4000000000b68000000000ad00000000008fc000000000d16000000000730000000000b8a000000000bc2000000000b84000000000fbd000000000ad8000000000a54000000000f0400000000090b000000000b7900000000107f) 0x9b80000000010790000000007bc000000001017000000000af4000000000b68000000000b24000000000914000000000d2a000000000730000000000ba8000000000cc2000000000bbc000000000fbd000000000ae2000000000b34000000000f0400000000094b000000000c3900000000107f))) (I i 32 (I i 27 (I i 24 (I i 23 (I i 22 0x9b80000000010790000000007d4000000001071000000000b1e000000000be0000000000b24000000000944000000000d4a000000000730000000000bb8000000000d16000000000bbc000000001071000000000b12000000000bb2000000000f4400000000097b000000000ce100000000116f 0x9e80000000010db00000000093c0000000010dd000000000c3e000000000be0000000000bb4000000000c1d000000000dea000000000730000000000bb8000000000d4e000000000c0c000000001071000000000b12000000000d02000000000ff800000000097b000000000d2100000000116f) 0xa380000000010db0000000009480000000010dd000000000c70000000000be2000000000be4000000000c1d000000000e80000000000760000000000ca8000000000d62000000000c1800000000107b000000000b4e000000000d5c0000000011060000000009db000000000d5d000000001181) (I i 26 0xa380000000011b3000000000948000000001245000000000e29000000000e6a000000000cb6000000000c1d000000000e80000000000760000000000ea0000000000d62000000000d53000000001261000000000cd6000000000e970000000011060000000009db000000000d5d00000000145a 0xb100000000012b30000000009b10000000012b1000000000fa3000000000f66000000000da6000000000c77000000000f4000000000078a0000000010e0000000000df2000000000ea30000000013b1000000000e5600000000107d00000000117e000000000a11000000000e1d00000000152c)) (I i 30 (I i 29 (I i 28 0xc3000000000130d000000000a7500000000131d000000000fe30000000010e6000000000e46000000000c97000000000fc00000000007fa000000001130000000000e92000000000ec3000000001431000000000e6600000000117d0000000011be000000000a11000000000e3d00000000172c 0xcdf00000000145d000000000a750000000013f5000000001063000000001140000000000f54000000000c97000000000fea0000000007fa00000000123e000000000fcd000000000fb30000000014d300000000104c0000000011ed0000000011e1000000000a11000000000f550000000017bc) 0xce700000000160d000000000ae10000000014750000000010630000000011b0000000000ff6000000000cd70000000010140000000007fa00000000127600000000101500000000103100000000152300000000106800000000122d0000000011ef000000000a71000000000f8d0000000017ec) (I i 31 0xce700000000160d000000000ae10000000014750000000010630000000011b0000000000ff6000000000cd70000000010140000000007fa00000000127600000000101500000000103100000000152300000000106800000000122d0000000011ef000000000a71000000000f8d0000000017ec 0xced00000000160d000000000b0900000000147500000000106f0000000012f4000000001086000000000d970000000010740000000007fa0000000012b60000000010270000000010410000000016d30000000010e800000000124500000000128f000000000ac1000000000fab0000000017ec))) (I i 38 (I i 35 (I i 34 (I i 33 0xced00000000175d000000000b090000000015290000000011bf00000000144400000000130e000000000d970000000010740000000007fa00000000144b00000000102700000000131a0000000018530000000011c90000000013cd00000000128f000000000ac1000000000fab00000000199c 0xcf500000000185d000000000b090000000015490000000011c100000000147c00000000137a000000000e6f0000000010980000000007fa0000000014a500000000103700000000145e0000000018c300000000126b0000000013d70000000012fb000000000ac1000000000faf0000000019b8) 0xdcd000000001959000000000d4000000000168900000000124100000000150c0000000013ac000000000e990000000010e80000000008da0000000014db00000000117b0000000014ae00000000199b00000000129500000000143700000000137b000000000b690000000010ab000000001a60) (I i 37 (I i 36 0xdcd000000001959000000000d4000000000168900000000124100000000150c0000000013ac000000000e990000000010e80000000008da0000000014db00000000117b0000000014ae00000000199b00000000129500000000143700000000137b000000000b690000000010ab000000001a60 0xe03000000001a31000000000d4000000000170700000000136100000000160800000000152c000000000e990000000011a80000000008da0000000015cb00000000119f0000000016ae000000001adf0000000013d50000000015b70000000013f3000000000b690000000010db000000001b38) 0xe03000000001a49000000000dcc00000000171300000000136100000000168800000000155c000000000f4d0000000011e000000000092a0000000015eb00000000119f00000000176e000000001adf0000000013d50000000015b700000000140b000000000b690000000010db000000001bf8)) (I i 41 (I i 40 (I i 39 0xe2b000000001bc9000000000e0b0000000017d30000000014030000000016ce0000000015ec000000000f5f0000000012280000000009340000000016e70000000011e70000000017ec000000001b1b0000000014a7000000001647000000001447000000000b7b00000000111b000000001c2a 0xf03000000001c05000000000e3b0000000017e30000000014c30000000017ae0000000015fa000000000f5f0000000012b800000000097400000000178900000000128f0000000017f6000000001bbb0000000015250000000016d70000000014b3000000000b9b000000001193000000001c8a) 0xf03000000001c05000000000e3b0000000017e30000000014c30000000017ae0000000015fa000000000f5f0000000012b800000000097400000000178900000000128f0000000017f6000000001bbb0000000015250000000016d70000000014b3000000000b9b000000001193000000001c8a) (I i 42 0xf5d000000001c05000000000fc30000000017ed00000000153b0000000017c00000000016fa00000000104f0000000012b8000000000ac40000000019390000000013250000000017f6000000001bf100000000155500000000178b000000001513000000000d5b000000001265000000001ce4 0xfd5000000001c5f0000000010d100000000196700000000167b0000000018300000000016fa00000000104f0000000012d0000000000af10000000019b10000000013b50000000017f6000000001c710000000015e500000000190b00000000152f000000000d9100000000130d000000001d74))))) (I i 65 (I i 54 (I i 49 (I i 46 (I i 45 (I i 44 0x101b000000001d5f0000000011910000000019d70000000016970000000018480000000017cc00000000104f0000000012fa000000000c410000000019b1000000001433000000001970000000001ca10000000015fd00000000195f000000001535000000000dc1000000001337000000001d80 0x10fc000000001edf000000001191000000001ac70000000017370000000018e800000000184a00000000104f000000001420000000000c410000000019ed00000000159b0000000019d2000000001d19000000001657000000001a5f0000000016ee000000000dc1000000001445000000001e34) 0x10fc000000001edf000000001191000000001ac70000000017370000000018e800000000184a00000000104f000000001420000000000c410000000019ed00000000159b0000000019d2000000001d19000000001657000000001a5f0000000016ee000000000dc1000000001445000000001e34) (I i 48 (I i 47 0x1168000000001edf0000000011eb000000001b0300000000185d00000000197e00000000184a00000000108b0000000015a8000000000c56000000001a7d0000000015e30000000019d2000000001deb0000000016b7000000001bd90000000018e6000000000ddc0000000014a5000000001f42 0x11c8000000001f4f000000001257000000001ba500000000194d00000000197e00000000185a0000000011170000000015a8000000000c9e000000001a7d000000001763000000001a42000000001deb0000000016b7000000001c090000000018e6000000000df4000000001565000000001f42) 0x11c80000000020b7000000001257000000001ddc000000001a42000000001b3e0000000019560000000011170000000015a8000000000c9e000000001b13000000001763000000001b1a000000001f730000000017c5000000001dc20000000018e6000000000df4000000001565000000002092)) (I i 52 (I i 51 0x11c80000000020e7000000001257000000001ddc000000001a42000000001b6e00000000198600000000111b0000000015b8000000000c9e000000001b25000000001763000000001b3e000000001f930000000017d3000000001dc20000000018f2000000000df40000000015650000000020a2 0x13420000000021c70000000014df000000001e12000000001bf2000000001c94000000001a1600000000111b000000001678000000000ede000000001ba5000000001949000000001c2e00000000210d0000000018d3000000001dc2000000001a32000000000df400000000159b0000000020cc) (I i 53 0x13ff0000000022330000000014df000000001f20000000001e32000000001dd4000000001af600000000111b0000000017bc000000000ede000000001ce90000000019b2000000001d2e00000000228d00000000198700000000204a000000001bac000000000df400000000161900000000228c 0x14110000000022830000000015ff000000001f50000000001e32000000001e76000000001baa0000000011330000000019a2000000000f02000000001d550000000019dc000000001d2e0000000022c3000000001acb000000002062000000001c4e000000000ea800000000161f00000000230a))) (I i 60 (I i 57 (I i 56 0x150d0000000023fd0000000017bf000000002010000000001e62000000001ef6000000001c280000000011330000000019c6000000000f95000000001db7000000001aa0000000001d88000000002323000000001b110000000020aa000000001c6a000000000f110000000016ab00000000239a 0x150d0000000025650000000017bf000000002128000000001f16000000002070000000001e200000000011330000000019c6000000000f95000000001faf000000001aa0000000001ed8000000002509000000001d990000000021a6000000001c6a000000000f110000000016ab0000000024de) (I i 59 (I i 58 0x150d0000000025770000000017cb0000000021a0000000001f460000000020a0000000001e300000000011bf0000000019c6000000000f9500000000208f000000001b00000000001f18000000002659000000001df9000000002236000000001d2a000000000f290000000016cb00000000256e 0x15490000000026970000000018130000000021d8000000001f500000000021100000000020160000000011db000000001ae6000000000fa400000000210d000000001b6c0000000020c80000000026bb000000001e65000000002248000000001e1a000000000f4400000000172b0000000025c2) 0x1549000000002769000000001823000000002258000000001fe0000000002140000000002034000000001203000000001aec000000000fb8000000002119000000001bec0000000020d20000000026bb000000001e650000000022b8000000001e50000000000f5000000000178b000000002682)) (I i 63 (I i 62 (I i 61 0x1549000000002769000000001823000000002258000000001fe0000000002140000000002034000000001203000000001aec000000000fb8000000002119000000001bec0000000020d20000000026bb000000001e650000000022b8000000001e50000000000f5000000000178b000000002682 0x15910000000027990000000018630000000022ac00000000203a000000002164000000002134000000001203000000001aec000000000ff0000000002119000000001c580000000022520000000026eb000000001e65000000002336000000001e50000000000f9800000000181b000000002682) 0x16590000000027b700000000199e0000000022ca00000000203a00000000226400000000220c000000001254000000001b9400000000104a000000002149000000001d480000000022ca00000000280b000000001e9d000000002336000000001f14000000001004000000001933000000002722) (I i 64 0x16c500000000296700000000199e0000000023ea00000000207000000000226e000000002266000000001254000000001b940000000010920000000021c7000000001d4800000000236c00000000283d000000001fc30000000023b4000000001fbc0000000010ac00000000197b00000000277c 0x16c5000000002a1b00000000199e0000000025020000000021d80000000023a9000000002426000000001254000000001b940000000010920000000022c3000000001d480000000024bc00000000291e00000000213d0000000025f4000000001fbc0000000010ac00000000197b0000000028e4)))) (I i 76 (I i 71 (I i 68 (I i 67 (I i 66 0x16c5000000002a1b00000000199e0000000025020000000021d80000000023a9000000002426000000001254000000001b940000000010920000000022c3000000001d480000000024bc00000000291e00000000213d0000000025f4000000001fbc0000000010ac00000000197b0000000028e4 0x16c5000000002a63000000001a2500000000251000000000226e0000000024270000000024e600000000129c000000001bc4000000001092000000002413000000001d480000000025bc0000000029c00000000022ed0000000026c6000000001ffc0000000010ac00000000197b000000002950) 0x1705000000002a95000000001b4500000000263600000000236e0000000024370000000024e60000000012a8000000001c3c000000001146000000002443000000001f080000000025bc000000002a300000000023ad0000000026c60000000020140000000010d0000000001a3b000000002980) (I i 70 (I i 69 0x1840000000002bd5000000001b450000000027320000000023c200000000248700000000260c0000000012a8000000001c7b00000000114600000000258700000000213f0000000026b8000000002ac00000000024cd00000000270c00000000204a0000000010d0000000001c33000000002a00 0x1880000000002c2f000000001b450000000028820000000023e20000000024870000000026280000000012cc000000001ccb00000000114e0000000025e100000000213f0000000026b8000000002ac000000000251300000000282c000000002086000000001118000000001d33000000002a00) 0x1880000000002c2f000000001b450000000028820000000023e20000000024870000000026280000000012cc000000001ccb00000000114e0000000025e100000000213f0000000026b8000000002ac000000000251300000000282c000000002086000000001118000000001d33000000002a00)) (I i 74 (I i 73 (I i 72 0x18d4000000002c2f000000001b750000000028a000000000246000000000253b000000002628000000001304000000001d4b0000000011660000000026510000000021e70000000026b8000000002bb00000000025a30000000028fe000000002086000000001160000000001e2f000000002a00 0x18d4000000002d6a000000001b75000000002a5000000000261000000000265300000000280e000000001304000000001d4b00000000116600000000278c0000000021e70000000027c6000000002cf000000000271d0000000029ee000000002086000000001160000000001e2f000000002b68) 0x1910000000002d6a000000001b75000000002a5000000000262e00000000266500000000281a0000000014b4000000001e5900000000118a0000000027c80000000021e70000000027ea000000002cf60000000027d1000000002a340000000020e00000000011b4000000001e57000000002b76) 0x19c4000000002d94000000001cfd000000002a5000000000262e00000000269d00000000283e00000000166d000000001eb90000000011ec0000000027d6000000002273000000002820000000002d1e0000000027db000000002a340000000021280000000011fa000000001ebb000000002bb6)) (I i 81 (I i 79 (I i 78 (I i 77 0x19f5000000002e54000000001cfd000000002aaa0000000028140000000027ed00000000295e00000000166d000000001f130000000011ec0000000029160000000022b20000000029a0000000002df000000000299b000000002b780000000021a60000000011fa000000001ee5000000002cdc 0x1ad5000000002ed2000000001da5000000002c5a0000000028140000000028ed000000002a7e000000001689000000001f330000000012400000000029a6000000002312000000002a40000000002df00000000029eb000000002c380000000022260000000012f6000000002005000000002e5c) 0x1b65000000002f32000000001ddb000000002cd200000000284a00000000297d000000002b6e0000000016a200000000200b00000000125c000000002b8c000000002392000000002b12000000002e6e000000002b9b000000002c680000000022e600000000130e000000002075000000002ec8) (I i 80 0x1b7d000000003076000000001ddb000000002dd200000000285a000000002a0d000000002bc80000000016f2000000002089000000001268000000002b8c00000000239a000000002b48000000002ede000000002c0b000000002c6800000000234800000000137a0000000020bd000000002f18 0x1fc500000000343e0000000021770000000032fa000000002b580000000030390000000031e60000000019bc0000000024900000000014cc00000000302a0000000028e200000000302c0000000033ed000000002f01000000002fe80000000025ec00000000165000000000261f0000000034a9)) (I i 84 (I i 83 (I i 82 0x216f0000000039370000000025a100000000373e00000000313c000000003325000000003690000000001dca0000000027fe0000000018060000000034f0000000002bfc0000000033f20000000037770000000034190000000036d8000000002a1600000000189700000000285b0000000037ff 0x290b000000003f4d0000000029e3000000003de80000000034ec000000003cab000000003ce0000000001f4f000000002f20000000001c86000000003d5b0000000031f800000000386c000000003e83000000003996000000003c5f000000002eca000000001aef000000002d57000000003def) 0x2cdf0000000044eb000000002ce000000000418600000000392c0000000041e900000000440a00000000218000000000322b000000001dc00000000043ff000000003524000000003d72000000004417000000003e610000000042e90000000032e7000000001ba3000000002e2300000000419f) (I i 85 0x31280000000049ed000000002e4a000000004726000000003f380000000045c30000000047c200000000246c00000000357300000000203e0000000048d300000000389b000000004288000000004a45000000004353000000004996000000003757000000001f680000000033570000000046e3 0x32ea00000000500300000000307c000000004e160000000042dc000000004903000000004b2200000000266a0000000037f80000000022f2000000004d89000000003ab40000000046a200000000509f0000000048e1000000004dca000000003ad50000000022620000000035e0000000004bbb)))))) (I i 129 (I i 108 (I i 97 (I i 92 (I i 89 (I i 88 (I i 87 0x37f30000000055a700000000336d0000000051f8000000004882000000004d43000000004e9d000000002b25000000003ac200000000274c0000000051b4000000003f34000000004b07000000005487000000004d100000000053ae000000003d670000000025e60000000038e700000000507c 0x3a78000000005b69000000003560000000005670000000004dd2000000005359000000005538000000002d88000000004113000000002a440000000058100000000041420000000051f8000000005ac70000000053c2000000005770000000004205000000002946000000003c4f000000005754) 0x4004000000006065000000003774000000005cd600000000537c00000000572a000000005a0c00000000314e00000000450d000000002cae000000005bda0000000046460000000057c0000000005e1800000000581c000000005c95000000004507000000002cf50000000041e3000000005b60) (I i 91 (I i 90 0x43740000000062e100000000394800000000608e0000000058aa000000005a9c000000005eee00000000342e00000000484b000000002ea70000000060ce000000004b15000000005b800000000063b0000000005d060000000060f10000000048cc000000003068000000004456000000005f68 0x47a0000000006789000000003c2d00000000651c000000005bbc0000000060980000000066210000000037af000000004abc0000000032430000000065420000000050510000000061fd0000000068a60000000060ba00000000646f000000004bd80000000034d00000000048b80000000066a0) 0x4aa6000000006a21000000003d020000000068be0000000062600000000063dc000000006c47000000003aa0000000004d05000000003645000000006c10000000005181000000006760000000006c4c00000000676a000000006913000000004c4c0000000037c6000000004b550000000068d2)) (I i 95 (I i 94 (I i 93 0x513400000000704f000000003fd600000000702a00000000676a000000006d0000000000709f000000003e06000000005220000000003aef0000000070fe000000005812000000006b340000000073a7000000006cba000000006ddf000000005430000000003ade00000000529800000000712a 0x54280000000076d700000000417c000000007708000000006d64000000007250000000007567000000004006000000005789000000003c9a000000007482000000005a3e0000000070fa0000000077e500000000711e000000007335000000005855000000003d7a0000000056900000000075fa) 0x57bd000000007b0b000000004512000000007ade0000000073fd0000000078c000000000791a000000004396000000005a36000000003d4e000000007ace000000005d700000000075c2000000007ddc0000000076e000000000794b000000005b17000000003f2a000000005923000000007aa1) (I i 96 0x5a4d0000000082070000000048a1000000007ed20000000078cf000000007ee20000000080d100000000446a000000005d6e000000003f3e000000007ed5000000005f50000000007b1b0000000082a4000000007bc2000000007dc7000000005e33000000004188000000005a850000000080cb 0x5df1000000008539000000004afb0000000083c8000000007f7c0000000082d80000000083470000000045960000000060a500000000402e0000000081850000000061f2000000007ded000000008658000000007e9200000000844b0000000062e50000000043ff000000005f36000000008497))) (I i 103 (I i 100 (I i 99 (I i 98 0x6153000000008d1d000000004e57000000008c1b00000000846a0000000087c000000000899300000000477a00000000673b0000000042860000000088810000000065e9000000008563000000008ed000000000864a000000008927000000006a45000000004633000000006372000000008d39 0x65980000000092a9000000005199000000008fbf000000008b3a000000008a71000000008fe90000000049ae00000000699700000000441e000000008db7000000006c4f0000000089a30000000092d0000000008b86000000008e2b000000006c440000000048250000000068ed0000000090a3) 0x681f00000000987100000000546f0000000093c9000000008e94000000008fc1000000009485000000004cda000000006c650000000046ae000000009413000000006e84000000008e0100000000975800000000914f000000009397000000006f60000000004a3b000000006b98000000009657) (I i 102 (I i 101 0x6cc3000000009ce10000000058d7000000009758000000009298000000009623000000009889000000004e1e00000000704c000000004a6a00000000976b00000000744600000000944f000000009df100000000951100000000974b0000000073a1000000004da100000000703e000000009b47 0x6e9b00000000a0c1000000005c77000000009c3500000000977c000000009915000000009c8b00000000504a00000000730e000000004b62000000009bc70000000077ac0000000098ad00000000a07300000000991f000000009ccd00000000757b000000004ffe0000000072c6000000009e2b) 0x742300000000a74300000000602400000000a207000000009e0900000000a04d00000000a22f00000000528f000000007914000000004eb200000000a257000000007e3c000000009ea100000000a8b500000000a01d00000000a162000000007b110000000052f200000000789200000000a489)) (I i 106 (I i 105 (I i 104 0x75bb00000000ad1d0000000061ff00000000a82900000000a2bb00000000a4d300000000a87d00000000562e000000007bef000000004fe200000000a8300000000080d000000000a4e700000000ad4100000000a60c00000000a6a6000000007d9b000000005464000000007baa00000000a9cf 0x795600000000b32100000000637100000000aebf00000000a84c00000000aa9b00000000ad130000000057de0000000081770000000053f800000000acfe0000000084c000000000a92300000000b13900000000abd400000000ac6500000000818f00000000575000000000805800000000ae31) 0x7b2f00000000b87300000000661900000000b58000000000acbc00000000b0ed00000000b25f000000005b340000000084fd00000000572c00000000b26200000000872c00000000ad8f00000000b64f00000000b01200000000b043000000008442000000005bba00000000830700000000b355) (I i 107 0x7e1d00000000bca30000000068bf00000000b98400000000b2ce00000000b44700000000b713000000005f6900000000883700000000596a00000000b732000000008bad00000000b1d400000000bb0e00000000b49600000000b828000000008744000000005fca0000000086f000000000b730 0x81f000000000c1cf000000006b3000000000bee600000000b61a00000000bcd900000000bd8600000000625a000000008d6f000000005c9a00000000bf5c000000008de200000000b74e00000000c0b400000000b96000000000bd1a000000008b550000000064ca00000000898a00000000bc06)))) (I i 119 (I i 114 (I i 111 (I i 110 (I i 109 0x88e400000000c5bb000000006ca600000000c3d600000000ba2700000000c0ea00000000c1940000000066500000000090d70000000060d700000000c49c00000000939a00000000bb6a00000000c44000000000bc6000000000c453000000008f9b0000000067f9000000008d3e00000000bf67 0x8beb00000000c98f000000006e6000000000c80400000000bee100000000c4c600000000c5ba0000000067b40000000094fc00000000642800000000c9e40000000096d400000000c06200000000c97a00000000c1b200000000c98f00000000940b000000006b3400000000912300000000c479) 0x911f00000000ce530000000070ae00000000cd5e00000000c22d00000000c89c00000000cb24000000006d6f0000000097b10000000068b800000000ce2b000000009a5200000000c60600000000d0a000000000c6f100000000cc61000000009724000000006f3c0000000095e300000000ca35) (I i 113 (I i 112 0x940c00000000d36600000000735100000000d0dc00000000c78b00000000cb2800000000d02d000000006fb40000000098a7000000006ac800000000d415000000009ccc00000000ca9700000000d38400000000cb2d00000000d2170000000098750000000072ca00000000971300000000cdc1 0x9ac100000000d8700000000076c100000000d78100000000cca100000000d2cf00000000d5130000000073da00000000a0c6000000006eba00000000d8cb00000000a2a300000000d00700000000dc3700000000d0b300000000d6d1000000009f7a000000007822000000009d9c00000000d663) 0x9ed900000000dff60000000077bd00000000de1700000000d21d00000000d7cb00000000d9f100000000767600000000a5670000000071eb00000000dc1700000000a53f00000000d6dd00000000e03500000000d50700000000db5900000000a4440000000079ec00000000a15000000000dbf7)) (I i 117 (I i 116 (I i 115 0xa25c00000000e400000000007b9200000000e1ab00000000d99500000000dca600000000df1e00000000798300000000a77300000000741900000000e1f500000000aa0300000000da9a00000000e65400000000da5b00000000e15900000000a6c9000000007a9600000000a40d00000000e094 0xa47000000000ea52000000007fa100000000e63900000000ddb700000000e20600000000e54f000000007c8600000000a9ff0000000076a700000000e71100000000aba300000000e12400000000ea9600000000de8600000000e58900000000a99d000000007bc600000000a5c500000000e6e2) 0xa93e00000000ed000000000083ef00000000eb9400000000e5c400000000e61400000000e92f000000007e9e00000000aeb20000000079e500000000eabf00000000aeac00000000e45c00000000ee8000000000e2ae00000000eb6f00000000acba000000007e3300000000aa3800000000e9ea) (I i 118 0xac4a00000000f39e00000000878300000000f0b100000000ea8e00000000ed5a00000000eebf00000000817e00000000b2ea000000007c9300000000efdf00000000b1fd00000000e9b800000000f3a200000000e9a200000000f0db00000000b2fc00000000824d00000000adb500000000f062 0xb22900000000f824000000008a4500000000f70100000000f0a800000000f15000000000f43700000000845a00000000b59b000000007ef500000000f4d900000000b62900000000efea00000000f70c00000000eec000000000f6b900000000b5dc00000000849100000000b37600000000f4b7))) (I i 124 (I i 122 (I i 121 (I i 120 0xb4fd00000000fb08000000008d0b00000000fb0500000000f5e600000000f70a00000000f86500000000866400000000b82300000000816b00000000fb2800000000b89c00000000f4de00000000fb7200000000f53a00000000fa7100000000b87600000000861500000000b5ab00000000f8af 0xba2f00000000ff58000000008f6f00000000ffee00000000f94c00000000fd4300000000fdf100000000896a00000000bc2b00000000849000000000fe6600000000bc9e00000000f93a0000000100c500000000f93200000000fe4f00000000bc740000000087db00000000bacb00000000ff01) 0xbc5300000001030a0000000092d500000001042e00000000fede0000000100770000000100ab000000008c3400000000be690000000087ce0000000101ae00000000bde400000000fcd200000001031100000000fd3a0000000103df00000000bf6e000000008a4900000000bd810000000101eb) (I i 123 0xc2d3000000010b2e00000000989a000000010dce0000000104b50000000106790000000105fd000000008fe800000000c551000000008bba0000000109ab00000000c58000000001045e000000010c0700000001051900000001095800000000c7d0000000008f4100000000c4a9000000010bcd 0xc4c3000000011275000000009bba000000011138000000010ab5000000010b05000000010d6d00000000940500000000c88d000000008d58000000010f5400000000c998000000010aa4000000011247000000010a33000000010e1400000000ca070000000090f900000000c7f100000001110f)) (I i 127 (I i 126 (I i 125 0xc93b000000011809000000009d3e000000011626000000010f580000000110a90000000111dd00000000959100000000cd0d000000008f9600000001148a00000000cd2a000000010e2e000000011701000000010e790000000114e800000000ce1f00000000937500000000cc64000000011719 0xcb8a000000011d23000000009ef4000000011a510000000113b80000000116a700000001161d00000000996d00000000d02c0000000091920000000118a800000000cff80000000113fa000000011d9900000001131500000001199200000000d1d300000000960700000000cec1000000011bb7) 0xcef600000001220500000000a208000000011eb3000000011991000000011a92000000011a66000000009c8b00000000d246000000009696000000011d5f00000000d4bb0000000118d800000001217200000001165e000000011f4f00000000d491000000009a2b00000000d2ab000000011f42) (I i 128 0xd1e700000001285d00000000a65f0000000122a7000000011f2f000000012064000000012142000000009e7a00000000d6c9000000009b3e0000000123bf00000000d91a000000011ea700000001289a000000011e2200000001244500000000d932000000009cbb00000000d4a4000000012522 0xd593000000012d2300000000a84f00000001291900000001240600000001245b0000000125ca00000000a06600000000d93b000000009eab00000001280900000000debe000000012379000000012d060000000123b000000001295500000000dc8200000000a05a00000000da4c0000000128cd))))) (I i 151 (I i 140 (I i 135 (I i 132 (I i 131 (I i 130 0xd91c0000000130ce00000000a99f000000012f8900000001287e0000000129e1000000012a3800000000a34600000000de9700000000a151000000012d2d00000000e1b20000000127d3000000013124000000012992000000012d9100000000e0fd00000000a3fd00000000de9f000000012de5 0xdd6400000001349600000000ac3c000000013483000000012b460000000130e100000001317100000000a73000000000e20d00000000a3b500000001322d00000000e73c000000012d52000000013700000000012d730000000131dd00000000e2a200000000a76900000000e37700000001329d) 0xde8f00000001391300000000af450000000137d300000001312a0000000133cd0000000136a200000000aa0900000000e3a400000000a76b00000001378300000000ea2900000001322e000000013a8a0000000133c30000000138cd00000000e4cb00000000aabd00000000e5650000000135f3) (I i 134 (I i 133 0xe66a000000013f2900000000b1e9000000013fd7000000013494000000013e70000000013c5c00000000ad7d00000000ec8800000000ac5d000000013e2700000000effa0000000136420000000141980000000137db000000013d0700000000eac900000000ae1d00000000eb61000000013c46 0xeade0000000144d800000000b44300000001450d0000000138d40000000143ae0000000141be00000000ae5300000000f0f200000000ae6700000001430700000000f356000000013ab800000001472c000000013aad00000001439100000000f06000000000af6500000000ec8d000000013ff6) 0xee400000000149da00000000b730000000014945000000013f6e0000000148b10000000145fe00000000b33a00000000f36100000000af350000000148ef00000000f641000000014030000000014cd3000000014137000000014b6000000000f34800000000b11100000000f104000000014650)) (I i 138 (I i 137 (I i 136 0xefba00000001505400000000ba07000000014e9f000000014312000000014bf1000000014ab800000000b48900000000f57d00000000b0a9000000014de000000000f7f10000000145d900000001532d00000001470d000000014f9400000000f66000000000b37f00000000f36c000000014b28 0xf49f0000000155f800000000bee100000001539700000001496400000001505d000000014cce00000000b73d00000000f99f00000000b3ec0000000150a200000000fc2400000001498100000001576b000000014a210000000155e500000000f9f000000000b59200000000f5fd000000014f92) 0xf73c000000015bd200000000c16d000000015871000000014eb400000001567300000001527400000000b85d00000001011900000000b6410000000156b600000000fe7a000000015051000000015dab0000000150790000000159a700000000ff1e00000000b75a00000000f9b000000001566a) (I i 139 0xfcda0000000160ce00000000c567000000015e6b000000015490000000015a230000000157f400000000ba0100000001041a00000000b7b5000000015b2e000000010279000000015785000000016106000000015551000000015ecf00000001019f00000000b9c800000000ffcb000000015a29 0xff9c0000000164e300000000c7f500000001618d0000000159be000000015d95000000015d3000000000be7c00000001065c00000000b8db00000001618e00000001068d000000015bb100000001669e000000015bd200000001632b00000001044d00000000bbd20000000101da000000015e31))) (I i 146 (I i 143 (I i 142 (I i 141 0x1043a00000001698b00000000cb61000000016663000000015d300000000163140000000162fa00000000bfde00000001099500000000bb0000000001657a000000010c35000000016113000000016b50000000015f240000000166bb0000000107e000000000bef000000001066600000001643c 0x1077c000000016bb600000000ccd5000000016b6e0000000163d40000000166580000000167b400000000c45e000000010d0700000000be2c000000016ab0000000010da90000000164df000000016ef600000001640c000000016b5f0000000109f200000000c17400000001096800000001666e) 0x10d3c0000000171e400000000d0a2000000017116000000016837000000016e1c000000016d2c00000000c6f200000001111100000000c1740000000170d2000000011359000000016949000000017558000000016b230000000170db00000001100200000000c4b0000000011034000000016dda) (I i 145 (I i 144 0x10fe800000001778700000000d33b0000000176b4000000016e3100000001736c00000001735c00000000c98a00000001145e00000000c1fa0000000175b00000000115350000000170a700000001799600000001711600000001763100000001138500000000c6860000000113ac0000000172aa 0x11402000000017bbb00000000d4a9000000017c5200000001752e0000000179000000000176c000000000cc5a00000001186200000000c440000000017a900000000119cc0000000174e7000000017dfa0000000175c4000000017b6300000001173500000000c9aa0000000117490000000176e2) 0x116ef00000001817900000000d6d500000001817a000000017a00000000017f22000000017c7e00000000ce64000000011c5a00000000c7cf000000017e76000000011bc10000000179a70000000182c2000000017a78000000017fdf000000011b0e00000000cd5c0000000118e1000000017d0c)) (I i 149 (I i 148 (I i 147 0x11a200000000184ab00000000d7af000000018504000000017fcd0000000183ad0000000180bb00000000d0d4000000011ee400000000cab700000001821a000000011f0e000000017dde000000018565000000017eb1000000018590000000011e7800000000d1bc000000011d850000000180d8 0x11d4c000000018bd500000000d9dc000000018c6c0000000184bb00000001889500000001874200000000d37400000001247e00000000ce7f000000018a4800000001229f00000001859c000000018ddd00000001869f000000018a6c0000000124d000000000d4ac00000001215800000001897a) 0x1226000000001916100000000dbce000000019046000000018bba000000018b87000000018c5800000000d78e00000001280c00000000d20c000000018f180000000129830000000189300000000191e4000000018b2d000000018fce0000000127b600000000d8de000000012700000000018da1) (I i 150 0x125b70000000195ce00000000dd680000000194b6000000018f140000000190d70000000190be00000000da1e000000012c6f00000000d5dd00000001945e000000012c0e000000018d4600000001966c000000018fb500000001953a000000012ba100000000dbd1000000012a0e000000019355 0x12a49000000019a3e00000000e09500000001982400000001939c00000001975f0000000195b600000000dc82000000012f3e00000000d9d50000000198050000000130f20000000194fd000000019c7a0000000193ff0000000198b2000000012f0b00000000e009000000012eea0000000198e9)))) (I i 162 (I i 157 (I i 154 (I i 153 (I i 152 0x12bce000000019da300000000e33c000000019be6000000019880000000019a51000000019ace00000000de00000000012fd200000000dbf3000000019d990000000133fd000000019a9c000000019efc000000019975000000019e34000000012ff500000000e34b00000001310f000000019bcd 0x1319b00000001a42500000000e6a400000001a251000000019e8000000001a21e000000019ff400000000e25200000001377300000000e02d00000001a293000000013bfd000000019f7000000001a87a000000019f3f00000001a27a00000001369000000000e7b00000000136c900000001a35a) 0x1339b00000001ab2c00000000e7e600000001a91f00000001a33200000001a6a400000001a5b200000000e4b4000000013b9200000000e20500000001a673000000013f0100000001a47e00000001ad0600000001a49500000001a7be000000013b0000000000ea38000000013a5900000001a8a0) (I i 156 (I i 155 0x1371300000001b13000000000eadb00000001ae7d00000001aa0b00000001ac6f00000001aabd00000000e87d000000013f4500000000e44d00000001abed0000000141ee00000001a90900000001b24400000001abc900000001add3000000013dab00000000ebce000000013e5f00000001adf6 0x138c500000001b78200000000ee0a00000001b37700000001ae7b00000001b2c100000001b19800000000ea6100000001429500000000e6eb00000001b19900000001443000000001af3900000001b75a00000001b0fc00000001b1b1000000013fb300000000eeb20000000140c300000001b31a) 0x13bc800000001bbb200000000f2a800000001b80200000001b5a100000001b61900000001b51800000000ec710000000146ee00000000e7f400000001b52700000001489d00000001b1b700000001bb2e00000001b48c00000001b9bc00000001437a00000000f10600000001445b00000001b74c)) (I i 160 (I i 159 (I i 158 0x13fef00000001c1e000000000f6ac00000001bdd900000001b8ed00000001beab00000001bb6a00000000ee3d000000014c8c00000000ea9f00000001bcf7000000014b2900000001b70300000001c0d400000001b8ea00000001beae00000001486600000000f4b400000001477c00000001bc22 0x1469b00000001c5cc00000000fa2600000001c26f00000001bda500000001c33c00000001c11000000000f12e000000014f2e00000000ed7d00000001c2cd0000000150ea00000001bc5f00000001c43900000001bc5000000001c4b0000000014b5f00000000f62a000000014a2200000001bf55) 0x1495a00000001cabd00000000fd4400000001c5ef00000001c25f00000001c71800000001c5a200000000f40f00000001520600000000f01900000001c9ac0000000153ac00000001c28900000001c97300000001c22900000001c9ec000000014e6700000000f806000000014d8200000001c467) (I i 161 0x14f4e00000001cf810000000100dc00000001cb8400000001c65f00000001cb1f00000001c9ca00000000f78d00000001557400000000f37d00000001cd7e0000000157a800000001c73900000001d01300000001c71900000001cd2400000001528e00000000fbb400000001527e00000001c9d6 0x1528c00000001d46c0000000103f600000001cf9d00000001cbbd00000001cdab00000001cd3c00000000fb430000000157ea00000000f4e900000001d1a0000000015a9400000001cb4300000001d2f700000001cac500000001d2da0000000155d400000000fe2600000001542800000001cd62))) (I i 167 (I i 165 (I i 164 (I i 163 0x157f000000001d97600000001089b00000001d4b300000001d0ff00000001d50100000001d2d000000000fe1f000000015e0200000000f8a500000001d713000000015f8400000001d13100000001da2b00000001d1e100000001d782000000015b4a000000010366000000015a3400000001d5a0 0x15ba800000001df87000000010a6200000001d9dd00000001d67b00000001d9fd00000001d94600000001022a0000000161b000000000fad900000001dbee00000001619000000001d9cf00000001de2900000001d7f900000001dc0a000000015f06000000010474000000015d5000000001db34) 0x1602700000001e391000000010cd200000001df0900000001dce900000001dd8d00000001dd8800000001040e0000000164d400000000feb700000001e08c0000000166f500000001dd1700000001e34f00000001dca100000001e14300000001635200000001071900000001605300000001dfb6) (I i 166 0x1627700000001e9d5000000010f9c00000001e4fc00000001e10b00000001e2ed00000001e3200000000107de0000000168650000000102c600000001e57a0000000168d400000001e24700000001e79100000001e09100000001e5730000000166470000000108f300000001624d00000001e604 0x1678e00000001ec8300000001121f00000001e91600000001e7d000000001e64200000001e896000000010b58000000016b8700000001081a00000001e9c3000000016b6e00000001e6b300000001ebd300000001e5fb00000001ea5f000000016855000000010cb300000001667a00000001e976)) (I i 170 (I i 169 (I i 168 0x16a2800000001f1d700000001150b00000001ede400000001ec9a00000001ed8800000001ee6e000000010f85000000016e78000000010c1a00000001ef19000000016e4a00000001ed0400000001f0f500000001ed3700000001efcb000000016d4400000001116b0000000169bb00000001efee 0x16fc800000001f65d00000001160500000001f56600000001f2b000000001f1be00000001f2d200000001146500000001722800000001108f00000001f2f30000000171e600000001f19e00000001f4a600000001f1bf00000001f49e0000000170d80000000114d200000001700300000001f3b0) 0x1730600000001f9020000000117f300000001f9e800000001f7ee00000001f77800000001f6b80000000115f100000001755b00000001142800000001f8010000000174f300000001f63800000001f90c00000001f6cd00000001f8560000000174920000000116e80000000172df00000001f7a8) (I i 171 0x177d800000001fd52000000011a4800000001fddc00000001fb4800000001fda600000001fcdf000000011a8f00000001787300000001188800000001fc2a0000000178d700000001fbd600000001fe8e00000001fb3a00000001fb4a0000000177e10000000119bc00000001771500000001fdf0 0x179940000000200da000000011cc40000000200da0000000200da0000000200da0000000200da000000011cc4000000017994000000011cc40000000200da0000000179940000000200da0000000200da0000000200da0000000200da000000017994000000011cc40000000179940000000200da))))))
noncomputable def tier_T3a:KnotTier:=⟨3,172,20,xs_T3a,knot_T3a,ceilKnot_T3a,cum_T3a,cap3WithInv inv1000 inv125⟩
end H3Tables
namespace H3K9
open H3Core H3Tables
def l_9_T1_0:List CertItem:=[B 9000 700 2,B 90000 700 2,B 900000 700 2,B 3500000 7000 2,W 2500000 12 18529 16 [1300000,1100000],W 750000 6 2100 16 [690000],W 350000 24 7000 64 [240000,42500],W 400000 12 700 32 [297000,3420,98580],W 300000 24 2100 64 [190000,9900,7240,91860],W 100000 12 2100 64 [99000,990],W 50000 6 700 8 [48000],W 50000 24 21001 64 [49000],B 200000 700 8,W 400000 6 2100 32 [390000],W 200000 24 21915 32 [190000,9900],B 50000 700 16,W 50000 24 22032 64 [49000],B 50000 700 16,B 20000 2100 16,B 10000 2100 64,B 10000 22127 64,B 5000 700 16,B 2000 2100 16,B 1000 2100 64,B 1000 22142 64,B 500 700 16,B 200 2100 16,B 100 2100 64,B 100 7000 64,B 50 700 16,B 20 2100 16,B 10 2100 64,B 10 7000 64,B 5 700 16,B 3 2100 64,B 1 7000 64]
def l_9_T1_1:List CertItem:=[S 22143 256 []]
def l_9_T2b_0:List CertItem:=[B 900 25 4,B 9000 25 4,B 90000 25 2,B 350000 250 2,B 250000 250 2,B 150000 741 4,B 70000 768 16,B 40000 75 8,B 20000 75 8,B 10000 75 4,B 10000 75 32]
def l_9_T2a_0:List CertItem:=[B 900 67 4,B 9000 67 4,B 90000 67 2,B 350000 670 2,W 250000 12 1787 16 [182000],W 75000 12 201 16 [38000],W 35000 6 201 16 [29000],B 40000 201 8,W 30000 6 201 16 [29000],W 10000 12 67 16 [7900,301,1699],W 10000 12 2011 64 [9900],B 20000 67 16,W 20000 12 67 32 [17800],W 20000 12 201 64 [19800],B 20000 670 32,W 10000 6 201 16 [9900],W 10000 12 201 64 [9900]]
def l_9_T3b_0:List CertItem:=[B 900 87 4,B 9000 87 4,B 90000 87 2,B 350000 870 2,W 250000 24 2321 32 [108000,27600,13400,990,148,78862,20000],W 75000 24 261 32 [36000,22000,3440,8600],B 15000 261 16,W 20000 24 261 32 [9200,790,11],W 40000 24 87 32 [28800,2370],W 30000 12 261 32 [22100,7800],W 10000 24 87 32 [8900,1000],W 10000 24 2611 64 [9900],B 20000 87 16,W 20000 24 87 32 [15800,2060,1940],W 10000 12 87 32 [8900],W 5000 3 87 16 [4800],W 5000 12 870 64 [4900,99],B 10000 261 16,W 10000 24 2749 64 [8900,884],B 5000 87 16,W 2000 12 87 32 [1800],W 1000 12 261 16 [990],B 2000 870 128,W 5000 6 87 32 [3800,960],W 2000 3 261 16 [1900],W 1000 24 261 128 [990],B 1000 261 16,W 500 3 87 16 [480],B 200 261 16,B 100 261 128,B 100 261 16,B 50 87 16,B 20 261 16,B 10 261 128,B 10 261 16,B 5 261 16,B 3 261 128,B 1 2765 64,S 2765 256 [(778,[Q 2,Q 127,Q 193,(L 20399 7 [Q 2,Q 7,Q 31,Q 47],1)])]]
def l_9_T3a_0:List CertItem:=[B 900 172 4,B 9000 172 4,B 90000 172 2,B 350000 1720 2,B 50000 172 4,B 50000 172 4,W 50000 24 1720 32 [43400,6500],B 50000 172 8,B 20000 172 8,W 30000 24 516 32 [25200,4700],W 30000 3 172 16 [26000],W 45000 24 1720 64 [28000,1980,568,11052],W 5000 12 1720 64 [4900],W 10000 6 516 32 [9900],W 5000 6 172 16 [3900,800],W 2000 6 172 32 [990,18],B 1000 516 64,B 1000 516 16,B 500 172 16,W 200 3 172 16 [180],B 100 516 32,B 100 516 16,B 50 172 16,W 20 3 172 16 [18],B 10 516 32,B 10 516 16,B 5 172 16,B 3 516 64,B 1 1720 256,S 4916 256 [(976,[(P 2,3),Q 1297,(L 77101 7 [(P 2,2),Q 3,(P 5,2),Q 257],1)])],B 10000 172 4,W 40000 6 516 16 [38000],W 10000 6 172 16 [9900],W 20000 24 1720 64 [12400,7500],W 10000 24 1720 64 [8900,1000],W 5000 6 172 16 [4800],W 2000 3 516 32 [1900],B 1000 516 32,W 1000 24 516 32 [890,108],W 500 3 172 16 [490]]
def l_9_T3a_1:List CertItem:=[B 200 516 32,B 100 516 32,W 100 24 516 64 [98],W 50 3 172 16 [49],B 20 516 32,B 10 516 64,B 10 5160 128,B 5 516 16,B 3 5160 256,S 5160 256 [(988,[(P 2,2),Q 7,Q 1471,(L 21851 6 [Q 2,(P 5,2),Q 19,Q 23],1)])],S 5161 256 [(976,[(P 2,3),Q 3,Q 43,(P 71,2),Q 173]),(998,[Q 2,Q 31,(L 14516129 3 [(P 2,5),(P 11,2),Q 23,Q 163],1)]),(988,[(P 2,2),Q 3,Q 37,Q 157,(L 12911 23 [Q 2,Q 5,Q 1291],1)])],W 20000 12 172 32 [19800],W 20000 24 516 32 [17000,2800],W 10000 12 516 32 [9600,390],W 5000 24 172 32 [3800,900],W 2000 24 172 64 [920,84],W 1000 24 516 32 [980],W 1000 24 172 64 [890],B 500 172 32,W 200 24 172 32 [98,2],W 100 24 516 32 [99],W 100 24 172 32 [89],B 50 172 32,B 20 516 32,B 10 516 128,B 10 516 32,B 5 516 32,B 3 1720 128]
def l_9_T3a_2:List CertItem:=[S 5330 256 [(976,[(P 2,10),Q 17,(L 55147 5 [Q 2,Q 3,Q 7,Q 13,Q 101],1)])],S 5330 256 [(976,[(P 2,3),(P 3,2),Q 13,(L 1025641 19 [(P 2,3),(P 3,2),Q 5,Q 7,Q 11,Q 37],1)])],W 10000 12 1720 32 [9900],W 5000 3 172 32 [4800],W 2000 3 516 32 [1900],W 1000 12 5431 128 [990],W 1000 6 1720 32 [990],W 500 12 172 16 [380,56],W 200 3 516 32 [190],W 100 12 5434 64 [99],W 100 24 516 64 [99],W 50 12 172 16 [39,8],W 20 3 516 32 [19],B 10 5434 64,B 10 516 256,B 5 516 32,B 3 5434 128]
def l_9_T3a_3:List CertItem:=[S 5434 256 [(976,[(P 2,8),Q 11,(L 348011 2 [Q 2,Q 5,Q 13,Q 2677],1)]),(996,[(P 2,2),Q 3,Q 23,(L 3550721 3 [(P 2,9),Q 5,Q 19,Q 73],1)]),(998,[Q 2,Q 11,(L 44545409 3 [(P 2,7),(L 348011 2 [Q 2,Q 5,Q 13,Q 2677],1)],1)])],S 5434 256 [(976,[(P 2,3),(L 122499997 2 [(P 2,2),Q 3,(L 10208333 2 [(P 2,2),Q 1559,Q 1637],1)],1)]),(996,[(P 2,2),Q 131,(L 1870229 2 [(P 2,2),(L 467557 2 [(P 2,2),Q 3,Q 47,Q 829],1)],1)]),(998,[Q 2,Q 3,Q 53,(L 3081761 3 [(P 2,5),Q 5,Q 11,Q 17,Q 103],1)])],W 5000 6 172 16 [4900],B 2000 516 32,W 1000 6 516 64 [990],W 1000 12 516 128 [990],W 500 3 172 16 [490],B 200 516 32,B 100 516 64,W 100 24 516 64 [99],W 50 3 172 16 [49],B 20 516 32,B 10 516 128,B 10 1720 128,B 5 172 32,B 3 1720 64,B 1 5450 256]
def l_9_T3a_4:List CertItem:=[S 5450 256 [(998,[Q 2,Q 13,Q 17,Q 929,Q 2411]),(988,[(P 2,2),Q 3,Q 61,(L 1352459 2 [Q 2,Q 19,(L 35591 17 [Q 2,Q 5,Q 3559],1)],1)]),(888,[(P 2,4),Q 1451,(L 42643 2 [Q 2,(P 3,2),Q 23,Q 103],1)])],W 5000 3 516 32 [4900],W 1000 24 1720 128 [990],W 1000 6 516 32 [990],W 500 3 172 16 [470],B 200 516 32,W 100 24 1720 256 [99],B 100 516 64,W 50 3 172 16 [48],B 20 516 32,B 10 1720 256,B 10 516 64,B 5 516 16,B 3 1720 256,S 5463 256 [(998,[Q 2,(L 498999499 2 [Q 2,Q 3,Q 31,(L 2682793 5 [(P 2,3),(P 3,2),Q 7,Q 5323],1)],1)])]]
def l_9_T3a_5:List CertItem:=[S 5463 256 [(976,[(P 2,3),Q 277,(L 450361 11 [(P 2,3),(P 3,4),Q 5,Q 139],1)]),(996,[(P 2,2),Q 7,Q 1297,(L 27481 7 [(P 2,3),Q 3,Q 5,Q 229],1)]),(998,[Q 2,Q 3,Q 71,(L 2342723 2 [Q 2,Q 67,(L 17483 2 [Q 2,Q 8741],1)],1)])],B 500 172 16,B 200 516 16,B 100 516 32,B 100 516 64,B 50 172 16,W 20 3 516 16 [19],B 10 516 64,B 10 516 64,B 5 172 32,B 3 516 64,B 1 5464 64,S 5464 256 [(998,[Q 2,(L 499499999 11 [Q 2,Q 499,(L 500501 14 [(P 2,2),(P 5,3),Q 7,Q 11,Q 13],1)],1)]),(988,[(P 2,2),Q 3,Q 7,Q 3191,Q 3727])],W 500 12 516 16 [390,49],W 200 3 1720 256 [180],W 50 3 172 16 [48],B 20 516 32,B 10 1720 256,B 10 516 64,B 5 516 16,B 3 1720 256]
def l_9_T3a_6:List CertItem:=[S 5466 256 [(976,[(P 2,6),Q 11,(L 1420169 3 [(P 2,3),Q 167,Q 1063],1)]),(996,[(P 2,2),Q 3,Q 7,Q 53,Q 71,Q 3163]),(998,[Q 2,Q 11,Q 313,(L 145193 3 [(P 2,3),(L 18149 2 [(P 2,2),Q 13,Q 349],1)],1)])],S 5466 256 [(976,[(P 2,3),Q 7,(L 17853571 22 [Q 2,(P 3,2),Q 5,Q 7,Q 17,Q 1667],1)]),(996,[(P 2,2),Q 13,Q 67,Q 347,Q 827]),(998,[Q 2,Q 3,Q 29,(L 5745977 3 [(P 2,3),Q 73,Q 9839],1)])],B 50 172 16,B 20 516 16,B 10 516 32,B 10 516 64,B 5 172 16,B 3 516 64,B 1 5466 64]
def l_9_T3a_7:List CertItem:=[S 5466 256 [(998,[Q 2,Q 79,Q 239,(L 26479 3 [Q 2,(P 3,2),Q 1471],1)])],W 50 6 516 16 [39,8],W 20 3 1720 64 [18],B 5 516 16,B 3 1720 256,S 5466 256 [(998,[Q 2,Q 17,Q 79,(L 372293 2 [(P 2,2),Q 163,Q 571],1)])]]
def l_9_T3a_8:List CertItem:=[S 5466 256 [(976,[(P 2,3),(L 124997497 5 [(P 2,3),Q 3,Q 13,Q 167,Q 2399],1)]),(996,[(P 2,2),Q 41,(L 6097439 19 [Q 2,Q 23,Q 41,Q 53,Q 61],1)]),(998,[Q 2,Q 3,Q 941,(L 177113 5 [(P 2,3),(P 13,2),Q 131],1)])],B 5 172 16,B 3 516 32,B 1 5466 64,S 5466 256 [(998,[Q 2,Q 7,Q 23,Q 1087,Q 2857]),(988,[(P 2,2),Q 3,Q 19,Q 167,(L 26263 3 [Q 2,(P 3,2),Q 1459],1)])],B 5 516 32,B 1 1720 64]
def l_9_T3a_9:List CertItem:=[S 5466 256 [(976,[(P 2,4),Q 11,Q 67,Q 137,Q 619]),(996,[(P 2,2),Q 3,(L 83333083 2 [Q 2,Q 3,Q 7,Q 17,Q 127,Q 919],1)]),(998,[Q 2,(P 7,2),(P 11,2),(P 13,2),Q 499])],S 5466 256 [(976,[(P 2,3),(L 124999747 2 [Q 2,Q 3,Q 19,(L 1096489 17 [(P 2,3),(P 3,2),Q 97,Q 157],1)],1)]),(996,[(P 2,2),Q 499,(L 501001 11 [(P 2,3),Q 3,(P 5,3),Q 167],1)]),(998,[Q 2,Q 3,Q 157,(L 1061569 7 [(P 2,6),(P 3,2),Q 19,Q 97],1)]),(988,[(P 2,2),Q 11,Q 239,(L 95093 2 [(P 2,2),(L 23773 5 [(P 2,2),Q 3,Q 7,Q 283],1)],1)])]]
def l_9_T3a_10:List CertItem:=[S 5466 256 [(976,[(P 2,9),Q 3,Q 653,Q 997]),(996,[(P 2,2),Q 29,Q 97,(L 88873 15 [(P 2,3),Q 3,Q 7,(P 23,2)],1)]),(998,[Q 2,(L 499999499 6 [Q 2,Q 29,Q 97,(L 88873 15 [(P 2,3),Q 3,Q 7,(P 23,2)],1)],1)]),(988,[(P 2,2),Q 3,Q 1433,(L 58153 10 [(P 2,3),Q 3,Q 2423],1)]),(896,[(P 2,4),Q 13,(L 4807687 21 [Q 2,Q 3,Q 13,(L 61637 2 [(P 2,2),Q 19,Q 811],1)],1)]),(888,[(P 2,3),Q 7,Q 17,Q 107,Q 9817]),(776,[(P 2,3),Q 7,Q 1367,(L 13063 5 [Q 2,Q 3,Q 7,Q 311],1)]),(968,[(P 2,3),Q 23,Q 73,(L 74449 13 [(P 2,4),(P 3,2),Q 11,Q 47],1)]),(796,[(P 2,2),Q 3,(L 83333233 35 [(P 2,4),(P 3,3),Q 23,Q 8387],1)]),(798,[Q 2,Q 43,(L 11627893 2 [(P 2,2),(P 3,2),(L 322997 2 [(P 2,2),(L 80749 2 [(P 2,2),(P 3,2),Q 2243],1)],1)],1)]),(978,[Q 2,Q 11,Q 47,Q 439,Q 2203])],S 5466 256 [(976,[(P 2,3),Q 17,Q 787,Q 9343]),(996,[(P 2,2),Q 3,(L 83333333 2 [(P 2,2),Q 31,(L 672043 7 [Q 2,Q 3,Q 7,(L 16001 3 [(P 2,7),(P 5,3)],1)],1)],1)]),(988,[(P 2,2),Q 13,Q 331,(L 58099 10 [Q 2,Q 3,Q 23,Q 421],1)]),(896,[(P 2,3),Q 7,Q 211,(L 84631 6 [Q 2,Q 3,Q 5,Q 7,Q 13,Q 31],1)]),(888,[(P 2,4),Q 3,Q 23,Q 37,(L 24481 11 [(P 2,5),(P 3,2),Q 5,Q 17],1)]),(776,[(P 2,5),(L 31249993 7 [(P 2,3),Q 3,Q 43,Q 107,Q 283],1)]),(968,[(P 2,5),Q 11,Q 59,Q 179,Q 269]),(796,[(P 2,2),Q 23,(L 10869563 2 [Q 2,Q 11,Q 17,(L 29063 10 [Q 2,Q 11,Q 1321],1)],1)]),(798,[Q 2,Q 3,Q 7,Q 31,(L 768049 11 [(P 2,4),Q 3,(L 16001 3 [(P 2,7),(P 5,3)],1)],1)]),(788,[(P 2,2),Q 101,(L 2475247 3 [Q 2,Q 3,Q 97,Q 4253],1)]),(978,[Q 2,Q 3,Q 383,(L 435161 6 [(P 2,3),Q 5,Q 11,Q 23,Q 43],1)]),(898,[Q 2,Q 2287,(L 218627 2 [Q 2,(L 109313 3 [(P 2,8),Q 7,Q 61],1)],1)])]]
end H3K9
namespace H3K10
open H3Core H3Tables
def l_10_T1_0:List CertItem:=[B 9000 701 2,B 90000 2100 2,B 900000 2100 2,B 9000000 2100 2,B 35000000 22400 2,B 5000000 2100 2,B 10000000 7000 8,W 10000000 24 22400 32 [9900000],W 7500000 12 7000 16 [5900000,1000000,197000],W 3500000 24 22400 64 [2400000,167000],W 4000000 6 2100 16 [3900000],W 3000000 24 7000 64 [1900000,99000,74000,917000],W 1000000 12 7000 64 [990000,9900],W 500000 6 2100 8 [490000],B 200000 2100 32,B 100000 2100 32,W 100000 24 2100 64 [99000,990],W 100000 24 22400 64 [99000,990],B 2000000 2100 8,W 4000000 6 7000 32 [3800000],W 1000000 12 2100 64 [990000,9900],B 1000000 22400 64,B 500000 2100 16,B 200000 2100 16,W 100000 12 2100 32 [99000],B 100000 7000 64,W 50000 6 2100 8 [49500],B 20000 2100 16,B 10000 2100 32,B 20000 69649 64,B 500000 2100 16,B 200000 2100 32,B 100000 7000 64,B 50000 2100 16,B 20000 2100 16,W 10000 12 2100 32 [9900,99],B 10000 7000 64]
def l_10_T1_1:List CertItem:=[W 10000 24 69975 64 [9900],B 50000 2100 16,B 20000 2100 32,B 10000 7000 64,B 10000 69997 64,B 5000 2100 16,B 2000 2100 32,B 1000 7000 64,B 1000 22400 64,B 500 2100 16,B 200 2100 32,B 100 7000 64,B 100 22400 64,B 50 2100 16,B 20 2100 32,B 10 7000 64,B 10 22400 64,B 5 2100 16,B 3 7000 64,B 1 22400 64,S 70000 256 []]
def l_10_T2b_0:List CertItem:=[B 900 25 4,B 9000 75 4,B 90000 75 2,B 900000 75 2,B 3500000 800 2,B 2500000 800 2,W 1500000 6 800 32 [980000,57000],B 300000 75 32,B 400000 800 64,B 400000 250 32,B 200000 250 16,B 100000 75 32,B 100000 800 32]
def l_10_T2a_0:List CertItem:=[B 900 67 4,B 9000 201 4,B 90000 201 2,B 900000 201 2,B 3500000 2144 2,B 500000 201 2,W 1000000 12 201 16 [990000],W 1000000 12 670 16 [392000,358000,122000,80000,40300],W 750000 12 2144 32 [380000,364000],W 350000 12 201 64 [161000,81000,7920,171],B 400000 201 16,W 300000 12 201 32 [194000,17100],W 100000 6 201 8 [89000,10000],B 50000 201 8,B 20000 201 16,B 10000 201 8,B 20000 2144 64,B 200000 201 16,W 200000 12 201 16 [190000],B 100000 201 16,W 100000 12 201 64 [99000],W 200000 12 2144 64 [190000],B 100000 670 64,W 100000 12 670 64 [99000,990]]
def l_10_T3b_0:List CertItem:=[B 900 87 4,B 9000 261 4,B 90000 261 2,B 900000 261 2,B 3500000 2784 2,B 500000 261 2,W 1000000 12 870 16 [980000],W 1000000 24 2784 32 [790000,200000],W 750000 24 2784 32 [270000,286000,42000,14800,86200,35000],W 150000 12 261 16 [49000,3910],W 200000 24 2784 64 [89000,10800,198,3],W 400000 12 261 16 [359000],W 300000 12 870 64 [190000,64000,44900,1080],B 100000 261 32,B 50000 261 16,B 20000 261 16,B 30000 2784 64,B 200000 261 16,W 200000 24 261 32 [180000],W 100000 12 261 16 [94000],B 50000 261 16,W 20000 12 261 16 [9800,297],W 10000 12 261 16 [9800,198],B 10000 261 16,B 5000 261 16,W 5000 24 870 64 [4900],W 100000 12 261 32 [99000],B 50000 261 16,B 20000 261 16,W 10000 24 261 32 [9800],B 10000 261 32,W 10000 6 2784 64 [9900],B 50000 261 16,W 20000 12 261 16 [18000],W 10000 12 261 32 [9800],W 10000 12 261 32 [9900],B 5000 261 16,B 5000 2784 128,W 50000 6 261 16 [39000,9000],W 20000 3 261 64 [18000]]
def l_10_T3b_1:List CertItem:=[B 10000 2784 64,W 10000 24 261 64 [9900],B 5000 261 16,W 2000 24 261 32 [1640],B 1000 870 128,B 1000 261 32,B 500 261 16,B 200 261 32,B 100 870 128,B 100 261 32,B 50 261 16,B 20 261 32,B 10 870 128,B 10 261 32,B 5 261 16,B 3 870 128,B 1 2784 128,S 8700 256 [(778,[Q 2,Q 31,(L 161290319 7 [Q 2,Q 7,Q 139,(L 82883 2 [Q 2,Q 29,Q 1429],1)],1)])]]
def l_10_T3a_0:List CertItem:=[B 900 172 4,B 9000 516 4,B 90000 516 2,B 900000 516 2,B 3500000 5504 4,B 500000 516 4,B 500000 516 4,B 200000 516 4,W 300000 24 1720 32 [290000,9900],B 500000 516 8,B 200000 516 8,W 300000 24 1720 64 [190000,69200,29800,10300],B 300000 516 16,B 200000 516 16,W 250000 24 1720 64 [98000,6300,111700],B 20000 516 16,W 30000 24 1720 64 [29000],W 100000 24 516 32 [89000,10000],W 50000 3 516 16 [48000],W 20000 12 516 16 [9900,297],W 10000 12 1720 64 [9900],W 10000 12 516 16 [9800],B 5000 516 16,W 2000 3 516 16 [1900],B 1000 516 128,W 1000 12 516 16 [990],B 500 516 16,W 200 3 516 16 [190],B 100 516 64,W 100 12 516 16 [99],B 50 516 16,W 20 3 516 16 [19],B 10 516 64,B 10 516 32,B 5 516 16,B 3 516 256,B 1 5504 256,S 15424 256 [(976,[(P 2,3),Q 71,Q 2251,Q 6257])],B 100000 516 8,W 400000 24 516 32 [340000]]
def l_10_T3a_1:List CertItem:=[B 100000 516 16,W 100000 24 1720 32 [99000],W 100000 24 1720 64 [99000],B 50000 516 16,W 50000 24 5504 64 [49000,990],B 50000 516 16,W 20000 24 516 64 [19000],W 10000 6 1720 32 [9900],W 10000 24 1720 32 [8900,1000],B 5000 516 16,W 2000 24 516 32 [1900],W 1000 6 516 128 [990],W 1000 24 1720 32 [890,100],B 500 516 16,W 200 24 516 32 [190],W 100 6 516 128 [99],W 100 24 1720 64 [98],B 50 516 16,W 20 3 516 64 [19],B 10 1720 64,B 10 5504 256,B 5 516 32,B 3 16326 256,S 16326 256 [(988,[(P 2,2),Q 31,Q 317,(L 228961 7 [(P 2,5),(P 3,3),Q 5,Q 53],1)])]]
def l_10_T3a_2:List CertItem:=[S 16326 256 [(976,[(P 2,3),Q 3,Q 11,Q 479,(L 71171 2 [Q 2,Q 5,Q 11,Q 647],1)]),(998,[Q 2,Q 11,Q 2311,(L 177019 2 [Q 2,Q 3,Q 163,Q 181],1)]),(988,[(P 2,2),Q 3,Q 7,Q 17,(L 6302521 46 [(P 2,3),(P 3,2),Q 5,Q 7,Q 41,Q 61],1)])],B 200000 516 32,B 100000 516 16,W 100000 24 516 32 [78000,16800,5000],W 100000 24 516 32 [78000,9520],W 50000 3 516 32 [48000],W 20000 24 516 32 [9900,2780],W 10000 24 516 32 [7900,1900,198],W 10000 12 516 32 [9600,390],W 5000 12 516 16 [3900,800],W 2000 6 516 32 [1800],W 1000 24 516 32 [890,108],W 1000 6 516 32 [990],W 500 6 516 16 [390,82],W 200 3 516 32 [180],W 100 24 516 64 [98],W 100 6 516 32 [99],W 50 6 516 16 [39,8],W 20 6 516 32 [11],B 10 1720 128,B 10 516 128,B 5 516 64,B 3 5504 256,S 16854 256 [(976,[(P 2,10),Q 19,Q 601,Q 821])]]
def l_10_T3a_3:List CertItem:=[S 16854 256 [(976,[(P 2,3),(P 3,2),Q 7,Q 59,Q 113,Q 2857])],W 100000 24 5504 64 [99000],B 50000 516 32,W 20000 24 516 32 [9900,1740],B 5000 516 16,W 5000 24 5504 128 [4900,99],B 10000 5504 64,W 5000 3 516 16 [4700],W 2000 3 516 32 [1800],W 1000 24 5504 128 [990],W 1000 24 1720 64 [990],W 500 3 516 16 [480],W 200 3 516 32 [180],W 100 24 5504 128 [99],W 100 24 1720 64 [99],W 50 3 516 16 [49],W 20 3 516 32 [18],B 10 5504 256,B 10 1720 128,B 5 516 32]
def l_10_T3a_4:List CertItem:=[B 3 5504 256,S 17027 256 [(976,[(P 2,9),Q 17,Q 23,(L 48953 3 [(P 2,3),Q 29,Q 211],1)]),(996,[(P 2,2),Q 3,(L 816666583 3 [Q 2,Q 3,Q 347,(L 392251 2 [Q 2,Q 3,(P 5,3),Q 523],1)],1)]),(998,[Q 2,(L 4899999499 3 [Q 2,Q 3,(L 816666583 3 [Q 2,Q 3,Q 347,(L 392251 2 [Q 2,Q 3,(P 5,3),Q 523],1)],1)],1)])],S 17027 256 [(976,[(P 2,3),Q 13,Q 239,(L 394271 11 [Q 2,Q 5,Q 89,Q 443],1)]),(996,[(P 2,2),Q 17,Q 5519,(L 26113 7 [(P 2,9),Q 3,Q 17],1)]),(998,[Q 2,Q 3,(L 23333 2 [(P 2,2),Q 19,Q 307],1),(L 70001 3 [(P 2,4),(P 5,4),Q 7],1)])],B 50000 516 16,W 20000 24 516 32 [19000],W 10000 12 1720 64 [9900],B 5000 516 16,W 5000 6 1720 128 [4900],B 5000 516 16,W 2000 3 516 32 [1900],B 1000 1720 64,W 1000 24 1720 64 [990],B 500 516 16,W 200 3 516 32 [190],B 100 1720 64,W 100 12 1720 128 [99],B 50 516 16,W 20 3 516 32 [19],B 10 1720 64,B 10 5504 128,B 5 516 32,B 3 5504 64]
def l_10_T3a_5:List CertItem:=[S 17149 256 [(988,[(P 2,2),Q 11,(L 224999977 7 [(P 2,3),Q 3,Q 19,Q 601,Q 821],1)])],S 17149 256 [(998,[Q 2,Q 7,Q 67,Q 1877,Q 5623]),(988,[(P 2,2),Q 3,Q 379,(L 2176781 2 [(P 2,2),Q 5,Q 127,Q 857],1)]),(888,[(P 2,4),Q 853,(L 725381 2 [(P 2,2),Q 5,(L 36269 2 [(P 2,2),Q 9067],1)],1)])],W 50000 12 516 32 [38000,3340],B 5000 516 16,B 2000 516 32,W 1000 24 516 32 [990],B 1000 516 32,W 1000 24 5504 128 [990],W 10000 24 1720 32 [9900,99],W 5000 3 516 16 [4900],W 2000 3 516 32 [1800],B 1000 5504 128,B 1000 1720 64,W 500 3 516 16 [490],W 200 3 516 32 [180],B 100 5504 128,B 100 1720 64,B 50 516 16,W 20 3 516 32 [18],B 10 5504 128,B 10 1720 64,B 5 516 32]
def l_10_T3a_6:List CertItem:=[B 3 5504 128,S 17190 256 [(998,[Q 2,Q 607,Q 2767,Q 2971])],S 17190 256 [(976,[(P 2,3),(L 14879 7 [Q 2,Q 43,Q 173],1),(L 83843 2 [Q 2,Q 11,Q 37,Q 103],1)]),(996,[(P 2,2),Q 107,(L 23317757 2 [(P 2,2),Q 7,Q 11,(L 75707 2 [Q 2,(L 37853 2 [(P 2,2),Q 9463],1)],1)],1)]),(998,[Q 2,Q 3,(L 1663333333 2 [(P 2,2),Q 3,Q 113,Q 313,Q 3919],1)])],B 5000 516 16,B 2000 516 32,B 1000 1720 64,B 1000 1720 64,B 500 516 16,B 200 516 32,B 100 1720 64,W 100 6 1720 64 [99],B 50 516 16,B 20 516 32,B 10 1720 64,B 10 1720 128,B 5 516 16,B 3 1720 64,B 1 5504 128]
def l_10_T3a_7:List CertItem:=[S 17195 256 [(998,[Q 2,Q 11,Q 23,Q 53,(L 372511 19 [Q 2,(P 3,2),Q 5,Q 4139],1)]),(988,[(P 2,2),Q 3,(L 832499999 11 [Q 2,Q 11,Q 41,Q 557,Q 1657],1)])],W 5000 3 516 32 [4800],W 2000 24 5504 128 [990,87],W 500 3 516 16 [490],W 200 3 516 32 [190],B 100 5504 128,B 100 1720 64,W 50 3 516 16 [49],W 20 3 516 32 [19],B 10 5504 128,B 10 1720 64,B 5 516 32,B 3 5504 128,S 17199 256 [(998,[Q 2,Q 13,(L 384538423 5 [Q 2,Q 3,Q 43,(L 1490459 2 [Q 2,Q 17,Q 59,Q 743],1)],1)])]]
def l_10_T3a_8:List CertItem:=[S 17199 256 [(976,[(P 2,3),Q 2039,(L 612923 2 [Q 2,Q 43,Q 7127],1)]),(996,[(P 2,2),Q 23,Q 313,(L 347201 12 [(P 2,6),(P 5,2),Q 7,Q 31],1)]),(998,[Q 2,Q 3,Q 7,Q 79,Q 1033,Q 2917])],B 500 516 16,B 200 516 32,B 100 516 256,B 100 1720 64,B 50 516 16,B 20 516 32,B 10 1720 64,B 10 1720 64,B 5 516 16,B 3 1720 64,B 1 5504 128,S 17199 256 [(998,[Q 2,Q 13,(L 384576923 2 [Q 2,(L 192288461 2 [(P 2,2),Q 5,Q 7,Q 13,(L 105653 2 [(P 2,2),Q 61,Q 433],1)],1)],1)])],W 500 3 516 32 [490],W 200 3 5504 128 [190],W 50 3 516 16 [49],W 20 3 516 32 [19],B 10 5504 128,B 10 1720 64,B 5 516 32,B 3 5504 128]
def l_10_T3a_9:List CertItem:=[S 17199 256 [(998,[Q 2,Q 7,Q 83,Q 1171,Q 7349])],S 17199 256 [(976,[(P 2,3),(P 17,2),Q 23,Q 173,Q 1087]),(996,[(P 2,2),(L 2499949999 17 [Q 2,(P 3,2),Q 7,Q 13,Q 641,Q 2381],1)]),(998,[Q 2,Q 3,(L 1666633333 5 [(P 2,2),Q 3,Q 7,Q 13,Q 641,Q 2381],1)])],B 50 516 16,B 20 516 32,B 10 516 256,B 10 1720 64,B 5 516 16,B 3 1720 64,B 1 5504 128]
def l_10_T3a_10:List CertItem:=[S 17200 256 [(998,[Q 2,Q 11,Q 9091,(L 49999 3 [Q 2,Q 3,Q 13,Q 641],1)])],W 50 3 516 32 [49],W 20 3 1720 256 [18],B 5 516 32,B 3 5504 128,S 17200 256 [(998,[Q 2,Q 29,(L 172413431 7 [Q 2,Q 5,Q 7,(L 2463049 19 [(P 2,3),(P 3,5),Q 7,Q 181],1)],1)])]]
def l_10_T3a_11:List CertItem:=[S 17200 256 [(976,[(P 2,3),(P 7,2),Q 2857,Q 8929]),(996,[(P 2,2),Q 257,Q 1907,Q 5101]),(998,[Q 2,Q 3,(L 1666663333 5 [(P 2,2),Q 3,(L 138888611 6 [Q 2,Q 5,Q 7,(L 1984123 2 [Q 2,(P 3,3),Q 7,Q 29,Q 181],1)],1)],1)])],B 5 516 16,B 3 516 256,B 1 5504 128,S 17200 256 [(998,[Q 2,(L 31573 5 [(P 2,2),(P 3,2),Q 877],1),(L 158363 2 [Q 2,(L 79181 2 [(P 2,2),Q 5,Q 37,Q 107],1)],1)]),(988,[(P 2,2),Q 3,(L 833332499 2 [Q 2,(L 416666249 3 [(P 2,3),Q 1181,(L 44101 6 [(P 2,2),(P 3,2),(P 5,2),(P 7,2)],1)],1)],1)])],B 5 516 256,B 1 1720 256]
def l_10_T3a_12:List CertItem:=[S 17200 256 [(976,[(P 2,4),(L 624999811 12 [Q 2,Q 3,Q 5,Q 79,Q 307,Q 859],1)]),(996,[(P 2,2),Q 3,Q 11,Q 619,(L 122387 2 [Q 2,Q 11,Q 5563],1)]),(998,[Q 2,(L 4999998499 2 [Q 2,Q 3,Q 11,Q 619,(L 122387 2 [Q 2,Q 11,Q 5563],1)],1)])],S 17200 256 [(976,[(P 2,3),Q 3251,(L 384497 3 [(P 2,4),Q 7,Q 3433],1)]),(996,[(P 2,2),Q 19,(L 131578921 7 [(P 2,3),(P 3,2),Q 5,Q 11,Q 149,Q 223],1)]),(998,[Q 2,Q 3,Q 293,(L 5688281 3 [(P 2,3),Q 5,Q 13,(L 10939 3 [Q 2,Q 3,Q 1823],1)],1)]),(988,[(P 2,2),(L 42727 3 [Q 2,Q 3,Q 7121],1),(L 58511 13 [Q 2,Q 5,Q 5851],1)])]]
def l_10_T3a_13:List CertItem:=[S 17200 256 [(976,[(P 2,13),Q 3,Q 11,Q 71,Q 521]),(996,[(P 2,2),Q 13,(L 192307673 3 [(P 2,3),Q 17,(L 1414027 2 [Q 2,(P 3,2),Q 17,Q 4621],1)],1)]),(998,[Q 2,Q 11,(L 454545409 21 [(P 2,12),Q 3,Q 71,Q 521],1)]),(988,[(P 2,2),Q 3,(P 7,3),Q 43,(L 56501 3 [(P 2,2),(P 5,3),Q 113],1)]),(896,[(P 2,4),(L 624999931 2 [Q 2,Q 3,Q 5,Q 23,Q 37,(L 24481 11 [(P 2,5),(P 3,2),Q 5,Q 17],1)],1)]),(888,[(P 2,3),Q 11,Q 61,(L 1862891 2 [Q 2,Q 5,Q 311,Q 599],1)]),(776,[(P 2,3),Q 29,Q 1951,(L 22093 6 [(P 2,2),Q 3,Q 7,Q 263],1)]),(968,[(P 2,3),Q 9323,(L 134077 2 [(P 2,2),Q 3,(L 11173 5 [(P 2,2),Q 3,(P 7,2),Q 19],1)],1)]),(796,[(P 2,2),Q 3,Q 127,(L 6561679 3 [Q 2,Q 3,Q 71,Q 73,Q 211],1)]),(798,[Q 2,(L 4999999399 3 [Q 2,Q 3,Q 127,(L 6561679 3 [Q 2,Q 3,Q 71,Q 73,Q 211],1)],1)]),(978,[Q 2,Q 17,Q 53,Q 1153,Q 4813])],S 17200 256 [(976,[(P 2,3),(L 1249999997 3 [(P 2,2),(P 7,2),(L 6377551 11 [Q 2,Q 3,(P 5,2),Q 17,Q 41,Q 61],1)],1)]),(996,[(P 2,2),Q 3,Q 7,Q 2381,(L 49999 3 [Q 2,Q 3,Q 13,Q 641],1)]),(988,[(P 2,2),(P 11,3),(L 1878287 5 [Q 2,Q 113,Q 8311],1)]),(896,[(P 2,3),Q 17,Q 19,Q 379,(L 10211 6 [Q 2,Q 5,Q 1021],1)]),(888,[(P 2,4),Q 3,Q 1409,(L 147859 2 [Q 2,Q 3,Q 19,Q 1297],1)]),(776,[(P 2,5),Q 13,Q 67,(L 358783 3 [Q 2,Q 3,(L 59797 2 [(P 2,2),(P 3,2),Q 11,Q 151],1)],1)]),(968,[(P 2,5),(P 7,2),(L 6377551 11 [Q 2,Q 3,(P 5,2),Q 17,Q 41,Q 61],1)]),(796,[(P 2,2),Q 163,Q 3581,Q 4283]),(798,[Q 2,Q 3,Q 59,(L 28248587 2 [Q 2,Q 1873,Q 7541],1)]),(978,[Q 2,Q 3,(L 19603 2 [Q 2,(P 3,4),(P 11,2)],1),(L 85021 7 [(P 2,2),Q 3,Q 5,Q 13,Q 109],1)]),(898,[Q 2,Q 7,(L 714285707 2 [Q 2,(L 357142853 2 [(P 2,2),Q 11,Q 2273,Q 3571],1)],1)])]]
end H3K10
namespace H3K11
open H3Core H3Tables
def l_11_T1_0:List CertItem:=[B 9000 701 2,B 90000 2221 2,B 900000 7000 2,B 9000000 7000 2,B 90000000 7000 2,B 350000000 70000 2,B 50000000 7000 2,W 100000000 12 7000 32 [99000000,990000],B 50000000 7000 4,W 50000000 24 22400 32 [49000000,990000],W 75000000 24 22400 32 [58000000,11000000,4910000],W 15000000 6 7000 32 [14000000],W 20000000 24 70000 64 [9900000,99000,990,77],W 40000000 12 7000 16 [34200000,5700000],W 30000000 24 22400 64 [19000000,990000,477000,9433000,99000],W 10000000 12 22400 64 [9900000,99000],B 5000000 7000 16,B 2000000 7000 32,B 1000000 7000 32,W 1000000 6 7000 64 [990000,9900],B 500000 7000 16,B 200000 7000 16,B 100000 7000 32,B 100000 7000 64,B 50000 7000 16,B 20000 7000 16,B 10000 7000 32,B 10000 7000 64,B 5000 7000 16,B 2000 7000 16,B 1000 7000 32,B 1000 7000 64,B 500 7000 16,B 200 7000 16,B 100 7000 32,B 100 7000 64,B 50 7000 16,B 20 7000 16]
def l_11_T1_1:List CertItem:=[B 10 7000 32,B 10 7000 64,B 5 7000 16,B 3 7000 64,B 1 22400 64,S 210001 256 [],B 20000000 7000 8,W 40000000 24 7000 64 [29000000,3490000,7410000,99000],W 10000000 12 7000 64 [9900000],B 5000000 7000 16,W 5000000 24 70000 64 [4900000],B 5000000 7000 16,B 2000000 7000 32,W 1000000 12 7000 32 [990000,9900],B 1000000 22400 64,B 500000 7000 16,W 200000 12 7000 16 [190000],B 100000 7000 64,B 100000 22400 64,B 50000 7000 16,W 20000 12 7000 16 [19000],W 10000 6 7000 32 [9900]]
def l_11_T1_2:List CertItem:=[B 10000 22400 64,B 5000 7000 16,W 2000 12 7000 16 [1900],W 1000 6 7000 32 [990],B 1000 22400 64,B 500 7000 16,W 200 12 7000 16 [190],B 100 7000 32,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 22400 64,S 220261 256 [],B 5000000 7000 16,W 2000000 24 7000 32 [1900000],B 1000000 22400 64,B 500000 7000 16,B 200000 7000 16]
def l_11_T1_3:List CertItem:=[B 100000 7000 64,B 100000 22400 64,B 50000 7000 16,B 20000 7000 16,B 10000 7000 64,B 10000 22400 64,B 5000 7000 16,B 2000 7000 16,B 1000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 16,B 100 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 16,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 22400 64]
def l_11_T1_4:List CertItem:=[S 221255 256 [],B 500000 7000 16,W 200000 12 7000 32 [190000],B 100000 22400 64,B 50000 7000 16,B 20000 7000 16,B 10000 7000 64,B 10000 22400 64,B 5000 7000 16,B 2000 7000 16,B 1000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 16,B 100 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 16,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64]
def l_11_T1_5:List CertItem:=[B 1 22400 64,S 221352 256 [],B 50000 7000 16,B 20000 7000 32,B 10000 22400 64,B 5000 7000 16,B 2000 7000 16,B 1000 7000 32,B 1000 22400 64,B 500 7000 16,B 200 7000 16,B 100 7000 32,B 100 22400 64,B 50 7000 16,B 20 7000 16,B 10 7000 32,B 10 22400 64,B 5 7000 16,B 3 7000 32,B 1 22400 64]
def l_11_T1_6:List CertItem:=[S 221367 256 [],B 5000 7000 16,B 2000 7000 32,B 1000 22400 64,B 500 7000 16,B 200 7000 16,B 100 7000 32,B 100 22400 64,B 50 7000 16,B 20 7000 16,B 10 7000 32,B 10 22400 64,B 5 7000 16,B 3 7000 32,B 1 22400 64,S 221368 256 [],B 500 7000 16,B 200 7000 32]
def l_11_T1_7:List CertItem:=[B 100 22400 64,B 50 7000 16,B 20 7000 16,B 10 7000 32,B 10 22400 64,B 5 7000 16,B 3 7000 32,B 1 22400 64,S 221368 256 [],B 50 7000 16,B 20 7000 32,B 10 22400 64,B 5 7000 16,B 3 7000 32,B 1 22400 64,S 221368 256 []]
def l_11_T1_8:List CertItem:=[B 5 7000 16,B 3 22400 64,S 221368 256 [],S 221368 256 []]
def l_11_T2b_0:List CertItem:=[B 900 25 4,B 9000 91 4,B 90000 250 2,B 900000 250 2,B 9000000 250 2,B 35000000 2500 2,B 25000000 2500 8,B 7500000 250 8,W 3500000 6 250 8 [2900000],B 4000000 250 16,B 3000000 800 32,B 1000000 250 8,B 1000000 800 64,B 2000000 250 8,B 2000000 250 8,B 2000000 800 32,B 2000000 800 64,B 1000000 800 32,B 500000 250 32,B 200000 800 32,B 100000 800 32,B 200000 800 64]
def l_11_T2a_0:List CertItem:=[B 900 67 4,B 9000 234 4,B 90000 670 2,B 900000 670 2,B 9000000 670 2,B 35000000 6700 2,B 5000000 670 2,W 10000000 12 670 16 [9600000],B 5000000 670 4,B 5000000 670 16,B 3000000 670 8,W 4500000 12 670 32 [3640000],B 1500000 670 16,W 2000000 12 670 32 [980000,29100],W 4000000 12 670 32 [3590000],W 3000000 12 670 64 [1970000,141000],W 1000000 6 670 16 [940000],B 500000 670 16,W 200000 3 670 16 [190000],B 100000 670 16,W 100000 6 670 16 [99000],B 50000 670 16,B 20000 670 16,B 10000 670 16,W 10000 6 670 16 [9900],B 5000 670 16,B 5000 2144 128,B 2000000 670 16,W 2000000 12 670 32 [1800000],B 1000000 670 32,W 500000 6 670 16 [380000,56000],W 500000 12 670 64 [494000],B 1000000 670 32,W 500000 6 670 16 [390000,47000],B 500000 2144 64,B 500000 670 16,W 200000 6 670 16 [190000],B 100000 670 32,B 200000 670 64,B 500000 670 16]
def l_11_T2a_1:List CertItem:=[B 500000 2144 64]
def l_11_T3b_0:List CertItem:=[B 900 87 4,B 9000 306 4,B 90000 870 2,B 900000 870 2,B 9000000 870 2,B 35000000 8700 4,B 5000000 870 2,W 10000000 24 2784 32 [7800000,2100000,99000],B 5000000 870 4,W 5000000 12 870 32 [3800000,1100000,99000],B 3000000 870 16,W 4500000 24 870 64 [2240000,720000,39600,7370,973030,220000],W 1500000 12 870 32 [480000,19800,311,989889],W 1000000 24 2784 64 [890000,108000],B 1000000 870 8,W 4000000 24 870 32 [2970000,432000],B 1000000 870 16,W 1000000 12 870 16 [890000,77000],W 1000000 24 870 32 [980000],W 1000000 12 870 32 [890000,100000],B 500000 870 16,B 200000 870 32,B 100000 870 16,W 100000 12 870 16 [89000,10000,990],B 50000 870 16,W 20000 3 870 16 [19000],B 10000 870 16,W 10000 12 870 16 [9900],B 5000 870 16,B 5000 2784 128,B 2000000 870 32,W 2000000 24 870 32 [1580000,200000,200000],W 1000000 12 870 32 [960000],B 500000 870 32,W 200000 12 870 32 [98000,5400],W 100000 12 870 32 [98000,1980],B 100000 870 32,W 50000 3 870 16 [48000],B 20000 870 32,B 10000 870 32]
def l_11_T3b_1:List CertItem:=[W 10000 12 870 16 [8900],W 5000 3 870 16 [4800],B 5000 2784 128,W 1000000 12 870 32 [890000,100000,9900],W 500000 3 870 16 [480000],B 200000 870 32,W 100000 24 870 32 [89000,8800],B 100000 870 64,B 50000 870 16,B 20000 870 32,W 10000 24 870 32 [9900],B 10000 870 32,B 5000 870 16,B 5000 2784 128,B 500000 870 16,W 200000 12 870 32 [180000],W 100000 12 870 64 [99000],W 100000 12 870 64 [99000],B 50000 870 16,W 20000 3 870 32 [18000],W 10000 12 870 32 [8900,1080],W 10000 24 870 32 [8890,490],B 5000 870 16,W 2000 3 870 32 [1900],W 1000 12 870 32 [920],W 1000 12 870 32 [890,48],B 500 870 16,B 500 8700 256,W 500000 3 870 32 [480000],W 200000 24 870 64 [98000,4830],B 50000 870 16,B 20000 870 32,B 10000 870 32,B 10000 870 32,B 5000 870 16,B 5000 2784 128,B 50000 870 16,W 50000 12 2784 64 [49000],B 50000 870 32,W 20000 24 870 64 [9900,8100]]
def l_11_T3b_2:List CertItem:=[B 10000 2784 64,B 10000 870 64,W 5000 6 870 16 [3900,900],B 2000 870 64,B 1000 2784 64,B 1000 870 64,W 500 3 870 16 [480],B 200 870 64,B 100 2784 64,B 100 870 64,W 50 3 870 16 [48],B 20 870 64,B 10 2784 64,B 10 870 64,B 5 870 32,B 3 2784 128,B 1 8700 256,S 27540 256 [(792,[(P 2,4),(P 3,3),Q 7,Q 11,Q 751,Q 4003]),(956,[(P 2,2),Q 53,Q 4507,(L 104659 2 [Q 2,Q 3,(L 17443 2 [Q 2,(P 3,3),Q 17,Q 19],1)],1)]),(936,[(P 2,6),(P 3,2),Q 79,(L 2197609 13 [(P 2,3),Q 3,Q 7,Q 103,Q 127],1)]),(778,[Q 2,(P 7,2),Q 79,(L 12916559 13 [Q 2,Q 41,(L 157519 6 [Q 2,(P 3,3),Q 2917],1)],1)]),(598,[Q 2,Q 43,Q 5657,(L 205549 6 [(P 2,2),Q 3,Q 7,Q 2447],1)])]]
def l_11_T3a_0:List CertItem:=[B 900 172 4,B 9000 604 4,B 90000 1720 2,B 900000 1720 2,B 9000000 1720 2,W 35000000 6 17200 16 [29000000,5100000],B 5000000 1720 8,B 5000000 1720 8,B 2000000 1720 8,B 1000000 1720 8,W 2000000 24 1720 64 [1970000],W 5000000 3 1720 8 [4900000],B 2000000 1720 8,B 1000000 1720 16,W 2000000 24 5504 64 [1560000,330000,103000],W 3000000 3 1720 32 [2800000],W 2000000 3 1720 16 [1900000],W 1000000 24 1720 32 [980000],W 1500000 6 1720 32 [990000,9900,99,2],W 200000 3 1720 16 [180000],W 100000 12 1720 16 [99000,990],B 100000 1720 16,B 50000 1720 16,B 20000 1720 16,W 10000 12 1720 16 [9900],W 20000 24 5504 64 [19800],W 1000000 24 1720 64 [890000,100000],W 500000 12 1720 16 [380000,110000],W 200000 6 1720 32 [99000,2970],B 50000 1720 16,W 50000 24 5504 64 [48800],W 100000 12 1720 32 [99000],W 50000 3 1720 16 [49000],B 20000 1720 32,W 10000 12 1720 64 [9900],W 10000 6 1720 32 [9900],B 5000 1720 16,W 2000 12 1720 16 [990,132],B 1000 1720 64,B 1000 1720 32]
def l_11_T3a_1:List CertItem:=[B 500 1720 16,W 200 12 1720 16 [164],B 100 1720 64,B 100 1720 32,B 50 1720 16,W 20 12 1720 16 [10],B 10 1720 64,B 10 1720 32,B 5 1720 32,B 3 1720 256,S 48660 256 [(976,[(P 2,10),(L 78124999 3 [Q 2,Q 3,Q 7,Q 19,Q 47,Q 2083],1)])],S 48660 256 [(976,[(P 2,3),Q 13,(L 769230769 7 [(P 2,4),Q 3,Q 23,Q 641,Q 1087],1)]),(996,[(P 2,2),Q 7,Q 97,Q 193,(L 152617 7 [(P 2,3),Q 3,Q 6359],1)]),(998,[Q 2,Q 3,Q 163,Q 409,(L 199999 3 [Q 2,(P 3,2),Q 41,Q 271],1)])],B 1000000 1720 8,B 2000000 1720 16,W 2000000 6 1720 32 [1900000],W 1000000 12 1720 16 [990000,9900],W 1000000 24 5504 64 [990000],B 500000 1720 16,W 500000 24 1720 64 [490000,9900],B 500000 1720 16,B 200000 1720 32,B 100000 1720 64,B 100000 1720 32,B 50000 1720 16,W 50000 24 5504 64 [49000]]
def l_11_T3a_2:List CertItem:=[W 500000 12 1720 16 [390000,80000],W 200000 24 1720 64 [190000],W 100000 6 1720 64 [99000],W 100000 24 5504 64 [89000],W 50000 3 1720 16 [49000],W 20000 24 1720 32 [18800,1188],W 10000 6 1720 64 [9900],W 10000 24 5504 64 [8900],B 5000 1720 16,W 2000 24 1720 32 [1900],W 1000 6 1720 64 [990],W 1000 24 1720 128 [890,108],B 500 1720 16,W 200 24 1720 32 [190],W 100 6 1720 64 [99],W 100 24 5504 64 [94],B 50 1720 16,W 20 3 1720 64 [19],B 10 5504 64,B 5 1720 16,B 3 1720 64,B 1 5504 128,S 51600 256 [(988,[(P 2,2),Q 47,Q 173,Q 449,Q 6163])],B 5 1720 32]
def l_11_T3a_3:List CertItem:=[B 2 5504 128,S 51600 256 [(988,[(P 2,2),Q 487,(L 46201231 6 [Q 2,(P 3,2),Q 5,(L 513347 2 [Q 2,Q 223,Q 1151],1)],1)])],S 51600 256 [(976,[(P 2,16),Q 43,Q 109,Q 293]),(988,[(P 2,2),Q 19,(L 13477 2 [(P 2,2),Q 3,Q 1123],1),(L 87869 2 [(P 2,2),Q 11,Q 1997],1)])]]
def l_11_T3a_4:List CertItem:=[S 51601 256 [(976,[(P 2,3),Q 3,Q 19,Q 73,(L 2703677 2 [(P 2,2),Q 107,Q 6317],1)]),(998,[Q 2,(L 15679 11 [Q 2,(P 3,2),Q 13,Q 67],1),(L 2870081 3 [(P 2,6),Q 5,Q 8969],1)]),(988,[(P 2,2),Q 3,(L 7499999999 7 [Q 2,Q 19,Q 73,(L 2703677 2 [(P 2,2),Q 107,Q 6317],1)],1)]),(888,[(P 2,4),Q 29,Q 113,(L 1716509 2 [(P 2,2),(L 429127 5 [Q 2,Q 3,Q 37,Q 1933],1)],1)]),(968,[(P 2,5),Q 313,Q 2287,Q 3929])],W 2000000 12 1720 32 [1980000],B 1000000 1720 16,W 1000000 24 1720 64 [760000,164000,74000,1980],W 1000000 24 1720 64 [788000,102000],W 500000 12 1720 32 [380000,26400],W 200000 24 1720 32 [89000,10800,1560],W 100000 24 1720 64 [88000,11800],W 100000 24 1720 32 [89000],B 50000 1720 32,W 20000 24 1720 32 [9900,1679],W 10000 24 1720 64 [9200],W 10000 24 1720 32 [9600],B 5000 1720 32,W 2000 24 1720 32 [990,278],W 1000 24 1720 64 [980],W 1000 12 1720 32 [980],B 500 1720 32,W 200 24 1720 32 [116],W 100 24 1720 128 [99],W 100 24 1720 32 [98],B 50 1720 32,W 20 3 1720 64 [19]]
def l_11_T3a_5:List CertItem:=[B 10 5504 256,B 10 1720 128,B 5 1720 128,B 2 5504 256,S 53303 256 [(976,[(P 2,3),Q 151,(L 79470197 2 [(P 2,2),Q 13,Q 211,Q 7243],1)])],S 53303 256 [(976,[(P 2,10),Q 7,Q 659,(L 20323 2 [Q 2,(P 3,2),Q 1129],1)])]]
def l_11_T3a_6:List CertItem:=[S 53303 256 [(976,[(P 2,3),(P 3,2),Q 157,(L 8492569 11 [(P 2,3),Q 3,Q 7,(L 50551 3 [Q 2,Q 3,(P 5,2),Q 337],1)],1)]),(776,[(P 2,5),Q 227,(L 13215859 2 [Q 2,Q 3,Q 31,Q 41,Q 1733],1)])],B 500000 1720 16,B 200000 1720 32,B 100000 1720 32,W 200000 24 5504 64 [190000,9900],W 500000 3 1720 32 [480000],W 200000 6 1720 64 [177000],W 50000 3 1720 16 [48000],B 20000 1720 32,B 10000 1720 64,B 10000 1720 32,B 5000 1720 16,B 2000 1720 32,B 1000 1720 64,B 1000 1720 32,B 500 1720 16,B 500 17200 256,B 50000 1720 16,W 50000 24 5504 64 [49000,990],B 50000 1720 32,W 20000 3 1720 64 [18000],W 5000 3 1720 16 [4900],B 2000 1720 32,B 1000 1720 64,B 1000 1720 32,B 500 1720 16]
def l_11_T3a_7:List CertItem:=[B 500 17200 256,W 10000 24 5504 64 [9900,99],B 5000 1720 32,W 2000 24 1720 32 [990,356],W 500 3 1720 16 [490],B 500 17200 256,W 1000 24 5504 64 [990],B 500 1720 32,W 200 24 1720 32 [99,51],B 100 17200 256,W 100 24 5504 64 [99],B 50 1720 32,W 20 3 1720 64 [19],B 10 17200 256]
def l_11_T3a_8:List CertItem:=[B 10 5504 128,B 5 1720 32,B 3 17200 256,S 53886 256 [(976,[(P 2,12),Q 11,Q 89,(L 24439 6 [Q 2,Q 3,Q 4073],1)]),(996,[(P 2,2),Q 3,Q 19,Q 71,Q 97,Q 139,Q 449]),(998,[Q 2,Q 11,Q 41,Q 3499,(L 31051 11 [Q 2,(P 3,3),(P 5,2),Q 23],1)])],S 53886 256 [(976,[(P 2,3),Q 29,Q 37,(L 11416589 2 [(P 2,2),Q 17,(L 167891 2 [Q 2,Q 5,Q 103,Q 163],1)],1)]),(996,[(P 2,2),Q 6709,(L 3651811 2 [Q 2,Q 3,Q 5,(L 121727 5 [Q 2,(P 11,2),Q 503],1)],1)]),(998,[Q 2,Q 3,(L 106031 19 [Q 2,Q 5,Q 23,Q 461],1),(L 154043 2 [Q 2,Q 7,(L 11003 2 [Q 2,Q 5501],1)],1)]),(988,[(P 2,2),Q 11,Q 491,Q 967,Q 4691]),(896,[(P 2,3),Q 3,Q 73,(L 55936073 3 [(P 2,3),Q 71,(L 98479 3 [Q 2,(P 3,2),Q 5471],1)],1)]),(888,[(P 2,4),Q 7,Q 281,Q 797,Q 3907]),(776,[(P 2,5),(P 3,2),Q 7,(L 48611111 23 [Q 2,Q 5,(L 4861111 3 [Q 2,Q 3,Q 5,Q 31,Q 5227],1)],1)])],B 500000 1720 32,W 200000 6 1720 64 [190000],B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,W 10000 24 1720 32 [9900],B 5000 1720 16,B 5000 5504 128,B 50000 1720 16,B 20000 1720 32,W 10000 24 1720 32 [9900],B 10000 1720 64,B 5000 1720 16]
def l_11_T3a_9:List CertItem:=[B 5000 5504 128,W 50000 6 1720 16 [48000],W 20000 12 1720 32 [19000],B 10000 5504 64,B 5000 1720 16,W 5000 6 5504 128 [4900],W 5000 6 1720 16 [4700],W 2000 6 1720 32 [1900],B 1000 5504 64,W 1000 6 5504 128 [990],W 500 6 1720 16 [480],W 200 3 1720 32 [190],B 100 5504 64,W 100 6 5504 128 [99],W 50 12 1720 16 [48],W 20 6 1720 32 [19],B 10 5504 64,B 10 5504 256,B 5 1720 32,B 3 5504 256]
def l_11_T3a_10:List CertItem:=[S 54144 256 [(976,[(P 2,9),Q 37,Q 79,Q 83,Q 797]),(988,[(P 2,2),Q 11,Q 211,Q 3209,Q 3323]),(888,[(P 2,3),Q 7,(L 15461 2 [(P 2,2),Q 5,Q 773],1),(L 114343 5 [Q 2,Q 3,Q 17,Q 19,Q 59],1)])],S 54144 256 [(976,[(P 2,3),Q 3,Q 5557,(L 742307 2 [Q 2,(L 371153 3 [(P 2,4),(L 23197 2 [(P 2,2),Q 3,Q 1933],1)],1)],1)]),(996,[(P 2,2),Q 227,(L 109030837 17 [(P 2,2),Q 3,Q 29,(L 313307 5 [Q 2,(P 7,2),Q 23,Q 139],1)],1)]),(998,[Q 2,Q 23,Q 673,(L 3197881 26 [(P 2,3),(P 3,5),Q 5,Q 7,Q 47],1)]),(988,[(P 2,2),Q 3,(L 8249999999 13 [Q 2,Q 5557,(L 742307 2 [Q 2,(L 371153 3 [(P 2,4),(L 23197 2 [(P 2,2),Q 3,Q 1933],1)],1)],1)],1)]),(896,[(P 2,3),Q 7,(L 1767857141 3 [(P 2,2),Q 5,Q 7,Q 2293,Q 5507],1)]),(888,[(P 2,4),(L 6187499993 3 [(P 2,3),Q 47,(L 16456117 2 [(P 2,2),Q 3,(L 1371343 6 [Q 2,Q 3,Q 7,Q 103,Q 317],1)],1)],1)]),(968,[(P 2,5),Q 823,Q 1399,Q 2687])],W 500000 6 1720 64 [390000,46000],B 50000 1720 32,W 20000 3 1720 32 [19000],B 10000 1720 64,B 10000 1720 32,W 5000 12 1720 16 [3800,520],W 2000 3 1720 32 [1900],B 1000 1720 64,B 1000 1720 32,W 500 6 1720 16 [380,52],B 500 5504 256,B 100000 5504 64,B 50000 1720 32,W 20000 3 1720 64 [19000],W 5000 3 1720 16 [4900],B 2000 1720 32,B 1000 1720 64,B 1000 1720 32,W 500 3 1720 16 [490]]
def l_11_T3a_11:List CertItem:=[W 500 24 5504 256 [490],B 10000 5504 64,B 5000 1720 32,W 2000 3 1720 64 [1900],B 500 1720 16,B 500 17200 256,B 1000 5504 64,B 500 1720 32,W 200 3 1720 64 [190],B 100 5504 256,B 100 5504 64,B 50 1720 32,W 20 3 1720 64 [19],B 10 5504 256,B 10 5504 64,B 5 1720 32]
def l_11_T3a_12:List CertItem:=[B 3 5504 256,S 54343 256 [(976,[(P 2,9),(L 194921873 3 [(P 2,4),Q 23,Q 41,(L 12919 6 [Q 2,Q 3,Q 2153],1)],1)]),(996,[(P 2,2),Q 3,(L 77263 5 [Q 2,Q 3,Q 79,Q 163],1),(L 107641 11 [(P 2,3),(P 3,2),Q 5,Q 13,Q 23],1)]),(998,[Q 2,Q 7,Q 47,Q 9133,(L 16607 5 [Q 2,(P 19,2),Q 23],1)])],S 54343 256 [(976,[(P 2,3),Q 43,(L 290116279 6 [Q 2,(P 3,2),Q 467,(L 34513 11 [(P 2,4),Q 3,Q 719],1)],1)]),(996,[(P 2,2),(L 127973 2 [(P 2,2),Q 13,Q 23,Q 107],1),(L 194963 2 [Q 2,Q 43,Q 2267],1)]),(998,[Q 2,Q 3,(L 16633333333 13 [(P 2,2),(P 3,2),Q 7,Q 11,(L 6000481 23 [(P 2,5),(P 3,4),Q 5,Q 463],1)],1)]),(988,[(P 2,2),Q 13,Q 4273,(L 449153 3 [(P 2,7),(P 11,2),Q 29],1)])],W 50000 6 1720 16 [49000],B 20000 1720 32,W 10000 12 5504 64 [9900],B 5000 1720 16,B 5000 5504 128,W 5000 3 1720 16 [4800],W 2000 3 1720 32 [1900],B 1000 5504 64,B 1000 5504 128,W 500 3 1720 16 [480],B 200 1720 32,B 100 5504 64,B 100 5504 128,W 50 3 1720 16 [48]]
def l_11_T3a_13:List CertItem:=[B 20 1720 32,B 10 5504 64,B 10 5504 128,B 5 1720 32,B 3 5504 128,B 1 17200 256,S 54422 256 [(976,[(P 2,3),Q 3,Q 7,(L 594642857 3 [(P 2,3),Q 4877,(L 15241 11 [(P 2,3),Q 3,Q 5,Q 127],1)],1)]),(998,[Q 2,Q 61,Q 79,(L 10365221 2 [(P 2,2),Q 5,(L 518261 2 [(P 2,2),Q 5,(L 25913 3 [(P 2,3),Q 41,Q 79],1)],1)],1)]),(988,[(P 2,2),Q 3,(L 8324999999 7 [Q 2,Q 7,(L 594642857 3 [(P 2,3),Q 4877,(L 15241 11 [(P 2,3),Q 3,Q 5,Q 127],1)],1)],1)]),(888,[(P 2,4),Q 13,Q 23,(L 20882107 2 [Q 2,(P 3,2),Q 7,(P 53,2),Q 59],1)])],W 50000 12 1720 32 [39000,4600],W 5000 12 1720 16 [3800,520],B 2000 1720 32,B 1000 1720 64,B 1000 1720 32,W 500 12 1720 16 [380,56],B 500 17200 256,B 10000 5504 64,B 5000 1720 32,W 2000 3 1720 64 [1900]]
def l_11_T3a_14:List CertItem:=[W 500 3 1720 16 [490],B 500 17200 256,B 1000 5504 64,B 500 1720 32,W 200 3 1720 64 [190],B 100 5504 256,B 100 5504 64,B 50 1720 32,W 20 3 1720 64 [19],B 10 5504 256,B 10 5504 64,B 5 1720 32,B 3 5504 256,S 54443 256 [(976,[(P 2,8),Q 11,Q 13,Q 113,(L 24169 11 [(P 2,3),Q 3,Q 19,Q 53],1)]),(996,[(P 2,2),Q 3,Q 1151,(L 7238633 3 [(P 2,3),Q 29,Q 41,Q 761],1)]),(998,[Q 2,Q 11,Q 31,Q 107,(L 1370077 2 [(P 2,2),Q 3,Q 29,Q 31,Q 127],1)])]]
def l_11_T3a_15:List CertItem:=[S 54443 256 [(976,[(P 2,3),(L 21961 17 [(P 2,3),(P 3,2),Q 5,Q 61],1),(L 569077 5 [(P 2,2),Q 3,Q 47,Q 1009],1)]),(996,[(P 2,2),(L 24994999999 3 [Q 2,(P 3,2),(L 1388611111 3 [Q 2,Q 3,Q 5,Q 37,Q 73,(L 17137 5 [(P 2,4),(P 3,2),Q 7,Q 17],1)],1)],1)]),(998,[Q 2,Q 3,Q 719,Q 2207,(L 10501 2 [(P 2,2),Q 3,(P 5,3),Q 7],1)]),(988,[(P 2,2),Q 11,(L 2272272727 5 [Q 2,Q 3,Q 41,(L 9236881 14 [(P 2,4),(P 3,2),Q 5,(L 12829 2 [(P 2,2),Q 3,Q 1069],1)],1)],1)])],B 5000 1720 16,B 2000 1720 32,B 1000 1720 128,B 1000 5504 128,W 500 3 1720 16 [490],B 200 1720 32,B 100 5504 64,B 100 5504 128,W 50 3 1720 16 [49],B 20 1720 32,B 10 5504 64,B 10 5504 128,B 5 1720 32,B 3 5504 64,B 1 17200 256]
def l_11_T3a_16:List CertItem:=[S 54445 256 [(976,[(P 2,3),Q 3,Q 47,(L 88643617 7 [(P 2,5),Q 3,(L 923371 10 [Q 2,Q 3,Q 5,Q 7,Q 4397],1)],1)]),(998,[Q 2,Q 7,(L 11261 2 [(P 2,2),Q 5,Q 563],1),(L 634237 2 [(P 2,2),Q 3,Q 17,Q 3109],1)]),(988,[(P 2,2),Q 3,(L 57077 2 [(P 2,2),Q 19,Q 751],1),(L 145987 2 [Q 2,Q 3,Q 29,Q 839],1)]),(888,[(P 2,4),Q 3119,(L 2003647 3 [Q 2,Q 3,(L 333941 2 [(P 2,2),Q 5,Q 59,Q 283],1)],1)])],W 5000 3 1720 32 [4800],W 500 3 1720 16 [480],B 500 5504 256,B 1000 1720 128,B 500 1720 32,W 200 3 1720 64 [190],B 100 5504 256,B 100 5504 64,B 50 1720 32,W 20 3 1720 64 [19],B 10 5504 256,B 10 5504 64,B 5 1720 32,B 3 5504 256]
def l_11_T3a_17:List CertItem:=[S 54446 256 [(976,[(P 2,7),(L 781234367 5 [Q 2,Q 11,Q 4507,Q 7879],1)]),(996,[(P 2,2),Q 3,Q 7,(L 16729 13 [(P 2,3),Q 3,Q 17,Q 41],1),(L 71161 11 [(P 2,3),Q 3,Q 5,Q 593],1)]),(998,[Q 2,Q 29,Q 101,(L 17070331 11 [Q 2,Q 3,Q 5,(L 569011 2 [Q 2,Q 3,Q 5,Q 13,Q 1459],1)],1)])],S 54446 256 [(976,[(P 2,3),Q 7,Q 37,(L 48261583 3 [Q 2,(P 3,4),(L 297911 11 [Q 2,Q 5,(P 31,3)],1)],1)]),(996,[(P 2,2),Q 109,(L 229353211 2 [Q 2,(P 3,2),Q 5,Q 331,Q 7699],1)]),(998,[Q 2,Q 3,(P 13,2),Q 17,Q 1801,Q 3221]),(988,[(P 2,2),Q 1999,(L 12506003 2 [Q 2,(L 6253001 7 [(P 2,3),(P 5,3),(P 13,2),Q 37],1)],1)])],B 500 1720 16,B 200 1720 32,B 100 1720 128,B 100 5504 128,B 50 1720 16,B 20 1720 32,B 10 5504 64,B 10 5504 128,B 5 1720 32,B 3 5504 64,B 1 17200 256]
def l_11_T3a_18:List CertItem:=[S 54446 256 [(998,[Q 2,(L 49999499999 7 [Q 2,Q 7,Q 67,Q 137,(L 389083 2 [Q 2,Q 3,Q 19,Q 3413],1)],1)]),(988,[(P 2,2),Q 3,(L 8333249999 7 [Q 2,(L 44189 2 [(P 2,2),(L 11047 3 [Q 2,Q 3,Q 7,Q 263],1)],1),(L 94291 2 [Q 2,Q 3,Q 5,Q 7,Q 449],1)],1)]),(888,[(P 2,4),(L 6249937493 2 [(P 2,2),(L 16091 6 [Q 2,Q 5,Q 1609],1),(L 97103 5 [Q 2,Q 47,Q 1033],1)],1)])],W 500 3 1720 32 [480],W 200 3 5504 256 [190],B 50 1720 32,W 20 3 1720 64 [19],B 10 5504 256,B 10 5504 64,B 5 1720 32,B 3 5504 256,S 54446 256 [(976,[(P 2,6),(P 7,2),Q 11,(L 2898881 3 [(P 2,6),Q 5,Q 9059],1)]),(996,[(P 2,2),Q 3,(L 14923 2 [Q 2,(P 3,2),Q 829],1),(L 558421 2 [(P 2,2),Q 3,Q 5,Q 41,Q 227],1)]),(998,[Q 2,Q 11,Q 4733,(L 960373 2 [(P 2,2),(P 3,2),Q 7,Q 37,Q 103],1)])]]
def l_11_T3a_19:List CertItem:=[S 54446 256 [(976,[(P 2,3),Q 59,Q 67,(L 3162149 2 [(P 2,2),Q 11,(L 71867 2 [Q 2,(L 35933 2 [(P 2,2),Q 13,Q 691],1)],1)],1)]),(996,[(P 2,2),(L 24999949999 6 [Q 2,(P 3,4),Q 17,Q 19,Q 41,Q 43,Q 271],1)]),(998,[Q 2,Q 3,Q 7,Q 173,(L 13762703 5 [Q 2,(L 6881351 7 [Q 2,(P 5,2),Q 7,(L 19661 2 [(P 2,2),Q 5,Q 983],1)],1)],1)]),(988,[(P 2,2),(P 11,2),Q 9091,(L 22727 5 [Q 2,Q 11,Q 1033],1)])],B 50 1720 16,B 20 1720 32,B 10 1720 128,B 10 5504 128,B 5 1720 32,B 3 5504 64,B 1 17200 256,S 54446 256 [(998,[Q 2,(P 53,2),Q 89,(L 199999 3 [Q 2,(P 3,2),Q 41,Q 271],1)]),(988,[(P 2,2),Q 3,Q 97,(L 85910567 7 [Q 2,Q 7,Q 23,Q 479,Q 557],1)]),(888,[(P 2,4),Q 7,Q 839,(L 1064191 6 [Q 2,Q 3,Q 5,Q 19,Q 1867],1)])],W 50 3 1720 32 [48],W 20 3 5504 256 [19],B 5 1720 32]
def l_11_T3a_20:List CertItem:=[B 3 5504 256,S 54446 256 [(976,[(P 2,5),(L 54091 3 [Q 2,(P 3,2),Q 5,Q 601],1),(L 57773 3 [(P 2,2),Q 11,Q 13,Q 101],1)]),(996,[(P 2,2),Q 3,(L 8333331583 3 [Q 2,Q 3,Q 5347,(L 259751 7 [Q 2,(P 5,3),Q 1039],1)],1)]),(998,[Q 2,Q 41,Q 61,Q 73,Q 137,Q 1999])],S 54446 256 [(976,[(P 2,3),Q 13,Q 103,(L 9335323 2 [Q 2,(P 3,2),Q 37,Q 107,Q 131],1)]),(996,[(P 2,2),Q 7,Q 3539,(L 1009163 2 [Q 2,Q 7,Q 11,Q 6553],1)]),(998,[Q 2,Q 3,Q 19,(L 877192807 5 [Q 2,Q 3,(P 7,2),Q 359,Q 8311],1)]),(988,[(P 2,2),(P 17,2),Q 29,(P 83,2),Q 433])],B 5 1720 16,B 3 1720 128,B 1 17200 256]
def l_11_T3a_21:List CertItem:=[S 54446 256 [(976,[(P 2,3),Q 3,(L 4166666249 3 [(P 2,3),Q 173,(L 3010597 2 [(P 2,2),Q 3,Q 31,Q 8093],1)],1)]),(996,[(P 2,2),Q 23,(L 21937 7 [(P 2,4),Q 3,Q 457],1),(L 49549 6 [(P 2,2),Q 3,Q 4129],1)]),(998,[Q 2,Q 179,Q 461,(L 605921 3 [(P 2,5),Q 5,Q 7,Q 541],1)]),(988,[(P 2,2),Q 3,Q 67,(L 124378097 3 [(P 2,4),Q 151,(L 51481 17 [(P 2,3),(P 3,2),Q 5,Q 11,Q 13],1)],1)]),(888,[(P 2,7),Q 89,Q 199,(L 44111 7 [Q 2,Q 5,Q 11,Q 401],1)])],B 5 1720 128,B 1 5504 256,S 54446 256 [(976,[(P 2,4),(P 11,2),(L 51652891 2 [Q 2,(P 3,4),Q 5,Q 43,Q 1483],1)]),(996,[(P 2,2),Q 3,Q 821,Q 1327,Q 7649]),(998,[Q 2,Q 11,Q 541,(L 8401949 2 [(P 2,2),(L 2100487 3 [Q 2,Q 3,Q 17,(L 20593 5 [(P 2,4),(P 3,2),Q 11,Q 13],1)],1)],1)])]]
def l_11_T3a_22:List CertItem:=[S 54446 256 [(976,[(P 2,3),Q 37,Q 4561,(L 74071 14 [Q 2,(P 3,2),Q 5,Q 823],1)]),(996,[(P 2,2),Q 71,(L 352112669 2 [(P 2,2),(L 88028167 6 [Q 2,Q 3,Q 29,Q 101,Q 5009],1)],1)]),(998,[Q 2,Q 3,Q 9239,(L 1803947 2 [Q 2,(L 901973 2 [(P 2,2),(L 225493 2 [(P 2,2),Q 3,Q 19,Q 23,Q 43],1)],1)],1)]),(988,[(P 2,2),Q 11,(L 19309 6 [(P 2,2),Q 3,Q 1609],1),(L 117703 3 [Q 2,(P 3,2),Q 13,Q 503],1)]),(896,[(P 2,3),Q 3,Q 19,Q 1367,(L 160423 6 [Q 2,Q 3,(L 26737 10 [(P 2,4),Q 3,Q 557],1)],1)]),(776,[(P 2,4),(P 3,2),Q 7,Q 41,Q 953,Q 2539])],S 54446 256 [(976,[(P 2,10),Q 3,Q 197,Q 373,Q 443]),(996,[(P 2,2),Q 43,(L 581395343 5 [Q 2,Q 11,Q 17,Q 223,Q 6971],1)]),(998,[Q 2,Q 19,(L 2631578921 3 [(P 2,3),Q 5,Q 17,Q 379,(L 10211 6 [Q 2,Q 5,Q 1021],1)],1)]),(988,[(P 2,2),Q 3,Q 79,Q 1999,(L 52769 3 [(P 2,5),Q 17,Q 97],1)]),(896,[(P 2,4),(P 7,2),Q 29,Q 31,Q 53,Q 2677]),(888,[(P 2,3),Q 5741,(L 2177321 3 [(P 2,3),Q 5,Q 29,Q 1877],1)]),(776,[(P 2,3),(L 26183 5 [Q 2,Q 13,Q 19,Q 53],1),(L 477409 19 [(P 2,5),Q 3,Q 4973],1)]),(968,[(P 2,3),Q 3413,(L 3662467 2 [Q 2,Q 3,Q 673,Q 907],1)]),(796,[(P 2,2),Q 3,Q 107,Q 167,(L 466357 6 [(P 2,2),Q 3,Q 11,Q 3533],1)]),(798,[Q 2,(P 7,3),Q 101,(L 1443293 2 [(P 2,2),(L 360823 3 [Q 2,Q 3,Q 7,(P 11,2),Q 71],1)],1)]),(978,[Q 2,Q 11,Q 7681,(L 591779 2 [Q 2,Q 11,Q 37,Q 727],1)])]]
def l_11_T3a_23:List CertItem:=[S 54446 256 [(976,[(P 2,3),Q 113,(L 110619469 2 [(P 2,2),(P 3,2),Q 307,(L 10009 11 [(P 2,3),(P 3,2),Q 139],1)],1)]),(996,[(P 2,2),Q 3,Q 13,Q 7477,(L 85733 2 [(P 2,2),(L 21433 5 [(P 2,3),Q 3,Q 19,Q 47],1)],1)]),(988,[(P 2,2),Q 7,Q 359,Q 367,(L 27107 2 [Q 2,(L 13553 3 [(P 2,4),Q 7,(P 11,2)],1)],1)]),(896,[(P 2,3),Q 8111,(L 1541117 2 [(P 2,2),(L 385279 3 [Q 2,Q 3,Q 157,Q 409],1)],1)]),(888,[(P 2,4),Q 3,Q 31,Q 311,(L 216091 10 [Q 2,(P 3,2),Q 5,(P 7,4)],1)]),(776,[(P 2,5),Q 17,Q 1381,(L 133109 2 [(P 2,2),Q 107,Q 311],1)]),(968,[(P 2,5),Q 11,(L 284090909 2 [(P 2,2),(P 61,2),(L 19087 19 [Q 2,Q 3,Q 3181],1)],1)]),(796,[(P 2,2),Q 19,Q 419,(L 3140309 2 [(P 2,2),Q 17,(L 46181 2 [(P 2,2),Q 5,Q 2309],1)],1)]),(798,[Q 2,Q 3,Q 167,(L 99800399 17 [Q 2,Q 107,(L 466357 6 [(P 2,2),Q 3,Q 11,Q 3533],1)],1)]),(788,[(P 2,2),Q 13,(L 1923076919 7 [Q 2,Q 7,(L 137362637 2 [(P 2,2),(L 34340659 3 [Q 2,Q 3,Q 11,(L 520313 3 [(P 2,3),Q 13,Q 5003],1)],1)],1)],1)]),(978,[Q 2,Q 3,Q 23,Q 47,(L 15417823 3 [Q 2,Q 3,Q 7,Q 43,Q 8537],1)]),(898,[Q 2,(P 97,2),Q 127,(L 41843 2 [Q 2,(L 20921 3 [(P 2,3),Q 5,Q 523],1)],1)])]]
end H3K11
namespace H3K12
open H3Core H3Tables
def l_12_T1_0:List CertItem:=[B 9000 701 2,B 90000 2221 2,B 900000 7000 2,B 9000000 7000 2,B 90000000 7000 2,B 900000000 7000 2,B 3500000000 224000 4,B 500000000 7000 2,W 1000000000 12 22400 16 [990000000],B 500000000 7000 4,B 200000000 7000 4,B 300000000 22400 32,W 750000000 24 22400 32 [380000000,110000000,32900000,76100000,41100000,38900000,20000000,990000,13100],W 150000000 12 7000 64 [140000000,9900000],W 100000000 6 22400 64 [99000000,990000,9900],B 100000000 7000 8,W 400000000 6 7000 32 [370000000],B 100000000 7000 16,W 200000000 24 22400 64 [99000000,10870000,89130000],B 50000000 7000 16,W 50000000 6 22400 64 [49000000],W 50000000 6 7000 16 [49500000],B 20000000 7000 64,B 10000000 7000 32,B 10000000 22400 64,B 5000000 7000 16,B 2000000 7000 32,B 1000000 7000 32,B 1000000 22400 64,B 500000 7000 16,B 200000 7000 32,B 100000 7000 32,B 100000 22400 64,B 50000 7000 16,B 20000 7000 32,B 10000 7000 32,B 10000 22400 64]
def l_12_T1_1:List CertItem:=[B 5000 7000 16,B 2000 7000 32,B 1000 7000 32,B 1000 22400 64,B 500 7000 16,B 200 7000 32,B 100 7000 32,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 32,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 70000 64,S 664082 256 [],B 200000000 7000 16,B 200000000 7000 16,W 200000000 24 7000 32 [180000000,19000000],B 100000000 22400 64,B 50000000 7000 16,B 20000000 7000 16,B 10000000 7000 32]
def l_12_T1_2:List CertItem:=[B 10000000 7000 64,W 10000000 24 70000 64 [9900000,99000],B 50000000 7000 16,B 20000000 7000 32,B 10000000 7000 64,W 10000000 6 70000 64 [9900000,99000],B 5000000 7000 16,B 2000000 7000 32,B 1000000 7000 64,B 1000000 22400 64,B 500000 7000 16,B 200000 7000 32,B 100000 7000 64,B 100000 22400 64,B 50000 7000 16,B 20000 7000 32,B 10000 7000 64,B 10000 22400 64,B 5000 7000 16,B 2000 7000 32,B 1000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 32,B 100 7000 64]
def l_12_T1_3:List CertItem:=[B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 70000 64,B 5 7000 16,B 3 7000 64,S 696494 256 [],S 696494 256 [],B 50000000 7000 16,B 20000000 7000 64,W 10000000 24 22400 64 [9900000]]
def l_12_T1_4:List CertItem:=[B 5000000 7000 16,B 2000000 7000 32,B 1000000 7000 64,W 1000000 24 70000 64 [990000,9900],B 500000 7000 16,B 200000 7000 32,B 100000 7000 64,W 100000 24 22400 64 [99000],B 50000 7000 16,B 20000 7000 32,B 10000 7000 64,B 10000 22400 64,B 5000 7000 16,B 2000 7000 32,B 1000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 32,B 100 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64]
def l_12_T1_5:List CertItem:=[B 1 70000 64,S 699650 256 [],B 5000000 7000 16,B 2000000 7000 64,B 1000000 22400 64,B 500000 7000 16,B 200000 7000 32,B 100000 7000 64,B 100000 22400 64,B 50000 7000 16,B 20000 7000 32,B 10000 7000 64,B 10000 22400 64,B 5000 7000 16,B 2000 7000 32,B 1000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 32]
def l_12_T1_6:List CertItem:=[B 100 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 22400 64,S 699975 256 [],B 500000 7000 16,B 200000 7000 64,B 100000 22400 64,B 50000 7000 16,B 20000 7000 32,B 10000 7000 64,B 10000 22400 64,B 5000 7000 16,B 2000 7000 32]
def l_12_T1_7:List CertItem:=[B 1000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 32,B 100 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 22400 64,S 699997 256 [],B 50000 7000 16,B 20000 7000 64,B 10000 22400 64,B 5000 7000 16,B 2000 7000 32]
def l_12_T1_8:List CertItem:=[B 1000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 32,B 100 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 22400 64,S 700000 256 [],B 5000 7000 16,B 2000 7000 64,B 1000 22400 64,B 500 7000 16,B 200 7000 32]
def l_12_T1_9:List CertItem:=[B 100 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 22400 64,S 700000 256 [],B 500 7000 16,B 200 7000 64,B 100 22400 64,B 50 7000 16,B 20 7000 32,B 10 7000 64,B 10 22400 64,B 5 7000 16]
def l_12_T1_10:List CertItem:=[B 3 7000 64,B 1 22400 64,S 700000 256 [],B 50 7000 16,B 20 7000 64,B 10 22400 64,B 5 7000 16,B 3 7000 64,B 1 22400 64,S 700000 256 [],B 5 7000 16]
def l_12_T1_11:List CertItem:=[B 3 22400 64,S 700000 256 [],S 700000 256 []]
def l_12_T2b_0:List CertItem:=[B 900 25 4,B 9000 91 4,B 90000 250 2,B 900000 250 2,B 9000000 250 2,B 90000000 250 2,B 350000000 2500 2,B 50000000 250 2,W 200000000 6 8000 32 [176000000],W 75000000 6 250 32 [38000000,5700000,7900000,8300000,1170000,10730000,3100000],W 35000000 6 250 32 [16600000,8800000],B 40000000 800 16,B 30000000 800 64,B 10000000 250 16,B 5000000 250 64,B 2000000 250 32,B 3000000 800 64,B 20000000 250 8,B 20000000 250 16,B 10000000 250 16,B 10000000 800 32,B 10000000 250 32,B 10000000 800 64,B 10000000 800 64,W 5000000 3 800 32 [4900000],B 2000000 800 64,B 1000000 800 64,B 1000000 800 64,B 500000 800 32,B 200000 800 64,B 100000 800 64,B 100000 800 32,B 100000 800 64]
def l_12_T2a_0:List CertItem:=[B 900 67 4,B 9000 234 4,B 90000 670 2,B 900000 670 2,B 9000000 670 2,B 90000000 670 2,B 350000000 21440 4,B 50000000 670 2,W 100000000 12 2144 16 [79000000,20700000],B 50000000 670 8,W 50000000 12 670 16 [38000000,9800000],B 30000000 670 8,W 45000000 12 2144 64 [28000000,2320000,13080000],B 15000000 670 16,W 20000000 12 670 64 [9200000,792000,14700],W 40000000 12 2144 64 [27000000,2970000,42800],B 10000000 670 8,W 20000000 12 670 64 [9900000,1120000],W 10000000 12 670 16 [7900000,1000000,1000000],B 5000000 670 16,W 2000000 12 670 16 [1880000,117000],B 1000000 670 16,W 1000000 6 670 16 [890000,100000],B 500000 670 16,W 200000 12 670 16 [190000],B 100000 670 16,W 100000 6 670 16 [89000,10000],B 50000 670 16,W 20000 3 670 16 [19000],B 10000 670 16,W 10000 6 670 16 [8900],B 5000 670 16,W 2000 3 670 16 [1900],B 1000 670 16,W 1000 6 670 16 [890],B 500 670 16,B 500 6700 256,B 20000000 670 32,B 10000000 670 16,W 10000000 12 670 32 [9800000]]
def l_12_T2a_1:List CertItem:=[B 10000000 670 64,B 5000000 670 32,B 2000000 670 32,B 1000000 670 32,B 1000000 670 32,W 1000000 12 670 64 [990000],B 10000000 670 64,B 5000000 670 32,B 2000000 670 32,W 3000000 12 2144 64 [2900000],W 5000000 6 670 16 [4700000],B 2000000 670 32,W 1000000 12 670 32 [890000],B 1000000 670 64,W 500000 12 670 16 [394000,29200],W 200000 12 670 16 [99000,47900,42100],B 300000 2144 64,W 5000000 12 670 16 [3800000,880000],W 2000000 3 670 32 [1900000],B 1000000 670 32,B 1000000 670 32,B 1000000 2144 64]
def l_12_T3b_0:List CertItem:=[B 900 87 4,B 9000 306 4,B 90000 870 2,B 900000 870 2,B 9000000 870 2,B 90000000 870 2,B 350000000 27840 4,B 50000000 870 4,B 50000000 870 4,W 50000000 12 870 16 [48000000],B 50000000 870 8,W 50000000 24 870 64 [29600000,9400000,6600000,3610000,780000],W 30000000 3 870 16 [27000000],W 20000000 6 870 8 [17200000],W 25000000 24 870 32 [9800000,2140000,8760000],W 15000000 24 870 64 [4900000,742000,9258000],B 5000000 870 16,W 5000000 24 870 64 [4600000,390000,9900],B 10000000 870 8,W 40000000 24 870 64 [27000000,2970000,234000],W 10000000 6 870 16 [9900000],W 10000000 12 870 32 [8900000,880000],W 10000000 12 870 64 [8900000,1000000,99000,990],W 10000000 24 870 32 [7900000,1000000,1000000],W 5000000 3 870 16 [4900000],W 2000000 3 870 32 [1900000],W 1000000 12 870 16 [980000,19800],W 1000000 6 870 32 [990000],B 500000 870 16,W 200000 12 870 16 [180000,19700],W 100000 12 870 16 [99000,990],B 100000 870 32,B 50000 870 16,W 20000 3 870 16 [19000],W 10000 6 870 16 [9900],B 10000 870 32,B 5000 870 16,B 5000 8700 128,B 20000000 870 32,W 20000000 24 870 64 [15600000,2200000,2000000]]
def l_12_T3b_1:List CertItem:=[W 10000000 24 870 32 [7800000,2010000],W 5000000 6 870 32 [3700000,620000],W 2000000 24 870 32 [889000,109000,40800],B 1000000 870 64,W 1000000 12 870 32 [990000],B 500000 870 32,W 200000 12 870 32 [98000,2070],W 100000 24 870 32 [98000],B 100000 870 32,B 50000 870 32,W 20000 6 870 32 [13700],W 10000 24 870 32 [9800],B 10000 870 32,W 5000 12 870 16 [3600,720],W 2000 3 870 32 [1900],W 1000 24 870 32 [990],B 1000 870 32,W 500 12 870 16 [360,72],B 500 2784 256,W 10000000 24 870 64 [8900000,1000000,99000],B 5000000 870 32,W 2000000 6 870 32 [990000,114000],W 1000000 24 870 64 [890000,88000,21000],B 500000 870 16,B 200000 870 16,W 100000 12 870 16 [89000,10800],B 100000 870 32,B 50000 870 16,B 20000 870 16,W 10000 12 870 16 [8900],W 10000 12 870 16 [8900,197],B 5000 870 16,B 5000 870 128,W 500000 6 870 16 [440000],W 200000 3 870 32 [190000],W 100000 12 870 64 [99000,990],W 100000 24 870 32 [99000],W 50000 3 870 16 [48000],B 20000 870 32,B 10000 870 64]
def l_12_T3b_2:List CertItem:=[B 10000 870 32,W 5000 3 870 16 [4900],B 2000 870 32,B 1000 870 64,B 1000 870 32,W 500 3 870 16 [490],B 500 2784 256,W 5000000 12 870 16 [4280000,710000],W 2000000 3 870 64 [1900000],W 1000000 24 870 64 [890000,100000,9900],W 1000000 12 870 64 [890000,58000],W 500000 6 870 16 [470000],W 200000 12 870 32 [99000,24800,72200,3940],W 100000 12 870 64 [98000],W 100000 12 870 64 [89000,6600],W 50000 6 870 16 [48000],W 20000 12 870 32 [15900,4000],W 10000 12 870 64 [9900],W 10000 12 870 64 [8900,680],W 5000 6 870 16 [4800],W 2000 12 870 32 [1590,400],W 1000 12 870 64 [990],W 1000 12 870 64 [890,84],W 500 6 870 16 [480],W 200 12 870 32 [159,40],W 100 12 870 64 [99],W 100 12 870 64 [89,6],W 50 6 870 16 [48],W 20 3 870 64 [19],B 10 870 256,B 10 2784 128,B 5 870 64,B 3 2784 128]
def l_12_T3b_3:List CertItem:=[B 1 8700 256,S 86564 256 [(568,[(P 2,4),(P 3,2),(L 6874999997 2 [(P 2,2),Q 131,Q 449,(L 29221 2 [(P 2,2),Q 3,Q 5,Q 487],1)],1)]),(856,[(P 2,4),(P 3,2),Q 7,Q 89,(L 11035313 3 [(P 2,4),Q 17,Q 29,Q 1399],1)]),(868,[(P 2,2),Q 3,Q 11,(L 7499999999 7 [Q 2,Q 19,Q 73,(L 2703677 2 [(P 2,2),Q 107,Q 6317],1)],1)])],W 5000000 24 870 32 [3800000,683000],B 500000 870 16,B 200000 870 32,B 100000 870 32,B 100000 870 16,B 50000 870 16,W 50000 24 2784 64 [49000,990],B 1000000 870 32,W 500000 6 870 16 [390000,80000],W 200000 3 870 32 [190000],B 100000 870 64,B 100000 870 32,W 50000 3 870 16 [49000],B 20000 870 32,B 10000 870 64,B 10000 870 32,B 5000 870 16,B 5000 2784 128,B 500000 870 16,W 200000 6 870 16 [190000],B 100000 870 32,B 100000 870 32,B 50000 870 16,W 20000 3 870 16 [19000],B 10000 870 32,B 10000 870 32,B 5000 870 16,B 5000 870 128,W 500000 6 870 32 [390000,90000],W 50000 3 870 16 [49000],B 20000 870 32,B 10000 870 32,B 10000 870 16,B 5000 870 16]
def l_12_T3b_4:List CertItem:=[B 5000 870 128,B 100000 870 32,B 50000 870 16,B 20000 870 32,B 10000 870 64,B 10000 870 32,B 5000 870 16,B 5000 2784 128,W 100000 24 2784 64 [99000,990],B 50000 870 32,W 20000 12 2784 64 [16400],B 5000 870 16,B 5000 2784 128,W 10000 6 2784 64 [9900],B 5000 870 32,W 2000 24 870 64 [1640],B 1000 2784 128,B 1000 870 128,B 500 870 32,W 200 3 870 64 [180],B 100 2784 128,B 100 870 128,B 50 870 32,W 20 3 870 64 [18],B 10 2784 128,B 10 870 128,B 5 870 64,B 3 2784 256]
def l_12_T3b_5:List CertItem:=[S 87000 256 [(792,[(P 2,3),Q 193,Q 607,(L 1066999 3 [Q 2,Q 3,Q 163,Q 1091],1)]),(568,[(P 2,3),(P 3,3),Q 19,(L 243664717 5 [(P 2,2),Q 3,Q 131,(L 155003 2 [Q 2,Q 19,Q 4079],1)],1)]),(956,[(P 2,2),(P 7,3),(L 728862973 6 [(P 2,2),Q 3,Q 199,(L 305219 2 [Q 2,Q 17,Q 47,Q 191],1)],1)]),(936,[(P 2,3),Q 29,(L 4310344823 5 [Q 2,Q 7,Q 37,Q 71,Q 233,Q 503],1)]),(778,[Q 2,Q 3,Q 11,Q 37,Q 199,(L 2057791 3 [Q 2,Q 3,Q 5,Q 7,Q 41,Q 239],1)])],S 87000 256 [(792,[(P 2,4),(P 3,2),(L 57131 2 [Q 2,Q 5,Q 29,Q 197],1),(L 121553 3 [(P 2,4),Q 71,Q 107],1)]),(568,[(P 2,4),Q 4129,(L 15136837 5 [(P 2,2),Q 3,Q 11,Q 13,Q 8821],1)]),(956,[(P 2,2),Q 139,Q 151,Q 1973,Q 6037]),(936,[(P 2,6),(P 3,2),(P 7,2),Q 17,Q 19,Q 43,Q 2551]),(778,[Q 2,(P 13,2),(L 2958579881 6 [(P 2,3),Q 5,(L 73964497 5 [(P 2,4),Q 3,(L 1540927 3 [Q 2,(P 3,2),(L 85607 5 [Q 2,Q 23,Q 1861],1)],1)],1)],1)]),(958,[Q 2,(L 499999999979 2 [Q 2,Q 139,Q 151,Q 1973,Q 6037],1)]),(784,[(P 2,3),Q 19,Q 263,Q 1531,(L 16339 2 [Q 2,Q 3,Q 7,Q 389],1)]),(376,[(P 2,4),Q 7,Q 31,(L 288018433 5 [(P 2,12),(P 3,2),Q 13,Q 601],1)]),(496,[(P 2,3),(L 124999999937 5 [(P 2,6),Q 7,Q 127,Q 1249,Q 1759],1)]),(592,[(P 2,3),Q 11,Q 37,Q 43,Q 47,(L 151967 5 [Q 2,(L 75983 5 [Q 2,(L 37991 7 [Q 2,Q 5,Q 29,Q 131],1)],1)],1)]),(598,[Q 2,(L 499999999799 11 [Q 2,Q 13,Q 17,Q 23,(L 49183553 5 [(P 2,6),Q 11,Q 19,Q 3677],1)],1)])]]
def l_12_T3a_0:List CertItem:=[B 900 172 4,B 9000 604 4,B 90000 1720 2,B 900000 1720 2,B 9000000 1720 2,B 90000000 1720 2,W 350000000 12 55040 16 [270000000,29000000,2340000],B 50000000 1720 8,B 50000000 1720 8,W 20000000 3 1720 8 [19000000],B 10000000 1720 8,B 10000000 1720 8,W 10000000 24 1720 32 [9900000,99000],B 50000000 1720 16,B 20000000 1720 8,B 10000000 1720 16,W 10000000 12 1720 16 [9900000],W 10000000 24 1720 64 [9600000],W 30000000 24 1720 32 [19800000,1580000],W 20000000 6 1720 16 [17000000],W 10000000 24 1720 64 [9900000],W 15000000 12 1720 32 [9600000,1280000],W 2000000 12 1720 16 [990000,10400],B 1000000 1720 32,W 1000000 6 1720 16 [990000],B 500000 1720 16,B 200000 1720 16,B 100000 1720 32,B 100000 1720 16,B 50000 1720 16,B 20000 1720 16,B 10000 1720 32,B 10000 1720 16,B 5000 1720 16,B 5000 5504 128,W 10000000 24 5504 64 [8280000,1500000,216000],W 5000000 12 1720 16 [2900000,1800000],W 2000000 24 1720 32 [990000,318000],B 500000 1720 16,W 200000 3 1720 16 [190000]]
def l_12_T3a_1:List CertItem:=[B 100000 1720 32,B 100000 1720 16,B 50000 1720 16,B 20000 1720 16,B 10000 1720 32,B 10000 1720 16,B 5000 1720 16,B 5000 5504 128,W 1000000 12 1720 32 [940000,59000,990],W 500000 3 1720 16 [470000],W 200000 3 1720 32 [190000],W 100000 12 5504 64 [99000],W 100000 12 1720 32 [99000],W 50000 3 1720 16 [49000],W 20000 3 1720 32 [19000],W 10000 12 5504 64 [9900],W 10000 12 1720 32 [9900],B 5000 1720 16,W 2000 3 1720 32 [1900],B 1000 1720 128,W 1000 6 1720 32 [990],B 500 1720 16,B 200 1720 32,B 100 1720 128,W 100 6 1720 32 [99],B 50 1720 16,W 20 3 1720 32 [19],B 10 1720 128,B 10 1720 64,B 5 1720 32,B 3 5504 256]
def l_12_T3a_2:List CertItem:=[S 153882 256 [(976,[(P 2,10),Q 19,(L 41118421 6 [(P 2,2),Q 3,Q 5,Q 7,Q 47,Q 2083],1)])],S 153882 256 [(976,[(P 2,3),Q 17,(L 5882352941 2 [(P 2,2),Q 5,(L 14033 3 [(P 2,4),Q 877],1),(L 20959 7 [Q 2,Q 3,Q 7,Q 499],1)],1)]),(996,[(P 2,2),Q 251,Q 1831,(L 435179 2 [Q 2,Q 31,Q 7019],1)]),(998,[Q 2,Q 3,Q 107,Q 1009,(L 1234991 7 [Q 2,Q 5,(L 123499 2 [Q 2,(P 3,3),Q 2287],1)],1)]),(896,[(P 2,3),Q 3,(L 33333333329 3 [(P 2,4),Q 71,Q 733,(L 40031 19 [Q 2,Q 5,Q 4003],1)],1)]),(968,[(P 2,5),Q 3,Q 13,Q 7477,(L 85733 2 [(P 2,2),(L 21433 5 [(P 2,3),Q 3,Q 19,Q 47],1)],1)])],B 10000000 1720 8,B 20000000 1720 16,W 20000000 12 1720 32 [9900000,2320000],B 10000000 1720 32,B 5000000 1720 16,W 5000000 24 5504 64 [4900000],B 5000000 1720 16,W 2000000 3 1720 16 [1800000],B 1000000 1720 32,W 2000000 24 5504 64 [1900000,99000],W 5000000 12 1720 16 [4900000],B 2000000 1720 32,B 1000000 5504 64,B 1000000 1720 64,B 500000 1720 16,B 200000 1720 32,B 100000 1720 32,B 100000 1720 32,B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,B 10000 1720 32]
def l_12_T3a_3:List CertItem:=[B 5000 1720 16,B 5000 5504 128,B 5000000 1720 32,W 2000000 24 5504 64 [1900000],W 1000000 6 5504 64 [990000],B 500000 1720 16,W 200000 6 1720 16 [190000,9900],W 100000 24 1720 64 [99000],W 100000 6 1720 32 [99000],B 50000 1720 16,W 50000 24 5504 64 [49000,990],W 500000 3 1720 16 [480000],W 200000 24 1720 64 [190000],W 100000 6 5504 64 [99000],B 50000 1720 16,W 20000 6 1720 16 [19000,990],W 10000 12 1720 64 [9900],B 10000 1720 32,W 10000 24 5504 64 [9900,99],W 50000 3 1720 16 [48000],W 20000 24 1720 64 [19000],W 10000 6 5504 64 [9900],B 5000 1720 16,W 5000 12 5504 128 [4900],W 5000 3 1720 16 [4900],W 2000 24 1720 64 [1900],W 1000 6 5504 64 [990],W 1000 12 5504 128 [990],W 500 3 1720 16 [490]]
def l_12_T3a_4:List CertItem:=[W 200 24 1720 64 [190],W 100 6 1720 256 [99],W 100 24 5504 128 [99],W 50 3 1720 16 [49],W 20 6 1720 128 [19],B 10 5504 128,B 5 1720 16,B 3 1720 128,B 1 5504 256,S 163196 256 [(988,[(P 2,2),Q 11,Q 41,Q 653,(L 763999 3 [Q 2,Q 3,Q 223,Q 571],1)])],B 5 1720 32,B 2 5504 256]
def l_12_T3a_5:List CertItem:=[S 163196 256 [(976,[(P 2,3),Q 113,(L 995575219 2 [Q 2,Q 3,Q 11,(L 15084473 3 [(P 2,3),Q 13,(L 145043 2 [Q 2,Q 47,Q 1543],1)],1)],1)]),(988,[(P 2,2),Q 7,Q 13,Q 8087,(L 305741 2 [(P 2,2),Q 5,(L 15287 5 [Q 2,Q 7643],1)],1)])],S 163196 256 [(976,[(P 2,10),Q 13,Q 769,(L 87917 2 [(P 2,2),Q 31,Q 709],1)]),(998,[Q 2,Q 3,Q 7499,(L 20002667 2 [Q 2,Q 191,(L 52363 5 [Q 2,(P 3,2),Q 2909],1)],1)]),(988,[(P 2,2),Q 2437,Q 4733,(L 19507 2 [Q 2,Q 3,Q 3251],1)]),(888,[(P 2,3),Q 97,Q 1999,(L 580187 2 [Q 2,Q 139,Q 2087],1)])]]
def l_12_T3a_6:List CertItem:=[S 163196 256 [(976,[(P 2,3),Q 3,Q 7,Q 11,Q 8863,(L 54949 2 [(P 2,2),Q 3,Q 19,Q 241],1)]),(998,[Q 2,Q 11,Q 71,Q 1019,(L 565441 22 [(P 2,6),Q 3,Q 5,Q 19,Q 31],1)]),(988,[(P 2,2),Q 3,Q 19,Q 37,(L 106685633 3 [(P 2,6),Q 31,(L 53773 2 [(P 2,2),Q 3,Q 4481],1)],1)]),(896,[(P 2,3),Q 47,Q 163,Q 3251,Q 4517]),(888,[(P 2,4),(P 11,2),Q 17,Q 101,(L 270749 2 [(P 2,2),Q 113,Q 599],1)]),(968,[(P 2,5),(L 28124999999 13 [Q 2,(L 14062499999 7 [Q 2,(L 7031249999 7 [Q 2,Q 277,Q 853,(L 14879 7 [Q 2,Q 43,Q 173],1)],1)],1)],1)]),(688,[(P 2,3),Q 3,Q 631,(L 59429477 2 [(P 2,2),Q 2837,Q 5237],1)])],W 20000000 24 1720 32 [17800000,2000000],B 10000000 1720 32,B 5000000 1720 32,W 2000000 3 1720 32 [1800000],W 3000000 24 1720 32 [2160000,820000,19800],W 5000000 6 1720 16 [4900000],W 5000000 24 1720 32 [2900000,173000,1907000],W 5000000 24 1720 32 [3700000,348000],W 2000000 24 1720 64 [980000,58800],W 1000000 24 5504 64 [780000,200000,19800,198],W 1000000 24 1720 32 [788000,11880,22320,175800],W 500000 3 1720 32 [480000],W 200000 24 1720 32 [89000,10800,468],W 100000 24 1720 64 [79000,19000,1980],W 100000 24 1720 32 [79000,10000],W 50000 3 1720 32 [49000],W 20000 24 1720 32 [9600,428],W 10000 24 5504 64 [8900,1080],W 10000 24 1720 32 [8900],B 5000 1720 32,W 2000 24 1720 32 [980,24],W 1000 24 1720 128 [980],W 1000 24 1720 32 [890]]
def l_12_T3a_7:List CertItem:=[B 500 1720 32,W 200 3 1720 64 [180],W 100 24 1720 128 [98],W 100 24 1720 32 [89],B 50 1720 32,W 20 24 1720 64 [14],B 10 5504 256,B 10 1720 256,B 5 1720 256,B 1 5504 128,S 168539 256 [(976,[(P 2,4),Q 3,Q 137,Q 281,(L 519521 6 [(P 2,5),Q 5,Q 17,Q 191],1)])]]
def l_12_T3a_8:List CertItem:=[S 168539 256 [(976,[(P 2,3),(L 119999999747 2 [Q 2,Q 11,Q 307,Q 2677,Q 6637],1)])],S 168539 256 [(976,[(P 2,10),(L 937499999 7 [Q 2,Q 181,(L 2589779 2 [Q 2,Q 37,Q 79,Q 443],1)],1)]),(776,[(P 2,3),Q 3,Q 7,Q 13,(P 31,2),(L 457399 3 [Q 2,(P 3,2),(L 25411 7 [Q 2,Q 3,Q 5,Q 7,(P 11,2)],1)],1)])]]
def l_12_T3a_9:List CertItem:=[S 168539 256 [(976,[(P 2,3),(P 3,2),Q 163,Q 409,(L 199999 3 [Q 2,(P 3,2),Q 41,Q 271],1)]),(988,[(P 2,2),Q 3,(L 79999999999 6 [Q 2,Q 3,Q 163,Q 409,(L 199999 3 [Q 2,(P 3,2),Q 41,Q 271],1)],1)]),(776,[(P 2,5),(L 29999999993 3 [(P 2,3),Q 19,Q 73,(L 2703677 2 [(P 2,2),Q 107,Q 6317],1)],1)])],B 5000000 1720 16,B 2000000 1720 32,B 1000000 1720 32,B 1000000 1720 64,W 1000000 24 5504 64 [990000],W 5000000 12 1720 32 [3800000,207000],W 2000000 24 1720 64 [980000,39400],B 500000 1720 32,W 200000 3 1720 32 [190000],B 100000 5504 64,B 100000 1720 32,W 50000 6 1720 16 [39000,8000],B 20000 1720 32,B 10000 5504 64,B 10000 1720 32,W 5000 3 1720 16 [4700],B 2000 1720 32,B 1000 1720 128,B 1000 1720 32,W 500 3 1720 16 [480],B 500 55040 256]
def l_12_T3a_10:List CertItem:=[B 500000 1720 16,B 200000 1720 32,B 100000 1720 32,B 100000 1720 64,B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,B 10000 1720 64,B 5000 1720 16,B 5000 5504 128,W 500000 3 1720 32 [490000],W 200000 24 1720 64 [99000,19800],B 50000 1720 32,B 20000 1720 32,B 10000 5504 64,B 10000 1720 32,W 5000 3 1720 16 [4800],B 2000 1720 32,B 1000 1720 128,B 1000 1720 32,W 500 3 1720 16 [480],B 500 55040 256,B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,B 10000 1720 64,B 5000 1720 16,B 5000 5504 128]
def l_12_T3a_11:List CertItem:=[B 50000 1720 32,W 20000 12 1720 64 [9900,840],W 5000 12 1720 16 [3900,800],B 2000 1720 32,W 1000 24 1720 128 [990],B 1000 1720 32,W 500 3 1720 16 [490],B 500 55040 256,B 5000 1720 16,B 5000 5504 128,B 5000 1720 32,W 2000 3 1720 64 [1800],W 500 6 1720 16 [470],B 500 55040 256,B 1000 5504 128,B 500 1720 32,W 200 3 1720 64 [180]]
def l_12_T3a_12:List CertItem:=[B 100 55040 256,B 100 5504 128,B 50 1720 32,W 20 12 1720 64 [15],B 10 55040 256,B 10 5504 128,B 5 1720 64,B 2 5504 256,S 170275 256 [(976,[(P 2,3),(P 3,2),Q 563,(L 24176041 11 [(P 2,3),Q 3,Q 5,Q 7,Q 17,Q 1693],1)]),(998,[Q 2,Q 7,Q 677,(L 103397341 6 [(P 2,2),Q 3,Q 5,Q 271,Q 6359],1)])]]
def l_12_T3a_13:List CertItem:=[S 170275 256 [(976,[(P 2,10),Q 47,Q 257,(L 79231 3 [Q 2,Q 3,Q 5,Q 19,Q 139],1)]),(996,[(P 2,2),Q 3,(L 100613 2 [(P 2,2),(L 25153 10 [(P 2,6),Q 3,Q 131],1)],1),(L 811691 6 [Q 2,Q 5,Q 11,Q 47,Q 157],1)]),(998,[Q 2,(L 221281 13 [(P 2,5),Q 3,Q 5,Q 461],1),(L 2214379 2 [Q 2,(P 3,4),(L 13669 6 [(P 2,2),Q 3,Q 17,Q 67],1)],1)]),(896,[(P 2,4),Q 6229,(L 9833039 19 [Q 2,Q 17,Q 137,Q 2111],1)]),(888,[(P 2,3),Q 3,Q 103,(L 396440129 3 [(P 2,6),Q 7,Q 149,Q 5939],1)]),(776,[(P 2,3),Q 19,Q 3467,(L 1859639 11 [Q 2,Q 11,Q 137,Q 617],1)])],S 170275 256 [(976,[(P 2,3),(L 122499999997 2 [(P 2,2),Q 3,Q 11,Q 139,Q 1259,Q 5303],1)]),(996,[(P 2,2),Q 23,Q 2609,(L 4082857 5 [(P 2,3),Q 3,Q 17,(L 10007 5 [Q 2,Q 5003],1)],1)]),(998,[Q 2,Q 3,Q 353,Q 661,(L 700001 3 [(P 2,5),(P 5,5),Q 7],1)]),(988,[(P 2,2),Q 1439,(L 170257123 2 [Q 2,(P 3,2),Q 7,(L 1351247 5 [Q 2,Q 13,(L 51971 2 [Q 2,Q 5,Q 5197],1)],1)],1)]),(896,[(P 2,3),Q 3,Q 43,Q 101,(L 9402103 5 [Q 2,(P 3,3),Q 157,Q 1109],1)]),(888,[(P 2,4),Q 7,Q 13,Q 383,Q 443,Q 3967]),(776,[(P 2,5),(P 3,3),Q 7,Q 809,(L 200293 5 [(P 2,2),Q 3,(L 16691 6 [Q 2,Q 5,Q 1669],1)],1)]),(968,[(P 2,5),Q 3,Q 11,Q 139,Q 1259,Q 5303])],B 5000000 1720 32,B 1000000 1720 32,W 1000000 6 1720 64 [990000],W 500000 3 1720 16 [490000],B 200000 1720 32,B 100000 1720 64,B 100000 1720 64,W 50000 3 1720 16 [49000],B 20000 1720 32,B 10000 1720 32,B 10000 1720 64,B 5000 1720 16,B 5000 5504 128,B 500000 1720 16,B 200000 1720 32,B 100000 1720 64,B 50000 1720 16,B 20000 1720 32,B 10000 1720 32]
def l_12_T3a_14:List CertItem:=[W 20000 12 5504 64 [19000],B 50000 1720 16,B 20000 1720 32,B 10000 1720 64,B 10000 5504 64,B 5000 1720 16,B 2000 1720 32,B 1000 1720 64,B 1000 1720 128,B 500 1720 16,B 500 5504 256,B 500000 1720 32,W 200000 3 1720 64 [190000],B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,B 10000 1720 64,B 5000 1720 16,B 5000 5504 128,B 50000 1720 16,B 20000 1720 32,B 10000 1720 64,B 10000 5504 64,B 5000 1720 16,B 2000 1720 32,B 1000 1720 64,W 1000 6 1720 64 [990],B 500 1720 16]
def l_12_T3a_15:List CertItem:=[B 500 5504 256,B 50000 1720 32,W 20000 3 1720 64 [19000],B 5000 1720 16,B 5000 5504 128,B 5000 1720 16,B 2000 1720 32,B 1000 1720 64,B 1000 1720 128,B 500 1720 16,B 500 5504 256,B 5000 1720 32,W 2000 3 1720 64 [1900],B 1000 5504 128,B 500 1720 16,W 500 6 5504 256 [490],B 500 1720 32,W 200 3 1720 64 [190],B 100 5504 128]
def l_12_T3a_16:List CertItem:=[W 100 6 5504 256 [99],B 50 1720 32,W 20 3 1720 64 [19],B 10 5504 128,B 10 55040 256,B 5 1720 32,B 3 17200 256,S 171138 256 [(976,[(P 2,11),Q 19,(L 25442023 5 [Q 2,Q 3,Q 271,(L 15647 5 [Q 2,Q 7823],1)],1)]),(998,[Q 2,Q 3,(L 27509 2 [(P 2,2),Q 13,(P 23,2)],1),(L 5998037 3 [(P 2,2),Q 11,(L 136319 7 [Q 2,(P 7,2),Q 13,Q 107],1)],1)]),(988,[(P 2,2),(P 7,2),Q 11,Q 13,Q 101,Q 191,Q 1831]),(896,[(P 2,4),Q 3,Q 397,Q 2591,(L 20051 2 [Q 2,(P 5,2),Q 401],1)]),(888,[(P 2,3),(L 83267 2 [Q 2,Q 17,Q 31,Q 79],1),(L 1486183 3 [Q 2,Q 3,(L 247697 3 [(P 2,4),Q 113,Q 137],1)],1)]),(968,[(P 2,3),Q 3,Q 23,(L 1793478259 3 [Q 2,(P 3,2),Q 11,Q 13,Q 641,Q 1087],1)])]]
def l_12_T3a_17:List CertItem:=[S 171138 256 [(976,[(P 2,3),Q 3,Q 13,(L 3173076923 2 [Q 2,(L 1586538461 2 [(P 2,2),Q 5,Q 13,Q 31,Q 41,Q 4801],1)],1)]),(996,[(P 2,2),Q 7,(L 35357142857 3 [(P 2,3),(P 7,2),(L 90196793 3 [(P 2,3),Q 7,(L 1610657 3 [(P 2,5),(L 50333 2 [(P 2,2),(L 12583 5 [Q 2,(P 3,3),Q 233],1)],1)],1)],1)],1)]),(998,[Q 2,Q 101,Q 149,(L 32892551 19 [Q 2,(P 5,2),Q 31,(L 21221 2 [(P 2,2),Q 5,Q 1061],1)],1)]),(988,[(P 2,2),Q 3,Q 157,(L 525477707 2 [Q 2,Q 13,Q 907,(L 22283 2 [Q 2,Q 13,Q 857],1)],1)]),(896,[(P 2,3),Q 173,(L 715317919 3 [Q 2,Q 3,Q 7,Q 239,(L 71261 3 [(P 2,2),Q 5,Q 7,Q 509],1)],1)]),(888,[(P 2,4),Q 19,Q 23,(L 141590389 6 [(P 2,2),Q 3,Q 941,(L 12539 2 [Q 2,Q 6269],1)],1)]),(968,[(P 2,5),(P 7,3),(L 90196793 3 [(P 2,3),Q 7,(L 1610657 3 [(P 2,5),(L 50333 2 [(P 2,2),(L 12583 5 [Q 2,(P 3,3),Q 233],1)],1)],1)],1)]),(688,[(P 2,3),Q 3,Q 7,Q 827,(L 7125583 3 [Q 2,Q 3,Q 257,Q 4621],1)]),(978,[Q 2,Q 11,(L 15679 11 [Q 2,(P 3,2),Q 13,Q 67],1),(L 2870081 3 [(P 2,6),Q 5,Q 8969],1)]),(768,[(P 2,3),Q 13,Q 17,Q 1871,(L 299281 21 [(P 2,4),Q 3,Q 5,Q 29,Q 43],1)])],W 5000000 24 1720 64 [3800000,214000],B 500000 1720 32,W 200000 12 1720 32 [99000,1940],W 100000 24 1720 64 [98000,1980],W 100000 12 1720 32 [99000],B 50000 1720 32,W 20000 12 1720 32 [12800],W 10000 24 1720 64 [9900],W 10000 6 1720 32 [9900],B 5000 1720 32,W 2000 6 1720 32 [990,11],W 1000 24 1720 64 [990],W 1000 6 1720 32 [990],B 500 1720 32,W 200 3 1720 32 [180],W 100 24 1720 64 [99],W 100 6 1720 32 [99],B 50 1720 32,W 20 12 1720 32 [14],B 10 1720 128,B 10 1720 64,B 5 1720 32,B 3 1720 256]
def l_12_T3a_18:List CertItem:=[B 1 5504 256,S 171655 256 [(976,[(P 2,3),(P 3,6),(L 170781893 2 [(P 2,2),Q 41,Q 389,Q 2677],1)])],B 500000 1720 16,B 200000 1720 32,B 100000 1720 32,W 200000 24 5504 64 [190000],B 500000 1720 32,W 200000 24 1720 64 [99000,990,18],B 50000 1720 32,W 20000 3 1720 32 [19000],B 10000 5504 64,B 10000 1720 32,B 5000 1720 32,W 2000 3 1720 32 [1900],B 1000 1720 128,B 1000 1720 32,B 500 1720 32,B 500 55040 256]
def l_12_T3a_19:List CertItem:=[B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,B 10000 1720 64,B 5000 1720 16,B 5000 5504 128,B 50000 1720 32,W 20000 3 1720 64 [18000],W 5000 6 1720 16 [4700],B 2000 1720 32,B 1000 1720 128,B 1000 1720 32,W 500 3 1720 16 [470],B 500 55040 256,B 5000 1720 16,B 5000 5504 128,B 5000 1720 32,W 2000 3 1720 64 [1800],W 500 3 1720 16 [470],B 500 55040 256,B 1000 5504 128]
def l_12_T3a_20:List CertItem:=[B 500 1720 32,W 200 3 1720 64 [180],B 100 55040 256,B 100 5504 128,B 50 1720 32,W 20 3 1720 64 [18],B 10 55040 256,B 10 5504 128,B 5 1720 64,B 3 55040 256]
def l_12_T3a_21:List CertItem:=[S 171828 256 [(976,[(P 2,11),Q 569,Q 859,Q 997]),(996,[(P 2,2),Q 3,Q 7,(P 11,2),Q 13,Q 491,(L 15383 5 [Q 2,Q 7691],1)]),(998,[Q 2,Q 17,(L 29352941147 2 [Q 2,Q 5153,(L 2848141 6 [(P 2,2),(P 3,2),Q 5,(L 15823 3 [Q 2,(P 3,3),Q 293],1)],1)],1)])],S 171828 256 [(976,[(P 2,3),Q 7,(L 17821428571 2 [Q 2,(P 3,3),Q 5,Q 11,(L 6000481 23 [(P 2,5),(P 3,4),Q 5,Q 463],1)],1)]),(996,[(P 2,2),Q 67,Q 9281,(L 401237 2 [(P 2,2),(P 11,2),Q 829],1)]),(998,[Q 2,Q 3,Q 797,(L 208699289 3 [(P 2,3),Q 7,(L 3726773 2 [(P 2,2),Q 7,Q 167,Q 797],1)],1)]),(988,[(P 2,2),Q 71,Q 1669,(L 2105503 5 [Q 2,Q 3,Q 7,(L 50131 2 [Q 2,(P 3,2),Q 5,Q 557],1)],1)]),(896,[(P 2,3),Q 3,(P 19,2),Q 61,(L 1888349 2 [(P 2,2),Q 7,Q 11,Q 6131],1)]),(888,[(P 2,4),Q 397,(L 157115869 22 [(P 2,2),Q 3,Q 7,Q 13,(L 143879 7 [Q 2,Q 7,Q 43,Q 239],1)],1)]),(776,[(P 2,5),(P 3,2),Q 13,(L 266559829 2 [(P 2,2),Q 3,Q 929,(L 23911 6 [Q 2,Q 3,Q 5,Q 797],1)],1)]),(968,[(P 2,5),Q 3,Q 79,Q 167,(L 787981 6 [(P 2,2),Q 3,Q 5,Q 23,Q 571],1)])],B 500000 1720 32,B 200000 1720 64,B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,B 10000 1720 64,B 5000 1720 16,B 5000 5504 128,B 50000 1720 16,B 20000 1720 32,B 10000 1720 64,W 10000 6 1720 64 [9900],B 5000 1720 16,B 5000 5504 128,B 50000 1720 32,B 20000 1720 64,B 5000 1720 16]
def l_12_T3a_22:List CertItem:=[B 5000 5504 128,B 5000 1720 16,B 5000 5504 128,B 5000 1720 32,W 2000 24 1720 32 [1900],B 1000 5504 128,B 1000 5504 128,B 500 1720 32,W 200 6 1720 32 [190],B 100 5504 128,B 100 5504 128,B 50 1720 32,W 20 6 1720 32 [18],B 10 5504 128,B 10 5504 128,B 5 1720 32,B 3 5504 128]
def l_12_T3a_23:List CertItem:=[S 171950 256 [(976,[(P 2,9),Q 7,(L 278738839 6 [Q 2,(P 3,2),Q 7,Q 127,(L 17419 3 [Q 2,Q 3,Q 2903],1)],1)]),(988,[(P 2,2),Q 43,(L 5808139529 3 [(P 2,3),Q 37,(L 19622093 2 [(P 2,2),Q 7,(L 700789 6 [(P 2,2),Q 3,Q 11,Q 5309],1)],1)],1)]),(888,[(P 2,3),(L 24091 7 [Q 2,Q 3,Q 5,Q 11,Q 73],1),(L 5183471 13 [Q 2,Q 5,Q 17,(L 30491 2 [Q 2,Q 5,Q 3049],1)],1)])],S 171950 256 [(976,[(P 2,3),Q 3,Q 11,Q 167,(L 22659227 2 [Q 2,Q 2437,Q 4649],1)]),(996,[(P 2,2),Q 1493,Q 3923,(L 42641 3 [(P 2,4),Q 5,Q 13,Q 41],1)]),(998,[Q 2,(P 7,2),Q 11,Q 13,Q 29,(L 2458133 2 [(P 2,2),Q 17,Q 37,Q 977],1)]),(988,[(P 2,2),Q 3,(L 30763 2 [Q 2,(P 3,2),Q 1709],1),(L 2706173 2 [(P 2,2),(P 7,2),(L 13807 5 [Q 2,(P 3,2),Q 13,Q 59],1)],1)]),(896,[(P 2,3),Q 41,Q 181,Q 1451,(L 11597 3 [(P 2,2),Q 13,Q 223],1)]),(888,[(P 2,4),Q 11,Q 31,Q 659,(L 277847 5 [Q 2,(L 138923 5 [Q 2,Q 7,Q 9923],1)],1)]),(968,[(P 2,5),(L 31218749999 13 [Q 2,(L 15609374999 7 [Q 2,Q 7,(L 1114955357 2 [(P 2,2),(L 278738839 6 [Q 2,(P 3,2),Q 7,Q 127,(L 17419 3 [Q 2,Q 3,Q 2903],1)],1)],1)],1)],1)])],W 500000 6 1720 64 [390000,90000],B 50000 1720 32,W 20000 12 1720 32 [12800],W 10000 24 1720 64 [9900],W 10000 6 1720 32 [9900],B 5000 1720 32,W 2000 12 1720 32 [1800],W 1000 24 1720 64 [990],W 1000 6 1720 32 [990],B 500 1720 32,W 200 12 1720 32 [180],B 100 1720 128,W 100 6 1720 32 [99],B 50 1720 32,B 20 1720 64,B 10 1720 128]
def l_12_T3a_24:List CertItem:=[B 10 1720 64,B 5 1720 32,B 3 5504 128,B 1 17200 256,S 171980 256 [(976,[(P 2,3),(P 3,2),(L 13883333333 2 [(P 2,2),(P 11,2),Q 103,(L 278491 2 [Q 2,Q 3,Q 5,Q 9283],1)],1)]),(996,[(P 2,2),Q 13,Q 1051,(L 18290273 3 [(P 2,5),Q 7,Q 11,Q 13,Q 571],1)])],B 50000 1720 16,B 20000 1720 32,B 10000 1720 32,W 10000 24 1720 32 [9900],B 10000 5504 64,B 50000 1720 32,W 20000 3 1720 64 [18000],B 5000 1720 32,B 2000 1720 32,B 1000 1720 128,B 1000 1720 32,B 500 1720 32]
def l_12_T3a_25:List CertItem:=[B 500 55040 256,B 5000 1720 16,B 5000 5504 128,B 5000 1720 32,W 2000 3 1720 64 [1800],B 500 1720 32,B 500 55040 256,B 1000 5504 128,B 500 1720 32,W 200 3 1720 64 [180],B 100 55040 256,B 100 5504 128,B 50 1720 32]
def l_12_T3a_26:List CertItem:=[W 20 3 1720 64 [18],B 10 55040 256,B 10 5504 128,B 5 1720 64,B 3 55040 256,S 171990 256 [(976,[(P 2,9),(L 1952734373 2 [(P 2,2),Q 29,(L 16833917 2 [(P 2,2),Q 11,(L 382589 2 [(P 2,2),Q 101,Q 947],1)],1)],1)]),(996,[(P 2,2),Q 3,(L 83316666583 3 [Q 2,(P 3,4),Q 3911,(L 131501 2 [(P 2,2),(P 5,3),Q 263],1)],1)]),(998,[Q 2,Q 61,Q 293,(L 27969563 2 [Q 2,Q 97,(L 144173 2 [(P 2,2),Q 7,Q 19,Q 271],1)],1)])],S 171990 256 [(976,[(P 2,3),Q 109,(L 1146559633 10 [(P 2,4),Q 3,Q 491,(L 48649 7 [(P 2,3),Q 3,Q 2027],1)],1)]),(996,[(P 2,2),Q 7,(L 35707142857 5 [(P 2,3),Q 3,Q 7,Q 11,Q 17,Q 23,(L 49417 5 [(P 2,3),Q 3,Q 29,Q 71],1)],1)]),(998,[Q 2,Q 3,(L 117389 2 [(P 2,2),(L 29347 3 [Q 2,Q 3,Q 67,Q 73],1)],1),(L 1419497 3 [(P 2,3),Q 13,(L 13649 3 [(P 2,4),Q 853],1)],1)]),(988,[(P 2,2),(L 149183 5 [Q 2,Q 11,Q 6781],1),(L 1675459 2 [Q 2,(P 3,3),Q 19,Q 23,Q 71],1)]),(896,[(P 2,3),Q 3,Q 89,(L 468071161 11 [(P 2,3),Q 3,Q 5,Q 23,(L 169591 6 [Q 2,Q 3,Q 5,Q 5653],1)],1)]),(888,[(P 2,4),Q 127,(L 492027559 3 [Q 2,Q 3,Q 11,Q 503,(L 14821 2 [(P 2,2),Q 3,Q 5,Q 13,Q 19],1)],1)]),(776,[(P 2,5),(P 3,2),Q 31,(L 111984767 5 [Q 2,(L 55992383 5 [Q 2,(L 27996191 22 [Q 2,Q 5,Q 53,Q 101,Q 523],1)],1)],1)]),(968,[(P 2,5),Q 3,(P 7,2),Q 11,Q 17,Q 23,(L 49417 5 [(P 2,3),Q 3,Q 29,Q 71],1)])],B 50000 1720 32]
def l_12_T3a_27:List CertItem:=[B 20000 1720 64,B 5000 1720 16,B 5000 5504 128,B 5000 1720 16,B 5000 5504 128,B 5000 1720 32,W 2000 12 1720 32 [1900],B 1000 5504 128,B 1000 5504 128,B 500 1720 32,W 200 6 1720 32 [190],B 100 5504 128,B 100 5504 128,B 50 1720 32,W 20 6 1720 32 [19],B 10 5504 128,B 10 5504 128,B 5 1720 32,B 3 5504 128]
def l_12_T3a_28:List CertItem:=[B 1 55040 256,S 171995 256 [(976,[(P 2,3),Q 3,(P 29,2),(L 49539239 7 [Q 2,Q 7,(L 3538517 2 [(P 2,2),(P 17,2),Q 3061],1)],1)]),(996,[(P 2,2),Q 43,Q 4999,(L 1162907 2 [Q 2,Q 173,Q 3361],1)]),(998,[Q 2,Q 41,(L 99551 7 [Q 2,(P 5,2),Q 11,Q 181],1),(L 122489 3 [(P 2,3),Q 61,Q 251],1)]),(988,[(P 2,2),Q 3,Q 37,Q 2683,(L 839369 3 [(P 2,3),Q 239,Q 439],1)]),(896,[(P 2,3),Q 7,Q 19,Q 79,Q 2797,Q 4253]),(888,[(P 2,4),(L 62493749993 3 [(P 2,3),Q 2309,(L 3383161 13 [(P 2,3),Q 3,Q 5,(P 11,2),Q 233],1)],1)]),(968,[(P 2,5),(L 136879 6 [Q 2,Q 3,Q 7,Q 3259],1),(L 228281 3 [(P 2,3),Q 5,Q 13,Q 439],1)])],W 50000 12 1720 32 [38000,2740],B 5000 1720 32,W 2000 3 1720 32 [1900],B 1000 1720 64,B 1000 1720 32,B 500 1720 32,B 500 17200 256,B 10000 5504 64,B 5000 1720 32,W 2000 3 1720 64 [1800],W 500 3 1720 16 [470]]
def l_12_T3a_29:List CertItem:=[B 500 55040 256,B 1000 5504 128,B 500 1720 32,W 200 3 1720 64 [180],B 100 55040 256,B 100 5504 128,B 50 1720 32,W 20 3 1720 64 [18],B 10 55040 256,B 10 5504 128,B 5 1720 32]
def l_12_T3a_30:List CertItem:=[B 3 55040 256,S 171999 256 [(976,[(P 2,8),Q 7,(L 558024553 13 [(P 2,3),(P 3,4),Q 31,(L 27779 2 [Q 2,Q 17,Q 19,Q 43],1)],1)]),(996,[(P 2,2),Q 3,Q 11,Q 557,Q 2459,Q 5531]),(998,[Q 2,Q 71,(L 7042112669 2 [(P 2,2),Q 4297,(L 409711 7 [Q 2,Q 3,Q 5,Q 7,Q 1951],1)],1)])],S 171999 256 [(976,[(P 2,3),Q 617,Q 4409,(L 45949 2 [(P 2,2),Q 3,Q 7,Q 547],1)]),(996,[(P 2,2),Q 1181,Q 2971,(L 71249 3 [(P 2,4),Q 61,Q 73],1)]),(998,[Q 2,Q 3,(P 7,4),(L 69414133 5 [(P 2,2),Q 3,Q 197,(L 29363 2 [Q 2,Q 53,Q 277],1)],1)]),(988,[(P 2,2),(L 241249 11 [(P 2,5),Q 3,Q 7,Q 359],1),(L 1036253 2 [(P 2,2),(P 7,2),Q 17,Q 311],1)]),(896,[(P 2,3),Q 3,(L 58687 6 [Q 2,Q 3,Q 9781],1),(L 709967 5 [Q 2,(L 354983 5 [Q 2,Q 23,Q 7717],1)],1)]),(888,[(P 2,4),Q 7727,(L 8088359 11 [Q 2,(L 4044179 2 [Q 2,Q 61,(L 33149 2 [(P 2,2),Q 8287],1)],1)],1)]),(776,[(P 2,5),(P 3,5),Q 17,Q 19,Q 43,Q 47,Q 197]),(968,[(P 2,5),Q 3,(L 10416458333 2 [(P 2,2),Q 7,Q 61,(L 6098629 2 [(P 2,2),Q 3,Q 479,Q 1061],1)],1)])],W 5000 6 1720 16 [4900],W 2000 3 1720 32 [1900],B 1000 5504 128,B 1000 5504 128,W 500 6 1720 16 [480],W 200 3 1720 32 [190],B 100 5504 128]
def l_12_T3a_31:List CertItem:=[B 100 5504 128,W 50 3 1720 16 [48],W 20 3 1720 32 [19],B 10 5504 128,B 10 5504 128,B 5 1720 32,B 3 5504 128,B 1 55040 256,S 171999 256 [(976,[(P 2,3),Q 3,Q 11,(L 22727 5 [Q 2,Q 11,Q 1033],1),(L 166667 2 [Q 2,Q 167,Q 499],1)]),(996,[(P 2,2),Q 13,(L 47569 17 [(P 2,4),Q 3,Q 991],1),(L 404267 2 [Q 2,Q 131,Q 1543],1)]),(998,[Q 2,Q 11,Q 263,Q 1777,(L 97259 6 [Q 2,Q 7,Q 6947],1)]),(988,[(P 2,2),Q 3,Q 7,Q 787,(L 15126611 6 [Q 2,Q 5,(L 1512661 6 [(P 2,2),Q 3,Q 5,Q 17,Q 1483],1)],1)]),(896,[(P 2,3),(L 124998749987 2 [Q 2,Q 11,Q 101,Q 5351,(L 10513 7 [(P 2,4),(P 3,2),Q 73],1)],1)]),(888,[(P 2,4),Q 11,Q 101,Q 5351,(L 10513 7 [(P 2,4),(P 3,2),Q 73],1)]),(968,[(P 2,5),Q 29,Q 61,(L 17665171 10 [Q 2,Q 3,Q 5,(L 588839 11 [Q 2,Q 227,Q 1297],1)],1)])],W 5000 12 1720 32 [3900,800],B 500 1720 32,B 500 17200 256]
def l_12_T3a_32:List CertItem:=[B 1000 5504 64,B 500 1720 32,W 200 3 1720 64 [180],B 100 55040 256,B 100 5504 128,B 50 1720 32,W 20 3 1720 64 [18],B 10 55040 256,B 10 5504 128,B 5 1720 32,B 3 55040 256]
def l_12_T3a_33:List CertItem:=[S 171999 256 [(976,[(P 2,7),(L 7812484367 5 [Q 2,(L 3906242183 5 [Q 2,Q 1523,(L 1282417 7 [(P 2,4),Q 3,(L 26717 2 [(P 2,2),Q 6679],1)],1)],1)],1)]),(996,[(P 2,2),Q 3,Q 367,Q 401,Q 463,Q 1223]),(998,[Q 2,Q 73,Q 2273,(L 3013331 2 [Q 2,Q 5,(L 301333 6 [(P 2,2),Q 3,(L 25111 3 [Q 2,(P 3,4),Q 5,Q 31],1)],1)],1)])],S 171999 256 [(976,[(P 2,3),Q 23,(P 53,2),Q 89,(L 21739 2 [Q 2,Q 3,Q 3623],1)]),(996,[(P 2,2),Q 19,Q 59,Q 61,Q 269,(L 13591 3 [Q 2,(P 3,2),Q 5,Q 151],1)]),(998,[Q 2,Q 3,(L 166666333333 2 [(P 2,2),Q 3,Q 167,Q 499,(L 166667 2 [Q 2,Q 167,Q 499],1)],1)]),(988,[(P 2,2),Q 13,(P 17,2),(L 66542321 3 [(P 2,4),Q 5,Q 13,Q 109,Q 587],1)]),(896,[(P 2,3),Q 3,Q 7,Q 101,(L 58934347 3 [Q 2,Q 3,Q 157,(L 62563 3 [Q 2,Q 3,(L 10427 2 [Q 2,Q 13,Q 401],1)],1)],1)]),(888,[(P 2,4),Q 3067,(L 20378179 3 [Q 2,(P 3,2),Q 313,Q 3617],1)]),(776,[(P 2,5),(P 3,2),Q 83,Q 251,(L 166669 10 [(P 2,2),Q 3,Q 17,Q 19,Q 43],1)]),(968,[(P 2,5),Q 3,Q 11,(L 946967803 2 [Q 2,Q 3,Q 11,Q 109,Q 139,Q 947],1)])],W 500 6 1720 16 [490],W 200 3 1720 32 [190],B 100 5504 128,B 100 5504 128,W 50 12 1720 16 [48],W 20 3 1720 32 [19],B 10 5504 128,B 10 5504 128,B 5 1720 32,B 3 5504 128]
def l_12_T3a_34:List CertItem:=[B 1 55040 256,S 172000 256 [(976,[(P 2,3),Q 3,(L 41666624999 23 [Q 2,(L 30139 2 [Q 2,Q 3,Q 5023],1),(L 691241 3 [(P 2,3),Q 5,Q 11,Q 1571],1)],1)]),(996,[(P 2,2),Q 17,Q 47,(L 10253 2 [(P 2,2),Q 11,Q 233],1),(L 30517 2 [(P 2,2),Q 3,Q 2543],1)]),(998,[Q 2,Q 31,Q 101,(P 127,2),Q 9901]),(988,[(P 2,2),Q 3,Q 167,Q 499,(L 1000003 2 [Q 2,Q 3,(L 166667 2 [Q 2,Q 167,Q 499],1)],1)]),(896,[(P 2,3),Q 13,(L 9615374999 19 [Q 2,Q 17,Q 3923,(L 72089 3 [(P 2,3),Q 9011],1)],1)]),(888,[(P 2,4),Q 7,Q 4091,(L 2182489 17 [(P 2,3),Q 3,Q 7,Q 11,Q 1181],1)]),(968,[(P 2,5),Q 109,Q 179,(L 1601659 2 [Q 2,(P 3,2),Q 101,Q 881],1)])],W 500 6 1720 32 [390,80],W 200 3 5504 256 [180],B 50 1720 32,W 20 3 1720 64 [18],B 10 55040 256,B 10 5504 128,B 5 1720 32]
def l_12_T3a_35:List CertItem:=[B 3 55040 256,S 172000 256 [(976,[(P 2,6),(L 15624996859 10 [Q 2,(P 3,2),Q 2251,(L 385631 7 [Q 2,Q 5,(P 7,2),Q 787],1)],1)]),(996,[(P 2,2),Q 3,Q 11,Q 17,Q 47,Q 163,(L 58169 6 [(P 2,3),Q 11,Q 661],1)]),(998,[Q 2,Q 107,Q 337,Q 733,(L 18917 2 [(P 2,2),Q 4729],1)])],S 172000 256 [(976,[(P 2,3),Q 113,Q 5531,(L 199999 3 [Q 2,(P 3,2),Q 41,Q 271],1)]),(996,[(P 2,2),Q 29,(L 8620687931 2 [Q 2,Q 5,(P 17,2),(P 83,2),Q 433],1)]),(998,[Q 2,Q 3,(L 193463 5 [Q 2,(L 96731 2 [Q 2,Q 5,Q 17,Q 569],1)],1),(L 861491 7 [Q 2,Q 5,Q 7,Q 31,Q 397],1)]),(988,[(P 2,2),Q 7,Q 347,(L 102922993 5 [(P 2,4),(P 3,2),Q 73,Q 9791],1)]),(896,[(P 2,3),Q 3,Q 2213,(L 18828133 2 [(P 2,2),Q 3,(L 1569011 2 [Q 2,Q 5,(L 156901 6 [(P 2,2),Q 3,(P 5,2),Q 523],1)],1)],1)]),(888,[(P 2,4),Q 1877,(L 33297809 3 [(P 2,4),Q 47,(L 44279 7 [Q 2,(P 13,2),Q 131],1)],1)]),(776,[(P 2,5),(P 3,2),(L 3472221527 5 [Q 2,Q 31,Q 1279,(L 43787 2 [Q 2,(L 21893 2 [(P 2,2),Q 13,Q 421],1)],1)],1)]),(968,[(P 2,5),Q 3,Q 13,Q 59,Q 1667,Q 8147])],W 50 6 1720 16 [49],B 20 1720 32,B 10 5504 128,B 10 5504 128,B 5 1720 32,B 3 5504 128]
def l_12_T3a_36:List CertItem:=[B 1 55040 256,S 172000 256 [(976,[(P 2,3),Q 3,(P 7,2),Q 11,Q 17,Q 193,(L 23561 3 [(P 2,3),Q 5,Q 19,Q 31],1)]),(996,[(P 2,2),Q 19,(L 13157893421 2 [(P 2,2),Q 5,Q 7,Q 53,Q 127,(L 13963 3 [Q 2,Q 3,Q 13,Q 179],1)],1)]),(998,[Q 2,Q 11,(L 45454540909 2 [(P 2,2),Q 3,(P 7,2),Q 17,Q 193,(L 23561 3 [(P 2,3),Q 5,Q 19,Q 31],1)],1)]),(988,[(P 2,2),Q 3,Q 29,Q 37,Q 1667,(L 46589 2 [(P 2,2),Q 19,Q 613],1)]),(896,[(P 2,3),Q 593,Q 3571,(L 59029 2 [(P 2,2),Q 3,Q 4919],1)]),(888,[(P 2,4),Q 11,(L 5681817613 2 [(P 2,2),(P 3,2),Q 6163,(L 25609 7 [(P 2,3),Q 3,Q 11,Q 97],1)],1)]),(968,[(P 2,6),(L 61547 2 [Q 2,(L 30773 3 [(P 2,2),(P 7,2),Q 157],1)],1),(L 253871 14 [Q 2,Q 5,Q 53,Q 479],1)])],W 50 6 1720 32 [39,5],W 20 3 5504 256 [18],B 5 1720 64,B 3 55040 256]
def l_12_T3a_37:List CertItem:=[S 172000 256 [(976,[(P 2,5),Q 311,(L 100482313 5 [(P 2,3),Q 3,Q 7,Q 67,Q 79,Q 113],1)]),(996,[(P 2,2),Q 3,Q 53,(L 33619 2 [Q 2,Q 3,Q 13,Q 431],1),(L 46769 3 [(P 2,4),Q 37,Q 79],1)]),(998,[Q 2,Q 19,Q 97,(L 271296793 10 [(P 2,3),(P 3,2),Q 13,(L 289847 5 [Q 2,Q 23,Q 6301],1)],1)])],S 172000 256 [(976,[(P 2,3),(L 124999997497 5 [(P 2,3),Q 3,Q 11,Q 97,Q 157,(L 31091 2 [Q 2,Q 5,Q 3109],1)],1)]),(996,[(P 2,2),Q 4999,(L 50010001 13 [(P 2,4),Q 3,(P 5,4),Q 1667],1)]),(998,[Q 2,Q 3,Q 1747,(L 95401639 7 [Q 2,(P 3,4),Q 127,Q 4637],1)]),(988,[(P 2,2),(L 462373 2 [(P 2,2),Q 3,Q 53,Q 727],1),(L 540689 3 [(P 2,4),Q 47,Q 719],1)]),(896,[(P 2,3),Q 3,Q 751,(L 55481579 2 [Q 2,(L 27740789 2 [(P 2,2),(L 6935197 2 [(P 2,2),Q 3,Q 31,Q 103,Q 181],1)],1)],1)]),(888,[(P 2,4),Q 7,Q 13,(L 686813173 2 [(P 2,2),Q 3,Q 1637,(L 34963 2 [Q 2,Q 3,Q 5827],1)],1)]),(776,[(P 2,8),(P 3,3),Q 7,Q 359,(L 57571 13 [Q 2,Q 3,Q 5,Q 19,Q 101],1)]),(968,[(P 2,6),Q 3,Q 11,Q 97,Q 157,(L 31091 2 [Q 2,Q 5,Q 3109],1)])],B 5 1720 32,B 3 5504 128,B 1 55040 256]
def l_12_T3a_38:List CertItem:=[S 172000 256 [(976,[(P 2,3),Q 3,(P 13,2),Q 769,(L 320609 3 [(P 2,5),Q 43,Q 233],1)]),(996,[(P 2,2),Q 7,Q 3371,(L 10594567 6 [Q 2,(P 3,2),Q 379,Q 1553],1)]),(998,[Q 2,Q 3527,(L 141763537 7 [(P 2,4),(P 3,2),(P 23,2),Q 1861],1)]),(988,[(P 2,2),Q 3,(L 21401 3 [(P 2,3),(P 5,2),Q 107],1),(L 3893899 2 [Q 2,Q 3,Q 19,(L 34157 2 [(P 2,2),Q 8539],1)],1)]),(896,[(P 2,3),Q 41,Q 463,Q 1367,Q 4817]),(888,[(P 2,7),Q 29,Q 5669,(L 47521 17 [(P 2,5),(P 3,3),Q 5,Q 11],1)]),(968,[(P 2,4),Q 7,(L 8928571339 2 [Q 2,(P 3,2),(L 496031741 2 [(P 2,2),Q 5,(L 24801587 2 [Q 2,(L 12400793 3 [(P 2,3),(L 1550099 2 [Q 2,Q 11,(L 70459 3 [Q 2,Q 3,(L 11743 3 [Q 2,Q 3,Q 19,Q 103],1)],1)],1)],1)],1)],1)],1)])],B 5 5504 128,B 1 5504 256,S 172000 256 [(976,[(P 2,4),(L 62499999811 2 [Q 2,Q 3,Q 5,Q 47,Q 397,(L 111653 2 [(P 2,2),Q 103,Q 271],1)],1)]),(996,[(P 2,2),Q 3,(P 7,2),Q 11,Q 13,(L 11892869 2 [(P 2,2),(P 13,2),Q 73,Q 241],1)]),(998,[Q 2,Q 179,Q 5581,(L 500501 14 [(P 2,2),(P 5,3),Q 7,Q 11,Q 13],1)]),(988,[(P 2,2),Q 3079,(L 81195193 10 [(P 2,3),(P 3,2),Q 13,Q 223,Q 389],1)]),(776,[(P 2,3),Q 11,Q 1291,(L 8802197 2 [(P 2,2),(P 13,2),Q 29,Q 449],1)])]]
def l_12_T3a_39:List CertItem:=[S 172000 256 [(976,[(P 2,3),(P 7,2),(L 24203 2 [Q 2,(L 12101 3 [(P 2,2),(P 5,2),(P 11,2)],1)],1),(L 105401 3 [(P 2,3),(P 5,2),Q 17,Q 31],1)]),(996,[(P 2,2),(L 249999999499 2 [Q 2,(P 3,2),Q 277,(L 50140393 5 [(P 2,3),Q 3,Q 19,Q 31,Q 3547],1)],1)]),(998,[Q 2,Q 3,Q 17,Q 19,(L 515995871 17 [Q 2,Q 5,(P 13,2),Q 101,Q 3023],1)]),(988,[(P 2,2),Q 499,(L 501002003 2 [Q 2,Q 17,Q 199,(L 74047 3 [Q 2,Q 3,Q 7,Q 41,Q 43],1)],1)]),(896,[(P 2,3),Q 3,Q 17,(L 2450980387 2 [Q 2,(P 3,2),Q 709,(L 192053 2 [(P 2,2),Q 7,(P 19,3)],1)],1)]),(888,[(P 2,6),Q 31,(L 504032257 10 [(P 2,10),(P 3,2),Q 7,Q 13,Q 601],1)]),(776,[(P 2,4),(P 3,2),Q 13,Q 29,Q 1913,Q 9629]),(968,[(P 2,4),Q 3,Q 67,(L 310945273 5 [(P 2,3),Q 3,Q 11,Q 971,Q 1213],1)]),(796,[(P 2,2),(L 25411 7 [Q 2,Q 3,Q 5,Q 7,(P 11,2)],1),(L 9838259 2 [Q 2,Q 967,Q 5087],1)])],S 172000 256 [(976,[(P 2,10),Q 3,Q 11,Q 947,(L 31249 23 [(P 2,4),(P 3,2),Q 7,Q 31],1)]),(996,[(P 2,2),(L 249999999749 2 [(P 2,2),Q 5827,(L 10725931 10 [Q 2,(P 3,2),Q 5,Q 37,Q 3221],1)],1)]),(998,[Q 2,Q 7,Q 11,Q 13,Q 23,Q 41,(L 529693 2 [(P 2,2),Q 3,Q 37,Q 1193],1)]),(988,[(P 2,2),Q 3,Q 71,(L 1173708919 6 [Q 2,(P 3,2),Q 31,Q 1103,Q 1907],1)]),(896,[(P 2,4),(L 21617 3 [(P 2,4),Q 7,Q 193],1),(L 2891243 2 [Q 2,Q 29,Q 79,Q 631],1)]),(888,[(P 2,3),Q 11,Q 101,(L 112511251 12 [Q 2,(P 3,2),(P 5,4),Q 73,Q 137],1)]),(776,[(P 2,3),(L 15373 2 [(P 2,2),(P 3,2),Q 7,Q 61],1),(L 8131139 2 [Q 2,(L 4065569 3 [(P 2,5),Q 13,Q 29,Q 337],1)],1)]),(968,[(P 2,3),Q 211,Q 839,(L 706099 2 [Q 2,Q 3,Q 137,Q 859],1)]),(796,[(P 2,2),Q 3,Q 19,(L 4385964907 5 [Q 2,(P 3,2),(L 243664717 5 [(P 2,2),Q 3,Q 131,(L 155003 2 [Q 2,Q 19,Q 4079],1)],1)],1)]),(798,[Q 2,Q 59,Q 419,(L 20225719 6 [Q 2,(P 3,2),(L 1123651 3 [Q 2,(P 3,2),(P 5,2),Q 11,Q 227],1)],1)]),(978,[Q 2,Q 1993,Q 4027,(L 62299 2 [Q 2,(P 3,2),Q 3461],1)])]]
def l_12_T3a_40:List CertItem:=[S 172000 256 [(976,[(P 2,3),(L 124999999997 2 [(P 2,2),Q 47,Q 1753,(L 379289 3 [(P 2,3),Q 7,Q 13,Q 521],1)],1)]),(996,[(P 2,2),Q 3,Q 31,(P 127,2),(L 166667 2 [Q 2,Q 167,Q 499],1)]),(988,[(P 2,2),Q 11,(L 124847 5 [Q 2,(L 62423 5 [Q 2,(P 23,2),Q 59],1)],1),(L 182041 13 [(P 2,3),Q 3,Q 5,Q 37,Q 41],1)]),(896,[(P 2,3),Q 719,Q 941,(L 184753 5 [(P 2,4),(P 3,2),Q 1283],1)]),(888,[(P 2,4),Q 3,Q 37,Q 479,(L 1175497 5 [(P 2,3),Q 3,Q 7,Q 6997],1)]),(776,[(P 2,5),(L 51239 23 [Q 2,Q 11,Q 17,Q 137],1),(L 609887 5 [Q 2,(L 304943 5 [Q 2,Q 11,Q 83,Q 167],1)],1)]),(968,[(P 2,5),Q 47,Q 1753,(L 379289 3 [(P 2,3),Q 7,Q 13,Q 521],1)]),(796,[(P 2,2),Q 7,(L 17987 5 [Q 2,Q 17,(P 23,2)],1),(L 1985561 3 [(P 2,3),Q 5,(L 49639 3 [Q 2,Q 3,Q 8273],1)],1)]),(688,[(P 2,3),Q 23,Q 349,(L 15572443 2 [Q 2,Q 3,Q 17,(L 152671 6 [Q 2,Q 3,Q 5,Q 7,Q 727],1)],1)]),(798,[Q 2,Q 3,Q 2389,(L 69764197 2 [(P 2,2),Q 3,Q 59,Q 211,Q 467],1)]),(788,[(P 2,2),(L 249999999947 2 [Q 2,Q 19,Q 263,Q 1531,(L 16339 2 [Q 2,Q 3,Q 7,Q 389],1)],1)]),(978,[Q 2,Q 3,Q 7,Q 59,Q 67,(L 6023153 3 [(P 2,4),Q 19,(L 19813 2 [(P 2,2),Q 3,Q 13,Q 127],1)],1)]),(768,[(P 2,3),Q 3,Q 7,(P 11,2),Q 797,(L 61723 5 [Q 2,(P 3,5),Q 127],1)]),(576,[(P 2,3),(P 3,2),Q 61,Q 67,(L 3398309 2 [(P 2,2),Q 337,Q 2521],1)]),(696,[(P 2,4),Q 3,Q 101,Q 1823,(L 113149 10 [(P 2,2),(P 3,2),Q 7,Q 449],1)]),(992,[(P 2,3),Q 7,Q 79,Q 103,Q 439,Q 4999]),(898,[Q 2,Q 19,Q 101,(L 260552371 3 [Q 2,Q 3,Q 5,(P 13,2),Q 17,Q 3023],1)])]]
end H3K12
open H3Core H3Tables OMA.S_oeis_a093811
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a093811_R1_H3_R1_H1_R1.H3 := by
  have inv1000_ok : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1 := by decide +kernel
  have inv125_ok : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1 := by decide +kernel
  have cum_T1_ok : checkCum2 inv1000 inv125 xs_T1 knot_T1 cum_T1 70 = true := by decide +kernel
  have knot_T1_ok : 0 < 70 ∧ xs_T1.length = 60 ∧ knot_T1 0 = 0 ∧ knot_T1 1 = 1 ∧ knot_T1 70 = 100 ∧ (∀ i < 70, knot_T1 i < knot_T1 (i + 1)) ∧ (∀ i < 70, 0 < i → knot_T1 (i + 1) ≤ 2 * knot_T1 i) ∧ (∀ r < 100, ceilKnot_T1 r ≤ 70 ∧ r ≤ knot_T1 (ceilKnot_T1 r) ∧ (0 < r → knot_T1 (ceilKnot_T1 r) ≤ 2 * r)) := by decide +kernel
  have valid_T1 : ValidTier tier_T1 := by
    obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc⟩ := knot_T1_ok
    refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap2WithInv_le inv1000 inv125 u _,fun u hu y hy j _ hxy => cap2WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy hxy,?_⟩
    simpa only [tier_T1,hL] using checkCum2_sound inv1000 inv125 xs_T1 knot_T1 cum_T1 70 hk0 (fun i hi => (hks i hi).le) cum_T1_ok
  have cum_T2b_ok : checkCum3 inv1000 inv125 xs_T2b knot_T2b cum_T2b 25 = true := by decide +kernel
  have knot_T2b_ok : 0 < 25 ∧ xs_T2b.length = 170 ∧ knot_T2b 0 = 0 ∧ knot_T2b 1 = 1 ∧ knot_T2b 25 = 1000 ∧ (∀ i < 25, knot_T2b i < knot_T2b (i + 1)) ∧ (∀ i < 25, 0 < i → knot_T2b (i + 1) ≤ 2 * knot_T2b i) ∧ (∀ r < 1000, ceilKnot_T2b r ≤ 25 ∧ r ≤ knot_T2b (ceilKnot_T2b r) ∧ (0 < r → knot_T2b (ceilKnot_T2b r) ≤ 2 * r)) ∧ (∀ j < 170, (xs_T2b.getD j 0) % 2 = 0 ∧ (xs_T2b.getD j 0) % 5 ≠ 0) := by decide +kernel
  have valid_T2b : ValidTier tier_T2b := by
    obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T2b_ok
    refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
    simpa only [tier_T2b,hL] using checkCum3_sound inv1000 inv125 xs_T2b knot_T2b cum_T2b 25 hk0 (fun i hi => (hks i hi).le) cum_T2b_ok
  have cum_T2a_ok : checkCum3 inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 = true := by decide +kernel
  have knot_T2a_ok : 0 < 67 ∧ xs_T2a.length = 150 ∧ knot_T2a 0 = 0 ∧ knot_T2a 1 = 1 ∧ knot_T2a 67 = 1000 ∧ (∀ i < 67, knot_T2a i < knot_T2a (i + 1)) ∧ (∀ i < 67, 0 < i → knot_T2a (i + 1) ≤ 2 * knot_T2a i) ∧ (∀ r < 1000, ceilKnot_T2a r ≤ 67 ∧ r ≤ knot_T2a (ceilKnot_T2a r) ∧ (0 < r → knot_T2a (ceilKnot_T2a r) ≤ 2 * r)) ∧ (∀ j < 150, (xs_T2a.getD j 0) % 2 = 0 ∧ (xs_T2a.getD j 0) % 5 ≠ 0) := by decide +kernel
  have valid_T2a : ValidTier tier_T2a := by
    obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T2a_ok
    refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
    simpa only [tier_T2a,hL] using checkCum3_sound inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 hk0 (fun i hi => (hks i hi).le) cum_T2a_ok
  have cum_T3b_ok : checkCum3 inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 = true := by decide +kernel
  have knot_T3b_ok : 0 < 87 ∧ xs_T3b.length = 60 ∧ knot_T3b 0 = 0 ∧ knot_T3b 1 = 1 ∧ knot_T3b 87 = 1000 ∧ (∀ i < 87, knot_T3b i < knot_T3b (i + 1)) ∧ (∀ i < 87, 0 < i → knot_T3b (i + 1) ≤ 2 * knot_T3b i) ∧ (∀ r < 1000, ceilKnot_T3b r ≤ 87 ∧ r ≤ knot_T3b (ceilKnot_T3b r) ∧ (0 < r → knot_T3b (ceilKnot_T3b r) ≤ 2 * r)) ∧ (∀ j < 60, (xs_T3b.getD j 0) % 2 = 0 ∧ (xs_T3b.getD j 0) % 5 ≠ 0) := by decide +kernel
  have valid_T3b : ValidTier tier_T3b := by
    obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T3b_ok
    refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
    simpa only [tier_T3b,hL] using checkCum3_sound inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 hk0 (fun i hi => (hks i hi).le) cum_T3b_ok
  have cum_T3a_ok : checkCum3 inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 = true := by decide +kernel
  have knot_T3a_ok : 0 < 172 ∧ xs_T3a.length = 20 ∧ knot_T3a 0 = 0 ∧ knot_T3a 1 = 1 ∧ knot_T3a 172 = 1000 ∧ (∀ i < 172, knot_T3a i < knot_T3a (i + 1)) ∧ (∀ i < 172, 0 < i → knot_T3a (i + 1) ≤ 2 * knot_T3a i) ∧ (∀ r < 1000, ceilKnot_T3a r ≤ 172 ∧ r ≤ knot_T3a (ceilKnot_T3a r) ∧ (0 < r → knot_T3a (ceilKnot_T3a r) ≤ 2 * r)) ∧ (∀ j < 20, (xs_T3a.getD j 0) % 2 = 0 ∧ (xs_T3a.getD j 0) % 5 ≠ 0) := by decide +kernel
  have valid_T3a : ValidTier tier_T3a := by
    obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T3a_ok
    refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
    simpa only [tier_T3a,hL] using checkCum3_sound inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 hk0 (fun i hi => (hks i hi).le) cum_T3a_ok
  have partition_ok : ∀ r < 1000, r % 100 ∈ tier_T1.xs ∨ r ∈ tier_T2b.xs ∨ r ∈ tier_T2a.xs ∨ r ∈ tier_T3b.xs ∨ r ∈ tier_T3a.xs := by decide +kernel
  have c_9_T1_0:tierCovered tier_T1 9 1000 9999999:=checkCertList_sound valid_T1 1000 H3K9.l_9_T1_0 (by decide +kernel)
  have c_9_T1_1:tierCovered tier_T1 9 9999999 10000000:=checkCertList_sound valid_T1 9999999 H3K9.l_9_T1_1 (by decide +kernel)
  have cov_9_T1:tierCovered tier_T1 9 1000 10000000:=c_9_T1_0 |>.join c_9_T1_1
  have c_9_T2b_0:tierCovered tier_T2b 9 100 1000000:=checkCertList_sound valid_T2b 100 H3K9.l_9_T2b_0 (by decide +kernel)
  have cov_9_T2b:tierCovered tier_T2b 9 100 1000000:=c_9_T2b_0
  have c_9_T2a_0:tierCovered tier_T2a 9 100 1000000:=checkCertList_sound valid_T2a 100 H3K9.l_9_T2a_0 (by decide +kernel)
  have cov_9_T2a:tierCovered tier_T2a 9 100 1000000:=c_9_T2a_0
  have c_9_T3b_0:tierCovered tier_T3b 9 100 1000000:=checkCertList_sound valid_T3b 100 H3K9.l_9_T3b_0 (by decide +kernel)
  have cov_9_T3b:tierCovered tier_T3b 9 100 1000000:=c_9_T3b_0
  have c_9_T3a_0:tierCovered tier_T3a 9 100 899500:=checkCertList_sound valid_T3a 100 H3K9.l_9_T3a_0 (by decide +kernel)
  have c_9_T3a_1:tierCovered tier_T3a 9 899500 959998:=checkCertList_sound valid_T3a 899500 H3K9.l_9_T3a_1 (by decide +kernel)
  have c_9_T3a_2:tierCovered tier_T3a 9 959998 979998:=checkCertList_sound valid_T3a 959998 H3K9.l_9_T3a_2 (by decide +kernel)
  have c_9_T3a_3:tierCovered tier_T3a 9 979998 989999:=checkCertList_sound valid_T3a 979998 H3K9.l_9_T3a_3 (by decide +kernel)
  have c_9_T3a_4:tierCovered tier_T3a 9 989999 997999:=checkCertList_sound valid_T3a 989999 H3K9.l_9_T3a_4 (by decide +kernel)
  have c_9_T3a_5:tierCovered tier_T3a 9 997999 999798:=checkCertList_sound valid_T3a 997999 H3K9.l_9_T3a_5 (by decide +kernel)
  have c_9_T3a_6:tierCovered tier_T3a 9 999798 999899:=checkCertList_sound valid_T3a 999798 H3K9.l_9_T3a_6 (by decide +kernel)
  have c_9_T3a_7:tierCovered tier_T3a 9 999899 999979:=checkCertList_sound valid_T3a 999899 H3K9.l_9_T3a_7 (by decide +kernel)
  have c_9_T3a_8:tierCovered tier_T3a 9 999979 999996:=checkCertList_sound valid_T3a 999979 H3K9.l_9_T3a_8 (by decide +kernel)
  have c_9_T3a_9:tierCovered tier_T3a 9 999996 999998:=checkCertList_sound valid_T3a 999996 H3K9.l_9_T3a_9 (by decide +kernel)
  have c_9_T3a_10:tierCovered tier_T3a 9 999998 1000000:=checkCertList_sound valid_T3a 999998 H3K9.l_9_T3a_10 (by decide +kernel)
  have cov_9_T3a:tierCovered tier_T3a 9 100 1000000:=c_9_T3a_0 |>.join c_9_T3a_1 |>.join c_9_T3a_2 |>.join c_9_T3a_3 |>.join c_9_T3a_4 |>.join c_9_T3a_5 |>.join c_9_T3a_6 |>.join c_9_T3a_7 |>.join c_9_T3a_8 |>.join c_9_T3a_9 |>.join c_9_T3a_10
  have record_9:recordAt (10 ^ 9 - 2):=recordAt_of_tiers (k := 9) (by decide) tier_T1 tier_T2b tier_T2a tier_T3b tier_T3a rfl rfl rfl rfl rfl partition_ok cov_9_T1 cov_9_T2b cov_9_T2a cov_9_T3b cov_9_T3a
  have c_10_T1_0:tierCovered tier_T1 10 1000 99890000:=checkCertList_sound valid_T1 1000 H3K10.l_10_T1_0 (by decide +kernel)
  have c_10_T1_1:tierCovered tier_T1 10 99890000 100000000:=checkCertList_sound valid_T1 99890000 H3K10.l_10_T1_1 (by decide +kernel)
  have cov_10_T1:tierCovered tier_T1 10 1000 100000000:=c_10_T1_0 |>.join c_10_T1_1
  have c_10_T2b_0:tierCovered tier_T2b 10 100 10000000:=checkCertList_sound valid_T2b 100 H3K10.l_10_T2b_0 (by decide +kernel)
  have cov_10_T2b:tierCovered tier_T2b 10 100 10000000:=c_10_T2b_0
  have c_10_T2a_0:tierCovered tier_T2a 10 100 10000000:=checkCertList_sound valid_T2a 100 H3K10.l_10_T2a_0 (by decide +kernel)
  have cov_10_T2a:tierCovered tier_T2a 10 100 10000000:=c_10_T2a_0
  have c_10_T3b_0:tierCovered tier_T3b 10 100 9970000:=checkCertList_sound valid_T3b 100 H3K10.l_10_T3b_0 (by decide +kernel)
  have c_10_T3b_1:tierCovered tier_T3b 10 9970000 10000000:=checkCertList_sound valid_T3b 9970000 H3K10.l_10_T3b_1 (by decide +kernel)
  have cov_10_T3b:tierCovered tier_T3b 10 100 10000000:=c_10_T3b_0 |>.join c_10_T3b_1
  have c_10_T3a_0:tierCovered tier_T3a 10 100 8500000:=checkCertList_sound valid_T3a 100 H3K10.l_10_T3a_0 (by decide +kernel)
  have c_10_T3a_1:tierCovered tier_T3a 10 8500000 8999999:=checkCertList_sound valid_T3a 8500000 H3K10.l_10_T3a_1 (by decide +kernel)
  have c_10_T3a_2:tierCovered tier_T3a 10 8999999 9599999:=checkCertList_sound valid_T3a 8999999 H3K10.l_10_T3a_2 (by decide +kernel)
  have c_10_T3a_3:tierCovered tier_T3a 10 9599999 9799995:=checkCertList_sound valid_T3a 9599999 H3K10.l_10_T3a_3 (by decide +kernel)
  have c_10_T3a_4:tierCovered tier_T3a 10 9799995 9899998:=checkCertList_sound valid_T3a 9799995 H3K10.l_10_T3a_4 (by decide +kernel)
  have c_10_T3a_5:tierCovered tier_T3a 10 9899998 9979995:=checkCertList_sound valid_T3a 9899998 H3K10.l_10_T3a_5 (by decide +kernel)
  have c_10_T3a_6:tierCovered tier_T3a 10 9979995 9989999:=checkCertList_sound valid_T3a 9979995 H3K10.l_10_T3a_6 (by decide +kernel)
  have c_10_T3a_7:tierCovered tier_T3a 10 9989999 9997999:=checkCertList_sound valid_T3a 9989999 H3K10.l_10_T3a_7 (by decide +kernel)
  have c_10_T3a_8:tierCovered tier_T3a 10 9997999 9999798:=checkCertList_sound valid_T3a 9997999 H3K10.l_10_T3a_8 (by decide +kernel)
  have c_10_T3a_9:tierCovered tier_T3a 10 9999798 9999899:=checkCertList_sound valid_T3a 9999798 H3K10.l_10_T3a_9 (by decide +kernel)
  have c_10_T3a_10:tierCovered tier_T3a 10 9999899 9999979:=checkCertList_sound valid_T3a 9999899 H3K10.l_10_T3a_10 (by decide +kernel)
  have c_10_T3a_11:tierCovered tier_T3a 10 9999979 9999996:=checkCertList_sound valid_T3a 9999979 H3K10.l_10_T3a_11 (by decide +kernel)
  have c_10_T3a_12:tierCovered tier_T3a 10 9999996 9999998:=checkCertList_sound valid_T3a 9999996 H3K10.l_10_T3a_12 (by decide +kernel)
  have c_10_T3a_13:tierCovered tier_T3a 10 9999998 10000000:=checkCertList_sound valid_T3a 9999998 H3K10.l_10_T3a_13 (by decide +kernel)
  have cov_10_T3a:tierCovered tier_T3a 10 100 10000000:=c_10_T3a_0 |>.join c_10_T3a_1 |>.join c_10_T3a_2 |>.join c_10_T3a_3 |>.join c_10_T3a_4 |>.join c_10_T3a_5 |>.join c_10_T3a_6 |>.join c_10_T3a_7 |>.join c_10_T3a_8 |>.join c_10_T3a_9 |>.join c_10_T3a_10 |>.join c_10_T3a_11 |>.join c_10_T3a_12 |>.join c_10_T3a_13
  have record_10:recordAt (10 ^ 10 - 2):=recordAt_of_tiers (k := 10) (by decide) tier_T1 tier_T2b tier_T2a tier_T3b tier_T3a rfl rfl rfl rfl rfl partition_ok cov_10_T1 cov_10_T2b cov_10_T2a cov_10_T3b cov_10_T3a
  have c_11_T1_0:tierCovered tier_T1 11 1000 899999970:=checkCertList_sound valid_T1 1000 H3K11.l_11_T1_0 (by decide +kernel)
  have c_11_T1_1:tierCovered tier_T1 11 899999970 989980000:=checkCertList_sound valid_T1 899999970 H3K11.l_11_T1_1 (by decide +kernel)
  have c_11_T1_2:tierCovered tier_T1 11 989980000 998700000:=checkCertList_sound valid_T1 989980000 H3K11.l_11_T1_2 (by decide +kernel)
  have c_11_T1_3:tierCovered tier_T1 11 998700000 998999999:=checkCertList_sound valid_T1 998700000 H3K11.l_11_T1_3 (by decide +kernel)
  have c_11_T1_4:tierCovered tier_T1 11 998999999 999899998:=checkCertList_sound valid_T1 998999999 H3K11.l_11_T1_4 (by decide +kernel)
  have c_11_T1_5:tierCovered tier_T1 11 999899998 999989999:=checkCertList_sound valid_T1 999899998 H3K11.l_11_T1_5 (by decide +kernel)
  have c_11_T1_6:tierCovered tier_T1 11 999989999 999999700:=checkCertList_sound valid_T1 999989999 H3K11.l_11_T1_6 (by decide +kernel)
  have c_11_T1_7:tierCovered tier_T1 11 999999700 999999990:=checkCertList_sound valid_T1 999999700 H3K11.l_11_T1_7 (by decide +kernel)
  have c_11_T1_8:tierCovered tier_T1 11 999999990 1000000000:=checkCertList_sound valid_T1 999999990 H3K11.l_11_T1_8 (by decide +kernel)
  have cov_11_T1:tierCovered tier_T1 11 1000 1000000000:=c_11_T1_0 |>.join c_11_T1_1 |>.join c_11_T1_2 |>.join c_11_T1_3 |>.join c_11_T1_4 |>.join c_11_T1_5 |>.join c_11_T1_6 |>.join c_11_T1_7 |>.join c_11_T1_8
  have c_11_T2b_0:tierCovered tier_T2b 11 100 100000000:=checkCertList_sound valid_T2b 100 H3K11.l_11_T2b_0 (by decide +kernel)
  have cov_11_T2b:tierCovered tier_T2b 11 100 100000000:=c_11_T2b_0
  have c_11_T2a_0:tierCovered tier_T2a 11 100 99500000:=checkCertList_sound valid_T2a 100 H3K11.l_11_T2a_0 (by decide +kernel)
  have c_11_T2a_1:tierCovered tier_T2a 11 99500000 100000000:=checkCertList_sound valid_T2a 99500000 H3K11.l_11_T2a_1 (by decide +kernel)
  have cov_11_T2a:tierCovered tier_T2a 11 100 100000000:=c_11_T2a_0 |>.join c_11_T2a_1
  have c_11_T3b_0:tierCovered tier_T3b 11 100 95980000:=checkCertList_sound valid_T3b 100 H3K11.l_11_T3b_0 (by decide +kernel)
  have c_11_T3b_1:tierCovered tier_T3b 11 95980000 99970000:=checkCertList_sound valid_T3b 95980000 H3K11.l_11_T3b_1 (by decide +kernel)
  have c_11_T3b_2:tierCovered tier_T3b 11 99970000 100000000:=checkCertList_sound valid_T3b 99970000 H3K11.l_11_T3b_2 (by decide +kernel)
  have cov_11_T3b:tierCovered tier_T3b 11 100 100000000:=c_11_T3b_0 |>.join c_11_T3b_1 |>.join c_11_T3b_2
  have c_11_T3a_0:tierCovered tier_T3a 11 100 79999000:=checkCertList_sound valid_T3a 100 H3K11.l_11_T3a_0 (by decide +kernel)
  have c_11_T3a_1:tierCovered tier_T3a 11 79999000 89000000:=checkCertList_sound valid_T3a 79999000 H3K11.l_11_T3a_1 (by decide +kernel)
  have c_11_T3a_2:tierCovered tier_T3a 11 89000000 89999995:=checkCertList_sound valid_T3a 89000000 H3K11.l_11_T3a_2 (by decide +kernel)
  have c_11_T3a_3:tierCovered tier_T3a 11 89999995 89999999:=checkCertList_sound valid_T3a 89999995 H3K11.l_11_T3a_3 (by decide +kernel)
  have c_11_T3a_4:tierCovered tier_T3a 11 89999999 95999970:=checkCertList_sound valid_T3a 89999999 H3K11.l_11_T3a_4 (by decide +kernel)
  have c_11_T3a_5:tierCovered tier_T3a 11 95999970 95999999:=checkCertList_sound valid_T3a 95999970 H3K11.l_11_T3a_5 (by decide +kernel)
  have c_11_T3a_6:tierCovered tier_T3a 11 95999999 97979500:=checkCertList_sound valid_T3a 95999999 H3K11.l_11_T3a_6 (by decide +kernel)
  have c_11_T3a_7:tierCovered tier_T3a 11 97979500 97999980:=checkCertList_sound valid_T3a 97979500 H3K11.l_11_T3a_7 (by decide +kernel)
  have c_11_T3a_8:tierCovered tier_T3a 11 97999980 98895000:=checkCertList_sound valid_T3a 97999980 H3K11.l_11_T3a_8 (by decide +kernel)
  have c_11_T3a_9:tierCovered tier_T3a 11 98895000 98999998:=checkCertList_sound valid_T3a 98895000 H3K11.l_11_T3a_9 (by decide +kernel)
  have c_11_T3a_10:tierCovered tier_T3a 11 98999998 99779500:=checkCertList_sound valid_T3a 98999998 H3K11.l_11_T3a_10 (by decide +kernel)
  have c_11_T3a_11:tierCovered tier_T3a 11 99779500 99799995:=checkCertList_sound valid_T3a 99779500 H3K11.l_11_T3a_11 (by decide +kernel)
  have c_11_T3a_12:tierCovered tier_T3a 11 99799995 99899950:=checkCertList_sound valid_T3a 99799995 H3K11.l_11_T3a_12 (by decide +kernel)
  have c_11_T3a_13:tierCovered tier_T3a 11 99899950 99977000:=checkCertList_sound valid_T3a 99899950 H3K11.l_11_T3a_13 (by decide +kernel)
  have c_11_T3a_14:tierCovered tier_T3a 11 99977000 99979999:=checkCertList_sound valid_T3a 99977000 H3K11.l_11_T3a_14 (by decide +kernel)
  have c_11_T3a_15:tierCovered tier_T3a 11 99979999 99989999:=checkCertList_sound valid_T3a 99979999 H3K11.l_11_T3a_15 (by decide +kernel)
  have c_11_T3a_16:tierCovered tier_T3a 11 99989999 99997998:=checkCertList_sound valid_T3a 99989999 H3K11.l_11_T3a_16 (by decide +kernel)
  have c_11_T3a_17:tierCovered tier_T3a 11 99997998 99998999:=checkCertList_sound valid_T3a 99997998 H3K11.l_11_T3a_17 (by decide +kernel)
  have c_11_T3a_18:tierCovered tier_T3a 11 99998999 99999799:=checkCertList_sound valid_T3a 99998999 H3K11.l_11_T3a_18 (by decide +kernel)
  have c_11_T3a_19:tierCovered tier_T3a 11 99999799 99999975:=checkCertList_sound valid_T3a 99999799 H3K11.l_11_T3a_19 (by decide +kernel)
  have c_11_T3a_20:tierCovered tier_T3a 11 99999975 99999989:=checkCertList_sound valid_T3a 99999975 H3K11.l_11_T3a_20 (by decide +kernel)
  have c_11_T3a_21:tierCovered tier_T3a 11 99999989 99999997:=checkCertList_sound valid_T3a 99999989 H3K11.l_11_T3a_21 (by decide +kernel)
  have c_11_T3a_22:tierCovered tier_T3a 11 99999997 99999999:=checkCertList_sound valid_T3a 99999997 H3K11.l_11_T3a_22 (by decide +kernel)
  have c_11_T3a_23:tierCovered tier_T3a 11 99999999 100000000:=checkCertList_sound valid_T3a 99999999 H3K11.l_11_T3a_23 (by decide +kernel)
  have cov_11_T3a:tierCovered tier_T3a 11 100 100000000:=c_11_T3a_0 |>.join c_11_T3a_1 |>.join c_11_T3a_2 |>.join c_11_T3a_3 |>.join c_11_T3a_4 |>.join c_11_T3a_5 |>.join c_11_T3a_6 |>.join c_11_T3a_7 |>.join c_11_T3a_8 |>.join c_11_T3a_9 |>.join c_11_T3a_10 |>.join c_11_T3a_11 |>.join c_11_T3a_12 |>.join c_11_T3a_13 |>.join c_11_T3a_14 |>.join c_11_T3a_15 |>.join c_11_T3a_16 |>.join c_11_T3a_17 |>.join c_11_T3a_18 |>.join c_11_T3a_19 |>.join c_11_T3a_20 |>.join c_11_T3a_21 |>.join c_11_T3a_22 |>.join c_11_T3a_23
  have record_11:recordAt (10 ^ 11 - 2):=recordAt_of_tiers (k := 11) (by decide) tier_T1 tier_T2b tier_T2a tier_T3b tier_T3a rfl rfl rfl rfl rfl partition_ok cov_11_T1 cov_11_T2b cov_11_T2a cov_11_T3b cov_11_T3a
  have c_12_T1_0:tierCovered tier_T1 12 1000 8999990000:=checkCertList_sound valid_T1 1000 H3K12.l_12_T1_0 (by decide +kernel)
  have c_12_T1_1:tierCovered tier_T1 12 8999990000 9780000000:=checkCertList_sound valid_T1 8999990000 H3K12.l_12_T1_1 (by decide +kernel)
  have c_12_T1_2:tierCovered tier_T1 12 9780000000 9899999800:=checkCertList_sound valid_T1 9780000000 H3K12.l_12_T1_2 (by decide +kernel)
  have c_12_T1_3:tierCovered tier_T1 12 9899999800 9980000000:=checkCertList_sound valid_T1 9899999800 H3K12.l_12_T1_3 (by decide +kernel)
  have c_12_T1_4:tierCovered tier_T1 12 9980000000 9989999998:=checkCertList_sound valid_T1 9980000000 H3K12.l_12_T1_4 (by decide +kernel)
  have c_12_T1_5:tierCovered tier_T1 12 9989999998 9998999700:=checkCertList_sound valid_T1 9989999998 H3K12.l_12_T1_5 (by decide +kernel)
  have c_12_T1_6:tierCovered tier_T1 12 9998999700 9999897000:=checkCertList_sound valid_T1 9998999700 H3K12.l_12_T1_6 (by decide +kernel)
  have c_12_T1_7:tierCovered tier_T1 12 9999897000 9999987000:=checkCertList_sound valid_T1 9999897000 H3K12.l_12_T1_7 (by decide +kernel)
  have c_12_T1_8:tierCovered tier_T1 12 9999987000 9999998700:=checkCertList_sound valid_T1 9999987000 H3K12.l_12_T1_8 (by decide +kernel)
  have c_12_T1_9:tierCovered tier_T1 12 9999998700 9999999895:=checkCertList_sound valid_T1 9999998700 H3K12.l_12_T1_9 (by decide +kernel)
  have c_12_T1_10:tierCovered tier_T1 12 9999999895 9999999995:=checkCertList_sound valid_T1 9999999895 H3K12.l_12_T1_10 (by decide +kernel)
  have c_12_T1_11:tierCovered tier_T1 12 9999999995 10000000000:=checkCertList_sound valid_T1 9999999995 H3K12.l_12_T1_11 (by decide +kernel)
  have cov_12_T1:tierCovered tier_T1 12 1000 10000000000:=c_12_T1_0 |>.join c_12_T1_1 |>.join c_12_T1_2 |>.join c_12_T1_3 |>.join c_12_T1_4 |>.join c_12_T1_5 |>.join c_12_T1_6 |>.join c_12_T1_7 |>.join c_12_T1_8 |>.join c_12_T1_9 |>.join c_12_T1_10 |>.join c_12_T1_11
  have c_12_T2b_0:tierCovered tier_T2b 12 100 1000000000:=checkCertList_sound valid_T2b 100 H3K12.l_12_T2b_0 (by decide +kernel)
  have cov_12_T2b:tierCovered tier_T2b 12 100 1000000000:=c_12_T2b_0
  have c_12_T2a_0:tierCovered tier_T2a 12 100 940000000:=checkCertList_sound valid_T2a 100 H3K12.l_12_T2a_0 (by decide +kernel)
  have c_12_T2a_1:tierCovered tier_T2a 12 940000000 1000000000:=checkCertList_sound valid_T2a 940000000 H3K12.l_12_T2a_1 (by decide +kernel)
  have cov_12_T2a:tierCovered tier_T2a 12 100 1000000000:=c_12_T2a_0 |>.join c_12_T2a_1
  have c_12_T3b_0:tierCovered tier_T3b 12 100 940000000:=checkCertList_sound valid_T3b 100 H3K12.l_12_T3b_0 (by decide +kernel)
  have c_12_T3b_1:tierCovered tier_T3b 12 940000000 979980000:=checkCertList_sound valid_T3b 940000000 H3K12.l_12_T3b_1 (by decide +kernel)
  have c_12_T3b_2:tierCovered tier_T3b 12 979980000 989999998:=checkCertList_sound valid_T3b 979980000 H3K12.l_12_T3b_2 (by decide +kernel)
  have c_12_T3b_3:tierCovered tier_T3b 12 989999998 999595000:=checkCertList_sound valid_T3b 989999998 H3K12.l_12_T3b_3 (by decide +kernel)
  have c_12_T3b_4:tierCovered tier_T3b 12 999595000 999999998:=checkCertList_sound valid_T3b 999595000 H3K12.l_12_T3b_4 (by decide +kernel)
  have c_12_T3b_5:tierCovered tier_T3b 12 999999998 1000000000:=checkCertList_sound valid_T3b 999999998 H3K12.l_12_T3b_5 (by decide +kernel)
  have cov_12_T3b:tierCovered tier_T3b 12 100 1000000000:=c_12_T3b_0 |>.join c_12_T3b_1 |>.join c_12_T3b_2 |>.join c_12_T3b_3 |>.join c_12_T3b_4 |>.join c_12_T3b_5
  have c_12_T3a_0:tierCovered tier_T3a 12 100 797700000:=checkCertList_sound valid_T3a 100 H3K12.l_12_T3a_0 (by decide +kernel)
  have c_12_T3a_1:tierCovered tier_T3a 12 797700000 799999998:=checkCertList_sound valid_T3a 797700000 H3K12.l_12_T3a_1 (by decide +kernel)
  have c_12_T3a_2:tierCovered tier_T3a 12 799999998 889990000:=checkCertList_sound valid_T3a 799999998 H3K12.l_12_T3a_2 (by decide +kernel)
  have c_12_T3a_3:tierCovered tier_T3a 12 889990000 899999500:=checkCertList_sound valid_T3a 889990000 H3K12.l_12_T3a_3 (by decide +kernel)
  have c_12_T3a_4:tierCovered tier_T3a 12 899999500 899999997:=checkCertList_sound valid_T3a 899999500 H3K12.l_12_T3a_4 (by decide +kernel)
  have c_12_T3a_5:tierCovered tier_T3a 12 899999997 899999999:=checkCertList_sound valid_T3a 899999997 H3K12.l_12_T3a_5 (by decide +kernel)
  have c_12_T3a_6:tierCovered tier_T3a 12 899999999 959999000:=checkCertList_sound valid_T3a 899999999 H3K12.l_12_T3a_6 (by decide +kernel)
  have c_12_T3a_7:tierCovered tier_T3a 12 959999000 959999997:=checkCertList_sound valid_T3a 959999000 H3K12.l_12_T3a_7 (by decide +kernel)
  have c_12_T3a_8:tierCovered tier_T3a 12 959999997 959999999:=checkCertList_sound valid_T3a 959999997 H3K12.l_12_T3a_8 (by decide +kernel)
  have c_12_T3a_9:tierCovered tier_T3a 12 959999999 978000000:=checkCertList_sound valid_T3a 959999999 H3K12.l_12_T3a_9 (by decide +kernel)
  have c_12_T3a_10:tierCovered tier_T3a 12 978000000 979900000:=checkCertList_sound valid_T3a 978000000 H3K12.l_12_T3a_10 (by decide +kernel)
  have c_12_T3a_11:tierCovered tier_T3a 12 979900000 979999700:=checkCertList_sound valid_T3a 979900000 H3K12.l_12_T3a_11 (by decide +kernel)
  have c_12_T3a_12:tierCovered tier_T3a 12 979999700 979999998:=checkCertList_sound valid_T3a 979999700 H3K12.l_12_T3a_12 (by decide +kernel)
  have c_12_T3a_13:tierCovered tier_T3a 12 979999998 988880000:=checkCertList_sound valid_T3a 979999998 H3K12.l_12_T3a_13 (by decide +kernel)
  have c_12_T3a_14:tierCovered tier_T3a 12 988880000 989899500:=checkCertList_sound valid_T3a 988880000 H3K12.l_12_T3a_14 (by decide +kernel)
  have c_12_T3a_15:tierCovered tier_T3a 12 989899500 989999800:=checkCertList_sound valid_T3a 989899500 H3K12.l_12_T3a_15 (by decide +kernel)
  have c_12_T3a_16:tierCovered tier_T3a 12 989999800 989999999:=checkCertList_sound valid_T3a 989999800 H3K12.l_12_T3a_16 (by decide +kernel)
  have c_12_T3a_17:tierCovered tier_T3a 12 989999999 995999998:=checkCertList_sound valid_T3a 989999999 H3K12.l_12_T3a_17 (by decide +kernel)
  have c_12_T3a_18:tierCovered tier_T3a 12 995999998 997800000:=checkCertList_sound valid_T3a 995999998 H3K12.l_12_T3a_18 (by decide +kernel)
  have c_12_T3a_19:tierCovered tier_T3a 12 997800000 997999000:=checkCertList_sound valid_T3a 997800000 H3K12.l_12_T3a_19 (by decide +kernel)
  have c_12_T3a_20:tierCovered tier_T3a 12 997999000 997999998:=checkCertList_sound valid_T3a 997999000 H3K12.l_12_T3a_20 (by decide +kernel)
  have c_12_T3a_21:tierCovered tier_T3a 12 997999998 998975000:=checkCertList_sound valid_T3a 997999998 H3K12.l_12_T3a_21 (by decide +kernel)
  have c_12_T3a_22:tierCovered tier_T3a 12 998975000 998999998:=checkCertList_sound valid_T3a 998975000 H3K12.l_12_T3a_22 (by decide +kernel)
  have c_12_T3a_23:tierCovered tier_T3a 12 998999998 999599980:=checkCertList_sound valid_T3a 998999998 H3K12.l_12_T3a_23 (by decide +kernel)
  have c_12_T3a_24:tierCovered tier_T3a 12 999599980 999779500:=checkCertList_sound valid_T3a 999599980 H3K12.l_12_T3a_24 (by decide +kernel)
  have c_12_T3a_25:tierCovered tier_T3a 12 999779500 999799950:=checkCertList_sound valid_T3a 999779500 H3K12.l_12_T3a_25 (by decide +kernel)
  have c_12_T3a_26:tierCovered tier_T3a 12 999799950 999850000:=checkCertList_sound valid_T3a 999799950 H3K12.l_12_T3a_26 (by decide +kernel)
  have c_12_T3a_27:tierCovered tier_T3a 12 999850000 999899998:=checkCertList_sound valid_T3a 999850000 H3K12.l_12_T3a_27 (by decide +kernel)
  have c_12_T3a_28:tierCovered tier_T3a 12 999899998 999977500:=checkCertList_sound valid_T3a 999899998 H3K12.l_12_T3a_28 (by decide +kernel)
  have c_12_T3a_29:tierCovered tier_T3a 12 999977500 999979995:=checkCertList_sound valid_T3a 999977500 H3K12.l_12_T3a_29 (by decide +kernel)
  have c_12_T3a_30:tierCovered tier_T3a 12 999979995 999989800:=checkCertList_sound valid_T3a 999979995 H3K12.l_12_T3a_30 (by decide +kernel)
  have c_12_T3a_31:tierCovered tier_T3a 12 999989800 999996000:=checkCertList_sound valid_T3a 999989800 H3K12.l_12_T3a_31 (by decide +kernel)
  have c_12_T3a_32:tierCovered tier_T3a 12 999996000 999997998:=checkCertList_sound valid_T3a 999996000 H3K12.l_12_T3a_32 (by decide +kernel)
  have c_12_T3a_33:tierCovered tier_T3a 12 999997998 999998998:=checkCertList_sound valid_T3a 999997998 H3K12.l_12_T3a_33 (by decide +kernel)
  have c_12_T3a_34:tierCovered tier_T3a 12 999998998 999999795:=checkCertList_sound valid_T3a 999998998 H3K12.l_12_T3a_34 (by decide +kernel)
  have c_12_T3a_35:tierCovered tier_T3a 12 999999795 999999898:=checkCertList_sound valid_T3a 999999795 H3K12.l_12_T3a_35 (by decide +kernel)
  have c_12_T3a_36:tierCovered tier_T3a 12 999999898 999999978:=checkCertList_sound valid_T3a 999999898 H3K12.l_12_T3a_36 (by decide +kernel)
  have c_12_T3a_37:tierCovered tier_T3a 12 999999978 999999989:=checkCertList_sound valid_T3a 999999978 H3K12.l_12_T3a_37 (by decide +kernel)
  have c_12_T3a_38:tierCovered tier_T3a 12 999999989 999999997:=checkCertList_sound valid_T3a 999999989 H3K12.l_12_T3a_38 (by decide +kernel)
  have c_12_T3a_39:tierCovered tier_T3a 12 999999997 999999999:=checkCertList_sound valid_T3a 999999997 H3K12.l_12_T3a_39 (by decide +kernel)
  have c_12_T3a_40:tierCovered tier_T3a 12 999999999 1000000000:=checkCertList_sound valid_T3a 999999999 H3K12.l_12_T3a_40 (by decide +kernel)
  have cov_12_T3a:tierCovered tier_T3a 12 100 1000000000:=c_12_T3a_0 |>.join c_12_T3a_1 |>.join c_12_T3a_2 |>.join c_12_T3a_3 |>.join c_12_T3a_4 |>.join c_12_T3a_5 |>.join c_12_T3a_6 |>.join c_12_T3a_7 |>.join c_12_T3a_8 |>.join c_12_T3a_9 |>.join c_12_T3a_10 |>.join c_12_T3a_11 |>.join c_12_T3a_12 |>.join c_12_T3a_13 |>.join c_12_T3a_14 |>.join c_12_T3a_15 |>.join c_12_T3a_16 |>.join c_12_T3a_17 |>.join c_12_T3a_18 |>.join c_12_T3a_19 |>.join c_12_T3a_20 |>.join c_12_T3a_21 |>.join c_12_T3a_22 |>.join c_12_T3a_23 |>.join c_12_T3a_24 |>.join c_12_T3a_25 |>.join c_12_T3a_26 |>.join c_12_T3a_27 |>.join c_12_T3a_28 |>.join c_12_T3a_29 |>.join c_12_T3a_30 |>.join c_12_T3a_31 |>.join c_12_T3a_32 |>.join c_12_T3a_33 |>.join c_12_T3a_34 |>.join c_12_T3a_35 |>.join c_12_T3a_36 |>.join c_12_T3a_37 |>.join c_12_T3a_38 |>.join c_12_T3a_39 |>.join c_12_T3a_40
  have record_12:recordAt (10 ^ 12 - 2):=recordAt_of_tiers (k := 12) (by decide) tier_T1 tier_T2b tier_T2a tier_T3b tier_T3a rfl rfl rfl rfl rfl partition_ok cov_12_T1 cov_12_T2b cov_12_T2a cov_12_T3b cov_12_T3a
  intro k h1 h2
  interval_cases k
  · exact record_9
  · exact record_10
  · exact record_11
  · exact record_12
