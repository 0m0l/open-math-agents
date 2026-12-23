import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R1

-- Step arxiv-2603.17434.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2603.17434.R1.H2.R1.H2.R1
-- Credit: @pankajarm

namespace OMA_2603_17434_H1

open Polynomial Polynomial.Chebyshev

private noncomputable def cVal (x i : ℤ) : ℤ := (C ℤ i).eval x

private noncomputable def sVal (x i : ℤ) : ℤ := (S ℤ i).eval x

private noncomputable def dVal (x i : ℤ) : ℤ := sVal x i - sVal x (i - 1)

/-! Chebyshev multiplication and shift identities -/

private lemma S_mul_C (m k : ℤ) :
    S ℤ m * C ℤ k = S ℤ (m + k) + S ℤ (m - k) := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp [mul_two]
  | one =>
    rw [S_add_one, C_one]
    ring
  | add_two k ih1 ih2 =>
    have h₁ := S_add_two ℤ (m + k)
    have h₂ := S_sub_two ℤ (m - k)
    have h₃ := C_add_two ℤ k
    linear_combination (norm := ring_nf) S ℤ m * h₃ - h₂ - h₁ - ih2 + (X : ℤ[X]) * ih1
  | neg_add_one k ih1 ih2 =>
    have h₁ := S_add_two ℤ (m + (-k - 1))
    have h₂ := S_sub_two ℤ (m - (-k - 1))
    have h₃ := C_add_two ℤ (-k - 1)
    linear_combination (norm := ring_nf) S ℤ m * h₃ - h₂ - h₁ - ih2 + (X : ℤ[X]) * ih1

private lemma cVal_add_two_mul (x a b : ℤ) :
    cVal x (a + 2 * b) = cVal x (a + b) * cVal x b - cVal x a := by
  have h := congrArg (Polynomial.eval x) (C_mul_C ℤ (a + b) b)
  simp only [eval_mul, eval_add] at h
  have h1 : a + b + b = a + 2 * b := by ring
  have h2 : a + b - b = a := by ring
  rw [h1, h2] at h
  change cVal x (a + b) * cVal x b = cVal x (a + 2 * b) + cVal x a at h
  linarith

private lemma dVal_add_two_mul (x a b : ℤ) :
    dVal x (a + 2 * b) = dVal x (a + b) * cVal x b - dVal x a := by
  have h₁ := congrArg (Polynomial.eval x) (S_mul_C (a + b) b)
  have h₂ := congrArg (Polynomial.eval x) (S_mul_C (a - 1 + b) b)
  simp only [eval_mul, eval_add] at h₁ h₂
  have e1 : a + b + b = a + 2 * b := by ring
  have e2 : a + b - b = a := by ring
  have e3 : a - 1 + b + b = a + 2 * b - 1 := by ring
  have e4 : a - 1 + b - b = a - 1 := by ring
  have e5 : a - 1 + b = a + b - 1 := by ring
  rw [e1, e2] at h₁
  rw [e3, e4, e5] at h₂
  change sVal x (a + b) * cVal x b = sVal x (a + 2 * b) + sVal x a at h₁
  change sVal x (a + b - 1) * cVal x b = sVal x (a + 2 * b - 1) + sVal x (a - 1) at h₂
  unfold dVal
  linear_combination h₂ - h₁

private lemma cVal_shift_dvd (x a b : ℤ) (t : ℕ) :
    cVal x b ∣ cVal x (a + 2 * (t : ℤ) * b) - (-1 : ℤ) ^ t * cVal x a := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep := cVal_add_two_mul x (a + 2 * (k : ℤ) * b) b
    have hidx : a + 2 * ((k + 1 : ℕ) : ℤ) * b = a + 2 * (k : ℤ) * b + 2 * b := by
      push_cast; ring
    rw [hidx, hstep, pow_succ]
    obtain ⟨q, hq⟩ := ih
    refine ⟨cVal x (a + 2 * (k : ℤ) * b + b) - q, ?_⟩
    linear_combination -hq

private lemma dVal_shift_dvd (x a b : ℤ) (t : ℕ) :
    cVal x b ∣ dVal x (a + 2 * (t : ℤ) * b) - (-1 : ℤ) ^ t * dVal x a := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep := dVal_add_two_mul x (a + 2 * (k : ℤ) * b) b
    have hidx : a + 2 * ((k + 1 : ℕ) : ℤ) * b = a + 2 * (k : ℤ) * b + 2 * b := by
      push_cast; ring
    rw [hidx, hstep, pow_succ]
    obtain ⟨q, hq⟩ := ih
    refine ⟨dVal x (a + 2 * (k : ℤ) * b + b) - q, ?_⟩
    linear_combination -hq

/-! Base values of `cVal` and `dVal` -/

private lemma cVal_two_mul (x k : ℤ) :
    cVal x (2 * k) = cVal x k ^ 2 - 2 := by
  have h := congrArg (Polynomial.eval x) (C_mul_C ℤ k k)
  simp only [eval_mul, eval_add, sub_self, C_zero, eval_ofNat] at h
  rw [show k + k = 2 * k by ring] at h
  change cVal x k * cVal x k = cVal x (2 * k) + 2 at h
  linarith

private lemma cVal_one (x : ℤ) : cVal x 1 = x := by
  simp [cVal, C_one]

private lemma cVal_neg_one (x : ℤ) : cVal x (-1) = x := by
  simp [cVal, C_neg_one]

private lemma cVal_two (x : ℤ) : cVal x 2 = x ^ 2 - 2 := by
  simp [cVal, C_two]

private lemma dVal_zero (x : ℤ) : dVal x 0 = 1 := by
  simp [dVal, sVal, S_zero, S_neg_one]

private lemma dVal_neg_one (x : ℤ) : dVal x (-1) = 1 := by
  simp [dVal, sVal, S_neg_one, S_neg_two]

private lemma dVal_one (x : ℤ) : dVal x 1 = x - 1 := by
  simp [dVal, sVal, S_one, S_zero]

private lemma dVal_neg_two (x : ℤ) : dVal x (-2) = x - 1 := by
  have h3 : S ℤ (-3) = -X := by
    have h := S_neg_sub_two ℤ 1
    rw [show (-1 - 2 : ℤ) = -3 by norm_num, S_one] at h
    exact h
  simp [dVal, sVal, S_neg_two, show (-2 - 1 : ℤ) = -3 by norm_num, h3]
  ring

/-! Arithmetic properties of `V_{2^e} = cVal x (2^e)` for odd `x ≥ 3` -/

private lemma cVal_pow2_props {x : ℕ} (hx : 3 ≤ x) (hodd : x % 2 = 1) (e : ℕ) (he : 1 ≤ e) :
    7 ≤ cVal (x : ℤ) (2 ^ e : ℕ) ∧
    cVal (x : ℤ) (2 ^ e : ℕ) % 8 = 7 ∧
    ((x : ℤ) - 1) ∣ cVal (x : ℤ) (2 ^ e : ℕ) + 1 := by
  induction e with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have h2 : cVal (x : ℤ) ((2 ^ 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - 2 := by
        simpa using cVal_two (x : ℤ)
      rw [h2]
      refine ⟨?_, ?_, ?_⟩
      · have hx' : (3 : ℤ) ≤ x := by exact_mod_cast hx
        nlinarith
      · set q : ℤ := (x : ℤ) / 2
        have hq : (x : ℤ) = 2 * q + 1 := by omega
        have hsq : ((x : ℤ) ^ 2 - 2) = 4 * q * (q + 1) - 1 := by rw [hq]; ring
        have heven : (2 : ℤ) ∣ q * (q + 1) := by
          rcases Int.emod_two_eq_zero_or_one q with h0 | h1
          · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) _
          · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
        obtain ⟨r, hr⟩ := heven
        rw [hsq, show 4 * q * (q + 1) - 1 = 8 * r - 1 by linear_combination 4 * hr]
        omega
      · refine ⟨(x : ℤ) + 1, ?_⟩
        ring
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨hge, hmod8, hdvd⟩ := ih hk1
      have hstep : cVal (x : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ) =
          cVal (x : ℤ) ((2 ^ k : ℕ) : ℤ) ^ 2 - 2 := by
        have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
          push_cast [pow_succ]; ring
        rw [hpow, cVal_two_mul]
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith
      · set v := cVal (x : ℤ) ((2 ^ k : ℕ) : ℤ)
        set q := v / 8
        have hv : v = 8 * q + 7 := by omega
        have hsq : v ^ 2 - 2 = 8 * (8 * q ^ 2 + 14 * q + 5) + 7 := by rw [hv]; ring
        rw [hsq]
        omega
      · obtain ⟨q, hq⟩ := hdvd
        set v := cVal (x : ℤ) ((2 ^ k : ℕ) : ℤ)
        refine ⟨q * (v - 1), ?_⟩
        linear_combination (v - 1) * hq

private lemma cVal_pow2_coprime_x {x : ℕ} (hodd : x % 2 = 1) (e : ℕ) (he : 1 ≤ e) :
    IsCoprime (x : ℤ) (cVal (x : ℤ) (2 ^ e : ℕ)) := by
  have hmod : ∃ s : ℤ, (s = 2 ∨ s = -2) ∧ (x : ℤ) ∣ cVal (x : ℤ) (2 ^ e : ℕ) - s := by
    induction e with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        refine ⟨-2, Or.inr rfl, ?_⟩
        have h2 : cVal (x : ℤ) ((2 ^ 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - 2 := by
          simpa using cVal_two (x : ℤ)
        rw [h2]
        exact ⟨(x : ℤ), by ring⟩
      · obtain ⟨s, hs, q, hq⟩ := ih (by omega)
        refine ⟨2, Or.inl rfl, ?_⟩
        have hstep : cVal (x : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ) =
            cVal (x : ℤ) ((2 ^ k : ℕ) : ℤ) ^ 2 - 2 := by
          have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
            push_cast [pow_succ]; ring
          rw [hpow, cVal_two_mul]
        rw [hstep]
        set v := cVal (x : ℤ) ((2 ^ k : ℕ) : ℤ)
        rcases hs with rfl | rfl
        · refine ⟨q * (v + 2), ?_⟩
          linear_combination (v + 2) * hq
        · refine ⟨q * (v - 2), ?_⟩
          linear_combination (v - 2) * hq
  obtain ⟨s, hs, q, hq⟩ := hmod
  have hcop2 : IsCoprime (x : ℤ) 2 := by
    refine ⟨1, -((x : ℤ) / 2), ?_⟩
    omega
  have hcops : IsCoprime (x : ℤ) s := by
    rcases hs with rfl | rfl
    · exact hcop2
    · exact hcop2.neg_right
  have hv : cVal (x : ℤ) (2 ^ e : ℕ) = s + (x : ℤ) * q := by linarith
  rw [hv]
  exact hcops.add_mul_left_right q

/-! Decomposition of positive multiples of 4 -/

private lemma exists_odd_mul_pow2 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    ∃ (e t : ℕ), 1 ≤ e ∧ Odd t ∧ n = 2 * t * 2 ^ e := by
  have hpos : n ≠ 0 := by omega
  let k := padicValNat 2 n
  let t := n / 2 ^ k
  have hk_dvd : 2 ^ k ∣ n := pow_padicValNat_dvd
  have h2_ge : 2 ≤ k := by
    have h4' : 2 ^ 2 ∣ n := by simpa using h4
    exact (padicValNat_dvd_iff_le hpos).mp h4'
  have ht_mul : t * 2 ^ k = n := Nat.div_mul_cancel hk_dvd
  have ht_odd : Odd t := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t', ht'⟩ := h2t
    have hdvd_succ : 2 ^ (k + 1) ∣ n := by
      refine ⟨t', ?_⟩
      rw [← ht_mul, ht', pow_succ]
      ring
    have hle := (padicValNat_dvd_iff_le hpos).mp hdvd_succ
    omega
  refine ⟨k - 1, t, by omega, ht_odd, ?_⟩
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [← ht_mul, hpow]
  ring

/-! Jacobi symbol obstructions -/

private lemma not_sq_of_jacobi_eq_neg_one {a z : ℤ} {b : ℕ}
    (hJ : jacobiSym a b = -1) (hdiv : (b : ℤ) ∣ z ^ 2 - a) : False := by
  have hmod : (z ^ 2) % (b : ℤ) = a % (b : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
  have h1 : jacobiSym (z ^ 2) b = jacobiSym a b := jacobiSym.mod_left' hmod
  rw [jacobiSym.pow_left, hJ] at h1
  have hnn : 0 ≤ (jacobiSym z b) ^ 2 := sq_nonneg _
  omega

private lemma jacobi_neg_one_of_mod8_eq_7 {b : ℕ} (hb : b % 8 = 7) :
    jacobiSym (-1) b = -1 := by
  have hodd : Odd b := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four (by omega)]

private lemma jacobi_two_of_mod8_eq_7 {b : ℕ} (hb : b % 8 = 7) :
    jacobiSym 2 b = 1 := by
  have hodd : Odd b := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  omega

private lemma jacobi_neg_pred_eq_neg_one {x : ℕ} (hx : 3 ≤ x) (hodd : x % 2 = 1)
    {b : ℕ} (hb8 : b % 8 = 7) (hdvd : ((x : ℤ) - 1) ∣ (b : ℤ) + 1) :
    jacobiSym (-((x : ℤ) - 1)) b = -1 := by
  have hxm1_pos : 0 < x - 1 := by omega
  let r := padicValNat 2 (x - 1)
  let y := (x - 1) / 2 ^ r
  have hr_dvd : 2 ^ r ∣ x - 1 := pow_padicValNat_dvd
  have hy_mul : 2 ^ r * y = x - 1 := by rw [mul_comm]; exact Nat.div_mul_cancel hr_dvd
  have hy_odd : Odd y := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨y', hy'⟩ := h2y
    have hdvd_succ : 2 ^ (r + 1) ∣ x - 1 := by
      refine ⟨y', ?_⟩
      rw [← hy_mul, hy', pow_succ]
      ring
    have hle := (padicValNat_dvd_iff_le (by omega : x - 1 ≠ 0)).mp hdvd_succ
    omega
  have hcast : -((x : ℤ) - 1) = (-1) * (2 : ℤ) ^ r * (y : ℤ) := by
    have hx1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
    rw [← hx1, ← hy_mul]
    push_cast
    ring
  rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobi_neg_one_of_mod8_eq_7 hb8, jacobi_two_of_mod8_eq_7 hb8, one_pow, mul_one]
  -- Now show jacobiSym (y : ℤ) b = 1
  have hy_dvd : (y : ℤ) ∣ (b : ℤ) + 1 := by
    have h1 : (y : ℤ) ∣ (x : ℤ) - 1 := by
      refine ⟨(2 ^ r : ℕ), ?_⟩
      have hx1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
      rw [← hx1, ← hy_mul]
      push_cast
      ring
    exact dvd_trans h1 hdvd
  have hbmod : ((b : ℤ)) % (y : ℤ) = (-1 : ℤ) % (y : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa [sub_neg_eq_add] using hy_dvd
  have hJb : jacobiSym (b : ℤ) y = jacobiSym (-1) y := jacobiSym.mod_left' hbmod
  have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hy_mod4 : y % 4 = 1 ∨ y % 4 = 3 := by
    have := Nat.odd_iff.mp hy_odd; omega
  have hJy : jacobiSym (y : ℤ) b = 1 := by
    rcases hy_mod4 with hy1 | hy3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hy1 hb_odd, hJb,
        jacobiSym.at_neg_one hy_odd, ZMod.χ₄_nat_one_mod_four hy1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hy3 (by omega : b % 4 = 3), hJb,
        jacobiSym.at_neg_one hy_odd, ZMod.χ₄_nat_three_mod_four hy3]
      norm_num
  rw [hJy]
  norm_num

/-! Main proofs of Clause 1 and Clause 2 -/

private lemma main_clause1 {x m : ℕ} (hx : 3 ≤ x) (hodd : x % 2 = 1) (hm : 3 ≤ m) (z : ℤ) :
    dVal (x : ℤ) (m : ℤ) ≠ z ^ 2 := by
  intro heq
  have hmod4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · obtain ⟨e, t, he, ht, hmt⟩ := exists_odd_mul_pow2 (n := m) (by omega) (Nat.dvd_of_mod_eq_zero h0)
    obtain ⟨hge, h8, _⟩ := cVal_pow2_props hx hodd e he
    let b : ℕ := (cVal (x : ℤ) (2 ^ e : ℕ)).toNat
    have hb_eq : (b : ℤ) = cVal (x : ℤ) (2 ^ e : ℕ) := Int.toNat_of_nonneg (by omega)
    have hb8 : b % 8 = 7 := by omega
    have hshift := dVal_shift_dvd (x : ℤ) 0 ((2 ^ e : ℕ) : ℤ) t
    rw [zero_add, dVal_zero, ht.neg_one_pow, mul_one, ← hb_eq] at hshift
    have hidx : 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hmt.symm
    rw [hidx, heq] at hshift
    exact not_sq_of_jacobi_eq_neg_one (jacobi_neg_one_of_mod8_eq_7 hb8) hshift
  · obtain ⟨e, t, he, ht, hmt⟩ :=
      exists_odd_mul_pow2 (n := m - 1) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨hge, h8, hdvd⟩ := cVal_pow2_props hx hodd e he
    let b : ℕ := (cVal (x : ℤ) (2 ^ e : ℕ)).toNat
    have hb_eq : (b : ℤ) = cVal (x : ℤ) (2 ^ e : ℕ) := Int.toNat_of_nonneg (by omega)
    have hb8 : b % 8 = 7 := by omega
    have hshift := dVal_shift_dvd (x : ℤ) 1 ((2 ^ e : ℕ) : ℤ) t
    rw [dVal_one, ht.neg_one_pow, ← hb_eq] at hshift
    have hidx : 1 + 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) = (m : ℤ) := by
      have : (1 : ℤ) + ((m - 1 : ℕ) : ℤ) = (m : ℤ) := by omega
      rw [← this, hmt]; push_cast; ring
    rw [hidx, heq] at hshift
    have hshift' : (b : ℤ) ∣ z ^ 2 - (-((x : ℤ) - 1)) := by
      simpa [neg_one_mul] using hshift
    exact not_sq_of_jacobi_eq_neg_one
      (jacobi_neg_pred_eq_neg_one hx hodd hb8 (hb_eq ▸ hdvd)) hshift'
  · obtain ⟨e, t, he, ht, hmt⟩ :=
      exists_odd_mul_pow2 (n := m + 2) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨hge, h8, hdvd⟩ := cVal_pow2_props hx hodd e he
    let b : ℕ := (cVal (x : ℤ) (2 ^ e : ℕ)).toNat
    have hb_eq : (b : ℤ) = cVal (x : ℤ) (2 ^ e : ℕ) := Int.toNat_of_nonneg (by omega)
    have hb8 : b % 8 = 7 := by omega
    have hshift := dVal_shift_dvd (x : ℤ) (-2) ((2 ^ e : ℕ) : ℤ) t
    rw [dVal_neg_two, ht.neg_one_pow, ← hb_eq] at hshift
    have hidx : -2 + 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) = (m : ℤ) := by
      have : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      have hmt' : ((m + 2 : ℕ) : ℤ) = 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hmt
      linarith
    rw [hidx, heq] at hshift
    have hshift' : (b : ℤ) ∣ z ^ 2 - (-((x : ℤ) - 1)) := by
      simpa [neg_one_mul] using hshift
    exact not_sq_of_jacobi_eq_neg_one
      (jacobi_neg_pred_eq_neg_one hx hodd hb8 (hb_eq ▸ hdvd)) hshift'
  · obtain ⟨e, t, he, ht, hmt⟩ :=
      exists_odd_mul_pow2 (n := m + 1) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨hge, h8, _⟩ := cVal_pow2_props hx hodd e he
    let b : ℕ := (cVal (x : ℤ) (2 ^ e : ℕ)).toNat
    have hb_eq : (b : ℤ) = cVal (x : ℤ) (2 ^ e : ℕ) := Int.toNat_of_nonneg (by omega)
    have hb8 : b % 8 = 7 := by omega
    have hshift := dVal_shift_dvd (x : ℤ) (-1) ((2 ^ e : ℕ) : ℤ) t
    rw [dVal_neg_one, ht.neg_one_pow, mul_one, ← hb_eq] at hshift
    have hidx : -1 + 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) = (m : ℤ) := by
      have : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hmt' : ((m + 1 : ℕ) : ℤ) = 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hmt
      linarith
    rw [hidx, heq] at hshift
    exact not_sq_of_jacobi_eq_neg_one (jacobi_neg_one_of_mod8_eq_7 hb8) hshift

private lemma main_clause2 {x m : ℕ} (hx : 3 ≤ x) (hodd : x % 2 = 1) (hm : 2 ≤ m) (z : ℤ) :
    cVal (x : ℤ) (2 * (m : ℤ) + 1) ≠ (x : ℤ) * z ^ 2 := by
  intro heq
  have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hpar with h0 | h1
  · obtain ⟨e, t, he, ht, hmt⟩ :=
      exists_odd_mul_pow2 (n := 2 * m) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨hge, h8, _⟩ := cVal_pow2_props hx hodd e he
    have hcop := cVal_pow2_coprime_x hodd e he
    let b : ℕ := (cVal (x : ℤ) (2 ^ e : ℕ)).toNat
    have hb_eq : (b : ℤ) = cVal (x : ℤ) (2 ^ e : ℕ) := Int.toNat_of_nonneg (by omega)
    have hb8 : b % 8 = 7 := by omega
    have hshift := cVal_shift_dvd (x : ℤ) 1 ((2 ^ e : ℕ) : ℤ) t
    rw [cVal_one, ht.neg_one_pow, ← hb_eq] at hshift
    have hidx : 1 + 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by
      have hmt' : 2 * (m : ℤ) = 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hmt
      linarith
    rw [hidx, heq] at hshift
    have hmul : (b : ℤ) ∣ (x : ℤ) * (z ^ 2 - (-1)) := by
      have hring : (x : ℤ) * (z ^ 2 - (-1)) = (x : ℤ) * z ^ 2 - (-1 : ℤ) * (x : ℤ) := by ring
      rw [hring]; exact hshift
    have hcop' : IsCoprime (b : ℤ) (x : ℤ) := (hb_eq.symm ▸ hcop).symm
    have hdvd : (b : ℤ) ∣ z ^ 2 - (-1) := hcop'.dvd_of_dvd_mul_left hmul
    exact not_sq_of_jacobi_eq_neg_one (jacobi_neg_one_of_mod8_eq_7 hb8) hdvd
  · obtain ⟨e, t, he, ht, hmt⟩ :=
      exists_odd_mul_pow2 (n := 2 * m + 2) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨hge, h8, _⟩ := cVal_pow2_props hx hodd e he
    have hcop := cVal_pow2_coprime_x hodd e he
    let b : ℕ := (cVal (x : ℤ) (2 ^ e : ℕ)).toNat
    have hb_eq : (b : ℤ) = cVal (x : ℤ) (2 ^ e : ℕ) := Int.toNat_of_nonneg (by omega)
    have hb8 : b % 8 = 7 := by omega
    have hshift := cVal_shift_dvd (x : ℤ) (-1) ((2 ^ e : ℕ) : ℤ) t
    rw [cVal_neg_one, ht.neg_one_pow, ← hb_eq] at hshift
    have hidx : -1 + 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by
      have hmt' : 2 * (m : ℤ) + 2 = 2 * (t : ℤ) * ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hmt
      linarith
    rw [hidx, heq] at hshift
    have hmul : (b : ℤ) ∣ (x : ℤ) * (z ^ 2 - (-1)) := by
      have hring : (x : ℤ) * (z ^ 2 - (-1)) = (x : ℤ) * z ^ 2 - (-1 : ℤ) * (x : ℤ) := by ring
      rw [hring]; exact hshift
    have hcop' : IsCoprime (b : ℤ) (x : ℤ) := (hb_eq.symm ▸ hcop).symm
    have hdvd : (b : ℤ) ∣ z ^ 2 - (-1) := hcop'.dvd_of_dvd_mul_left hmul
    exact not_sq_of_jacobi_eq_neg_one (jacobi_neg_one_of_mod8_eq_7 hb8) hdvd

end OMA_2603_17434_H1

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro x m hx hodd hm z
    exact OMA_2603_17434_H1.main_clause1 hx hodd hm z
  · intro x m hx hodd hm z
    exact OMA_2603_17434_H1.main_clause2 hx hodd hm z
