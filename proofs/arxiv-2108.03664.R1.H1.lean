-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2108_03664_R1

namespace TrottH1

open OMA.S_arxiv_2108_03664
open OMA.R_arxiv_2108_03664_R1

lemma lc_ge_two {b c : ℕ} {x : ℝ} (hbc : b < c) (hc_lt_sq : c < b ^ 2)
    (htb : IsTrott b x) (htc : IsTrott c x)
    (hbound :
      let a₁ := Nat.sqrt b
      let r_b := b - a₁ ^ 2
      (b : ℝ) ^ 3 ≤ ((r_b : ℝ) * (b : ℝ) ^ 2 - (a₁ : ℝ) * (c : ℝ)) * ((a₁ : ℝ) * (b : ℝ) + 1)) :
    2 ≤ (Nat.digits c (continuedDigit x 1)).length := by
  have h1b := stage1_pinning htb
  have h2b := stage2_digit_bounds htb
  have h2c := stage2_digit_bounds htc
  have hLlt := stage2_length_lt hbc htb htc
  have hresb := stage2_residual_bounds htb
  rcases htb with ⟨hb, hx0, hx1, hirr, _⟩
  rcases htc with ⟨hc, _, _, _, _⟩
  have h0 := continuedDigit_zero_bounds hx0 hx1 hirr
  have h1 := continuedDigit_one_bounds hx0 hx1 hirr
  set a₁ := continuedDigit x 0
  set a₂ := continuedDigit x 1
  set Lb := (Nat.digits b a₂).length
  set Lc := (Nat.digits c a₂).length
  set r_b := b - a₁ ^ 2
  set η := 1 - (a₁ : ℝ) * x
  by_contra hnot
  have hLc_eq : Lc = 1 := by
    have := h2c.1
    omega
  have ha2_lt_c : a₂ < c := by
    have hlt := Nat.lt_base_pow_length_digits (b := c) (m := a₂) (by omega)
    simpa [Lc, hLc_eq] using hlt
  have hLb_eq : Lb = 2 := by
    have hLb_ge2 : 2 ≤ Lb := by omega
    have hpow : b ^ (Lb - 1) ≤ a₂ := base_pow_length_digits_sub_one_le hb h1.1
    have hlt_sq : b ^ (Lb - 1) < b ^ 2 := lt_of_le_of_lt hpow (lt_trans ha2_lt_c hc_lt_sq)
    have hexp : Lb - 1 < 2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hlt_sq
    omega
  have hb_le_a2 : b ≤ a₂ := by
    have hpow := base_pow_length_digits_sub_one_le hb h1.1
    simpa [Lb, hLb_eq] using hpow
  have heta_pos : 0 < η := by linarith [h0.2.2]
  have ha1b_le : (a₁ : ℝ) * (b : ℝ) + 1 ≤ (a₁ : ℝ) * (a₂ : ℝ) + 1 := by
    have : (b : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast hb_le_a2
    nlinarith
  have heta_b : η * ((a₁ : ℝ) * (b : ℝ) + 1) < 1 := by
    calc
      η * ((a₁ : ℝ) * (b : ℝ) + 1) ≤ η * ((a₁ : ℝ) * (a₂ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left ha1b_le heta_pos.le
      _ < 1 := h1.2.2
  have hb3_pos : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
  have hTb_mul : (η * (b : ℝ) ^ 3) * ((a₁ : ℝ) * (b : ℝ) + 1) < (b : ℝ) ^ 3 := by
    calc
      (η * (b : ℝ) ^ 3) * ((a₁ : ℝ) * (b : ℝ) + 1)
          = (η * ((a₁ : ℝ) * (b : ℝ) + 1)) * (b : ℝ) ^ 3 := by ring
      _ < 1 * (b : ℝ) ^ 3 := mul_lt_mul_of_pos_right heta_b hb3_pos
      _ = (b : ℝ) ^ 3 := one_mul _
  have hresb2 : (r_b : ℝ) * (b : ℝ) ^ 2 - (a₁ : ℝ) * (a₂ : ℝ) < (a₁ : ℝ) + η * (b : ℝ) ^ 3 := by
    simpa [a₁, a₂, Lb, r_b, η, hLb_eq] using hresb.2
  have ha2c_R : (a₂ : ℝ) + 1 ≤ (c : ℝ) := by
    have : a₂ + 1 ≤ c := ha2_lt_c
    exact_mod_cast this
  have hdiff_lt : (r_b : ℝ) * (b : ℝ) ^ 2 - (a₁ : ℝ) * (c : ℝ) < η * (b : ℝ) ^ 3 := by
    nlinarith
  have hfac_pos : (0 : ℝ) < (a₁ : ℝ) * (b : ℝ) + 1 := by positivity
  have hcontra :
      ((r_b : ℝ) * (b : ℝ) ^ 2 - (a₁ : ℝ) * (c : ℝ)) * ((a₁ : ℝ) * (b : ℝ) + 1) < (b : ℝ) ^ 3 :=
    lt_trans (mul_lt_mul_of_pos_right hdiff_lt hfac_pos) hTb_mul
  have hbound' :
      (b : ℝ) ^ 3 ≤ ((r_b : ℝ) * (b : ℝ) ^ 2 - (a₁ : ℝ) * (c : ℝ)) * ((a₁ : ℝ) * (b : ℝ) + 1) := by
    simpa [r_b, a₁, h1b.2.2.2] using hbound
  linarith

lemma term_lower_bound {m L₀ p q : ℕ} {x : ℝ} (ht : IsTrott m x)
    (hL : L₀ ≤ (Nat.digits m (continuedDigit x 1)).length) (hq : 0 < q)
    (hcond :
      let a₁ := continuedDigit x 0
      let r := m - a₁ ^ 2
      p * r ≤ q * m ∧ p * a₁ ≤ (q * m - p * r) * m ^ L₀) :
    (p : ℝ) < (q : ℝ) *
      ((1 - (continuedDigit x 0 : ℝ) * x) *
        (m : ℝ) ^ ((Nat.digits m (continuedDigit x 1)).length + 1)) := by
  have h1m := stage1_pinning ht
  have hres := stage2_residual_bounds ht
  rcases ht with ⟨hm, hx0, hx1, hirr, _⟩
  have h0 := continuedDigit_zero_bounds hx0 hx1 hirr
  have h1 := continuedDigit_one_bounds hx0 hx1 hirr
  set a₁ := continuedDigit x 0
  set a₂ := continuedDigit x 1
  set L := (Nat.digits m a₂).length
  set r := m - a₁ ^ 2
  set η := 1 - (a₁ : ℝ) * x
  set T := η * (m : ℝ) ^ (L + 1)
  have heta_pos : 0 < η := by linarith [h0.2.2]
  have hmL1_pos : (0 : ℝ) < (m : ℝ) ^ (L + 1) := by positivity
  have hT_pos : 0 < T := mul_pos heta_pos hmL1_pos
  have ha1a2_lt : a₁ * a₂ < r * m ^ L := by
    have hR : (a₁ : ℝ) * (a₂ : ℝ) < (r : ℝ) * (m : ℝ) ^ L := by linarith [hres.1]
    exact_mod_cast hR
  have hstep : a₁ * (a₂ + 1) + 1 ≤ r * m ^ L + a₁ := by
    have : a₁ * a₂ + 1 ≤ r * m ^ L := ha1a2_lt
    nlinarith
  have hstep_R : (a₁ : ℝ) * ((a₂ : ℝ) + 1) + 1 ≤ (r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ) := by
    exact_mod_cast hstep
  have h1_lt : 1 < η * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) := by
    calc
      1 < η * ((a₁ : ℝ) * ((a₂ : ℝ) + 1) + 1) := h1.2.1
      _ ≤ η * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) := mul_le_mul_of_nonneg_left hstep_R heta_pos.le
  have hmul : (m : ℝ) ^ (L + 1) < T * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) := by
    calc
      (m : ℝ) ^ (L + 1) = 1 * (m : ℝ) ^ (L + 1) := (one_mul _).symm
      _ < (η * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ))) * (m : ℝ) ^ (L + 1) :=
        mul_lt_mul_of_pos_right h1_lt hmL1_pos
      _ = T * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) := by dsimp [T]; ring
  have hpow_le : m ^ L₀ ≤ m ^ L := Nat.pow_le_pow_right (by omega) hL
  have hnat_ineq : p * (r * m ^ L + a₁) ≤ q * m ^ (L + 1) := by
    have hpr : p * r ≤ q * m := hcond.1
    have hpa : p * a₁ ≤ (q * m - p * r) * m ^ L :=
      le_trans hcond.2 (Nat.mul_le_mul_left _ hpow_le)
    have hsub : (q * m - p * r) * m ^ L + p * r * m ^ L = q * m ^ (L + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpr, pow_succ]
      ring
    nlinarith
  have hR_ineq : (p : ℝ) * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) ≤ (q : ℝ) * (m : ℝ) ^ (L + 1) := by
    exact_mod_cast hnat_ineq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hcomb :
      (p : ℝ) * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) <
        ((q : ℝ) * T) * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) := by
    calc
      (p : ℝ) * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) ≤ (q : ℝ) * (m : ℝ) ^ (L + 1) := hR_ineq
      _ < (q : ℝ) * (T * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ))) :=
        mul_lt_mul_of_pos_left hmul hq_pos
      _ = ((q : ℝ) * T) * ((r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ)) := by ring
  have hden_pos : (0 : ℝ) < (r : ℝ) * (m : ℝ) ^ L + (a₁ : ℝ) := by
    have : 1 ≤ a₁ := h0.1
    positivity
  exact lt_of_mul_lt_mul_right hcomb hden_pos.le

lemma term_upper_bound {m L₀ p q : ℕ} {x : ℝ} (ht : IsTrott m x)
    (hL : L₀ ≤ (Nat.digits m (continuedDigit x 1)).length) (hq : 0 < q)
    (hcond :
      let a₁ := continuedDigit x 0
      let r := m - a₁ ^ 2
      q * m ≤ p * r ∧ p * (a₁ * (a₁ - 1) + m ^ 2) < (p * r - q * m) * a₁ * m ^ L₀) :
    (q : ℝ) *
      ((1 - (continuedDigit x 0 : ℝ) * x) *
        (m : ℝ) ^ ((Nat.digits m (continuedDigit x 1)).length + 1)) < (p : ℝ) := by
  have h2m := stage2_digit_bounds ht
  have hres := stage2_residual_bounds ht
  rcases ht with ⟨hm, hx0, hx1, hirr, _⟩
  have h0 := continuedDigit_zero_bounds hx0 hx1 hirr
  have h1 := continuedDigit_one_bounds hx0 hx1 hirr
  set a₁ := continuedDigit x 0
  set a₂ := continuedDigit x 1
  set L := (Nat.digits m a₂).length
  set r := m - a₁ ^ 2
  set η := 1 - (a₁ : ℝ) * x
  set T := η * (m : ℝ) ^ (L + 1)
  have heta_pos : 0 < η := by linarith [h0.2.2]
  have ha1_ge : 1 ≤ a₁ := h0.1
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have hL_ge1 : 1 ≤ L := h2m.1
  have hT_pos : 0 < T := mul_pos heta_pos (by positivity)
  have hcrude : (a₁ : ℝ) * T < (m : ℝ) ^ 2 := by
    have hpow : m ^ (L - 1) ≤ a₂ := base_pow_length_digits_sub_one_le hm h1.1
    have hpow_R : (m : ℝ) ^ (L - 1) ≤ (a₂ : ℝ) := by exact_mod_cast hpow
    have hlt_in : (a₁ : ℝ) * (m : ℝ) ^ (L - 1) < (a₁ : ℝ) * (a₂ : ℝ) + 1 := by nlinarith
    have hmul_lt : η * ((a₁ : ℝ) * (m : ℝ) ^ (L - 1)) < 1 :=
      lt_trans (mul_lt_mul_of_pos_left hlt_in heta_pos) h1.2.2
    have hpow_split : (m : ℝ) ^ (L + 1) = (m : ℝ) ^ (L - 1) * (m : ℝ) ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    calc
      (a₁ : ℝ) * T = (η * ((a₁ : ℝ) * (m : ℝ) ^ (L - 1))) * (m : ℝ) ^ 2 := by
        dsimp [T]; rw [hpow_split]; ring
      _ < 1 * (m : ℝ) ^ 2 := mul_lt_mul_of_pos_right hmul_lt hm2_pos
      _ = (m : ℝ) ^ 2 := one_mul _
  set K : ℝ := (a₁ : ℝ) * (r : ℝ) * (m : ℝ) ^ L - ((a₁ : ℝ) * ((a₁ - 1 : ℕ) : ℝ) + (m : ℝ) ^ 2)
  have ha1_sub : ((a₁ - 1 : ℕ) : ℝ) = (a₁ : ℝ) - 1 := by
    rw [Nat.cast_sub ha1_ge]
    norm_num
  have hK_lt : K < (a₁ : ℝ) * ((a₁ : ℝ) * (a₂ : ℝ) + 1) := by
    have hres_mul : (a₁ : ℝ) * ((r : ℝ) * (m : ℝ) ^ L - (a₁ : ℝ) * (a₂ : ℝ)) <
        (a₁ : ℝ) * ((a₁ : ℝ) + T) := mul_lt_mul_of_pos_left hres.2 ha1_pos
    dsimp [K]
    rw [ha1_sub]
    linarith
  have hTK_lt : T * K < (a₁ : ℝ) * (m : ℝ) ^ (L + 1) := by
    have h1' : T * K < T * ((a₁ : ℝ) * ((a₁ : ℝ) * (a₂ : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hK_lt hT_pos
    have h2' : T * ((a₁ : ℝ) * ((a₁ : ℝ) * (a₂ : ℝ) + 1)) < (a₁ : ℝ) * (m : ℝ) ^ (L + 1) := by
      have hpos : (0 : ℝ) < (a₁ : ℝ) * (m : ℝ) ^ (L + 1) := by positivity
      calc
        T * ((a₁ : ℝ) * ((a₁ : ℝ) * (a₂ : ℝ) + 1))
            = (η * ((a₁ : ℝ) * (a₂ : ℝ) + 1)) * ((a₁ : ℝ) * (m : ℝ) ^ (L + 1)) := by
              dsimp [T]; ring
        _ < 1 * ((a₁ : ℝ) * (m : ℝ) ^ (L + 1)) := mul_lt_mul_of_pos_right h1.2.2 hpos
        _ = (a₁ : ℝ) * (m : ℝ) ^ (L + 1) := one_mul _
    exact lt_trans h1' h2'
  have hpow_le : m ^ L₀ ≤ m ^ L := Nat.pow_le_pow_right (by omega) hL
  have hnat_ineq :
      q * a₁ * m ^ (L + 1) + p * (a₁ * (a₁ - 1) + m ^ 2) < p * (a₁ * r * m ^ L) := by
    have hqm : q * m ≤ p * r := hcond.1
    have hlt_L : p * (a₁ * (a₁ - 1) + m ^ 2) < (p * r - q * m) * a₁ * m ^ L :=
      lt_of_lt_of_le hcond.2 (Nat.mul_le_mul_left _ hpow_le)
    have hsub : (p * r - q * m) * a₁ * m ^ L + q * a₁ * m ^ (L + 1) = p * (a₁ * r * m ^ L) := by
      have : (p * r - q * m) * a₁ * m ^ L + q * m * a₁ * m ^ L = p * r * a₁ * m ^ L := by
        calc
          (p * r - q * m) * a₁ * m ^ L + q * m * a₁ * m ^ L
              = ((p * r - q * m) + q * m) * (a₁ * m ^ L) := by ring
          _ = (p * r) * (a₁ * m ^ L) := by rw [Nat.sub_add_cancel hqm]
          _ = p * r * a₁ * m ^ L := by ring
      rw [pow_succ]
      linarith
    omega
  have hR_ineq : (q : ℝ) * (a₁ : ℝ) * (m : ℝ) ^ (L + 1) < (p : ℝ) * K := by
    have hcast :
        (q : ℝ) * (a₁ : ℝ) * (m : ℝ) ^ (L + 1) +
          (p : ℝ) * ((a₁ : ℝ) * ((a₁ - 1 : ℕ) : ℝ) + (m : ℝ) ^ 2) <
          (p : ℝ) * ((a₁ : ℝ) * (r : ℝ) * (m : ℝ) ^ L) := by
      exact_mod_cast hnat_ineq
    dsimp [K]
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hK_pos : 0 < K := by
    have hlhs_pos : 0 < (q : ℝ) * (a₁ : ℝ) * (m : ℝ) ^ (L + 1) := by positivity
    have hpK_pos : 0 < (p : ℝ) * K := lt_trans hlhs_pos hR_ineq
    by_contra hKle
    push Not at hKle
    have : (p : ℝ) * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) hKle
    linarith
  have hcomb : ((q : ℝ) * T) * K < (p : ℝ) * K := by
    calc
      ((q : ℝ) * T) * K = (q : ℝ) * (T * K) := by ring
      _ < (q : ℝ) * ((a₁ : ℝ) * (m : ℝ) ^ (L + 1)) := mul_lt_mul_of_pos_left hTK_lt hq_pos
      _ = (q : ℝ) * (a₁ : ℝ) * (m : ℝ) ^ (L + 1) := by ring
      _ < (p : ℝ) * K := hR_ineq
  exact lt_of_mul_lt_mul_right hcomb hK_pos.le

lemma diff_bounds {b c : ℕ} {x : ℝ} (htb : IsTrott b x) (htc : IsTrott c x) :
    let a₁ := continuedDigit x 0
    let a₂ := continuedDigit x 1
    let Lb := (Nat.digits b a₂).length
    let Lc := (Nat.digits c a₂).length
    let r_b := b - a₁ ^ 2
    let r_c := c - a₁ ^ 2
    let η := 1 - (a₁ : ℝ) * x
    let D : ℤ := (r_b : ℤ) * (b : ℤ) ^ Lb - (r_c : ℤ) * (c : ℤ) ^ Lc
    η * (b : ℝ) ^ (Lb + 1) - η * (c : ℝ) ^ (Lc + 1) - (a₁ : ℝ) < (D : ℝ) ∧
      (D : ℝ) < η * (b : ℝ) ^ (Lb + 1) - η * (c : ℝ) ^ (Lc + 1) + (a₁ : ℝ) := by
  have hrb := stage2_residual_bounds htb
  have hrc := stage2_residual_bounds htc
  intro a₁ a₂ Lb Lc r_b r_c η D
  have hD : (D : ℝ) = (r_b : ℝ) * (b : ℝ) ^ Lb - (r_c : ℝ) * (c : ℝ) ^ Lc := by
    dsimp [D]
    push_cast
    rfl
  rw [hD]
  exact ⟨by linarith [hrb.1, hrc.2], by linarith [hrb.2, hrc.1]⟩

lemma zpow_emod_one {a m : ℤ} (hm : 1 < m) (h : a % m = 1) (n : ℕ) : a ^ n % m = 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Int.emod_eq_of_lt (by omega) hm
  | succ n ih =>
    rw [pow_succ, Int.mul_emod, ih, h, one_mul]
    exact Int.emod_eq_of_lt (by omega) hm

lemma zpow_emod_zero {a m : ℤ} (h : a % m = 0) {n : ℕ} (hn : 1 ≤ n) : a ^ n % m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, Int.mul_emod, h]
  simp

lemma five_pow_emod_three (n : ℕ) : (5 : ℤ) ^ n % 3 = 1 ∨ (5 : ℤ) ^ n % 3 = 2 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> omega

lemma case_5_6 {x : ℝ} (htb : IsTrott 5 x) (htc : IsTrott 6 x) : False := by
  have h1b := stage1_pinning htb
  have ha1 : continuedDigit x 0 = 2 := by
    have := h1b.2.2.2
    norm_num at this
    exact this
  have hLlt := stage2_length_lt (by omega : 5 < 6) htb htc
  have hLc2 : 2 ≤ (Nat.digits 6 (continuedDigit x 1)).length :=
    lc_ge_two (by omega) (by norm_num) htb htc (by norm_num)
  have hLb3 : 3 ≤ (Nat.digits 5 (continuedDigit x 1)).length := by omega
  set a₂ := continuedDigit x 1
  set Lb := (Nat.digits 5 a₂).length
  set Lc := (Nat.digits 6 a₂).length
  set η := 1 - (2 : ℝ) * x
  set Tb := η * (5 : ℝ) ^ (Lb + 1)
  set Tc := η * (6 : ℝ) ^ (Lc + 1)
  have hTb_lo : (49 : ℝ) < 10 * Tb := by
    have h := term_lower_bound (L₀ := 3) (p := 49) (q := 10) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTb_hi : 10 * Tb < (57 : ℝ) := by
    have h := term_upper_bound (L₀ := 3) (p := 57) (q := 10) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTc_lo : (29 : ℝ) < 10 * Tc := by
    have h := term_lower_bound (L₀ := 2) (p := 29) (q := 10) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hTc_hi : 10 * Tc < (41 : ℝ) := by
    have h := term_upper_bound (L₀ := 2) (p := 41) (q := 10) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hdb := diff_bounds htb htc
  set D : ℤ := (5 : ℤ) ^ Lb - 2 * (6 : ℤ) ^ Lc
  have hD_lo_R : (-12 : ℝ) < 10 * (D : ℝ) := by
    have h : Tb - Tc - 2 < (D : ℝ) := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.1
    linarith
  have hD_hi_R : 10 * (D : ℝ) < (48 : ℝ) := by
    have h : (D : ℝ) < Tb - Tc + 2 := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.2
    linarith
  have hD_lo : (-12 : ℤ) < 10 * D := by exact_mod_cast hD_lo_R
  have hD_hi : 10 * D < (48 : ℤ) := by exact_mod_cast hD_hi_R
  have hmod5 : D % 5 = 3 := by
    have h5 : (5 : ℤ) ^ Lb % 5 = 0 := zpow_emod_zero (by norm_num) (by omega)
    have h6 : (6 : ℤ) ^ Lc % 5 = 1 := zpow_emod_one (by omega) (by norm_num) Lc
    dsimp [D]
    rw [Int.sub_emod, h5, Int.mul_emod, h6]
    norm_num
  have hD_eq : D = 3 := by omega
  have hmod3 : D % 3 ≠ 0 := by
    have h5 := five_pow_emod_three Lb
    have h6 : (6 : ℤ) ^ Lc % 3 = 0 := zpow_emod_zero (by norm_num) (by omega)
    dsimp [D]
    rw [Int.sub_emod, Int.mul_emod, h6]
    rcases h5 with h | h <;> rw [h] <;> omega
  omega

lemma case_10_11 {x : ℝ} (htb : IsTrott 10 x) (htc : IsTrott 11 x) : False := by
  have h1b := stage1_pinning htb
  have ha1 : continuedDigit x 0 = 3 := by
    have := h1b.2.2.2
    norm_num at this
    exact this
  have hLlt := stage2_length_lt (by omega : 10 < 11) htb htc
  have hLc2 : 2 ≤ (Nat.digits 11 (continuedDigit x 1)).length :=
    lc_ge_two (by omega) (by norm_num) htb htc (by norm_num)
  have hLb3 : 3 ≤ (Nat.digits 10 (continuedDigit x 1)).length := by omega
  set a₂ := continuedDigit x 1
  set Lb := (Nat.digits 10 a₂).length
  set Lc := (Nat.digits 11 a₂).length
  set η := 1 - (3 : ℝ) * x
  set Tb := η * (10 : ℝ) ^ (Lb + 1)
  set Tc := η * (11 : ℝ) ^ (Lc + 1)
  have hTb_lo : (99 : ℝ) < 10 * Tb := by
    have h := term_lower_bound (L₀ := 3) (p := 99) (q := 10) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTb_hi : 10 * Tb < (104 : ℝ) := by
    have h := term_upper_bound (L₀ := 3) (p := 104) (q := 10) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTc_lo : (54 : ℝ) < 10 * Tc := by
    have h := term_lower_bound (L₀ := 2) (p := 54) (q := 10) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hTc_hi : 10 * Tc < (67 : ℝ) := by
    have h := term_upper_bound (L₀ := 2) (p := 67) (q := 10) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hdb := diff_bounds htb htc
  set D : ℤ := (10 : ℤ) ^ Lb - 2 * (11 : ℤ) ^ Lc
  have hD_lo_R : (2 : ℝ) < 10 * (D : ℝ) := by
    have h : Tb - Tc - 3 < (D : ℝ) := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.1
    linarith
  have hD_hi_R : 10 * (D : ℝ) < (80 : ℝ) := by
    have h : (D : ℝ) < Tb - Tc + 3 := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.2
    linarith
  have hD_lo : (2 : ℤ) < 10 * D := by exact_mod_cast hD_lo_R
  have hD_hi : 10 * D < (80 : ℤ) := by exact_mod_cast hD_hi_R
  have hmod10 : D % 10 = 8 := by
    have h10 : (10 : ℤ) ^ Lb % 10 = 0 := zpow_emod_zero (by norm_num) (by omega)
    have h11 : (11 : ℤ) ^ Lc % 10 = 1 := zpow_emod_one (by omega) (by norm_num) Lc
    dsimp [D]
    rw [Int.sub_emod, h10, Int.mul_emod, h11]
    norm_num
  omega

lemma case_10_12 {x : ℝ} (htb : IsTrott 10 x) (htc : IsTrott 12 x) : False := by
  have h1b := stage1_pinning htb
  have ha1 : continuedDigit x 0 = 3 := by
    have := h1b.2.2.2
    norm_num at this
    exact this
  have hLlt := stage2_length_lt (by omega : 10 < 12) htb htc
  have hLc2 : 2 ≤ (Nat.digits 12 (continuedDigit x 1)).length :=
    lc_ge_two (by omega) (by norm_num) htb htc (by norm_num)
  have hLb3 : 3 ≤ (Nat.digits 10 (continuedDigit x 1)).length := by omega
  set a₂ := continuedDigit x 1
  set Lb := (Nat.digits 10 a₂).length
  set Lc := (Nat.digits 12 a₂).length
  set η := 1 - (3 : ℝ) * x
  set Tb := η * (10 : ℝ) ^ (Lb + 1)
  set Tc := η * (12 : ℝ) ^ (Lc + 1)
  have hTb_lo : (9 : ℝ) < Tb := by
    have h := term_lower_bound (L₀ := 3) (p := 9) (q := 1) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTb_hi : Tb < (11 : ℝ) := by
    have h := term_upper_bound (L₀ := 3) (p := 11) (q := 1) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTc_lo : (3 : ℝ) < Tc := by
    have h := term_lower_bound (L₀ := 2) (p := 3) (q := 1) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hTc_hi : Tc < (5 : ℝ) := by
    have h := term_upper_bound (L₀ := 2) (p := 5) (q := 1) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hdb := diff_bounds htb htc
  set D : ℤ := (10 : ℤ) ^ Lb - 3 * (12 : ℤ) ^ Lc
  have hD_lo_R : (1 : ℝ) < (D : ℝ) := by
    have h : Tb - Tc - 3 < (D : ℝ) := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.1
    linarith
  have hD_hi_R : (D : ℝ) < (11 : ℝ) := by
    have h : (D : ℝ) < Tb - Tc + 3 := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.2
    linarith
  have hD_lo : (1 : ℤ) < D := by exact_mod_cast hD_lo_R
  have hD_hi : D < (11 : ℤ) := by exact_mod_cast hD_hi_R
  have hmod8 : D % 8 = 0 := by
    obtain ⟨kb, hkb⟩ := Nat.exists_eq_add_of_le' hLb3
    obtain ⟨kc, hkc⟩ := Nat.exists_eq_add_of_le' hLc2
    have h10 : (10 : ℤ) ^ Lb % 8 = 0 := by
      rw [hkb, pow_add, Int.mul_emod]
      norm_num
    have h12 : (12 : ℤ) ^ Lc % 8 = 0 := by
      rw [hkc, pow_add, Int.mul_emod]
      norm_num
    dsimp [D]
    rw [Int.sub_emod, h10, Int.mul_emod, h12]
    norm_num
  have hmod3 : D % 3 = 1 := by
    have h10 : (10 : ℤ) ^ Lb % 3 = 1 := zpow_emod_one (by omega) (by norm_num) Lb
    have h12 : (12 : ℤ) ^ Lc % 3 = 0 := zpow_emod_zero (by norm_num) (by omega)
    dsimp [D]
    rw [Int.sub_emod, h10, Int.mul_emod, h12]
    norm_num
  omega

lemma case_11_12 {x : ℝ} (htb : IsTrott 11 x) (htc : IsTrott 12 x) : False := by
  have h1b := stage1_pinning htb
  have ha1 : continuedDigit x 0 = 3 := by
    have := h1b.2.2.2
    norm_num at this
    exact this
  have hLlt := stage2_length_lt (by omega : 11 < 12) htb htc
  have hLc2 : 2 ≤ (Nat.digits 12 (continuedDigit x 1)).length :=
    lc_ge_two (by omega) (by norm_num) htb htc (by norm_num)
  have hLb3 : 3 ≤ (Nat.digits 11 (continuedDigit x 1)).length := by omega
  set a₂ := continuedDigit x 1
  set Lb := (Nat.digits 11 a₂).length
  set Lc := (Nat.digits 12 a₂).length
  set η := 1 - (3 : ℝ) * x
  set Tb := η * (11 : ℝ) ^ (Lb + 1)
  set Tc := η * (12 : ℝ) ^ (Lc + 1)
  have hTb_lo : (5 : ℝ) < Tb := by
    have h := term_lower_bound (L₀ := 3) (p := 5) (q := 1) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTb_hi : Tb < (6 : ℝ) := by
    have h := term_upper_bound (L₀ := 3) (p := 6) (q := 1) htb hLb3 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lb, η, Tb] using h
  have hTc_lo : (3 : ℝ) < Tc := by
    have h := term_lower_bound (L₀ := 2) (p := 3) (q := 1) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hTc_hi : Tc < (5 : ℝ) := by
    have h := term_upper_bound (L₀ := 2) (p := 5) (q := 1) htc hLc2 (by omega)
      (by rw [ha1]; norm_num)
    simpa [ha1, a₂, Lc, η, Tc] using h
  have hdb := diff_bounds htb htc
  set D : ℤ := 2 * (11 : ℤ) ^ Lb - 3 * (12 : ℤ) ^ Lc
  have hD_lo_R : (-3 : ℝ) < (D : ℝ) := by
    have h : Tb - Tc - 3 < (D : ℝ) := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.1
    linarith
  have hD_hi_R : (D : ℝ) < (6 : ℝ) := by
    have h : (D : ℝ) < Tb - Tc + 3 := by simpa [ha1, a₂, Lb, Lc, η, Tb, Tc, D] using hdb.2
    linarith
  have hD_lo : (-3 : ℤ) < D := by exact_mod_cast hD_lo_R
  have hD_hi : D < (6 : ℤ) := by exact_mod_cast hD_hi_R
  have hmod11 : D % 11 = 8 := by
    have h11 : (11 : ℤ) ^ Lb % 11 = 0 := zpow_emod_zero (by norm_num) (by omega)
    have h12 : (12 : ℤ) ^ Lc % 11 = 1 := zpow_emod_one (by omega) (by norm_num) Lc
    dsimp [D]
    rw [Int.sub_emod, Int.mul_emod 2, h11, Int.mul_emod 3, h12]
    norm_num
  omega

end TrottH1

theorem OMA.solution : OMA.R_arxiv_2108_03664_R1.H1 := by
  intro b c x hbc hsq3 hsq_lt hup htb htc
  set s := Nat.sqrt b
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs_cases with hs | hs | hs | hs
  · rw [hs] at hsq_lt hup; omega
  · rw [hs] at hsq_lt hup; omega
  · rw [hs] at hsq_lt hup
    have hb5 : b = 5 := by omega
    have hc6 : c = 6 := by omega
    subst hb5 hc6
    exact TrottH1.case_5_6 htb htc
  · rw [hs] at hsq_lt hup
    have hpair : (b = 10 ∧ c = 11) ∨ (b = 10 ∧ c = 12) ∨ (b = 11 ∧ c = 12) := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact TrottH1.case_10_11 htb htc
    · exact TrottH1.case_10_12 htb htc
    · exact TrottH1.case_11_12 htb htc
