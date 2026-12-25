import OMAStatements.S_mo_210528
import Mathlib

open OMA.S_mo_210528

namespace OMAMo210528Proof

private lemma sq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))

private lemma sq2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma hex_equations {κ dσ : ℝ} {θσ r0 r1 rsp : ℂ}
    (h : IsIsingHexagonDatum κ dσ θσ r0 r1 rsp) :
    r0 ^ 2 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 + rsp) ∧
    r1 = -rsp * r0 ∧
    θσ ^ 2 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 - rsp) ∧
    r0 ^ 8 = -1 ∧ θσ ^ 8 = -1 := by
  rcases h with ⟨hκ, hd, hrsp, hhex, hθ⟩
  have hκ2 : (κ : ℂ) ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hκne : (κ : ℂ) ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hdC : (dσ : ℂ) ^ 2 = 2 := by exact_mod_cast hd
  have hdne : (dσ : ℂ) ≠ 0 := fun hz => by rw [hz] at hdC; norm_num at hdC
  have hsne := sq2_ne
  have hs2 := sq2_sq
  have h00 := hhex 0 0
  have h01 := hhex 0 1
  simp only [isingF, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul, mul_one, mul_neg] at h00 h01
  change r0 * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * r0 =
    ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) +
    ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * rsp * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) at h00
  change r0 * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * r1 =
    ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) +
    ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * rsp * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * (-1)) at h01
  have hr0_sq : r0 ^ 2 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 + rsp) := by
    exact mul_left_cancel₀ (div_ne_zero hκne hsne) (by linear_combination h00)
  have hr0_r1 : r0 * r1 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 - rsp) := by
    exact mul_left_cancel₀ (div_ne_zero hκne hsne) (by linear_combination h01)
  have hr04 : r0 ^ 4 = rsp := by
    have h1 : (r0 ^ 2) ^ 2 = ((κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 + rsp)) ^ 2 := congrArg (· ^ 2) hr0_sq
    rw [← pow_mul] at h1
    have h2 : ((κ : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 = 1 / 2 := by rw [div_pow, hκ2, hs2]
    rw [mul_pow, h2] at h1
    have h3 : (1 + rsp) ^ 2 = 2 * rsp := by linear_combination hrsp
    rw [h3] at h1; linear_combination h1
  have hr08 : r0 ^ 8 = -1 := by
    rw [show r0 ^ 8 = (r0 ^ 4) ^ 2 by ring, hr04, hrsp]
  have hr0ne : r0 ≠ 0 := fun hz => by rw [hz] at hr08; norm_num at hr08
  have hr1 : r1 = -rsp * r0 := by
    have : r0 * r1 = r0 * (-rsp * r0) := by
      rw [hr0_r1, show r0 * (-rsp * r0) = -rsp * r0 ^ 2 by ring, hr0_sq]
      linear_combination (κ : ℂ) / (Real.sqrt 2 : ℂ) * hrsp
    exact mul_left_cancel₀ hr0ne this
  have hθ2 : θσ ^ 2 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 - rsp) := by
    rw [hθ, hr1, div_pow, hdC]
    have hsum : (r0 + -rsp * r0) ^ 2 = r0 ^ 2 * (-2 * rsp) := by linear_combination r0 ^ 2 * hrsp
    rw [hsum, hr0_sq]
    field_simp [hsne]
    linear_combination -hrsp
  have hθ8 : θσ ^ 8 = -1 := by
    have h4 : θσ ^ 4 = -rsp := by
      rw [show θσ ^ 4 = (θσ ^ 2) ^ 2 by ring, hθ2, mul_pow,
        show ((κ : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 = 1 / 2 by rw [div_pow, hκ2, hs2],
        show (1 - rsp) ^ 2 = -2 * rsp by linear_combination hrsp]
      ring
    rw [show θσ ^ 8 = (θσ ^ 4) ^ 2 by ring, h4, neg_sq, hrsp]
  exact ⟨hr0_sq, hr1, hθ2, hr08, hθ8⟩

private lemma exists_hex_of_pow8 {dσ : ℝ} {θσ : ℂ}
    (hd : dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2) (hθ : θσ ^ 8 = -1) :
    ∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ dσ θσ r0 r1 rsp := by
  have hd2 : dσ ^ 2 = 2 := by
    rcases hd with rfl | rfl <;> simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hdC : (dσ : ℂ) ^ 2 = 2 := by exact_mod_cast hd2
  have hdne : (dσ : ℂ) ≠ 0 := fun hz => by rw [hz] at hdC; norm_num at hdC
  have hsne := sq2_ne
  have hs2 := sq2_sq
  have hθ4 : θσ ^ 4 = Complex.I ∨ θσ ^ 4 = -Complex.I := by
    have h : (θσ ^ 4 - Complex.I) * (θσ ^ 4 + Complex.I) = 0 := by
      calc (θσ ^ 4 - Complex.I) * (θσ ^ 4 + Complex.I)
          = θσ ^ 8 - Complex.I ^ 2 := by ring
        _ = -1 - (-1) := by rw [hθ, Complex.I_sq]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp h with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  let rsp : ℂ := -θσ ^ 4
  have hrsp2 : rsp ^ 2 = -1 := by
    dsimp only [rsp]; rcases hθ4 with h | h <;> rw [h] <;> simp [Complex.I_sq]
  have hrsp_eq : θσ ^ 4 = -rsp := by dsimp only [rsp]; ring
  have h1mrsp_sq : (1 - rsp) ^ 2 = -2 * rsp := by linear_combination hrsp2
  have hsq_eq : (θσ ^ 2 * (Real.sqrt 2 : ℂ) / (1 - rsp)) ^ 2 = 1 := by
    have hne : 1 - rsp ≠ 0 := fun hz => by
      have : rsp = 1 := (sub_eq_zero.mp hz).symm
      rw [this] at hrsp2; norm_num at hrsp2
    rw [div_pow, mul_pow, hs2, h1mrsp_sq, show (θσ ^ 2) ^ 2 = θσ ^ 4 by ring, hrsp_eq]
    field_simp [show rsp ≠ 0 from fun hz => by rw [hz] at hrsp2; norm_num at hrsp2]
  have hκ_cases : θσ ^ 2 * (Real.sqrt 2 : ℂ) / (1 - rsp) = 1 ∨
      θσ ^ 2 * (Real.sqrt 2 : ℂ) / (1 - rsp) = -1 := by
    have : (θσ ^ 2 * (Real.sqrt 2 : ℂ) / (1 - rsp) - 1) * (θσ ^ 2 * (Real.sqrt 2 : ℂ) / (1 - rsp) + 1) = 0 := by
      linear_combination hsq_eq
    rcases mul_eq_zero.mp this with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have h1mrsp_ne : 1 - rsp ≠ 0 := fun hz => by
    have : rsp = 1 := (sub_eq_zero.mp hz).symm
    rw [this] at hrsp2; norm_num at hrsp2
  have hbuild : ∀ (κ : ℝ), (κ = 1 ∨ κ = -1) → θσ ^ 2 * (Real.sqrt 2 : ℂ) / (1 - rsp) = (κ : ℂ) →
      IsIsingHexagonDatum κ dσ θσ ((dσ : ℂ) * θσ / (1 - rsp)) (-rsp * ((dσ : ℂ) * θσ / (1 - rsp))) rsp := by
    intro κ hκ hval
    have hθ2 : θσ ^ 2 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 - rsp) := by
      have h1 := (div_eq_iff h1mrsp_ne).mp hval
      field_simp [hsne] at h1 ⊢
      linear_combination h1
    have hκ2 : (κ : ℂ) ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
    set r0 : ℂ := (dσ : ℂ) * θσ / (1 - rsp)
    set r1 : ℂ := -rsp * r0
    have hr0_sq : r0 ^ 2 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 + rsp) := by
      dsimp only [r0]; rw [div_pow, mul_pow, hdC, hθ2, h1mrsp_sq]
      have hrne : rsp ≠ 0 := fun hz => by rw [hz] at hrsp2; norm_num at hrsp2
      field_simp [hsne, hrne]
      ring_nf; rw [hrsp2]; ring
    have hr1_sq : r1 ^ 2 = -r0 ^ 2 := by dsimp only [r1]; linear_combination r0 ^ 2 * hrsp2
    have hr01 : r0 * r1 = (κ : ℂ) / (Real.sqrt 2 : ℂ) * (1 - rsp) := by
      dsimp only [r1]; rw [show r0 * (-rsp * r0) = -rsp * r0 ^ 2 by ring, hr0_sq]
      ring_nf; rw [hrsp2]; ring
    have hks2 : ((κ : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 = 1 / 2 := by rw [div_pow, hκ2, hs2]
    refine ⟨hκ, hd2, hrsp2, ?_, ?_⟩
    · intro a b; fin_cases a <;> fin_cases b <;>
        (simp only [isingF, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.smul_apply, smul_eq_mul, mul_one, mul_neg];
         try change r0 * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * r0 = _)
      · change r0 * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * r0 =
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) +
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * rsp * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1)
        linear_combination (κ : ℂ) / (Real.sqrt 2 : ℂ) * hr0_sq
      · change r0 * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * r1 =
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) +
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * rsp * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * (-1))
        linear_combination (κ : ℂ) / (Real.sqrt 2 : ℂ) * hr01
      · change r1 * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * r0 =
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) +
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * (-1)) * rsp * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1)
        linear_combination (κ : ℂ) / (Real.sqrt 2 : ℂ) * hr01
      · change r1 * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * (-1)) * r1 =
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * 1) +
          ((κ : ℂ) / (Real.sqrt 2 : ℂ) * (-1)) * rsp * ((κ : ℂ) / (Real.sqrt 2 : ℂ) * (-1))
        linear_combination -(κ : ℂ) / (Real.sqrt 2 : ℂ) * (hr1_sq.trans (by rw [hr0_sq]))
    · dsimp only [r1, r0]; field_simp [hdne, h1mrsp_ne]; ring
  rcases hκ_cases with h1 | h2
  · exact ⟨1, _, _, rsp, hbuild 1 (Or.inl rfl) (by simpa using h1)⟩
  · exact ⟨-1, _, _, rsp, hbuild (-1) (Or.inr rfl) (by simpa using h2)⟩

private lemma hex_unique (dσ : ℝ) (θσ : ℂ) (κ₁ κ₂ : ℝ) (r0₁ r1₁ rsp₁ r0₂ r1₂ rsp₂ : ℂ)
    (h₁ : IsIsingHexagonDatum κ₁ dσ θσ r0₁ r1₁ rsp₁)
    (h₂ : IsIsingHexagonDatum κ₂ dσ θσ r0₂ r1₂ rsp₂) :
    κ₁ = κ₂ ∧ r0₁ = r0₂ ∧ r1₁ = r1₂ ∧ rsp₁ = rsp₂ := by
  have e₁ := hex_equations h₁
  have e₂ := hex_equations h₂
  have hrsp_eq : rsp₁ = rsp₂ := by
    have h41 : θσ ^ 4 = -rsp₁ := by
      rw [show θσ ^ 4 = (θσ ^ 2) ^ 2 by ring, e₁.2.2.1, mul_pow,
        show ((κ₁ : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 = 1 / 2 by
          rw [div_pow, show (κ₁ : ℂ) ^ 2 = 1 by rcases h₁.1 with rfl | rfl <;> norm_num, sq2_sq],
        show (1 - rsp₁) ^ 2 = -2 * rsp₁ by linear_combination h₁.2.2.1]
      ring
    have h42 : θσ ^ 4 = -rsp₂ := by
      rw [show θσ ^ 4 = (θσ ^ 2) ^ 2 by ring, e₂.2.2.1, mul_pow,
        show ((κ₂ : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 = 1 / 2 by
          rw [div_pow, show (κ₂ : ℂ) ^ 2 = 1 by rcases h₂.1 with rfl | rfl <;> norm_num, sq2_sq],
        show (1 - rsp₂) ^ 2 = -2 * rsp₂ by linear_combination h₂.2.2.1]
      ring
    exact neg_inj.mp (h41.symm.trans h42)
  subst hrsp_eq
  have h1mne : 1 - rsp₁ ≠ 0 := fun hz => by
    have h1 : rsp₁ = 1 := (sub_eq_zero.mp hz).symm
    have h2 := h₁.2.2.1; rw [h1] at h2; norm_num at h2
  have hκC : (κ₁ : ℂ) = (κ₂ : ℂ) := by
    have h := e₁.2.2.1.symm.trans e₂.2.2.1
    exact mul_right_cancel₀ (div_ne_zero h1mne sq2_ne) (by linear_combination h)
  have hκ : κ₁ = κ₂ := by exact_mod_cast hκC
  have hr0 : r0₁ = r0₂ := by
    have h1 : (r0₁ + r1₁) / (dσ : ℂ) = (r0₂ + r1₂) / (dσ : ℂ) := h₁.2.2.2.2.symm.trans h₂.2.2.2.2
    have hdne : (dσ : ℂ) ≠ 0 := fun hz => by
      have hdC : (dσ : ℂ) ^ 2 = 2 := by exact_mod_cast h₁.2.1
      rw [hz] at hdC; norm_num at hdC
    have h2 : r0₁ + r1₁ = r0₂ + r1₂ := mul_right_cancel₀ (inv_ne_zero hdne) (by simpa [div_eq_mul_inv] using h1)
    rw [e₁.2.1, e₂.2.1] at h2
    exact mul_left_cancel₀ h1mne (by linear_combination h2)
  have hr1 : r1₁ = r1₂ := by rw [e₁.2.1, e₂.2.1, hr0]
  exact ⟨hκ, hr0, hr1, rfl⟩

private lemma ising_modular {dσ : ℝ} {θσ : ℂ}
    (hd : dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2) (hθ : θσ ^ 8 = -1) :
    IsIsingModularDatum dσ θσ ∧ isingGauss dσ θσ = θσ := by
  have hd2 : dσ ^ 2 = 2 := by rcases hd with rfl | rfl <;> simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hdC : (dσ : ℂ) ^ 2 = 2 := by exact_mod_cast hd2
  have hdne : (dσ : ℂ) ≠ 0 := fun hz => by rw [hz] at hdC; norm_num at hdC
  have hθ_norm : θσ * star θσ = 1 := by
    have hnorm8 : ‖θσ‖ ^ 8 = 1 := by
      have := congrArg (‖·‖) hθ; simpa [norm_pow] using this
    have hnorm : ‖θσ‖ = 1 := by
      have hnn : 0 ≤ ‖θσ‖ := norm_nonneg _
      have h4 : ‖θσ‖ ^ 4 = 1 := by
        have hfac : (‖θσ‖ ^ 4 - 1) * (‖θσ‖ ^ 4 + 1) = 0 := by linear_combination hnorm8
        rcases mul_eq_zero.mp hfac with h | h
        · linarith
        · linarith [pow_nonneg hnn 4]
      have h2 : ‖θσ‖ ^ 2 = 1 := by
        have hfac : (‖θσ‖ ^ 2 - 1) * (‖θσ‖ ^ 2 + 1) = 0 := by linear_combination h4
        rcases mul_eq_zero.mp hfac with h | h
        · linarith
        · linarith [sq_nonneg ‖θσ‖]
      nlinarith [sq_nonneg ‖θσ‖]
    have := Complex.mul_conj θσ
    rw [Complex.normSq_eq_norm_sq, hnorm] at this
    simpa [RCLike.star_def] using this
  have hS_sym : (isingS dσ).transpose = isingS dσ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hS00 : isingS dσ 0 0 = 1 / 2 := by simp [isingS]
  have hS01 : isingS dσ 0 1 = (dσ : ℂ) / 2 := by simp [isingS]; ring
  have hS02 : isingS dσ 0 2 = 1 / 2 := by simp [isingS]
  have hS10 : isingS dσ 1 0 = (dσ : ℂ) / 2 := by simp [isingS]; ring
  have hS11 : isingS dσ 1 1 = 0 := by simp [isingS]
  have hS12 : isingS dσ 1 2 = -(dσ : ℂ) / 2 := by simp [isingS]; ring
  have hS20 : isingS dσ 2 0 = 1 / 2 := by simp [isingS]
  have hS21 : isingS dσ 2 1 = -(dσ : ℂ) / 2 := by simp [isingS]; ring
  have hS22 : isingS dσ 2 2 = 1 / 2 := by simp [isingS]
  have hS_sq : isingS dσ * isingS dσ = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hS00, hS01, hS02, hS10, hS11, hS12, hS20, hS21, hS22, Matrix.one_apply, ite_true, ite_false,
        Fin.reduceEq] <;>
      (ring_nf; try simp only [hdC]; try ring)
  have hS_real : (isingS dσ).conjTranspose = (isingS dσ).transpose := by
    ext i j; show star (isingS dσ j i) = isingS dσ j i
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hS00, hS01, hS02, hS10, hS11, hS12, hS20, hS21, hS22,
        star_div₀, star_one, star_ofNat, star_neg, star_zero, Complex.star_def, Complex.conj_ofReal]
  have hS_unit : isingS dσ * (isingS dσ).conjTranspose = 1 := by
    rw [hS_real, hS_sym, hS_sq]
  have hT_unit : isingT θσ * (isingT θσ).conjTranspose = 1 := by
    have hθ_norm' : θσ * (starRingEnd ℂ) θσ = 1 := by simpa [Complex.star_def] using hθ_norm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [isingT, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hθ_norm']
  have hverl : ∀ i j k : Fin 3,
      (∑ a : Fin 3, isingS dσ i a * isingS dσ j a * star (isingS dσ k a) / isingS dσ 0 a) =
        (isingN i j k : ℂ) := by
    intro i j k; rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, isingN,
        hS00, hS01, hS02, hS10, hS11, hS12, hS20, hS21, hS22,
        star_div₀, star_one, star_ofNat, star_neg, star_zero, Complex.star_def, Complex.conj_ofReal,
        Nat.cast_zero, Nat.cast_one];
       field_simp [hdne]; ring_nf;
       try simp only [hdC];
       try ring)
  have hG : isingGauss dσ θσ = θσ := by
    unfold isingGauss; rw [hdC]; ring
  have hST3 : (isingS dσ * isingT θσ) ^ 3 = isingGauss dσ θσ • (isingS dσ * isingS dσ) := by
    rw [hG, hS_sq, pow_succ, pow_two]
    have hST : ∀ i j : Fin 3, (isingS dσ * isingT θσ) i j =
        match i, j with
        | 0, 0 => 1 / 2 | 0, 1 => (dσ : ℂ) / 2 * θσ | 0, 2 => -1 / 2
        | 1, 0 => (dσ : ℂ) / 2 | 1, 1 => 0 | 1, 2 => (dσ : ℂ) / 2
        | 2, 0 => 1 / 2 | 2, 1 => -(dσ : ℂ) / 2 * θσ | 2, 2 => -1 / 2 := by
      intro i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, isingT, Matrix.diagonal_apply,
          hS00, hS01, hS02, hS10, hS11, hS12, hS20, hS21, hS22, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
          ite_true, ite_false, Fin.reduceEq]; ring)
    have hθ2 : θσ ^ 4 = Complex.I ∨ θσ ^ 4 = -Complex.I := by
      have hf : (θσ ^ 4 - Complex.I) * (θσ ^ 4 + Complex.I) = 0 := by
        linear_combination hθ - Complex.I_sq
      rcases mul_eq_zero.mp hf with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    have hST2 : ∀ i j : Fin 3, ((isingS dσ * isingT θσ) * (isingS dσ * isingT θσ)) i j =
        match i, j with
        | 0, 0 => (dσ : ℂ) ^ 2 / 4 * θσ | 0, 1 => (dσ : ℂ) / 2 * θσ | 0, 2 => (dσ : ℂ) ^ 2 / 4 * θσ
        | 1, 0 => (dσ : ℂ) / 2 | 1, 1 => 0 | 1, 2 => -(dσ : ℂ) / 2
        | 2, 0 => -(dσ : ℂ) ^ 2 / 4 * θσ | 2, 1 => (dσ : ℂ) / 2 * θσ | 2, 2 => -(dσ : ℂ) ^ 2 / 4 * θσ := by
      intro i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hST]; ring)
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hST2, hST,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, ite_false, Fin.reduceEq];
       ring_nf; try simp only [hdC]; try ring)
  exact ⟨⟨hS_sym, hS_sq, hS_unit, hT_unit, hverl, hST3⟩, hG⟩

private lemma twist_pow8 (m : Fin 8) : (isingTwist m) ^ 8 = -1 := by
  unfold isingTwist
  rw [← Complex.exp_nat_mul]
  have heq : (8 : ℕ) * (↑Real.pi * Complex.I * ((2 * m.val + 1 : ℕ) : ℂ) / 8) =
      (2 * m.val + 1 : ℕ) * (↑Real.pi * Complex.I) := by push_cast; ring
  rw [heq, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_add, pow_mul]; norm_num

private lemma twist_inj : Function.Injective isingTwist := by
  intro a b h
  have hdiv : Complex.exp (↑Real.pi * Complex.I * (((2 * a.val + 1 : ℤ) - (2 * b.val + 1 : ℤ)) : ℂ) / 8) = 1 := by
    unfold isingTwist at h
    have : Complex.exp (↑Real.pi * Complex.I * ((2 * a.val + 1 : ℕ) : ℂ) / 8) /
        Complex.exp (↑Real.pi * Complex.I * ((2 * b.val + 1 : ℕ) : ℂ) / 8) = 1 := by
      rw [h, div_self (Complex.exp_ne_zero _)]
    rw [← Complex.exp_sub] at this
    convert this using 2; push_cast; ring
  rw [Complex.exp_eq_one_iff] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hpi : (↑Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hq : (((a.val : ℤ) - (b.val : ℤ)) : ℂ) = ((8 * k : ℤ) : ℂ) := by
    apply mul_left_cancel₀ hpi
    have h1 : (↑Real.pi * Complex.I) * ((((2 * a.val + 1 : ℤ) - (2 * b.val + 1 : ℤ)) : ℂ) / 8) =
        (↑Real.pi * Complex.I) * ((2 * k : ℤ) : ℂ) := by push_cast at hk ⊢; linear_combination hk
    have h2 : (((2 * a.val + 1 : ℤ) - (2 * b.val + 1 : ℤ)) : ℂ) / 8 = ((2 * k : ℤ) : ℂ) := mul_left_cancel₀ hpi h1
    push_cast at h2 ⊢; linear_combination 4 * (↑Real.pi * Complex.I) * h2
  have hZ : (a.val : ℤ) - (b.val : ℤ) = 8 * k := by exact_mod_cast hq
  exact Fin.ext (by omega)

private lemma mem_twists_iff (θ : ℂ) : θ ^ 8 = -1 ↔ ∃ m : Fin 8, θ = isingTwist m := by
  constructor
  · intro h
    let S : Finset ℂ := Finset.univ.image isingTwist
    have hcard : S.card = 8 := by rw [Finset.card_image_of_injective _ twist_inj, Finset.card_fin]
    have hroots : ∀ z ∈ S, Polynomial.IsRoot (Polynomial.X ^ 8 + 1 : Polynomial ℂ) z := by
      intro z hz; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      simp [Polynomial.IsRoot, twist_pow8 m]
    have hsub : S ⊆ (Polynomial.X ^ 8 + 1 : Polynomial ℂ).roots.toFinset := by
      intro z hz; rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
        intro hp; have := congrArg (Polynomial.eval 0) hp; simp at this)]
      exact hroots z hz
    have hcard_le : (Polynomial.X ^ 8 + 1 : Polynomial ℂ).roots.toFinset.card ≤ 8 := by
      calc (Polynomial.X ^ 8 + 1 : Polynomial ℂ).roots.toFinset.card
          ≤ (Polynomial.X ^ 8 + 1 : Polynomial ℂ).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ 8 + 1 : Polynomial ℂ).natDegree := Polynomial.card_roots' _
        _ ≤ 8 := by compute_degree!
    have heq : S = (Polynomial.X ^ 8 + 1 : Polynomial ℂ).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : θ ∈ (Polynomial.X ^ 8 + 1 : Polynomial ℂ).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
        intro hp; have := congrArg (Polynomial.eval 0) hp; simp at this)]
      simp [Polynomial.IsRoot, h]
    rw [← heq] at hmem
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, rfl⟩; exact twist_pow8 m

private lemma main_proof :
    (∀ (dσ : ℝ) (θσ : ℂ),
      ((∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ dσ θσ r0 r1 rsp) ↔
        (dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2) ∧ θσ ^ 8 = -1)) ∧
    (∀ (dσ : ℝ) (θσ : ℂ) (κ₁ κ₂ : ℝ) (r0₁ r1₁ rsp₁ r0₂ r1₂ rsp₂ : ℂ),
      IsIsingHexagonDatum κ₁ dσ θσ r0₁ r1₁ rsp₁ →
      IsIsingHexagonDatum κ₂ dσ θσ r0₂ r1₂ rsp₂ →
      κ₁ = κ₂ ∧ r0₁ = r0₂ ∧ r1₁ = r1₂ ∧ rsp₁ = rsp₂) ∧
    (∀ (dσ : ℝ) (θσ : ℂ), (dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2) → θσ ^ 8 = -1 →
      IsIsingModularDatum dσ θσ ∧ isingGauss dσ θσ = θσ) ∧
    (∃ s : Finset (ℝ × ℂ), s.card = 16 ∧
      ∀ p : ℝ × ℂ, p ∈ s ↔ ∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ p.1 p.2 r0 r1 rsp) ∧
    (∃ u : Finset (ℝ × ℂ), u.card = 8 ∧
      ∀ p : ℝ × ℂ, p ∈ u ↔ (0 < p.1 ∧ ∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ p.1 p.2 r0 r1 rsp)) ∧
    (isingGauss (Real.sqrt 2) (isingTwist 0) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ) / 8)) ∧
    (∀ (n : ℕ) (_hn1 : 1 ≤ n) (hn7 : n ≤ 7),
      sugawara 1 ((2 * n + 1) * n : ℚ) (2 * n - 1 : ℚ) = ((2 * n + 1 : ℕ) : ℚ) / 2 ∧
      Complex.exp (2 * ↑Real.pi * Complex.I * (sugawara 1 ((2 * n + 1) * n : ℚ) (2 * n - 1 : ℚ) : ℂ) / 8) =
        isingTwist ⟨n, Nat.lt_succ_of_le hn7⟩) ∧
    (sugawara 1 105 13 = 15 / 2 ∧ sugawara 2 248 30 = 31 / 2 ∧ sugawara 1 248 30 = 8 ∧
      Complex.exp (-2 * ↑Real.pi * Complex.I * (sugawara 1 105 13 : ℂ) / 8) = isingTwist 0 ∧
      Complex.exp (-2 * ↑Real.pi * Complex.I * (sugawara 2 248 30 : ℂ) / 8) = isingTwist 0 ∧
      2 * sugawara 1 248 30 - sugawara 2 248 30 = 1 / 2) := by
  classical
  have hiff : ∀ (dσ : ℝ) (θσ : ℂ),
      ((∃ (κ : ℝ) (r0 r1 rsp : ℂ), IsIsingHexagonDatum κ dσ θσ r0 r1 rsp) ↔
        (dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2) ∧ θσ ^ 8 = -1) := by
    intro dσ θσ; constructor
    · rintro ⟨κ, r0, r1, rsp, h⟩
      have hd : dσ = Real.sqrt 2 ∨ dσ = -Real.sqrt 2 := by
        have := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h.2.1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] : dσ ^ 2 = Real.sqrt 2 ^ 2)
        exact this
      exact ⟨hd, (hex_equations h).2.2.2.2⟩
    · rintro ⟨hd, hθ⟩; exact exists_hex_of_pow8 hd hθ
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hds_ne : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
  let dims : Finset ℝ := {Real.sqrt 2, -Real.sqrt 2}
  let tws : Finset ℂ := Finset.univ.image isingTwist
  refine ⟨hiff, hex_unique, fun dσ θσ hd hθ => ising_modular hd hθ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨dims ×ˢ tws, ?_, ?_⟩
    · rw [Finset.card_product, Finset.card_pair hds_ne, Finset.card_image_of_injective _ twist_inj, Finset.card_fin]
    · intro p; rw [hiff, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, mem_twists_iff]
      simp [tws, eq_comm]
  · refine ⟨({Real.sqrt 2} : Finset ℝ) ×ˢ tws, ?_, ?_⟩
    · rw [Finset.card_product, Finset.card_singleton, Finset.card_image_of_injective _ twist_inj, Finset.card_fin, one_mul]
    · intro p; rw [hiff, Finset.mem_product, Finset.mem_singleton, mem_twists_iff]
      constructor
      · rintro ⟨hp1, hp2⟩
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hp2
        exact ⟨hp1 ▸ hsq_pos, Or.inl hp1, m, hm.symm⟩
      · rintro ⟨hpos, hd, m, hm⟩
        have hp1 : p.1 = Real.sqrt 2 := hd.resolve_right (by linarith)
        exact ⟨hp1, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm.symm⟩⟩
  · rw [(ising_modular (Or.inl rfl) (twist_pow8 0)).2]
    unfold isingTwist; congr 1; simp only [Fin.val_zero]; push_cast; ring
  · intro n hn1 hn7
    have hc : sugawara 1 ((2 * n + 1) * n : ℚ) (2 * n - 1 : ℚ) = ((2 * n + 1 : ℕ) : ℚ) / 2 := by
      unfold sugawara
      have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
      have hden : (1 : ℚ) + (2 * (n : ℚ) - 1) ≠ 0 := by linarith
      push_cast; field_simp [hden]; ring
    refine ⟨hc, ?_⟩
    rw [hc]; unfold isingTwist; congr 1; push_cast; ring
  · have h1 : sugawara 1 105 13 = 15 / 2 := by unfold sugawara; norm_num
    have h2 : sugawara 2 248 30 = 31 / 2 := by unfold sugawara; norm_num
    have h3 : sugawara 1 248 30 = 8 := by unfold sugawara; norm_num
    refine ⟨h1, h2, h3, ?_, ?_, by rw [h2, h3]; norm_num⟩
    · rw [h1]; unfold isingTwist
      have heq : -2 * ↑Real.pi * Complex.I * ((15 / 2 : ℚ) : ℂ) / 8 =
          ↑Real.pi * Complex.I * ((2 * (0 : Fin 8).val + 1 : ℕ) : ℂ) / 8 + (-1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
        simp only [Fin.val_zero]; push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [h2]; unfold isingTwist
      have heq : -2 * ↑Real.pi * Complex.I * ((31 / 2 : ℚ) : ℂ) / 8 =
          ↑Real.pi * Complex.I * ((2 * (0 : Fin 8).val + 1 : ℕ) : ℂ) / 8 + (-2 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
        simp only [Fin.val_zero]; push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end OMAMo210528Proof

theorem OMA.solution : type_of% @OMA.S_mo_210528.main :=
  OMAMo210528Proof.main_proof