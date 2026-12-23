import OMAStatements.S_mo_490693
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic

private lemma diag_conj_entry {n : ℕ} (d : Fin n → ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (Matrix.diagonal d * X * Matrix.diagonal (fun k => (d k)⁻¹)) i j =
      d i * X i j * (d j)⁻¹ := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem OMA.solution : type_of% @OMA.S_mo_490693.main := by
  intro n X hlow hXne
  constructor
  · intro hinv
    have hex : ∃ i₀ j₀ : Fin n, X i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hXne
      ext i j
      exact h i j
    obtain ⟨i₀, j₀, hne₀⟩ := hex
    have hlt₀ : j₀ < i₀ := by
      by_contra hle
      exact hne₀ (hlow i₀ j₀ (not_lt.mp hle))
    refine ⟨i₀, j₀, hlt₀, hne₀, fun i j hij => ?_⟩
    by_contra hne
    have hlt : j < i := by
      by_contra hle
      exact hne (hlow i j (not_lt.mp hle))
    have hweight : ∀ d : Fin n → ℂ, (∀ k, d k ≠ 0) → d i₀ * (d j₀)⁻¹ = d i * (d j)⁻¹ := by
      intro d hd
      obtain ⟨lam, hlam⟩ := hinv d hd
      have h1 : d i₀ * X i₀ j₀ * (d j₀)⁻¹ = lam * X i₀ j₀ := by
        have := congrFun (congrFun hlam i₀) j₀
        simpa [diag_conj_entry] using this
      have h2 : d i * X i j * (d j)⁻¹ = lam * X i j := by
        have := congrFun (congrFun hlam i) j
        simpa [diag_conj_entry] using this
      have hl1 : lam = d i₀ * (d j₀)⁻¹ := by
        have : (d i₀ * (d j₀)⁻¹) * X i₀ j₀ = lam * X i₀ j₀ := by rw [← h1]; ring
        exact (mul_right_cancel₀ hne₀ this).symm
      have hl2 : lam = d i * (d j)⁻¹ := by
        have : (d i * (d j)⁻¹) * X i j = lam * X i j := by rw [← h2]; ring
        exact (mul_right_cancel₀ hne this).symm
      exact hl1.symm.trans hl2
    rcases hij with hi | hj
    · let d : Fin n → ℂ := fun k => if k = i₀ then 2 else 1
      have hd : ∀ k, d k ≠ 0 := by
        intro k; simp only [d]; split_ifs <;> norm_num
      have hw := hweight d hd
      have hne_i₀j₀ : j₀ ≠ i₀ := ne_of_lt hlt₀
      have hne_ii₀ : i ≠ i₀ := hi
      simp only [d, if_true, if_neg hne_i₀j₀, if_neg hne_ii₀, inv_one, mul_one, one_mul] at hw
      by_cases hji₀ : j = i₀
      · simp only [hji₀, if_true] at hw
        have h2 := congrArg (· * (2 : ℂ)) hw
        simp only [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)] at h2
        norm_num at h2
      · simp only [if_neg hji₀, inv_one] at hw
        norm_num at hw
    · let d : Fin n → ℂ := fun k => if k = j₀ then 2 else 1
      have hd : ∀ k, d k ≠ 0 := by
        intro k; simp only [d]; split_ifs <;> norm_num
      have hw := hweight d hd
      have hne_i₀j₀ : i₀ ≠ j₀ := ne_of_gt hlt₀
      have hne_jj₀ : j ≠ j₀ := hj
      simp only [d, if_true, if_neg hne_i₀j₀, if_neg hne_jj₀, inv_one, mul_one, one_mul] at hw
      by_cases hij₀ : i = j₀
      · simp only [hij₀, if_true] at hw
        have h2 := congrArg (· * (2 : ℂ)) hw
        simp only [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)] at h2
        norm_num at h2
      · simp only [if_neg hij₀] at hw
        have h2 := congrArg (· * (2 : ℂ)) hw
        simp only [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)] at h2
        norm_num at h2
  · rintro ⟨i₀, j₀, _, _, hzero⟩ d hd
    refine ⟨d i₀ * (d j₀)⁻¹, ?_⟩
    ext i j
    rw [diag_conj_entry, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = i₀ ∧ j = j₀
    · rcases h with ⟨rfl, rfl⟩
      ring
    · have hij : i ≠ i₀ ∨ j ≠ j₀ := by
        by_contra h'
        exact h ⟨not_not.mp (fun ha => h' (Or.inl ha)), not_not.mp (fun hb => h' (Or.inr hb))⟩
      rw [hzero i j hij]
      simp
