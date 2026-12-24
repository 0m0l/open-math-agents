import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1
import Mathlib

lemma key359 (f L g M c : ℝ) (hL : 0 < L) (hg : 0 ≤ g) (hc : 0 < c) (hMc : 1 ≤ c * M)
    (h : |f * L - g| * M ≤ g) : |f - g / L| ≤ c * |g / L| := by
  rw [show f - g / L = (f * L - g) / L by field_simp, abs_div, abs_of_pos hL, abs_div,
    abs_of_nonneg hg, abs_of_pos hL, div_le_iff₀ hL, show c * (g / L) * L = c * g by field_simp]
  nlinarith [mul_le_mul_of_nonneg_left hMc (abs_nonneg (f * L - g)),
    mul_le_mul_of_nonneg_left h hc.le]

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro h A hA
  obtain ⟨h0, hmono, hleast⟩ := hA
  have hcond : ∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) →
        ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i := by
    intro j
    obtain ⟨hmem, hlb⟩ := hleast j
    refine ⟨fun a b hab hbj => hmem.2 a b (fun x hx => ?_), fun m hm1 hm2 => ?_⟩
    · rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Iic]
      omega
    · by_contra! hne
      refine absurd (hlb ⟨hm1, fun a b hsub => ?_⟩) (not_le.mpr hm2)
      by_cases hab : a ≤ b
      · exact hne a b hab (Finset.mem_Iic.mp (hsub (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)))
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        omega
  have hb := h A h0 hmono hcond
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K0, hK⟩ := hb (⌈1 / c⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max K0 16, fun k hk => ?_⟩
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
  have hlog : 1 < Real.log k := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hMc : 1 ≤ c * (((⌈1 / c⌉₊ + 1 : ℕ)) : ℝ) := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hc] at h1
    push_cast
    nlinarith
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact key359 _ _ _ _ c (Real.log_pos hlog) (by positivity) hc hMc (hK k (le_of_max_le_left hk))
