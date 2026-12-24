import OMAStatements.S_mo_378937
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open OMA.S_mo_378937 MeasureTheory

private lemma rpow_two_le_add {Q₀ Q₁ : ℝ} (h0 : 0 < Q₀) (h02 : Q₀ ≤ 2) (h21 : 2 ≤ Q₁)
    (a : ENNReal) : a ^ (2 : ℝ) ≤ a ^ Q₀ + a ^ Q₁ := by
  rcases le_total a 1 with ha | ha
  · by_cases ha0 : a = 0
    · simp [ha0, h0]
    · exact (ENNReal.rpow_le_rpow_of_exponent_ge ha h02).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le ha h21).trans le_add_self

private lemma lintegral_enorm_rpow_lt_top {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {q : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂μ < ⊤ := by
  have hne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hnetop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hlt := hf.2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 hnetop, htoReal] at hlt
  have hinv : 0 < 1 / q := one_div_pos.2 hq
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h, ENNReal.top_rpow_of_pos hinv] at hlt
  exact lt_irrefl _ hlt

theorem OMA.solution : type_of% @OMA.S_mo_378937.main := by
  intro α _ μ Q₀ Q₁ h10 h02 h21 f hf0 hf1
  have h0pos : 0 < Q₀ := by linarith
  have h1pos : 0 < Q₁ := by linarith
  refine ⟨hf0.1, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hI0 : ∫⁻ x, ‖f x‖ₑ ^ Q₀ ∂μ < ⊤ := lintegral_enorm_rpow_lt_top h0pos hf0
  have hI1 : ∫⁻ x, ‖f x‖ₑ ^ Q₁ ∂μ < ⊤ := lintegral_enorm_rpow_lt_top h1pos hf1
  have hI2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    calc
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ x, (‖f x‖ₑ ^ Q₀ + ‖f x‖ₑ ^ Q₁) ∂μ :=
          lintegral_mono fun x => rpow_two_le_add h0pos h02.le h21.le ‖f x‖ₑ
      _ = (∫⁻ x, ‖f x‖ₑ ^ Q₀ ∂μ) + (∫⁻ x, ‖f x‖ₑ ^ Q₁ ∂μ) :=
          lintegral_add_left' (hf0.1.enorm.pow_const Q₀) _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI0, hI1⟩
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hI2.ne
