import OMAStatements.S_mo_415866
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open OMA.S_mo_415866

namespace OMA.P_mo_415866

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section Parameters

private def R (B : ℕ) : ℕ := B ^ 2

private def M (B : ℕ) : ℕ := B ^ 2 - 2

private lemma R_ge_16 {B : ℕ} (hB : 4 ≤ B) : 16 ≤ R B := by
  dsimp [R]
  nlinarith

private lemma M_ge_14 {B : ℕ} (hB : 4 ≤ B) : 14 ≤ M B := by
  have := R_ge_16 hB
  dsimp [M, R] at *
  omega

private lemma M_pos {B : ℕ} (hB : 4 ≤ B) : 0 < M B := by
  have := M_ge_14 hB
  omega

private lemma M_lt_R {B : ℕ} (hB : 4 ≤ B) : M B < R B := by
  have := R_ge_16 hB
  dsimp [M, R] at *
  omega

private noncomputable def cVal (B : ℕ) : ℝ := 1 / (16 * (B : ℝ) ^ 4)

private lemma cVal_pos {B : ℕ} (hB : 4 ≤ B) : 0 < cVal B := by
  dsimp [cVal]
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  positivity

private noncomputable def alpha (B : ℕ) : ℝ :=
  Real.log (M B) / Real.log (R B)

private lemma alpha_pos {B : ℕ} (hB : 4 ≤ B) : 0 < alpha B := by
  have hM2 : (2 : ℝ) ≤ M B := by exact_mod_cast (by have := M_ge_14 hB; omega : 2 ≤ M B)
  have hR2 : (2 : ℝ) ≤ R B := by exact_mod_cast (by have := R_ge_16 hB; omega : 2 ≤ R B)
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))

private lemma alpha_lt_one {B : ℕ} (hB : 4 ≤ B) : alpha B < 1 := by
  have hMpos : (0 : ℝ) < M B := by exact_mod_cast M_pos hB
  have hR2 : (2 : ℝ) ≤ R B := by exact_mod_cast (by have := R_ge_16 hB; omega : 2 ≤ R B)
  have hlt : (M B : ℝ) < R B := by exact_mod_cast M_lt_R hB
  have hden : 0 < Real.log (R B) := Real.log_pos (by linarith)
  exact (div_lt_one hden).mpr (Real.log_lt_log hMpos hlt)

private lemma tendsto_alpha : Tendsto alpha atTop (𝓝 1) := by
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlow : ∀ B : ℕ, 4 ≤ B → 1 - (2 / (M B : ℝ)) / Real.log 16 ≤ alpha B := by
    intro B hB
    have hMpos : (0 : ℝ) < M B := by exact_mod_cast M_pos hB
    have hR16 : (16 : ℝ) ≤ R B := by exact_mod_cast R_ge_16 hB
    have hRpos : (0 : ℝ) < R B := by linarith
    have hlogR_ge : Real.log 16 ≤ Real.log (R B) := Real.log_le_log (by norm_num) hR16
    have hlogR_pos : 0 < Real.log (R B) := lt_of_lt_of_le hlog16 hlogR_ge
    have hdiv_pos : 0 < (R B : ℝ) / (M B : ℝ) := div_pos hRpos hMpos
    have hlog_div : Real.log (R B) - Real.log (M B) = Real.log ((R B : ℝ) / (M B : ℝ)) := by
      rw [Real.log_div hRpos.ne' hMpos.ne']
    have hlog_ub : Real.log ((R B : ℝ) / (M B : ℝ)) ≤ 2 / (M B : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have h2 : (R B : ℝ) / (M B : ℝ) - 1 = 2 / (M B : ℝ) := by
        have hRM : (R B : ℝ) = (M B : ℝ) + 2 := by
          have := R_ge_16 hB
          dsimp [M, R] at *
          have hle : 2 ≤ B ^ 2 := by omega
          zify [hle]
          ring
        rw [hRM]
        field_simp [hMpos.ne']
        ring
      linarith
    have hdiff_le : (Real.log (R B) - Real.log (M B)) / Real.log (R B) ≤
        (2 / (M B : ℝ)) / Real.log 16 := by
      rw [hlog_div]
      calc Real.log ((R B : ℝ) / (M B : ℝ)) / Real.log (R B)
          ≤ (2 / (M B : ℝ)) / Real.log (R B) := div_le_div_of_nonneg_right hlog_ub hlogR_pos.le
        _ ≤ (2 / (M B : ℝ)) / Real.log 16 := by
            gcongr
    have heq : 1 - alpha B = (Real.log (R B) - Real.log (M B)) / Real.log (R B) := by
      dsimp [alpha]
      field_simp [hlogR_pos.ne']
    linarith
  have htend_M : Tendsto (fun B : ℕ => (M B : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    refine eventually_atTop.2 ⟨4, fun B hB => ?_⟩
    have : B ≤ M B := by
      have hsq : 4 * B ≤ B ^ 2 := by nlinarith
      dsimp [M]
      omega
    exact Nat.cast_le.mpr this
  have htend_err : Tendsto (fun B : ℕ => (2 / (M B : ℝ)) / Real.log 16) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B : ℕ => 2 / (M B : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htend_M
    simpa using h1.div_const (Real.log 16)
  have hlim : Tendsto (fun B : ℕ => 1 - (2 / (M B : ℝ)) / Real.log 16) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend_err
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · exact eventually_atTop.2 ⟨4, hlow⟩
  · exact eventually_atTop.2 ⟨4, fun B hB => (alpha_lt_one hB).le⟩

end Parameters

section CantorConstruction

private def IsGoodChild (B k a : ℕ) (j : Fin (R B)) : Prop :=
  if k = 0 then True
  else
    ∀ (p : ℤ) (q : ℕ), 0 < q →
      (1 / 2 : ℝ) * (B : ℝ) ^ (k - 1) ≤ (q : ℝ) →
      (q : ℝ) < (1 / 2 : ℝ) * (B : ℝ) ^ k →
      ∀ x : ℝ,
        ((a * R B + j.1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) ≤ x →
        x ≤ ((a * R B + j.1 + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) →
        cVal B / (q : ℝ) ^ 2 < |x - (p : ℝ) / (q : ℝ)|

private lemma cVal_div_sq_le {B k q : ℕ} (hB : 4 ≤ B) (hk : 1 ≤ k) (hq0 : 0 < q)
    (hq : (1 / 2 : ℝ) * (B : ℝ) ^ (k - 1) ≤ (q : ℝ)) :
    cVal B / (q : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  dsimp [cVal]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hB4 : (0 : ℝ) < (B : ℝ) ^ 4 := by positivity
    calc 1 / (16 * (B : ℝ) ^ 4) / (q : ℝ) ^ 2
        ≤ 1 / (16 * (B : ℝ) ^ 4) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hq2
      _ ≤ (1 / 4 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (1 + 1)) := by
          rw [inv_pow]
          have : (1 / (16 * (B : ℝ) ^ 4) / 1) = (1 / 16 : ℝ) * ((B : ℝ) ^ 4)⁻¹ := by ring
          have : (1 / 4 : ℝ) * ((B : ℝ) ^ (2 * (1 + 1)))⁻¹ = (1 / 4 : ℝ) * ((B : ℝ) ^ 4)⁻¹ := by
            ring
          linarith [inv_pos.mpr hB4]
  · have hq_sq : (1 / 4 : ℝ) * (B : ℝ) ^ (2 * (k - 1)) ≤ (q : ℝ) ^ 2 := by
      have := (sq_le_sq₀ (by positivity) (by positivity)).mpr hq
      nlinarith [show ((1 / 2 : ℝ) * (B : ℝ) ^ (k - 1)) ^ 2 = (1 / 4 : ℝ) * (B : ℝ) ^ (2 * (k - 1)) by
        rw [mul_pow, ← pow_mul, mul_comm (k - 1) 2]; ring]
    have hden_pos : 0 < (1 / 4 : ℝ) * (B : ℝ) ^ (2 * (k - 1)) := by positivity
    calc 1 / (16 * (B : ℝ) ^ 4) / (q : ℝ) ^ 2
        ≤ 1 / (16 * (B : ℝ) ^ 4) / ((1 / 4 : ℝ) * (B : ℝ) ^ (2 * (k - 1))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hq_sq
      _ = (1 / 4 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by
          rw [inv_pow]
          have hexp : 2 * (k + 1) = 4 + 2 * (k - 1) := by omega
          rw [hexp, pow_add]
          field_simp [hBpos.ne']
          ring

private lemma badChildren_close {B k a : ℕ} (hB : 4 ≤ B) (hk : 1 ≤ k)
    {j₁ j₂ : Fin (R B)} (h₁ : ¬ IsGoodChild B k a j₁) (h₂ : ¬ IsGoodChild B k a j₂) :
    j₁.1 ≤ j₂.1 + 1 ∧ j₂.1 ≤ j₁.1 + 1 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hk0 : k ≠ 0 := by omega
  simp only [IsGoodChild, hk0, ↓reduceIte, not_forall, not_lt] at h₁ h₂
  rcases h₁ with ⟨p₁, q₁, hq₁0, hq₁lo, hq₁hi, x₁, hx₁lo, hx₁hi, hx₁bad⟩
  rcases h₂ with ⟨p₂, q₂, hq₂0, hq₂lo, hq₂hi, x₂, hx₂lo, hx₂hi, hx₂bad⟩
  have hbad₁ : |x₁ - (p₁ : ℝ) / (q₁ : ℝ)| ≤ (1 / 4 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) :=
    hx₁bad.trans (cVal_div_sq_le hB hk hq₁0 hq₁lo)
  have hbad₂ : |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| ≤ (1 / 4 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) :=
    hx₂bad.trans (cVal_div_sq_le hB hk hq₂0 hq₂lo)
  have hparent₁ : (a : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) ≤ x₁ ∧
      x₁ ≤ ((a + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) := by
    have hpow_eq : (R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) = (B : ℝ)⁻¹ ^ (2 * k) := by
      dsimp [R]
      rw [Nat.cast_pow, inv_pow, inv_pow, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      field_simp [hBpos.ne']
    have h1 : (a : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) ≤ ((a * R B + j₁.1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by
      have : (a * R B : ℝ) ≤ (a * R B + j₁.1 : ℕ) := by exact_mod_cast Nat.le_add_right _ _
      calc (a : ℝ) * (B : ℝ)⁻¹ ^ (2 * k)
          = (a : ℝ) * ((R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1))) := by rw [hpow_eq]
        _ = (a * R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by ring
        _ ≤ ((a * R B + j₁.1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) :=
            mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : ((a * R B + j₁.1 + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) ≤
        ((a + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) := by
      have hj : a * R B + j₁.1 + 1 ≤ (a + 1) * R B := by
        have := j₁.2
        nlinarith
      have hjR : ((a * R B + j₁.1 + 1 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (R B : ℝ) := by
        exact_mod_cast hj
      calc ((a * R B + j₁.1 + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1))
          ≤ (((a + 1 : ℕ) : ℝ) * (R B : ℝ)) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) :=
            mul_le_mul_of_nonneg_right hjR (by positivity)
        _ = ((a + 1 : ℕ) : ℝ) * ((R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1))) := by ring
        _ = ((a + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) := by rw [hpow_eq]
    exact ⟨h1.trans hx₁lo, hx₁hi.trans h2⟩
  have hparent₂ : (a : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) ≤ x₂ ∧
      x₂ ≤ ((a + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) := by
    have hpow_eq : (R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) = (B : ℝ)⁻¹ ^ (2 * k) := by
      dsimp [R]
      rw [Nat.cast_pow, inv_pow, inv_pow, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      field_simp [hBpos.ne']
    have h1 : (a : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) ≤ ((a * R B + j₂.1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by
      have : (a * R B : ℝ) ≤ (a * R B + j₂.1 : ℕ) := by exact_mod_cast Nat.le_add_right _ _
      calc (a : ℝ) * (B : ℝ)⁻¹ ^ (2 * k)
          = (a : ℝ) * ((R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1))) := by rw [hpow_eq]
        _ = (a * R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by ring
        _ ≤ ((a * R B + j₂.1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) :=
            mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : ((a * R B + j₂.1 + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) ≤
        ((a + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) := by
      have hj : a * R B + j₂.1 + 1 ≤ (a + 1) * R B := by
        have := j₂.2
        nlinarith
      have hjR : ((a * R B + j₂.1 + 1 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (R B : ℝ) := by
        exact_mod_cast hj
      calc ((a * R B + j₂.1 + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1))
          ≤ (((a + 1 : ℕ) : ℝ) * (R B : ℝ)) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) :=
            mul_le_mul_of_nonneg_right hjR (by positivity)
        _ = ((a + 1 : ℕ) : ℝ) * ((R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1))) := by ring
        _ = ((a + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * k) := by rw [hpow_eq]
    exact ⟨h1.trans hx₂lo, hx₂hi.trans h2⟩
  have hx12 : |x₁ - x₂| ≤ (B : ℝ)⁻¹ ^ (2 * k) := by
    rw [abs_sub_le_iff]
    push_cast at hparent₁ hparent₂
    constructor <;> linarith
  have hrat_eq : (p₁ : ℝ) / (q₁ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ) := by
    by_contra hne
    have hq1_pos : (0 : ℝ) < q₁ := by exact_mod_cast hq₁0
    have hq2_pos : (0 : ℝ) < q₂ := by exact_mod_cast hq₂0
    have hnum_ne : p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ) ≠ 0 := by
      intro h0
      apply hne
      have h0R : (p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ) = 0 := by exact_mod_cast h0
      field_simp [hq1_pos.ne', hq2_pos.ne']
      linarith
    have hnum_ge : (1 : ℝ) ≤ |(p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)| := by
      have h1 : 1 ≤ Int.natAbs (p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ)) := Int.natAbs_pos.mpr hnum_ne
      have h2 : (1 : ℝ) ≤ (Int.natAbs (p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ)) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_natAbs] using h2
    have hdiff_ge : (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| := by
      have heq : (p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ) =
          ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        field_simp [hq1_pos.ne', hq2_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
      exact div_le_div_of_nonneg_right hnum_ge (mul_pos hq1_pos hq2_pos).le
    have hprod_lt : (q₁ : ℝ) * (q₂ : ℝ) < (1 / 4 : ℝ) * (B : ℝ) ^ (2 * k) := by
      have h1 := mul_lt_mul hq₁hi (le_of_lt hq₂hi) hq2_pos (by positivity)
      calc (q₁ : ℝ) * (q₂ : ℝ)
          < ((1 / 2 : ℝ) * (B : ℝ) ^ k) * ((1 / 2 : ℝ) * (B : ℝ) ^ k) := h1
        _ = (1 / 4 : ℝ) * (B : ℝ) ^ (2 * k) := by
            rw [show 2 * k = k + k by omega, pow_add]; ring
    have hgt4 : 4 * (B : ℝ)⁻¹ ^ (2 * k) < |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| := by
      have h1 : 4 * (B : ℝ)⁻¹ ^ (2 * k) = 1 / ((1 / 4 : ℝ) * (B : ℝ) ^ (2 * k)) := by
        rw [inv_pow]; field_simp
      rw [h1]
      exact lt_of_lt_of_le (one_div_lt_one_div_of_lt (mul_pos hq1_pos hq2_pos) hprod_lt) hdiff_ge
    have hpow_pos : 0 < (B : ℝ)⁻¹ ^ (2 * k) := by positivity
    have hle2 : |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| ≤ 2 * (B : ℝ)⁻¹ ^ (2 * k) := by
      have htri : |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| ≤
          |x₁ - (p₁ : ℝ) / (q₁ : ℝ)| + |x₁ - x₂| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| := by
        have : (p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ) =
            -((x₁ - (p₁ : ℝ) / (q₁ : ℝ))) + (x₁ - x₂) + (x₂ - (p₂ : ℝ) / (q₂ : ℝ)) := by ring
        rw [this]
        calc |-(x₁ - (p₁ : ℝ) / (q₁ : ℝ)) + (x₁ - x₂) + (x₂ - (p₂ : ℝ) / (q₂ : ℝ))|
            ≤ |-(x₁ - (p₁ : ℝ) / (q₁ : ℝ)) + (x₁ - x₂)| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| := abs_add_le _ _
          _ ≤ |-(x₁ - (p₁ : ℝ) / (q₁ : ℝ))| + |x₁ - x₂| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| := by
              gcongr; exact abs_add_le _ _
          _ = |x₁ - (p₁ : ℝ) / (q₁ : ℝ)| + |x₁ - x₂| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| := by
              rw [abs_neg]
      have hsub_le : (B : ℝ)⁻¹ ^ (2 * (k + 1)) ≤ (B : ℝ)⁻¹ ^ (2 * k) := by
        rw [inv_pow, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ B)) (by omega))
      linarith
    linarith
  have hx12_small : |x₁ - x₂| ≤ (1 / 2 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by
    have : x₁ - x₂ = (x₁ - (p₁ : ℝ) / (q₁ : ℝ)) - (x₂ - (p₂ : ℝ) / (q₂ : ℝ)) := by
      rw [hrat_eq]; ring
    rw [this]
    calc |(x₁ - (p₁ : ℝ) / (q₁ : ℝ)) - (x₂ - (p₂ : ℝ) / (q₂ : ℝ))|
        ≤ |x₁ - (p₁ : ℝ) / (q₁ : ℝ)| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| := abs_sub _ _
      _ ≤ (1 / 4 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) + (1 / 4 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) :=
          add_le_add hbad₁ hbad₂
      _ = (1 / 2 : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by ring
  have hL_pos : 0 < (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by positivity
  have hgap : ∀ u v : Fin (R B), u.1 + 2 ≤ v.1 →
      ∀ xu xv : ℝ,
        xu ≤ ((a * R B + u.1 + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) →
        ((a * R B + v.1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) ≤ xv →
        (B : ℝ)⁻¹ ^ (2 * (k + 1)) ≤ |xu - xv| := by
    intro u v huv xu xv hxu hxv
    have hle : ((a * R B + u.1 + 1 : ℕ) + 1 : ℕ) ≤ a * R B + v.1 := by omega
    have hleR : ((a * R B + u.1 + 1 : ℕ) : ℝ) + 1 ≤ ((a * R B + v.1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hdiff : (B : ℝ)⁻¹ ^ (2 * (k + 1)) ≤ xv - xu := by
      calc (B : ℝ)⁻¹ ^ (2 * (k + 1))
          = (((a * R B + u.1 + 1 : ℕ) : ℝ) + 1 - ((a * R B + u.1 + 1 : ℕ) : ℝ)) *
              (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by ring
        _ ≤ (((a * R B + v.1 : ℕ) : ℝ) - ((a * R B + u.1 + 1 : ℕ) : ℝ)) *
              (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by
            gcongr
        _ = ((a * R B + v.1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) -
              ((a * R B + u.1 + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * (k + 1)) := by ring
        _ ≤ xv - xu := by linarith
    exact hdiff.trans (le_trans (le_abs_self _) (by rw [abs_sub_comm]))
  constructor
  · by_contra hgt
    have hge : j₂.1 + 2 ≤ j₁.1 := by omega
    have h1 := hgap j₂ j₁ hge x₂ x₁ hx₂hi hx₁lo
    rw [abs_sub_comm] at h1
    linarith
  · by_contra hgt
    have hge : j₁.1 + 2 ≤ j₂.1 := by omega
    have h1 := hgap j₁ j₂ hge x₁ x₂ hx₁hi hx₂lo
    linarith

private noncomputable def goodFinset (B k a : ℕ) : Finset (Fin (R B)) := by
  classical
  exact Finset.univ.filter (fun j => IsGoodChild B k a j)

private lemma M_le_card_goodFinset {B : ℕ} (hB : 4 ≤ B) (k a : ℕ) :
    M B ≤ (goodFinset B k a).card := by
  classical
  by_cases hk : k = 0
  · subst hk
    have hfilt : goodFinset B 0 a = Finset.univ := by
      ext j
      simp [goodFinset, IsGoodChild]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    exact (M_lt_R hB).le
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let bad : Finset (Fin (R B)) := Finset.univ.filter (fun j => ¬ IsGoodChild B k a j)
    have hbad_card : bad.card ≤ 2 := by
      by_cases hne : bad.Nonempty
      · let j0 := bad.min' hne
        have hj0 : j0 ∈ bad := Finset.min'_mem bad hne
        have hbad_j0 : ¬ IsGoodChild B k a j0 := (Finset.mem_filter.mp hj0).2
        have himg : bad.image Fin.val ⊆ Finset.Icc j0.1 (j0.1 + 1) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          have hj_ge : j0 ≤ j := Finset.min'_le bad j hj
          have hbad_j : ¬ IsGoodChild B k a j := (Finset.mem_filter.mp hj).2
          have hclose := badChildren_close hB hk1 hbad_j0 hbad_j
          rw [Finset.mem_Icc]
          exact ⟨hj_ge, hclose.2⟩
        have hcard_img := Finset.card_le_card himg
        rw [Finset.card_image_of_injective bad Fin.val_injective, Nat.card_Icc] at hcard_img
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hsum : (goodFinset B k a).card + bad.card = R B := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (R B))))
        (p := fun j => IsGoodChild B k a j)
      simpa [goodFinset, bad, Finset.card_univ, Fintype.card_fin] using h
    dsimp [M, R] at *
    omega

private noncomputable def childDigit (B : ℕ) (hB : 4 ≤ B) (k a : ℕ) :
    Fin (M B) ↪o Fin (R B) :=
  (goodFinset B k a).orderEmbOfCardLe (M_le_card_goodFinset hB k a)

private lemma childDigit_good {B : ℕ} (hB : 4 ≤ B) (k a : ℕ) (i : Fin (M B)) :
    IsGoodChild B k a (childDigit B hB k a i) := by
  classical
  have hmem := Finset.orderEmbOfCardLe_mem (goodFinset B k a) (M_le_card_goodFinset hB k a) i
  exact (Finset.mem_filter.mp hmem).2

private noncomputable def prefixNat (B : ℕ) (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixNat B hB ω n * R B + (childDigit B hB n (prefixNat B hB ω n) (ω n)).1

private lemma prefixNat_lt {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) (n : ℕ) :
    prefixNat B hB ω n < B ^ (2 * n) := by
  induction n with
  | zero => simp [prefixNat]
  | succ n ih =>
    dsimp [prefixNat]
    have hd : (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 < R B :=
      (childDigit B hB n (prefixNat B hB ω n) (ω n)).2
    have hpow : B ^ (2 * (n + 1)) = B ^ (2 * n) * R B := by
      dsimp [R]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    rw [hpow]
    nlinarith

private lemma prefixNat_eq_of_prefix_eq {B : ℕ} (hB : 4 ≤ B) {ω ω' : ℕ → Fin (M B)} {n : ℕ}
    (h : ∀ i < n, ω' i = ω i) : prefixNat B hB ω' n = prefixNat B hB ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [prefixNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma prefixNat_injective {B : ℕ} (hB : 4 ≤ B) {ω ω' : ℕ → Fin (M B)} {n : ℕ}
    (h : prefixNat B hB ω' n = prefixNat B hB ω n) : ∀ i < n, ω' i = ω i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    dsimp [prefixNat] at h
    have hd' : (childDigit B hB n (prefixNat B hB ω' n) (ω' n)).1 < R B :=
      (childDigit B hB n (prefixNat B hB ω' n) (ω' n)).2
    have hd : (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 < R B :=
      (childDigit B hB n (prefixNat B hB ω n) (ω n)).2
    have ha_eq : prefixNat B hB ω' n = prefixNat B hB ω n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith
      · nlinarith
    have hd_eq : (childDigit B hB n (prefixNat B hB ω n) (ω' n)).1 =
        (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 := by
      rw [ha_eq] at h
      omega
    have hωn : ω' n = ω n :=
      (childDigit B hB n (prefixNat B hB ω n)).injective (Fin.ext hd_eq)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact ih ha_eq i hi'
    · exact hωn

private noncomputable def leftEnd (B : ℕ) (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) (n : ℕ) : ℝ :=
  (prefixNat B hB ω n : ℝ) * (B : ℝ)⁻¹ ^ (2 * n)

private noncomputable def rightEnd (B : ℕ) (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) (n : ℕ) : ℝ :=
  ((prefixNat B hB ω n + 1 : ℕ) : ℝ) * (B : ℝ)⁻¹ ^ (2 * n)

private lemma leftEnd_mono {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) :
    Monotone (leftEnd B hB ω) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  refine monotone_nat_of_le_succ fun n => ?_
  dsimp [leftEnd, prefixNat]
  have hpow : (B : ℝ)⁻¹ ^ (2 * n) = (R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (n + 1)) := by
    dsimp [R]
    rw [Nat.cast_pow, inv_pow, inv_pow, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    field_simp [hBpos.ne']
  rw [hpow]
  have hnat : prefixNat B hB ω n * R B ≤
      prefixNat B hB ω n * R B + (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 :=
    Nat.le_add_right _ _
  have hreal : ((prefixNat B hB ω n : ℝ) * (R B : ℝ)) ≤
      ((prefixNat B hB ω n * R B + (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc (prefixNat B hB ω n : ℝ) * ((R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (n + 1)))
      = ((prefixNat B hB ω n : ℝ) * (R B : ℝ)) * (B : ℝ)⁻¹ ^ (2 * (n + 1)) := by ring
    _ ≤ ((prefixNat B hB ω n * R B + (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 : ℕ) : ℝ) *
          (B : ℝ)⁻¹ ^ (2 * (n + 1)) := mul_le_mul_of_nonneg_right hreal (by positivity)

private lemma rightEnd_anti {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) :
    Antitone (rightEnd B hB ω) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  refine antitone_nat_of_succ_le fun n => ?_
  dsimp [rightEnd, prefixNat]
  have hpow : (B : ℝ)⁻¹ ^ (2 * n) = (R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (n + 1)) := by
    dsimp [R]
    rw [Nat.cast_pow, inv_pow, inv_pow, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    field_simp [hBpos.ne']
  rw [hpow]
  have hd := (childDigit B hB n (prefixNat B hB ω n) (ω n)).2
  have hnat : prefixNat B hB ω n * R B + (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 + 1 ≤
      (prefixNat B hB ω n + 1) * R B := by nlinarith
  have hreal : ((prefixNat B hB ω n * R B + (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 + 1 : ℕ) : ℝ) ≤
      ((prefixNat B hB ω n + 1 : ℕ) : ℝ) * (R B : ℝ) := by
    exact_mod_cast hnat
  calc ((prefixNat B hB ω n * R B + (childDigit B hB n (prefixNat B hB ω n) (ω n)).1 + 1 : ℕ) : ℝ) *
          (B : ℝ)⁻¹ ^ (2 * (n + 1))
      ≤ (((prefixNat B hB ω n + 1 : ℕ) : ℝ) * (R B : ℝ)) * (B : ℝ)⁻¹ ^ (2 * (n + 1)) :=
        mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = ((prefixNat B hB ω n + 1 : ℕ) : ℝ) * ((R B : ℝ) * (B : ℝ)⁻¹ ^ (2 * (n + 1))) := by ring

private lemma leftEnd_le_rightEnd {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) (m n : ℕ) :
    leftEnd B hB ω m ≤ rightEnd B hB ω n := by
  let k := max m n
  have h1 : leftEnd B hB ω m ≤ leftEnd B hB ω k := leftEnd_mono hB ω (le_max_left m n)
  have h2 : leftEnd B hB ω k ≤ rightEnd B hB ω k := by
    dsimp [leftEnd, rightEnd]
    gcongr
    exact_mod_cast Nat.le_succ (prefixNat B hB ω k)
  have h3 : rightEnd B hB ω k ≤ rightEnd B hB ω n := rightEnd_anti hB ω (le_max_right m n)
  exact h1.trans (h2.trans h3)

private noncomputable def eval (B : ℕ) (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) : ℝ :=
  ⨆ n : ℕ, leftEnd B hB ω n

private lemma bddAbove_leftEnd {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) :
    BddAbove (Set.range (leftEnd B hB ω)) := by
  refine ⟨rightEnd B hB ω 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact leftEnd_le_rightEnd hB ω n 0

private lemma leftEnd_le_eval {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) (n : ℕ) :
    leftEnd B hB ω n ≤ eval B hB ω :=
  le_ciSup (bddAbove_leftEnd hB ω) n

private lemma eval_le_rightEnd {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) (n : ℕ) :
    eval B hB ω ≤ rightEnd B hB ω n :=
  ciSup_le fun m => leftEnd_le_rightEnd hB ω m n

private lemma dist_eval_le_of_prefix_eq {B : ℕ} (hB : 4 ≤ B) {ω ω' : ℕ → Fin (M B)} {n : ℕ}
    (h : ∀ i < n, ω' i = ω i) :
    dist (eval B hB ω') (eval B hB ω) ≤ (B : ℝ)⁻¹ ^ (2 * n) := by
  have hpref : prefixNat B hB ω' n = prefixNat B hB ω n := prefixNat_eq_of_prefix_eq hB h
  have hlo := leftEnd_le_eval hB ω n
  have hhi := eval_le_rightEnd hB ω n
  have hlo' : leftEnd B hB ω n ≤ eval B hB ω' := by
    simpa [leftEnd, hpref] using leftEnd_le_eval hB ω' n
  have hhi' : eval B hB ω' ≤ rightEnd B hB ω n := by
    simpa [rightEnd, hpref] using eval_le_rightEnd hB ω' n
  have hgap : rightEnd B hB ω n - leftEnd B hB ω n = (B : ℝ)⁻¹ ^ (2 * n) := by
    dsimp [leftEnd, rightEnd]
    push_cast
    ring
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private lemma continuous_eval {B : ℕ} (hB : 4 ≤ B) : Continuous (eval B hB) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hpow_tend : Tendsto (fun n : ℕ => (B : ℝ)⁻¹ ^ (2 * n)) atTop (𝓝 0) := by
    have h2 : (B : ℝ)⁻¹ ^ 2 < 1 := by
      rw [inv_pow]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < B)) (by omega))
    simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
  rcases (hpow_tend.eventually (gt_mem_nhds hε)).exists with ⟨n, hn⟩
  let U : Set (ℕ → Fin (M B)) := ⋂ i ∈ Finset.range n, (fun f : ℕ → Fin (M B) => f i) ⁻¹' {ω i}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun i _ => ?_
    exact (isOpen_discrete _).preimage (continuous_apply i)
  have hωU : ω ∈ U := by
    simp [U]
  refine Filter.mem_of_superset (hU_open.mem_nhds hωU) fun ω' hω' => ?_
  have hpref : ∀ i < n, ω' i = ω i := by
    intro i hi
    have := Set.mem_iInter₂.mp hω' i (Finset.mem_range.mpr hi)
    simpa using this
  exact (dist_eval_le_of_prefix_eq hB hpref).trans_lt hn

private lemma eval_mem_badlyApprox {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B)) :
    eval B hB ω ∈ {x : ℝ | ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |x - (p : ℝ) / (q : ℝ)|} := by
  refine ⟨cVal B, cVal_pos hB, fun p q hq0 => ?_⟩
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (B : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hB1).const_mul_atTop (by norm_num)
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (q : ℝ) < (1 / 2 : ℝ) * (B : ℝ) ^ k := by
    rcases (htend.eventually_gt_atTop (q : ℝ)).exists with ⟨k, hk⟩
    refine ⟨max k 1, le_max_right _ _, ?_⟩
    have hpow : (B : ℝ) ^ k ≤ (B : ℝ) ^ (max k 1) :=
      pow_le_pow_right₀ hB1.le (le_max_left _ _)
    linarith
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hk_hi : (q : ℝ) < (1 / 2 : ℝ) * (B : ℝ) ^ k := hk_spec.2
  have hk_lo : (1 / 2 : ℝ) * (B : ℝ) ^ (k - 1) ≤ (q : ℝ) := by
    rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
    · rw [← hk_eq1, Nat.sub_self, pow_zero, mul_one]
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      linarith
    · have hprev := Nat.find_min hex (by omega : k - 1 < k)
      push_neg at hprev
      exact hprev (by omega)
  have hgood := childDigit_good hB k (prefixNat B hB ω k) (ω k)
  have hk0 : k ≠ 0 := by omega
  simp only [IsGoodChild, hk0, ↓reduceIte] at hgood
  have hlo := leftEnd_le_eval hB ω (k + 1)
  have hhi := eval_le_rightEnd hB ω (k + 1)
  dsimp [leftEnd, rightEnd, prefixNat] at hlo hhi
  exact hgood p q hq0 hk_lo hk_hi (eval B hB ω) hlo hhi

private lemma prefixNat_sub_abs_le_one_of_dist_lt {B : ℕ} (hB : 4 ≤ B)
    {ω ω' : ℕ → Fin (M B)} {n : ℕ}
    (hd : dist (eval B hB ω') (eval B hB ω) < (B : ℝ)⁻¹ ^ (2 * n)) :
    |(prefixNat B hB ω' n : ℤ) - (prefixNat B hB ω n : ℤ)| < 2 := by
  have hpow_pos : (0 : ℝ) < (B : ℝ)⁻¹ ^ (2 * n) := by positivity
  have hlo := leftEnd_le_eval hB ω n
  have hhi := eval_le_rightEnd hB ω n
  have hlo' := leftEnd_le_eval hB ω' n
  have hhi' := eval_le_rightEnd hB ω' n
  dsimp [leftEnd, rightEnd] at hlo hhi hlo' hhi'
  rw [Real.dist_eq, abs_lt] at hd
  push_cast at hhi hhi'
  have hlt1 : (prefixNat B hB ω' n : ℝ) * (B : ℝ)⁻¹ ^ (2 * n) <
      ((prefixNat B hB ω n : ℝ) + 2) * (B : ℝ)⁻¹ ^ (2 * n) := by linarith
  have hlt2 : (prefixNat B hB ω n : ℝ) * (B : ℝ)⁻¹ ^ (2 * n) <
      ((prefixNat B hB ω' n : ℝ) + 2) * (B : ℝ)⁻¹ ^ (2 * n) := by linarith
  have h1 : (prefixNat B hB ω' n : ℝ) < (prefixNat B hB ω n : ℝ) + 2 :=
    lt_of_mul_lt_mul_right hlt1 hpow_pos.le
  have h2 : (prefixNat B hB ω n : ℝ) < (prefixNat B hB ω' n : ℝ) + 2 :=
    lt_of_mul_lt_mul_right hlt2 hpow_pos.le
  have h1Z : (prefixNat B hB ω' n : ℤ) < (prefixNat B hB ω n : ℤ) + 2 := by exact_mod_cast h1
  have h2Z : (prefixNat B hB ω n : ℤ) < (prefixNat B hB ω' n : ℤ) + 2 := by exact_mod_cast h2
  exact abs_lt.mpr ⟨by omega, by omega⟩

end CantorConstruction

section MeasureAndRegularity

private noncomputable def coordMeas (B : ℕ) : Measure (Fin (M B)) :=
  ((M B : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_coordMeas {B : ℕ} (hB : 4 ≤ B) :
    IsProbabilityMeasure (coordMeas B) := by
  refine ⟨?_⟩
  dsimp [coordMeas]
  rw [Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
  have hne0 : (M B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos hB).ne'
  have hnetop : (M B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.inv_mul_cancel hne0 hnetop

private noncomputable def nu (B : ℕ) (hB : 4 ≤ B) : Measure (ℕ → Fin (M B)) :=
  let _ : IsProbabilityMeasure (coordMeas B) := isProbabilityMeasure_coordMeas hB
  Measure.infinitePi (fun _ => coordMeas B)

private lemma isProbabilityMeasure_nu {B : ℕ} (hB : 4 ≤ B) :
    IsProbabilityMeasure (nu B hB) := by
  let _ : IsProbabilityMeasure (coordMeas B) := isProbabilityMeasure_coordMeas hB
  dsimp [nu]
  infer_instance

private noncomputable def mu (B : ℕ) (hB : 4 ≤ B) : Measure ℝ :=
  (nu B hB).map (eval B hB)

private lemma isProbabilityMeasure_mu {B : ℕ} (hB : 4 ≤ B) :
    IsProbabilityMeasure (mu B hB) := by
  let _ : IsProbabilityMeasure (nu B hB) := isProbabilityMeasure_nu hB
  exact Measure.isProbabilityMeasure_map (continuous_eval hB).measurable.aemeasurable

private def cyl (B n : ℕ) (p : Fin n → Fin (M B)) : Set (ℕ → Fin (M B)) :=
  (Finset.range n : Set ℕ).pi fun i =>
    if hi : i < n then {p ⟨i, hi⟩} else Set.univ

private lemma nu_cyl {B : ℕ} (hB : 4 ≤ B) (n : ℕ) (p : Fin n → Fin (M B)) :
    nu B hB (cyl B n p) = (M B : ℝ≥0∞)⁻¹ ^ n := by
  let _ : IsProbabilityMeasure (coordMeas B) := isProbabilityMeasure_coordMeas hB
  dsimp [nu, cyl]
  rw [Measure.infinitePi_pi _ (fun i _ => by
    split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ)]
  have hterm : ∀ i ∈ Finset.range n,
      coordMeas B (if hi : i < n then {p ⟨i, hi⟩} else Set.univ) = (M B : ℝ≥0∞)⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dif_pos hi]
    dsimp [coordMeas]
    rw [Measure.count_singleton, mul_one]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

private lemma rpow_alpha_inv_pow {B : ℕ} (hB : 4 ≤ B) (n : ℕ) :
    ((B : ℝ)⁻¹ ^ (2 * n)) ^ alpha B = (M B : ℝ)⁻¹ ^ n := by
  have hMpos : (0 : ℝ) < M B := by exact_mod_cast M_pos hB
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hR2 : (2 : ℝ) ≤ R B := by exact_mod_cast (by have := R_ge_16 hB; omega : 2 ≤ R B)
  have hlogR : Real.log (R B) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hpow_pos : 0 < (B : ℝ)⁻¹ ^ (2 * n) := by positivity
  rw [Real.rpow_def_of_pos hpow_pos, Real.log_pow, Real.log_inv]
  have hlogR_eq : Real.log (R B) = 2 * Real.log B := by
    dsimp [R]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hexp : (((2 * n : ℕ) : ℝ) * -Real.log B) * alpha B =
      (n : ℝ) * (-Real.log (M B)) := by
    dsimp [alpha]
    rw [hlogR_eq]
    push_cast
    have hlogB : Real.log B ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < B))).ne'
    field_simp [hlogB]
  rw [hexp, show (n : ℝ) * (-Real.log (M B)) = Real.log (M B : ℝ)⁻¹ * (n : ℝ) by
      rw [Real.log_inv]; ring, ← Real.rpow_def_of_pos (inv_pos.mpr hMpos), Real.rpow_natCast]

private lemma rpow_alpha_sq {B : ℕ} (hB : 4 ≤ B) :
    ((B : ℝ) ^ 2) ^ alpha B = (M B : ℝ) := by
  have h := rpow_alpha_inv_pow hB 1
  rw [pow_one, mul_one, inv_pow, Real.inv_rpow (by positivity), inv_inj] at h
  exact h

private lemma mu_ball_upper {B : ℕ} (hB : 4 ≤ B) (ω : ℕ → Fin (M B))
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    mu B hB (Metric.ball (eval B hB ω) r) ≤ ENNReal.ofReal (3 * (M B : ℝ) * r ^ alpha B) := by
  have : IsProbabilityMeasure (mu B hB) := isProbabilityMeasure_mu hB
  by_cases hr_big : (B : ℝ)⁻¹ ^ 2 < r
  · have h1 : (1 : ℝ) ≤ (M B : ℝ) * r ^ alpha B := by
      have hal : ((B : ℝ)⁻¹ ^ 2) ^ alpha B ≤ r ^ alpha B :=
        Real.rpow_le_rpow (by positivity) hr_big.le (alpha_pos hB).le
      have hal1 : ((B : ℝ)⁻¹ ^ 2) ^ alpha B = (M B : ℝ)⁻¹ := by
        simpa using rpow_alpha_inv_pow hB 1
      rw [hal1] at hal
      have hMpos : (0 : ℝ) < M B := by exact_mod_cast M_pos hB
      calc (1 : ℝ) = (M B : ℝ) * (M B : ℝ)⁻¹ := (mul_inv_cancel₀ hMpos.ne').symm
        _ ≤ (M B : ℝ) * r ^ alpha B := mul_le_mul_of_nonneg_left hal hMpos.le
    calc mu B hB (Metric.ball (eval B hB ω) r) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (3 * (M B : ℝ) * r ^ alpha B) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  · push_neg at hr_big
    have hpow_tend : Tendsto (fun n : ℕ => (B : ℝ)⁻¹ ^ (2 * n)) atTop (𝓝 0) := by
      have h2 : (B : ℝ)⁻¹ ^ 2 < 1 := by
        rw [inv_pow]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < B)) (by omega))
      simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
    have hex : ∃ n : ℕ, (B : ℝ)⁻¹ ^ (2 * n) < r :=
      (hpow_tend.eventually (gt_mem_nhds hr.1)).exists
    classical
    let m := Nat.find hex
    have hm_lt : (B : ℝ)⁻¹ ^ (2 * m) < r := Nat.find_spec hex
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt2
      have hm_le1 : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with hm0 | hm1
      · rw [hm0, mul_zero, pow_zero] at hm_lt; linarith [hr.2]
      · rw [hm1, mul_one] at hm_lt; linarith
    let n := m - 1
    have hr_le : r ≤ (B : ℝ)⁻¹ ^ (2 * n) := by
      have := Nat.find_min hex (by omega : n < m)
      linarith
    have hsucc_lt : (B : ℝ)⁻¹ ^ (2 * (n + 1)) < r := by
      rw [show n + 1 = m by omega]; exact hm_lt
    let P := prefixNat B hB ω n
    let idxSet : Finset ℕ := Finset.Icc (P - 1) (P + 1)
    have hcard_idx : idxSet.card ≤ 3 := by
      calc idxSet.card = (P + 1) + 1 - (P - 1) := Nat.card_Icc (P - 1) (P + 1)
        _ ≤ 3 := by omega
    let f : (Fin n → Fin (M B)) → ℕ := fun p =>
      prefixNat B hB (fun i => if hi : i < n then p ⟨i, hi⟩ else ⟨0, M_pos hB⟩) n
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ heq
      have hagree := prefixNat_injective hB heq
      ext i
      have hi := hagree i.1 i.2
      rw [dif_pos i.2, dif_pos i.2] at hi
      exact congrArg Fin.val hi
    let S : Finset (Fin n → Fin (M B)) := Finset.univ.filter (fun p => f p ∈ idxSet)
    have hcard_S : S.card ≤ 3 := by
      have himg : (S.image f).card ≤ idxSet.card :=
        Finset.card_le_card (fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          exact (Finset.mem_filter.mp hp).2)
      rw [Finset.card_image_of_injective S hf_inj] at himg
      exact himg.trans hcard_idx
    have hcover : eval B hB ⁻¹' Metric.ball (eval B hB ω) r ⊆ ⋃ p ∈ S, cyl B n p := by
      intro ω' hω'
      rw [Set.mem_preimage, Metric.mem_ball] at hω'
      have hdist_lt : dist (eval B hB ω') (eval B hB ω) < (B : ℝ)⁻¹ ^ (2 * n) :=
        lt_of_lt_of_le hω' hr_le
      have habs := abs_lt.mp (prefixNat_sub_abs_le_one_of_dist_lt hB hdist_lt)
      let p' : Fin n → Fin (M B) := fun i => ω' i.1
      have hp'_eq : f p' = prefixNat B hB ω' n := by
        apply prefixNat_eq_of_prefix_eq hB
        intro i hi
        simp [p', hi]
      have hp'_mem : p' ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hp'_eq, Finset.mem_Icc]
        dsimp [P]
        omega
      refine Set.mem_biUnion hp'_mem fun i hi => ?_
      rw [Finset.mem_coe, Finset.mem_range] at hi
      dsimp only
      rw [dif_pos hi, Set.mem_singleton_iff]
    have hmeas_ball : MeasurableSet (Metric.ball (eval B hB ω) r) :=
      Metric.isOpen_ball.measurableSet
    calc mu B hB (Metric.ball (eval B hB ω) r)
        = nu B hB (eval B hB ⁻¹' Metric.ball (eval B hB ω) r) := by
          dsimp [mu]; rw [Measure.map_apply (continuous_eval hB).measurable hmeas_ball]
      _ ≤ nu B hB (⋃ p ∈ S, cyl B n p) := measure_mono hcover
      _ ≤ ∑ p ∈ S, nu B hB (cyl B n p) := measure_biUnion_finset_le S (cyl B n)
      _ = (S.card : ℝ≥0∞) * (M B : ℝ≥0∞)⁻¹ ^ n := by
          simp_rw [nu_cyl hB n, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (M B : ℝ≥0∞)⁻¹ ^ n := by
          gcongr
          exact_mod_cast hcard_S
      _ = ENNReal.ofReal (3 * (M B : ℝ)⁻¹ ^ n) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast M_pos hB), ENNReal.ofReal_natCast]
          simp
      _ ≤ ENNReal.ofReal (3 * (M B : ℝ) * r ^ alpha B) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep : (B : ℝ)⁻¹ ^ (2 * n) < (B : ℝ) ^ 2 * r := by
            calc (B : ℝ)⁻¹ ^ (2 * n)
                = (B : ℝ) ^ 2 * (B : ℝ)⁻¹ ^ (2 * (n + 1)) := by
                  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
                  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, inv_pow, inv_pow]
                  field_simp [hBpos.ne']
              _ < (B : ℝ) ^ 2 * r := mul_lt_mul_of_pos_left hsucc_lt (by positivity)
          have hal := Real.rpow_le_rpow (by positivity) hstep.le (alpha_pos hB).le
          rw [rpow_alpha_inv_pow hB n, Real.mul_rpow (by positivity) hr.1.le,
            rpow_alpha_sq hB] at hal
          linarith

private lemma mu_range_eq_one {B : ℕ} (hB : 4 ≤ B) :
    mu B hB (Set.range (eval B hB)) = 1 := by
  let _ : IsProbabilityMeasure (nu B hB) := isProbabilityMeasure_nu hB
  have hcomp : IsCompact (Set.range (eval B hB)) :=
    isCompact_range (continuous_eval hB)
  dsimp [mu]
  rw [Measure.map_apply (continuous_eval hB).measurable hcomp.measurableSet,
    Set.preimage_range, measure_univ]

private lemma mu_compl_range_eq_zero {B : ℕ} (hB : 4 ≤ B) :
    mu B hB (Set.range (eval B hB))ᶜ = 0 := by
  have hclosed : IsClosed (Set.range (eval B hB)) :=
    (isCompact_range (continuous_eval hB)).isClosed
  let _ : IsProbabilityMeasure (mu B hB) := isProbabilityMeasure_mu hB
  rw [measure_compl hclosed.measurableSet (measure_ne_top _ _), mu_range_eq_one hB,
    measure_univ, tsub_self]

private lemma mu_singleton_zero {B : ℕ} (hB : 4 ≤ B) (x : ℝ) : mu B hB {x} = 0 := by
  by_cases hx : x ∈ Set.range (eval B hB)
  · rcases hx with ⟨ω, rfl⟩
    rw [← nonpos_iff_eq_zero]
    have htend : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (3 * (M B : ℝ) * ((1 / ((n : ℝ) + 1)) ^ alpha B))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact htop.inv_tendsto_atTop.congr (fun n => (one_div ((n : ℝ) + 1)).symm)
      have hpow : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ alpha B) atTop (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ => x ^ alpha B) 0 :=
          Real.continuousAt_rpow_const 0 (alpha B) (Or.inr (alpha_pos hB).le)
        simpa [Function.comp_def, Real.zero_rpow (alpha_pos hB).ne'] using hc.tendsto.comp hinv
      have hmul : Tendsto (fun n : ℕ =>
          3 * (M B : ℝ) * ((1 / ((n : ℝ) + 1)) ^ alpha B)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hpow
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hmul
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n => ?_
    have hr : (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr.1))).trans
      (mu_ball_upper hB ω hr)
  · exact measure_mono_null (Set.singleton_subset_iff.mpr hx) (mu_compl_range_eq_zero hB)

end MeasureAndRegularity

section MainProof

private lemma mu_le_hausdorff {B : ℕ} (hB : 4 ≤ B) :
    ((ENNReal.ofReal (3 * (M B : ℝ)))⁻¹ • mu B hB) ≤ μH[alpha B] := by
  let C : ℝ := 3 * (M B : ℝ)
  have hCpos : 0 < C := by
    have : (0 : ℝ) < M B := by exact_mod_cast M_pos hB
    positivity
  refine Measure.le_hausdorffMeasure (alpha B) _ (1 / 2 : ℝ≥0∞) (by norm_num) fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  suffices hmu_le : mu B hB s ≤ ENNReal.ofReal C * Metric.ediam s ^ alpha B by
    calc (ENNReal.ofReal C)⁻¹ * mu B hB s
        ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Metric.ediam s ^ alpha B) :=
          mul_le_mul_of_nonneg_left hmu_le (by simp)
      _ = ((ENNReal.ofReal C)⁻¹ * ENNReal.ofReal C) * Metric.ediam s ^ alpha B :=
          (mul_assoc _ _ _).symm
      _ = 1 * Metric.ediam s ^ alpha B := by
          rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top]
      _ = Metric.ediam s ^ alpha B := one_mul _
  by_cases hne : (s ∩ Set.range (eval B hB)).Nonempty
  · rcases hne with ⟨x, hxs, ω, rfl⟩
    by_cases hdiam0 : Metric.ediam s = 0
    · have hsub : s ⊆ {eval B hB ω} := by
        intro y hy
        rw [Set.mem_singleton_iff, ← edist_eq_zero, ← nonpos_iff_eq_zero, ← hdiam0]
        exact Metric.edist_le_ediam_of_mem hy hxs
      calc mu B hB s ≤ mu B hB {eval B hB ω} := measure_mono hsub
        _ = 0 := mu_singleton_zero hB _
        _ ≤ _ := by simp
    · have hdiam_le_half : (Metric.ediam s).toReal ≤ 1 / 2 := by
        have := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) hs
        simpa using this
      have hdiam_real_pos : 0 < (Metric.ediam s).toReal :=
        ENNReal.toReal_pos hdiam0 (ne_top_of_le_ne_top (by norm_num) hs)
      have hbound : ∀ m : ℕ, mu B hB s ≤
          ENNReal.ofReal (C * ((Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)) ^ alpha B) := by
        intro m
        let r : ℝ := (Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)
        have hr : r ∈ Set.Ioc (0 : ℝ) 1 := by
          constructor
          · positivity
          · have : (1 / ((m : ℝ) + 3)) ≤ 1 / 3 := by
              gcongr; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
            linarith
        have hs_ball : s ⊆ Metric.ball (eval B hB ω) r := by
          intro y hy
          rw [Metric.mem_ball, dist_edist]
          have hle : (edist y (eval B hB ω)).toReal ≤ (Metric.ediam s).toReal :=
            ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) hs)
              (Metric.edist_le_ediam_of_mem hy hxs)
          have hposm : 0 < 1 / ((m : ℝ) + 3) := by positivity
          linarith
        exact (measure_mono hs_ball).trans (mu_ball_upper hB ω hr)
      have htend : Tendsto (fun m : ℕ =>
          ENNReal.ofReal (C * ((Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)) ^ alpha B))
          atTop (𝓝 (ENNReal.ofReal (C * (Metric.ediam s).toReal ^ alpha B))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        refine tendsto_const_nhds.mul ?_
        refine (ContinuousAt.tendsto ((Real.continuousAt_rpow_const _ _
          (Or.inl hdiam_real_pos.ne')))).comp ?_
        have htop : Tendsto (fun m : ℕ => (m : ℝ) + 3) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [Function.comp_def, one_div] using tendsto_const_nhds.add htop.inv_tendsto_atTop
      have hlim := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
      rwa [ENNReal.ofReal_mul hCpos.le,
        ← ENNReal.ofReal_rpow_of_pos hdiam_real_pos,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) hs)] at hlim
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : s ⊆ (Set.range (eval B hB))ᶜ := fun y hy hy2 =>
      Set.notMem_empty y (hne ▸ ⟨hy, hy2⟩)
    calc mu B hB s ≤ mu B hB (Set.range (eval B hB))ᶜ := measure_mono hsub
      _ = 0 := mu_compl_range_eq_zero hB
      _ ≤ _ := by simp

private lemma dimH_badlyApprox_eq_one :
    dimH {x : ℝ | ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |x - (p : ℝ) / (q : ℝ)|} = 1 := by
  let BA : Set ℝ := {x : ℝ | ∃ c : ℝ, 0 < c ∧
    ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |x - (p : ℝ) / (q : ℝ)|}
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  have hge_alpha : ∀ B : ℕ, 4 ≤ B → ENNReal.ofReal (alpha B) ≤ dimH BA := by
    intro B hB
    have hle := mu_le_hausdorff hB
    have hsub : Set.range (eval B hB) ⊆ BA := by
      rintro _ ⟨ω, rfl⟩
      exact eval_mem_badlyApprox hB ω
    have hpos_lhs : 0 < ((ENNReal.ofReal (3 * (M B : ℝ)))⁻¹ • mu B hB) BA := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hC_ne : (ENNReal.ofReal (3 * (M B : ℝ)))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have hmu_ge : 1 ≤ mu B hB BA := by
        rw [← mu_range_eq_one hB]
        exact measure_mono hsub
      exact ENNReal.mul_pos hC_ne (lt_of_lt_of_le zero_lt_one hmu_ge).ne'
    have hH_ne0 : μH[((alpha B).toNNReal : ℝ)] BA ≠ 0 := by
      rw [Real.coe_toNNReal _ (alpha_pos hB).le]
      exact (lt_of_lt_of_le hpos_lhs (hle BA)).ne'
    have hdim := le_dimH_of_hausdorffMeasure_ne_zero hH_ne0
    change ENNReal.ofReal (alpha B) ≤ dimH BA at hdim
    exact hdim
  have htend : Tendsto (fun B : ℕ => ENNReal.ofReal (alpha B)) atTop (𝓝 1) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_alpha
    simpa only [Function.comp_def, ENNReal.ofReal_one] using h1
  exact le_of_tendsto htend (eventually_atTop.2 ⟨4, hge_alpha⟩)

end MainProof

end OMA.P_mo_415866

theorem OMA.solution : type_of% @OMA.S_mo_415866.main :=
  OMA.P_mo_415866.dimH_badlyApprox_eq_one
