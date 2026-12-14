import OMAStatements.S_mo_196356
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω _ μ _ ψ hψ0 _ hψ1 X Y _ _ hS1 hS2
  set S1 := {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c}
  set S2 := {c : ℝ | OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c}
  set I := ∫ ω, X ω * Y ω ∂μ
  have key : ∀ c ∈ S1, ∀ d ∈ S2, I ≤ 2 * c * d := by
    intro c hc d hd
    obtain ⟨hc0, -, hcI, hcle⟩ := hc
    obtain ⟨hd0, hdfin, hdI, hdle⟩ := hd
    by_cases hint : Integrable (fun ω => X ω * Y ω) μ
    swap
    · have : I = 0 := integral_undef hint
      rw [this]; positivity
    have hpt : ∀ᵐ ω ∂μ, X ω / c * (Y ω / d) ≤
        (((ψ (X ω / c)) : EReal)).toReal + (OMA.S_mo_196356.conj ψ (Y ω / d)).toReal := by
      filter_upwards [hdfin] with ω hω
      set x := X ω / c
      set y := Y ω / d
      have h1 : (((x * y - ψ x : ℝ)) : EReal) ≤ OMA.S_mo_196356.conj ψ y :=
        le_iSup (fun x : ℝ => ((x * y - ψ x : ℝ) : EReal)) x
      have h2 : (((0 * y - ψ 0 : ℝ)) : EReal) ≤ OMA.S_mo_196356.conj ψ y :=
        le_iSup (fun x : ℝ => ((x * y - ψ x : ℝ) : EReal)) 0
      have hbot : OMA.S_mo_196356.conj ψ y ≠ ⊥ := by
        intro h; rw [h] at h2; exact EReal.coe_ne_bot _ (le_bot_iff.mp h2)
      have hcoe : OMA.S_mo_196356.conj ψ y = ((OMA.S_mo_196356.conj ψ y).toReal : EReal) :=
        (EReal.coe_toReal hω hbot).symm
      rw [hcoe] at h1
      have h3 := EReal.coe_le_coe_iff.mp h1
      rw [EReal.toReal_coe]
      linarith
    have hint2 : Integrable (fun ω => X ω / c * (Y ω / d)) μ := by
      have := hint.const_mul (c * d)⁻¹
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only; field_simp
    have hmono := integral_mono_ae hint2 (hcI.add hdI) hpt
    have hadd := integral_add hcI hdI
    simp only [Pi.add_apply] at hmono hadd hcle hdle
    rw [hadd] at hmono
    have heq : ∫ ω, X ω / c * (Y ω / d) ∂μ = (c * d)⁻¹ * I := by
      rw [← integral_const_mul]
      congr 1; funext ω; field_simp
    rw [heq] at hmono
    have hcd : 0 < c * d := mul_pos hc0 hd0
    have : (c * d)⁻¹ * I ≤ 2 := by linarith
    rw [inv_mul_le_iff₀ hcd] at this
    linarith
  have hS1b : ∀ c ∈ S1, 0 ≤ c := fun c hc => le_of_lt hc.1
  have hS2b : ∀ c ∈ S2, 0 ≤ c := fun c hc => le_of_lt hc.1
  have ha : 0 ≤ sInf S1 := Real.sInf_nonneg hS1b
  have hb : 0 ≤ sInf S2 := Real.sInf_nonneg hS2b
  show I ≤ 2 * sInf S1 * sInf S2
  have step : ∀ d ∈ S2, I ≤ 2 * sInf S1 * d := by
    intro d hd
    have hd0 : 0 < d := hd.1
    have : I / (2 * d) ≤ sInf S1 := by
      apply le_csInf hS1
      intro c hc
      rw [div_le_iff₀ (by positivity)]
      have := key c hc d hd
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  rcases eq_or_lt_of_le ha with h0 | hpos
  · obtain ⟨d, hd⟩ := hS2
    have := step d hd
    rw [← h0] at this ⊢
    simpa using this
  · have : I / (2 * sInf S1) ≤ sInf S2 := by
      apply le_csInf hS2
      intro d hd
      rw [div_le_iff₀ (by positivity)]
      have := step d hd
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
