import OMAStatements.S_mo_222184
import Mathlib

theorem Hsc (a b m : ℝ) (hm : m = (a + b) / 2) :
    ∫ v in a..b, Real.sin (v - m) * Real.cos (v - m) = 0 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun v => Real.sin (v - m) ^ 2 / 2)
      (Real.sin (x - m) * Real.cos (x - m)) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_sin (x - m)).comp x ((hasDerivAt_id x).sub_const m)).pow 2
    have h2 := h1.div_const 2
    refine h2.congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  have e1 : a - m = -((b - a) / 2) := by rw [hm]; ring
  have e2 : b - m = (b - a) / 2 := by rw [hm]; ring
  simp only [e1, e2, Real.sin_neg]
  ring

theorem Hcc (a b m : ℝ) (hm : m = (a + b) / 2) :
    ∫ v in a..b, Real.cos (v - m) * Real.cos (v - m) = ((b - a) + Real.sin (b - a)) / 2 := by
  have : (fun v => Real.cos (v - m) * Real.cos (v - m)) = fun v => (fun x => Real.cos x ^ 2) (v - m) := by
    funext v; ring
  rw [this, intervalIntegral.integral_comp_sub_right (fun x => Real.cos x ^ 2) m, integral_cos_sq]
  have e1 : a - m = -((b - a) / 2) := by rw [hm]; ring
  have e2 : b - m = (b - a) / 2 := by rw [hm]; ring
  have e3 : Real.sin (b - a) = 2 * Real.sin ((b - a) / 2) * Real.cos ((b - a) / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [e1, e2, Real.cos_neg, Real.sin_neg, e3]
  ring

theorem Hss (a b m : ℝ) (hm : m = (a + b) / 2) :
    ∫ v in a..b, Real.sin (v - m) * Real.sin (v - m) = ((b - a) - Real.sin (b - a)) / 2 := by
  have : (fun v => Real.sin (v - m) * Real.sin (v - m)) = fun v => (fun x => Real.sin x ^ 2) (v - m) := by
    funext v; ring
  rw [this, intervalIntegral.integral_comp_sub_right (fun x => Real.sin x ^ 2) m, integral_sin_sq]
  have e1 : a - m = -((b - a) / 2) := by rw [hm]; ring
  have e2 : b - m = (b - a) / 2 := by rw [hm]; ring
  have e3 : Real.sin (b - a) = 2 * Real.sin ((b - a) / 2) * Real.cos ((b - a) / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [e1, e2, Real.cos_neg, Real.sin_neg, e3]
  ring

theorem HT (a b m : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (u : ℝ) :
    ∫ v in a..b, Real.cos (u - v) * g v =
      Real.cos (u - m) * (∫ v in a..b, Real.cos (v - m) * g v) +
      Real.sin (u - m) * (∫ v in a..b, Real.sin (v - m) * g v) := by
  have : (fun v => Real.cos (u - v) * g v) = fun v =>
      Real.cos (u - m) * (Real.cos (v - m) * g v) + Real.sin (u - m) * (Real.sin (v - m) * g v) := by
    funext v
    rw [show u - v = (u - m) - (v - m) by ring, Real.cos_sub]
    ring
  rw [this, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_222184.main := by
  intro a b hab m C S p q T
  have hm : m = (a + b) / 2 := rfl
  have hba : 0 < b - a := by linarith
  have hT : ∀ g, Continuous g → ∀ u, T g u =
      C u * (∫ v in a..b, C v * g v) + S u * (∫ v in a..b, S v * g v) :=
    fun g hg u => HT a b m g hg u
  have hCc : Continuous C := by fun_prop
  have hSc : Continuous S := by fun_prop
  have hCC : (∫ v in a..b, C v * C v) = p := Hcc a b m hm
  have hSS : (∫ v in a..b, S v * S v) = q := Hss a b m hm
  have hSC : (∫ v in a..b, S v * C v) = 0 := Hsc a b m hm
  have hCS : (∫ v in a..b, C v * S v) = 0 := by
    rw [← hSC]; congr 1; funext v; ring
  have hp : 0 < p := by
    have := Real.neg_one_le_sin (b - a)
    have h2 : -(b - a) < Real.sin (b - a) := by
      rcases le_or_gt (b - a) 1 with hx | hx
      · have := Real.sin_pos_of_pos_of_lt_pi hba (by linarith [Real.pi_gt_three])
        linarith
      · linarith
    show 0 < ((b - a) + Real.sin (b - a)) / 2
    linarith
  have hq : 0 < q := by
    have := Real.sin_lt hba
    show 0 < ((b - a) - Real.sin (b - a)) / 2
    linarith
  have hC0 : C m = 1 := by simp [C]
  have hS0 : S m = 0 := by simp [S]
  have hC1 : C (m + Real.pi / 2) = 0 := by simp [C]
  have hS1 : S (m + Real.pi / 2) = 1 := by simp [S]
  refine ⟨hp, hq, ?_, ?_, hT, ?_, ?_⟩
  · intro u; rw [hT C hCc u, hCC, hSC]; ring
  · intro u; rw [hT S hSc u, hCS, hSS]; ring
  · intro g hg
    constructor
    · intro h0
      have e1 := h0 m
      have e2 := h0 (m + Real.pi / 2)
      rw [hT g hg, hC0, hS0] at e1
      rw [hT g hg, hC1, hS1] at e2
      constructor <;> linarith
    · rintro ⟨h1, h2⟩ u
      rw [hT g hg, h1, h2]; ring
  · intro l hl
    constructor
    · rintro ⟨g, hg, hg0, hgl⟩
      set I1 := ∫ v in a..b, C v * g v with hI1
      set I2 := ∫ v in a..b, S v * g v with hI2
      have hgform : ∀ u, g u = l⁻¹ * (C u * I1 + S u * I2) := by
        intro u; rw [← hT g hg u, hgl u]; field_simp
      have hgf : g = fun u => l⁻¹ * (C u * I1 + S u * I2) := funext hgform
      have k1 : I1 = l⁻¹ * (I1 * p) := by
        have : (fun v => C v * g v) = fun v => l⁻¹ * I1 * (C v * C v) + l⁻¹ * I2 * (C v * S v) := by
          funext v; rw [hgform v]; ring
        conv_lhs => rw [hI1, this]
        rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hCC, hCS]
        · ring
        · apply Continuous.intervalIntegrable; fun_prop
        · apply Continuous.intervalIntegrable; fun_prop
      have k2 : I2 = l⁻¹ * (I2 * q) := by
        have : (fun v => S v * g v) = fun v => l⁻¹ * I1 * (S v * C v) + l⁻¹ * I2 * (S v * S v) := by
          funext v; rw [hgform v]; ring
        conv_lhs => rw [hI2, this]
        rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hSC, hSS]
        · ring
        · apply Continuous.intervalIntegrable; fun_prop
        · apply Continuous.intervalIntegrable; fun_prop
      by_cases h1 : I1 = 0
      · by_cases h2 : I2 = 0
        · exfalso; apply hg0; rw [hgf, h1, h2]; funext u; simp
        · right
          have : l * I2 = I2 * q := by
            calc l * I2 = l * (l⁻¹ * (I2 * q)) := by rw [← k2]
              _ = I2 * q := by field_simp
          have := mul_right_cancel₀ h2 (show l * I2 = q * I2 by linarith)
          exact this
      · left
        have : l * I1 = I1 * p := by
          calc l * I1 = l * (l⁻¹ * (I1 * p)) := by rw [← k1]
            _ = I1 * p := by field_simp
        exact mul_right_cancel₀ h1 (show l * I1 = p * I1 by linarith)
    · rintro (rfl | rfl)
      · refine ⟨C, hCc, fun h => ?_, fun u => ?_⟩
        · have := congrFun h m; rw [hC0] at this; simp at this
        · rw [hT C hCc u, hCC, hSC]; ring
      · refine ⟨S, hSc, fun h => ?_, fun u => ?_⟩
        · have := congrFun h (m + Real.pi / 2); rw [hS1] at this; simp at this
        · rw [hT S hSc u, hCS, hSS]; ring
