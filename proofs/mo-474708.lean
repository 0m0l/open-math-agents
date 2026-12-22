import OMAStatements.S_mo_474708
import Mathlib
theorem hq2aux_474708_conv (a b x z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ y : ℝ, OMA.S_mo_474708.heatKernel a (x - y) * OMA.S_mo_474708.heatKernel b (y - z) =
      OMA.S_mo_474708.heatKernel (a + b) (x - z) := by
  set c : ℝ := (a + b) / (4 * a * b) with hc
  set m : ℝ := (b * x + a * z) / (a + b) with hm
  have hab : 0 < a + b := by linarith
  have hcpos : 0 < c := by positivity
  set K : ℝ := 1 / Real.sqrt (4 * Real.pi * a) * (1 / Real.sqrt (4 * Real.pi * b)) *
    Real.exp (-((x - z) ^ 2) / (4 * (a + b))) with hK
  have key : ∀ y : ℝ, OMA.S_mo_474708.heatKernel a (x - y) * OMA.S_mo_474708.heatKernel b (y - z) =
      K * Real.exp (-c * (y - m) ^ 2) := by
    intro y
    simp only [OMA.S_mo_474708.heatKernel, hK]
    rw [mul_assoc (1 / Real.sqrt (4 * Real.pi * a) * (1 / Real.sqrt (4 * Real.pi * b))),
      ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    rw [hc, hm]
    field_simp
    ring
  simp_rw [key]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y => Real.exp (-c * y ^ 2)) m, integral_gaussian]
  simp only [OMA.S_mo_474708.heatKernel, hK]
  have hpi := Real.pi_pos
  have hs : 1 / Real.sqrt (4 * Real.pi * a) * (1 / Real.sqrt (4 * Real.pi * b)) *
      Real.sqrt (Real.pi / c) = 1 / Real.sqrt (4 * Real.pi * (a + b)) := by
    have e1 : 1 / Real.sqrt (4 * Real.pi * a) * (1 / Real.sqrt (4 * Real.pi * b)) *
        Real.sqrt (Real.pi / c) =
        Real.sqrt (Real.pi / c / ((4 * Real.pi * a) * (4 * Real.pi * b))) := by
      calc 1 / Real.sqrt (4 * Real.pi * a) * (1 / Real.sqrt (4 * Real.pi * b)) *
            Real.sqrt (Real.pi / c)
          = Real.sqrt (Real.pi / c) / (Real.sqrt (4 * Real.pi * a) * Real.sqrt (4 * Real.pi * b)) := by
            ring
        _ = Real.sqrt (Real.pi / c) / Real.sqrt ((4 * Real.pi * a) * (4 * Real.pi * b)) := by
            rw [Real.sqrt_mul (show (0:ℝ) ≤ 4 * Real.pi * a by positivity) (4 * Real.pi * b)]
        _ = _ := (Real.sqrt_div' (Real.pi / c)
              (show (0:ℝ) ≤ (4 * Real.pi * a) * (4 * Real.pi * b) by positivity)).symm
    rw [e1, one_div, ← Real.sqrt_inv]
    congr 1
    rw [hc]
    field_simp
  rw [← hs]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_474708.main := by
  refine ⟨fun a b x z ha hb => hq2aux_474708_conv a b x z ha hb, fun a b x z ha hb => ?_⟩
  have hk : ∀ y : ℝ, OMA.S_mo_474708.heatKernel b (z - y) = OMA.S_mo_474708.heatKernel b (y - z) := by
    intro y
    simp only [OMA.S_mo_474708.heatKernel]
    rw [show (z - y) ^ 2 = (y - z) ^ 2 by ring]
  simp_rw [hk]
  exact hq2aux_474708_conv a b x z ha hb
