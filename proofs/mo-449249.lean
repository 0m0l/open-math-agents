import OMAStatements.S_mo_449249
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449249.main) := by
  intro h
  have h5 := h 5 (by norm_num)
  let g : ℝ → ℝ := fun s =>
    5 * Real.exp (-(5 + s) ^ 2 / (2 * s)) / Real.sqrt (2 * Real.pi * s ^ 3)
  change ∫ s in Set.Ioi (0 : ℝ), g s = 1 at h5
  by_cases hint : IntegrableOn g (Set.Ioi (0 : ℝ))
  · have hdom_int : IntegrableOn (fun s : ℝ => (16 / 125 : ℝ) * Real.exp ((-1 / 4 : ℝ) * s))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) 0).const_mul _
    have hle : ∀ s ∈ Set.Ioi (0 : ℝ),
        g s ≤ (16 / 125 : ℝ) * Real.exp ((-1 / 4 : ℝ) * s) := by
      intro s hs
      have hs0 : 0 < s := hs
      have hsq : -(5 + s) ^ 2 / (2 * s) = -5 + (-25 / (2 * s)) + (-s / 2) := by
        field_simp [hs0.ne']
        ring
      have hexp_split : Real.exp (-(5 + s) ^ 2 / (2 * s)) =
          Real.exp (-5) * Real.exp (-25 / (2 * s)) * Real.exp (-s / 2) := by
        rw [hsq, Real.exp_add, Real.exp_add]
      have hexp5 : Real.exp (-5) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hu_pos : 0 < 25 / (2 * s) := by positivity
      have hexp_quad : (25 / (2 * s)) ^ 2 / 2 ≤ Real.exp (25 / (2 * s)) := by
        have := Real.sum_le_exp_of_nonneg hu_pos.le 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one] at this
        linarith
      have hexp_inv : Real.exp (-25 / (2 * s)) ≤ 8 * s ^ 2 / 625 := by
        have hneg : -25 / (2 * s) = -(25 / (2 * s)) := by ring
        rw [hneg, Real.exp_neg]
        have hinv := inv_anti₀ (by positivity) hexp_quad
        refine hinv.trans_eq ?_
        field_simp [hs0.ne']
        ring
      have hpi1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_three]
      have hsqrt_s3 : Real.sqrt (2 * Real.pi * s ^ 3) =
          Real.sqrt (2 * Real.pi) * (s * Real.sqrt s) := by
        rw [Real.sqrt_mul (by positivity), show s ^ 3 = s ^ 2 * s by ring,
          Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
      have hsqrt_le : Real.sqrt s ≤ 2 * Real.exp (s / 4) := by
        have h1 : Real.sqrt s ≤ 2 + s / 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        have h2 : 1 + s / 4 ≤ Real.exp (s / 4) := by
          linarith [Real.add_one_le_exp (s / 4)]
        linarith
      have hden_ge : s * Real.sqrt s ≤ Real.sqrt (2 * Real.pi * s ^ 3) := by
        rw [hsqrt_s3]
        exact le_mul_of_one_le_left (by positivity) hpi1
      have hnum_le : 5 * Real.exp (-(5 + s) ^ 2 / (2 * s)) ≤
          5 * (8 * s ^ 2 / 625) * Real.exp (-s / 2) := by
        rw [hexp_split]
        have h1 : Real.exp (-5) * Real.exp (-25 / (2 * s)) ≤ 1 * (8 * s ^ 2 / 625) :=
          mul_le_mul hexp5 hexp_inv (Real.exp_nonneg _) (by norm_num)
        rw [one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-s / 2))
        nlinarith
      have hstep1 : g s ≤ (5 * (8 * s ^ 2 / 625) * Real.exp (-s / 2)) / (s * Real.sqrt s) := by
        dsimp only [g]
        calc 5 * Real.exp (-(5 + s) ^ 2 / (2 * s)) / Real.sqrt (2 * Real.pi * s ^ 3)
            ≤ (5 * (8 * s ^ 2 / 625) * Real.exp (-s / 2)) / Real.sqrt (2 * Real.pi * s ^ 3) :=
              div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
          _ ≤ (5 * (8 * s ^ 2 / 625) * Real.exp (-s / 2)) / (s * Real.sqrt s) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have hsimp : (5 * (8 * s ^ 2 / 625) * Real.exp (-s / 2)) / (s * Real.sqrt s) =
          (8 / 125 : ℝ) * Real.sqrt s * Real.exp (-s / 2) := by
        have hsq_s : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
        have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
        field_simp [hs0.ne', hsq_ne]
        nlinarith [hsq_s]
      calc g s
          ≤ (8 / 125 : ℝ) * Real.sqrt s * Real.exp (-s / 2) := hstep1.trans_eq hsimp
        _ ≤ (8 / 125 : ℝ) * (2 * Real.exp (s / 4)) * Real.exp (-s / 2) := by
            have := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 8 / 125)
            exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
        _ = (16 / 125 : ℝ) * Real.exp ((-1 / 4 : ℝ) * s) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add]
            ring_nf
    have hmono := setIntegral_mono_on hint hdom_int measurableSet_Ioi hle
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) 0] at hmono
    norm_num at hmono
    linarith
  · rw [integral_undef hint] at h5
    norm_num at h5
