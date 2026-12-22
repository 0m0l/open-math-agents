import FormalConjectures.ErdosProblems.«91»
open Real

/-! A regular heptagon and a centered hexagonal wheel are not similar. -/

-- First proof: amp2600 (#455); earlier revisions: joshuadc11 and MMexicann.
-- SPDX-License-Identifier: Apache-2.0
open Erdos91 EuclideanGeometry Dilation

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven := by
  rintro ⟨f, hf⟩
  let r := 1 / (2 * sin (π / 7))
  let c : ℝ² := !₂[r * cos (π / 7), r * sin (4 * π / 7)]
  let y := √ 3 / 2
  have h (x : ℝ) (hx : !₂[x, y] ∈ (wheelSeven : Set ℝ²)) :
      (x - f c 0)^2 + (y - f c 1)^2 = (ratio f * r)^2 := by
    rw [← hf] at hx
    obtain ⟨p, hp, e⟩ := hx
    have d := congrArg (· ^ 2) (Dilation.dist_eq f p c)
    rw [e, mul_pow] at d
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, dist_eq, c] at d
    linear_combination d + (ratio f : ℝ)^2 * r^2 *
      sin_sq_add_cos_sq (2 * π * k / 7)
  nlinarith [h 0 (by simp [wheelSeven, y]), h 1 (by simp [wheelSeven, y]),
    h 2 (by simp [wheelSeven, y])]
