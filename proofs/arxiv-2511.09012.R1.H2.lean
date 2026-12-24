import OMAReductions.R_arxiv_2511_09012_R1

open Asymptotics Filter OMA.S_arxiv_2511_09012
open scoped InnerProductSpace Topology

theorem OMA.solution : OMA.R_arxiv_2511_09012_R1.H2 := by
  intro d θ r s hθ w hw
  let A := ‖r - s‖ ^ 2 + θ ^ 2
  have hA : 0 < A := by positivity
  let v := fittedWeight θ r s
  have hv : v * A = ⟪r - s, r⟫_ℝ + θ ^ 2 := div_mul_cancel₀ _ hA.ne'
  have hex (t : ℝ) : fitLoss θ r s t = A * t ^ 2 - 2 * (v * A) * t + ‖r‖ ^ 2 + θ ^ 2 := by
    rw [hv]; unfold fitLoss
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp [A]; ring
  have : 0 < A * (w - v) ^ 2 := mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
  linarith [hex w, hex v, show A * w ^ 2 - 2 * (v * A) * w - (A * v ^ 2 - 2 * (v * A) * v) =
    A * (w - v) ^ 2 by ring]
