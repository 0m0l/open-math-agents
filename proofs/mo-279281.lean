import OMAStatements.S_mo_279281

open OMA.S_mo_279281
open MeasureTheory Set

namespace OMA.P_mo_279281

lemma phi_mono : StrictMono Phi := by
  intro a b hab
  have hi : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
    convert integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num) using 1
    ext u
    congr 1
    ring
  have hp : 0 < ∫ u in a..b, Real.exp (-(u ^ 2) / 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos hi.intervalIntegrable
      (fun _ => Real.exp_pos _) hab
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn] at hp
  unfold Phi
  exact mul_lt_mul_of_pos_left (sub_pos.mp hp) (by positivity)

lemma gneg (x : ℝ) : g 1 (-1) x < 0 := by
  unfold g
  rw [one_mul, sub_neg]
  exact phi_mono (by linarith : -x + -1 < -x)

end OMA.P_mo_279281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279281.main) := by
  intro h
  obtain ⟨x, y, _, hx, _⟩ :=
    (h 1 (-1) (by norm_num) (by norm_num)).2.2 (OMA.P_mo_279281.gneg _)
  exact (ne_of_lt (OMA.P_mo_279281.gneg x)) hx
