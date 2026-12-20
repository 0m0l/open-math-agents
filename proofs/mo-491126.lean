import OMAStatements.S_mo_491126
import Mathlib
open Real
open OMA.S_mo_491126 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_491126.main := by
  let a := π / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a < π / 2 := by dsimp [a]; linarith [pi_pos]
  have trig (t : ℝ) (ht : 0 < t) (ht' : t < π/2) : 0 < sin t ∧ 0 < cos t :=
    ⟨sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos]), cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht'⟩⟩
  obtain ⟨hs, hc⟩ := trig a ha hb
  have hp : 0 < prob a := by unfold prob; positivity
  have hq : prob a < 1 := by unfold prob; nlinarith [sin_sq_add_cos_sq a, mul_self_pos.mpr hc.ne']
  have hspeed (t : ℝ) (ht : 0 < t) (ht' : t < π/2) : speed t = 2 := by
    obtain ⟨hs', hc'⟩ := trig t ht ht'
    have hd : HasDerivAt prob (2 * sin t * cos t) t := by
      change HasDerivAt (sin ^ 2) _ t
      simpa using (hasDerivAt_sin t).pow 2
    have he : HasDerivAt (fun s => 1 - prob s) (0 - 2 * sin t * cos t) t := by
      exact (hasDerivAt_const t (1 : ℝ)).sub hd
    unfold speed
    rw [hd.deriv, he.deriv, prob, show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t]]
    have eqn : (2 * sin t * cos t)^2 / sin t^2 + (0 - 2 * sin t * cos t)^2 / cos t^2 = 4 := by
      calc
        _ = 4 * cos t^2 + 4 * sin t^2 := by field_simp [hs'.ne', hc'.ne']; ring
        _ = 4 := by linarith [sin_sq_add_cos_sq t]
    rw [eqn]; norm_num
  refine ⟨a, ha, hb, hp, hq, fun t ht => hspeed t ht.1 (ht.2.trans hb), ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    have hi : IntervalIntegrable (fun _ => (2 : ℝ)) volume 0 a := intervalIntegrable_const
    exact hi.1.congr_fun (fun t ht => (hspeed t ht.1 (lt_of_le_of_lt ht.2 hb)).symm) measurableSet_Ioc
  · simp [kl, prob, show 0 < sin a ^ 2 by exact hp]
