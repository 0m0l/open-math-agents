import OMAStatements.S_mo_357280
import Mathlib
open OMA.S_mo_357280

theorem OMA.solution : type_of% @OMA.S_mo_357280.main := by
  intro d hd p hp hfin T
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  have h2 : (2 : ℝ) < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) hfin.ne).2 hp
  have e (t : ℝ) (ht : 0 ≤ t) : t ^ p.toReal = t ^ (2 : ℝ) * t ^ (p.toReal - 2) := by rw [← Real.rpow_add' ht (by linarith)]; ring_nf
  let I := (lp.linearMapOfLE ℂ (fun _ => ℂ) hp.le).comp T.toLinearMap
  have c f : ‖I f‖ ≤ ‖T‖ * ‖f‖ := (lp.norm_le_of_forall_sum_le (f := I f) (by linarith) (norm_nonneg (T f)) fun s => calc
    ∑ i ∈ s, ‖T f i‖ ^ p.toReal ≤ ∑ i ∈ s, ‖T f i‖ ^ (2 : ℝ) * ‖T f‖ ^ (p.toReal - 2) := Finset.sum_le_sum fun i _ => by
      rw [e _ (norm_nonneg _)]; gcongr; exact lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ _ := by rw [← Finset.sum_mul, e _ (norm_nonneg _)]; gcongr; simpa using lp.sum_rpow_le_norm_rpow (by norm_num) (T f) s).trans (T.le_opNorm f)
  exact ⟨I.mkContinuous _ c, fun _ _ => rfl, LinearMap.mkContinuous_norm_le _ (norm_nonneg T) c⟩
