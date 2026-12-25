import OMAStatements.S_mo_271988
import Mathlib

open Filter Topology OMA.S_mo_271988 in
theorem OMA.solution : type_of% @OMA.S_mo_271988.main := by
  intro H _ _ ρ hc v hv s
  have key : ∀ l [NeBot l] g, Tendsto (fun t => geo t * g * geo (-t)) l (𝓝 1) → ρ g v = v := by
    intro l _ g h
    have h2 : ∀ t, ‖ρ (geo t) (ρ g v) - v‖ = ‖ρ g v - v‖ := fun t => by
      simpa [hv] using (ρ (geo t)).norm_map (ρ g v - v)
    simpa [hv, h2, sub_eq_zero] using ((((hc v).tendsto 1).comp h).sub_const v).norm
  refine ⟨key atBot _ ?_, key atTop _ ?_⟩ <;>
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_) <;>
    fin_cases i <;> fin_cases j <;>
    simp [↓Matrix.SpecialLinearGroup.coe_mul, geo, horoPlus, horoMinus, neg_div, mul_right_comm _ s,
      ← Real.exp_add, ← neg_add]
  · simpa using Real.tendsto_exp_atBot.mul_const s
  · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const s
