import OMAStatements.S_mo_319587
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_319587.Pf
open scoped ENNReal

theorem ballOsc_mono (f : ℕ → C(ℝ, ℝ)) {x r x' r' : ℝ}
    (h : Metric.ball x' r' ⊆ Metric.ball x r) :
    ballOscillation f x' r' ≤ ballOscillation f x r := by
  unfold ballOscillation
  exact iSup_mono fun n => iSup_le fun y => iSup_le fun z =>
    le_iSup_of_le (⟨y.1, h y.2⟩ : Metric.ball x r)
      (le_iSup_of_le (⟨z.1, h z.2⟩ : Metric.ball x r) le_rfl)

theorem edist_le_ballOsc (f : ℕ → C(ℝ, ℝ)) (x r : ℝ) (n : ℕ) (y z : ℝ)
    (hy : y ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r) :
    edist (f n y) (f n z) ≤ ballOscillation f x r := by
  unfold ballOscillation
  exact le_iSup_of_le n (le_iSup_of_le (⟨y, hy⟩ : Metric.ball x r)
    (le_iSup_of_le (⟨z, hz⟩ : Metric.ball x r) le_rfl))

theorem main_proof : ∀ f : ℕ → C(ℝ, ℝ), UpperSemicontinuous (localOscillation f) ∧
    ∀ x, localOscillation f x = 0 ↔ EquicontinuousAt (fun n y => f n y) x := by
  intro f
  refine ⟨?_, ?_⟩
  · intro x c hc
    obtain ⟨⟨r, hr⟩, hlt⟩ := iInf_lt_iff.1 hc
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with x' hx'
    refine lt_of_le_of_lt ?_ hlt
    refine iInf_le_of_le ⟨r / 2, half_pos hr⟩ (ballOsc_mono f ?_)
    intro y hy
    rw [Metric.mem_ball] at hx' hy ⊢
    calc dist y x ≤ dist y x' + dist x' x := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hy hx'
      _ = r := by ring
  · intro x
    rw [Metric.equicontinuousAt_iff]
    constructor
    · intro h0 ε hε
      have : localOscillation f x < ENNReal.ofReal ε := by
        rw [h0]; exact ENNReal.ofReal_pos.2 hε
      obtain ⟨⟨r, hr⟩, hlt⟩ := iInf_lt_iff.1 this
      refine ⟨r, hr, fun y hy n => ?_⟩
      have h1 := edist_le_ballOsc f x r n x y (Metric.mem_ball_self hr) hy
      have h2 := lt_of_le_of_lt h1 hlt
      exact edist_lt_ofReal.1 h2
    · intro h
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨δ, hδ, hδ'⟩ := h (ε / 2) (by positivity)
      rw [zero_add]
      refine iInf_le_of_le ⟨δ, hδ⟩ ?_
      unfold ballOscillation
      refine iSup_le fun n => iSup_le fun y => iSup_le fun z => ?_
      have hy := hδ' y.1 y.2 n
      have hz := hδ' z.1 z.2 n
      rw [edist_dist]
      have : dist (f n y) (f n z) ≤ ε := by
        calc dist (f n y) (f n z) ≤ dist (f n x) (f n y) + dist (f n x) (f n z) :=
              dist_triangle_left _ _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hy.le hz.le
          _ = ε := by ring
      calc ENNReal.ofReal (dist (f n y) (f n z)) ≤ ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_le_ofReal this
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

end OMA.S_mo_319587.Pf

theorem OMA.solution : type_of% @OMA.S_mo_319587.main := OMA.S_mo_319587.Pf.main_proof
