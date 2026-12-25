import OMAStatements.S_mo_145179
import Mathlib

open MeasureTheory Set Manifold
open scoped ENNReal ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145179.main) := by
  intro h
  obtain ⟨i, B, -, hG⟩ := h ℝ ℝ
  have hv : OMA.S_mo_145179.dvol ℝ ℝ = (volume : Measure ℝ) := by
    simp only [OMA.S_mo_145179.dvol, Module.finrank_self, Nat.cast_one, pow_one,
      hausdorffMeasure_real, Real.volume_ball, mul_one, ENNReal.ofReal_ofNat]
    rw [ENNReal.div_self (by norm_num) (by norm_num), one_smul]
  obtain ⟨K, hK, f, hf, hf1, -⟩ := hG.tight 1 one_pos
  have hL := hG.subL2 f hf
  rw [hv] at hL hf1
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict Kᶜ) := by
    refine (hL.restrict Kᶜ).mono aestronglyMeasurable_const ?_
    filter_upwards [hf1] with x hx
    rw [norm_one]
    exact hx.trans (Real.le_norm_self _)
  rw [memLp_const_iff (by norm_num) (by norm_num)] at h1
  have h2 : volume Kᶜ < ⊤ := by simpa using h1
  have h3 : volume (univ : Set ℝ) < ⊤ := by
    rw [← union_compl_self K]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, h2⟩)
  simp at h3
