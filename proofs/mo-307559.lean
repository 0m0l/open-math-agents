import OMAStatements.S_mo_307559
import Mathlib

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_307559.main := by
  intro α hα p hp X _ _ ⟨x⟩ hconv Y _ _ _ hfree ⟨f, hfc, hfe⟩
  have hβ : Irrational ((p : ℝ) * α / 1) := by
    rw [div_one]
    exact hα.natCast_mul (by omega)
  have hdense := (AddCircle.denseRange_zsmul_coe_iff (a := (p : ℝ) * α) (p := 1)).mpr hβ
  have hseq : ∀ k : ℕ, ∃ b : ℤ, dist (b • (((p : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))
      (-(α : AddCircle (1 : ℝ))) < 1 / (k + 1) := by
    intro k
    obtain ⟨b, hb⟩ := Metric.denseRange_iff.mp hdense (-(α : AddCircle (1 : ℝ))) (1 / (k + 1))
      (by positivity)
    exact ⟨b, by rw [dist_comm]; exact hb⟩
  choose b hb using hseq
  have hbt : Filter.Tendsto (fun k => b k • (((p : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))
      Filter.atTop (𝓝 (-(α : AddCircle (1 : ℝ)))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun k => dist_nonneg) (fun k => (hb k).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let a : ℕ → ℤ := fun k => 1 + p * b k
  have ha : ∀ k, a k • (α : AddCircle (1 : ℝ)) =
      (α : AddCircle (1 : ℝ)) + b k • (((p : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
    intro k
    simp only [a, add_zsmul, one_zsmul]
    congr 1
    rw [mul_comm, mul_zsmul]
    congr 1
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]
  have hat : Filter.Tendsto (fun k => a k • (α : AddCircle (1 : ℝ))) Filter.atTop (𝓝 0) := by
    simp only [ha]
    have := (tendsto_const_nhds (x := (α : AddCircle (1 : ℝ)))).add hbt
    rwa [add_neg_cancel] at this
  have hx := (hconv x a).mpr hat
  have hfx := (hfc.tendsto x).comp hx
  rw [nhds_discrete, Filter.tendsto_pure] at hfx
  obtain ⟨k, hk⟩ := hfx.exists
  simp only [Function.comp_apply] at hk
  rw [hfe] at hk
  have hcast : ((a k : ℤ) : ZMod p) = 1 := by
    simp [a]
  rw [hcast] at hk
  exact hfree _ hk
