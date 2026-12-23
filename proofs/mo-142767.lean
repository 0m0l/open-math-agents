import OMAStatements.S_mo_142767

open MeasureTheory Filter OMA.S_mo_142767
open scoped Topology

-- Moving point masses as in Davide Giraudo's source comment and #254889.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142767.main) := by
  intro h
  let x (n : ℕ) : Fin 1 → ℝ := fun _ => 1 / (n + 1 : ℝ)
  have hx : Tendsto x atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_one_div_add_atTop_nhds_zero_nat
  have hne (n : ℕ) : x n ≠ 0 :=
    fun e => (by positivity : 0 < 1 / (n + 1 : ℝ)).ne' (congrFun e 0)
  have hint : IntegralsConverge (fun n => Measure.dirac (x n)) (Measure.dirac 0) := by
    intro f hf
    simpa only [integral_dirac, Function.comp_def] using (hf.continuous.tendsto 0).comp hx
  have hs := h 1 _ _ hint {0} (measurableSet_singleton 0)
  simp [hne] at hs
