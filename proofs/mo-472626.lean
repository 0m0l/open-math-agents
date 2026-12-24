import OMAStatements.S_mo_472626

open OMA.S_mo_472626
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_472626.main := by
  intro a γ ρ ha hγ hρ K hK hsub f g hf hg hbf hbg
  classical
  obtain ⟨A, hA⟩ := hbf
  obtain ⟨B, hB⟩ := hbg
  have hwpos (z : ℂ) : 0 < weight a γ z := Real.exp_pos _
  have hwle (z : ℂ) : weight a γ z ≤ 1 := by
    unfold weight
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ a * ‖z‖ ^ γ := by positivity
    linarith
  have hdiff (z : ℂ) : ‖f z - g z‖ * weight a γ z ≤ A + B := by
    calc
      _ ≤ (‖f z‖ + ‖g z‖) * weight a γ z :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hwpos z).le
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (hA (mem_range_self z)) (hB (mem_range_self z))
  have hAB : 0 ≤ A + B := (mul_nonneg (norm_nonneg _) (hwpos 0).le).trans (hdiff 0)
  have heq (z : ℂ) (hz : z ∉ K) : R K f z - R K g z = f z - g z := by
    simp [R, hz]
  have hb : BddAbove (range fun z => ‖R K f z - R K g z‖ * weight a γ z) := by
    refine ⟨A + B, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ K
    · simpa [R, hz] using hAB
    · change ‖R K f z - R K g z‖ * weight a γ z ≤ A + B
      rw [heq z hz]
      exact hdiff z
  let N := wnorm a γ (fun z => R K f z - R K g z)
  have hN (z : ℂ) : ‖R K f z - R K g z‖ * weight a γ z ≤ N := le_ciSup hb z
  have hN0 : 0 ≤ N := (mul_nonneg (norm_nonneg _) (hwpos 0).le).trans (hN 0)
  have hC : 1 ≤ Real.exp (a * ρ ^ γ) := Real.one_le_exp (by positivity)
  change (⨆ z : ℂ, ‖f z - g z‖ * weight a γ z) ≤ Real.exp (a * ρ ^ γ) * N
  apply ciSup_le
  intro z
  by_cases hz : z ∈ K
  · have hzn : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp (hsub hz)
    have hrbound (r : ℝ) (hr : ρ < r) : ‖f z - g z‖ ≤ Real.exp (a * r ^ γ) * N := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (U := closedBall (0 : ℂ) r) (f := fun w => f w - g w)
        isBounded_closedBall (hf.sub hg).diffContOnCl ?_ ?_
      · intro w hw
        have hwr : ‖w‖ = r := mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hw)
        have hwK : w ∉ K := by
          intro hw'
          have := mem_closedBall_zero_iff.mp (hsub hw')
          linarith
        have hh := hN w
        rw [heq w hwK, weight, hwr, Real.exp_neg] at hh
        have hp : 0 < Real.exp (a * r ^ γ) := Real.exp_pos _
        rw [mul_inv_le_iff₀ hp] at hh
        simpa [mul_comm] using hh
      · exact subset_closure (mem_closedBall_zero_iff.mpr (hzn.trans hr.le))
    have hcont : Continuous (fun r : ℝ => Real.exp (a * r ^ γ) * N) :=
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const hγ.le))).mul continuous_const
    have hclosed : IsClosed {r : ℝ | ‖f z - g z‖ ≤ Real.exp (a * r ^ γ) * N} :=
      isClosed_le continuous_const hcont
    have hρmem : ρ ∈ closure (Ioi ρ) := by rw [closure_Ioi]; exact self_mem_Ici
    have hlim : ‖f z - g z‖ ≤ Real.exp (a * ρ ^ γ) * N :=
      closure_minimal (fun r hr => hrbound r hr) hclosed hρmem
    calc
      _ ≤ ‖f z - g z‖ * 1 := mul_le_mul_of_nonneg_left (hwle z) (norm_nonneg _)
      _ = ‖f z - g z‖ := mul_one _
      _ ≤ _ := hlim
  · calc
      _ = ‖R K f z - R K g z‖ * weight a γ z := by rw [heq z hz]
      _ ≤ N := hN z
      _ ≤ Real.exp (a * ρ ^ γ) * N := by
        simpa using mul_le_mul_of_nonneg_right hC hN0
