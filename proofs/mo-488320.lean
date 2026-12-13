import OMAStatements.S_mo_488320

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6

open MeasureTheory Filter Set
open OMA.S_mo_488320
namespace TensorBmoWitness

private def tent (y : ℝ) := max 0 (1-|y|)
private noncomputable def op (f : ℝ → ℝ) (y : ℝ) := (∫ t in Icc (0:ℝ) 1, f t) * tent y

private theorem tentContinuous : Continuous tent := by unfold tent; fun_prop
private theorem tentBound (y : ℝ) : |tent y| ≤ 1 := by
  unfold tent
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (by linarith [abs_nonneg y])

private theorem tentCompact : HasCompactSupport tent := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro x hx
  apply max_eq_left
  by_contra! h
  exact hx (abs_le.mp (by linarith : |x|≤1))

private theorem localOperator : LocalOperator 1 op := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  have integ {f : ℝ → ℝ} (h : LocalP 1 f) : Integrable f μ := by
    apply memLp_one_iff_integrable.mp
    simpa [μ] using h 0 1
  refine ⟨?_,?_,?_,?_,0,1,1,by norm_num,?_⟩
  · intro f g hf hg
    funext y
    change (∫ x, f x+g x ∂μ)*tent y=_
    rw [integral_add (integ hf) (integ hg),add_mul]
    rfl
  · intro c f _
    funext y
    change (∫ x, c*f x ∂μ)*tent y=c*((∫ x, f x ∂μ)*tent y)
    rw [integral_const_mul,mul_assoc]
  · intro f g _ _ eqv
    funext y
    exact congrArg (fun a => a*tent y) (integral_congr_ae (ae_restrict_of_ae eqv))
  · intro f _
    refine ⟨continuous_const.mul tentContinuous,?_⟩
    have h:=tendsto_const_nhds (x:=(∫ t in Icc (0:ℝ) 1,f t)) (f:=cocompact ℝ)
    change Tendsto (fun y => (∫ t in Icc (0:ℝ) 1,f t)*tent y) _ _
    simpa only [mul_zero] using h.mul tentCompact.is_zero_at_infty
  · intro f hf y
    change |(∫ x, f x ∂μ)*tent y|≤1*_
    rw [abs_mul,one_mul]
    calc
      _ ≤ |∫ x, f x ∂μ| := mul_le_of_le_one_right (abs_nonneg _) (tentBound y)
      _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
      _ = _ := by simp only [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_enorm,integral_norm_eq_lintegral_enorm (integ hf).aestronglyMeasurable,μ]

private theorem bad : ¬ squareOsc (tensor op (fun _ _ => 1)) 0 := by
  intro h
  obtain ⟨c,hc⟩:=h 0 0 1 (by norm_num)
  have eval (x y : ℝ) : tensor op (fun _ _ => 1) x y=tent y := by
    simp [tensor,op]
  simp only [zero_add,eval,intervalIntegral.integral_const,sub_zero,one_smul,zero_mul] at hc
  have pos : 0<∫ y in (0:ℝ)..1,|tent y-c| := by
    apply intervalIntegral.integral_pos (by norm_num)
    · exact (tentContinuous.sub continuous_const).abs.continuousOn
    · intro y _; exact abs_nonneg _
    · by_cases hc : c=0
      · exact ⟨0,by norm_num,by simp [tent,hc]⟩
      · exact ⟨1,by norm_num,by simpa [tent] using abs_pos.mpr hc⟩
  exact (not_lt_of_ge hc) pos

end TensorBmoWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488320.main) := by
  intro claim
  obtain ⟨K,_,bound⟩:=claim 1 le_rfl _ TensorBmoWitness.localOperator
  have domain : PlaneP 1 (fun _ _ => 1) := by
    intro a b c d
    exact memLp_const _
  have osc : squareOsc (fun _ _ => 1) 0 := by
    intro a b l _
    exact ⟨1,by simp⟩
  have wrong:=(bound _ 0 domain le_rfl osc).2
  rw [mul_zero] at wrong
  exact TensorBmoWitness.bad wrong
