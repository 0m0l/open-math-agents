import OMAStatements.S_mo_386651

namespace OMA.S_mo_386651
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

private theorem positive (n m N : ℕ) (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (E : Fin N → Set (Space n)) (v : Fin N → Space m) (hE : ∀ i, MeasurableSet (E i))
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ≥0, ∀ L ≥ K, ∃ g : Space n → Space m,
    LipschitzWith L g ∧ eLpNorm (stepFunction E v-g) 1 μ ≤ ENNReal.ofReal ε := by
  have hf : MemLp (stepFunction E v) 1 μ := memLp_finsetSum' Finset.univ (fun i _ =>
    (memLp_const (v i)).indicator (hE i))
  obtain ⟨g,hc,hd,hg⟩ := hf.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hε
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  exact ⟨K,fun _ h => ⟨g,hK.weaken h,hg⟩⟩

end
end OMA.S_mo_386651

namespace OMA.S_mo_386651
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

private def location (K : ℝ≥0) : ℝ := 1/(2*(1+(K:ℝ)))

private theorem pairLoss {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    (2⁻¹ : ℝ≥0∞) ≤ ‖(singletonStep-g) 0‖ₑ + ‖(singletonStep-g) (location K)‖ₑ := by
  have hx : 0 < location K := by unfold location; positivity
  have hg' := hg.dist_le_mul 0 (location K)
  simp only [Real.dist_eq,zero_sub,abs_neg,abs_of_pos hx] at hg'
  have hsmall : (K:ℝ)*location K ≤ 1/2 := by
    unfold location
    have hp : 0 < 2*(1+(K:ℝ)) := by positivity
    rw [mul_one_div,div_le_iff₀ hp]; linarith
  have hu : 1/2 ≤ |1-g 0|+|g (location K)| := by
    linarith [le_abs_self (1-g 0),le_abs_self (g 0-g (location K)),le_abs_self (g (location K))]
  have h := ENNReal.ofReal_le_ofReal hu
  simpa [singletonStep,hx.ne',Real.enorm_eq_ofReal_abs, ENNReal.ofReal_add,abs_nonneg] using h

private theorem obstruction (L : ℕ → ℝ≥0) : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    ∀ (k : ℕ) (g : ℝ → ℝ), LipschitzWith (L k) g →
      (2⁻¹ : ℝ≥0∞)^(k+3) ≤ eLpNorm (singletonStep-g) 1 μ := by
  let q : ℝ≥0∞ := 2⁻¹
  let ν (k : ℕ) : Measure ℝ := (q^(k+2)) • (Measure.dirac 0 + Measure.dirac (location (L k)))
  refine ⟨Measure.sum ν,⟨?_⟩,?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    have h (k : ℕ) : ν k Set.univ = q^k*(q^2*2) := by
      simp [ν, Measure.smul_apply, Measure.add_apply, pow_add]
      ring
    simp_rw [h]
    rw [ENNReal.tsum_mul_right,show (∑' k : ℕ, q^k) = 2 from ENNReal.tsum_geometric_two]
    change 2*((2⁻¹ : ℝ≥0∞)^2*2)=1
    rw [show (2:ℝ≥0∞)*(2⁻¹^2*2)=(2*2⁻¹)*(2*2⁻¹) by ring]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  · intro k g hg
    apply le_trans _ (eLpNorm_mono_measure _ (Measure.le_sum ν k))
    rw [eLpNorm_one_eq_lintegral_enorm]
    dsimp only [ν]
    rw [lintegral_smul_measure,lintegral_add_measure]
    simp only [lintegral_dirac,smul_eq_mul]
    calc
      _ = q^(k+2)*q := pow_succ _ _
      _ ≤ _ := mul_le_mul_right (pairLoss hg) _

end
end OMA.S_mo_386651

open OMA.S_mo_386651 in
theorem OMA.solution : type_of% @OMA.S_mo_386651.main := by
  exact ⟨fun n m N μ _ E v hE _ => positive n m N μ E v hE,obstruction⟩
