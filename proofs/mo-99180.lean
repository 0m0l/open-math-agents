import OMAStatements.S_mo_99180

open MeasureTheory Filter Set
open scoped ENNReal

namespace OMA.S_mo_99180

lemma norm_const_one_two {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    lorentzNorm 2 ν (fun _ => (1 : ℝ)) = 2 * (ν univ) ^ (1 / (2 : ℝ)) := by
  classical
  have heq : (fun t : ℝ => (ν {x : X | t ≤ 1}) ^ (1 / (2 : ℝ))) =
      (Iic (1 : ℝ)).indicator (fun _ => (ν univ) ^ (1 / (2 : ℝ))) := by
    funext t
    by_cases ht : t ∈ Iic (1 : ℝ)
    · have hs : {x : X | t ≤ (1 : ℝ)} = univ := by ext x; simp [mem_Iic.mp ht]
      rw [hs, indicator_of_mem ht]
    · have hs : {x : X | t ≤ (1 : ℝ)} = ∅ := by ext x; simp [show ¬ t ≤ 1 from ht]
      rw [hs, measure_empty, indicator_of_notMem ht, ENNReal.zero_rpow_of_pos (by norm_num)]
  have hi : Iic (1 : ℝ) ∩ Ici 0 = Icc 0 1 := by ext t; simp [and_comm]
  unfold lorentzNorm
  norm_num only [Nat.cast_ofNat]
  rw [heq, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    hi, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

lemma const_one_actual_limit :
    Tendsto (fun R : ℝ => ENNReal.ofReal (R⁻¹) *
      lorentzNorm 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        (fun _ => 1)) atTop
      (nhds (2 * (ENNReal.ofReal Real.pi) ^ (1 / (2 : ℝ)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hp : ((ENNReal.ofReal R) ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) = ENNReal.ofReal R := by
    simpa only [one_div, Nat.cast_ofNat] using
      ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) (ENNReal.ofReal R)
  have hm : ENNReal.ofReal R⁻¹ * ENNReal.ofReal R = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one]
  rw [norm_const_one_two, Measure.restrict_apply_univ, EuclideanSpace.volume_ball_fin_two,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hp]
  symm
  calc
    _ = (ENNReal.ofReal R⁻¹ * ENNReal.ofReal R) *
          (2 * (ENNReal.ofReal Real.pi) ^ (1 / (2 : ℝ))) := by ac_rfl
    _ = _ := by rw [hm, one_mul]

end OMA.S_mo_99180

open OMA.S_mo_99180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99180.main) := by
  intro h
  let Ω := ULift Unit
  let : MeasurableSpace Ω := ⊤
  let μ : Measure Ω := Measure.dirac (ULift.up ())
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let : AddAction (EuclideanSpace ℝ (Fin 2)) Ω := {
    vadd := fun _ ω => ω
    zero_vadd := fun _ => rfl
    add_vadd := fun _ _ _ => rfl }
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Ω => p.1 +ᵥ p.2) :=
    measurable_snd
  have hp (y : EuclideanSpace ℝ (Fin 2)) : MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ :=
    MeasurePreserving.id μ
  have he : ErgodicVAdd (EuclideanSpace ℝ (Fin 2)) Ω μ := by
    refine (ergodicVAdd_iff _ _ _).mpr ⟨⟨fun y s _ => rfl⟩, ?_⟩
    intro s _ _
    first | apply eventuallyEmptyOrUniv_iff.mpr | apply eventuallyConst_set.mpr
    by_cases hs : ULift.up () ∈ s
    · exact Or.inl (Eventually.of_forall fun x => by rcases x with ⟨⟨⟩⟩; exact hs)
    · exact Or.inr (Eventually.of_forall fun x => by rcases x with ⟨⟨⟩⟩; exact hs)
  obtain ⟨ω, hω⟩ := (h 2 (by decide) μ hm hp he (fun _ => 1) (integrable_const 1)).exists
  have hnorm : lorentzNorm 2 μ (fun _ => 1) = 2 := by rw [norm_const_one_two, measure_univ, ENNReal.one_rpow, mul_one]
  rw [hnorm, EuclideanSpace.volume_ball_fin_two] at hω
  norm_num at hω
  have eq := tendsto_nhds_unique const_one_actual_limit hω
  have ht : (ENNReal.ofReal Real.pi) ^ (1 / (2 : ℝ)) < ENNReal.ofReal Real.pi := by
    have hpi : (1 : ℝ≥0∞) < ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_lt_rpow_of_exponent_lt hpi ENNReal.ofReal_ne_top
        (show (1 / (2 : ℝ)) < 1 by norm_num)
  apply ht.ne
  apply (ENNReal.mul_right_inj (a := 2) (by norm_num) (by simp)).mp
  simpa only [mul_comm] using eq
