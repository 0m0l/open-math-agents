import OMAStatements.S_mo_138605
import Mathlib

/-!
The statement is false: A is only assumed measurable, not F_S-measurable.
Counterexample on Ω = Bool with the uniform measure: F n is trivial for n ≤ 2 and everything for
n ≥ 3, X = indicator of true, Y n = E[X | F n] (a martingale), t = 1, S ≡ 2, T ≡ 3, A = {true}.
Conditioning on F 1 = ⊥ gives constants: E[1_A X] = 1/2 on the left and E[1_A E[X]] = 1/4 on the
right, so the inequality fails.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138605.main) := by
  intro h
  let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    show ((2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)) Set.univ = 1
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hint : ∀ f : Bool → ℝ, ∫ x, f x ∂μ = (f true + f false) / 2 := by
    intro f
    rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have hmono : Monotone
      (fun n : ℕ => if n ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance) := by
    intro i j hij
    show (if i ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance) ≤
      (if j ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance)
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso
      omega
    · exact le_rfl
  have hle : ∀ i : ℕ, (fun n : ℕ => if n ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance) i
      ≤ (inferInstance : MeasurableSpace Bool) := by
    intro i
    show (if i ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance) ≤
      (inferInstance : MeasurableSpace Bool)
    split_ifs
    · exact bot_le
    · exact le_rfl
  let F : Filtration ℕ (inferInstance : MeasurableSpace Bool) := ⟨_, hmono, hle⟩
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hF1 : (F 1 : MeasurableSpace Bool) = ⊥ := by
    show (if (1 : ℕ) ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance) = ⊥
    exact if_pos (by norm_num)
  have hF2 : (F 2 : MeasurableSpace Bool) = ⊥ := by
    show (if (2 : ℕ) ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance) = ⊥
    exact if_pos (by norm_num)
  have hF3 : (F 3 : MeasurableSpace Bool) = (inferInstance : MeasurableSpace Bool) := by
    show (if (3 : ℕ) ≤ 2 then (⊥ : MeasurableSpace Bool) else inferInstance) =
      (inferInstance : MeasurableSpace Bool)
    exact if_neg (by norm_num)
  have hY2 : μ[X | F 2] = fun _ => ∫ x, X x ∂μ := by
    rw [hF2, condExp_bot]
  have hY3 : μ[X | F 3] = X := by
    have : SigmaFinite (μ.trim le_rfl) := by
      rw [trim_eq_self]
      infer_instance
    rw [hF3]
    exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete Integrable.of_finite
  have key := h μ F (fun n => μ[X | F n]) (martingale_condExp X F μ).supermartingale 1
    (fun _ => ((2 : ℕ) : WithTop ℕ)) (fun _ => ((3 : ℕ) : WithTop ℕ)) {true} one_pos
    (isStoppingTime_const F 2) (isStoppingTime_const F 3)
    (fun _ => ⟨WithTop.coe_lt_coe.2 (by norm_num), WithTop.coe_lt_coe.2 (by norm_num)⟩)
    (fun _ => ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩) (measurableSet_singleton true)
    (fun _ _ => WithTop.coe_lt_coe.2 (by norm_num)) Integrable.of_finite Integrable.of_finite
  have hT : stoppedValue (fun n => μ[X | F n]) (fun _ => ((3 : ℕ) : WithTop ℕ)) = μ[X | F 3] :=
    rfl
  have hS : stoppedValue (fun n => μ[X | F n]) (fun _ => ((2 : ℕ) : WithTop ℕ)) = μ[X | F 2] :=
    rfl
  rw [hF1, condExp_bot, condExp_bot, hT, hS, hY3, hY2] at key
  obtain ⟨_, hfin⟩ := key.exists
  simp only [hint] at hfin
  norm_num [Set.indicator_apply, X] at hfin
