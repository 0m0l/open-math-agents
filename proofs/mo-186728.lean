import OMAStatements.S_mo_186728
import Mathlib

/-! Counterexample: one fair coin, `f = ±1`, `c = 2`, `t = 1/2`. The two-sided deviation event is
everything (probability one), while the claimed bound is `exp (-1/8) < 1`. -/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro h
  let ν : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  let μ : Fin 1 → Measure Bool := fun _ => ν
  let g : Bool → ℝ := fun b => if b then 1 else -1
  let f : (Fin 1 → Bool) → ℝ := fun x => g (x 0)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun _ => by
    show IsProbabilityMeasure (PMF.uniformOfFintype Bool).toMeasure
    infer_instance
  have hsm : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  have hbd : ∀ (x : Fin 1 → Bool) (i : Fin 1) (y : Bool),
      ‖f x - f (Function.update x i y)‖ ≤ (fun _ : Fin 1 => (2 : ℝ)) i := by
    intro x i y
    simp only [f, g, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have H := h 1 Bool μ hprob ℝ f (fun _ => 2) hsm hbd (1 / 2) (by norm_num)
  -- the mean is zero
  have hint : ∫ z, f z ∂(Measure.pi μ) = 0 := by
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Bool) (Measure.pi μ) ν :=
      measurePreserving_funUnique ν (Fin 1)
    have h1 : ∫ z, f z ∂(Measure.pi μ) = ∫ b, g b ∂ν := by
      rw [← hmp.integral_comp' g]
      rfl
    rw [h1, PMF.integral_eq_sum]
    simp [g, Fintype.sum_bool, PMF.uniformOfFintype_apply]
  have hset : {x : Fin 1 → Bool | (1 / 2 : ℝ) < ‖f x - ∫ z, f z ∂(Measure.pi μ)‖} = Set.univ := by
    ext x
    simp only [hint, sub_zero, Set.mem_setOf_eq, Set.mem_univ, iff_true, f, g, Real.norm_eq_abs]
    split_ifs <;> norm_num
  rw [hset] at H
  haveI : ∀ i, IsProbabilityMeasure (μ i) := hprob
  rw [measure_univ] at H
  have hlt : Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / ∑ _i : Fin 1, (2 : ℝ) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have : ENNReal.ofReal (Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / ∑ _i : Fin 1, (2 : ℝ) ^ 2)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact hlt
  exact absurd H (not_le.mpr this)
