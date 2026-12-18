import OMAStatements.S_mo_410318
import Mathlib

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_410318.main := by
  let Q : Bool → ℕ → ℝ≥0 := fun a i => if a then (i : ℝ≥0) + 2 else (i : ℝ≥0) + 1
  have hconst : Measurable (fun r : ℝ => fun _ : Bool × ℕ => r) := measurable_pi_lambda _ fun _ => measurable_id
  refine ⟨fun _ => Measure.map (fun r : ℝ => fun _ : Bool × ℕ => r) (gaussianReal 0 1),
    fun a x i => (NNReal.sqrt (Q a i) : ℝ) * x (false, 0), Q, fun a => ?_, fun a i => ?_, fun a i => ?_,
    fun a => ?_, fun i => ?_, fun a i => ?_, rfl, fun T hT => ?_⟩
  · exact Measure.isProbabilityMeasure_map hconst.aemeasurable
  · exact measurable_const.mul (measurable_pi_apply _)
  · cases a <;> simp [Q] <;> positivity
  · cases a <;> intro i j hij <;> simp [Q] <;> exact_mod_cast hij
  · simp [Q]
  · show Measure.map (fun x : Bool × ℕ → ℝ => (NNReal.sqrt (Q a i) : ℝ) * x (false, 0))
      (Measure.map (fun r : ℝ => fun _ : Bool × ℕ => r) (gaussianReal 0 1)) = _
    rw [Measure.map_map ((measurable_pi_apply (false, 0)).const_mul _) hconst]
    have : ((fun x : Bool × ℕ → ℝ => (NNReal.sqrt (Q a i) : ℝ) * x (false, 0)) ∘ fun r : ℝ => fun _ : Bool × ℕ => r)
        = fun r => (NNReal.sqrt (Q a i) : ℝ) * r := rfl
    rw [this, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  · by_contra h
    push Not at h
    have h1 := h false
    have h2 := h true
    have hU : {x | T x ≠ false} ∪ {x | T x ≠ true} = Set.univ := by
      ext x; cases T x <;> simp
    have hle := measure_union_le (μ := Measure.map (fun r : ℝ => fun _ : Bool × ℕ => r) (gaussianReal 0 1))
      {x | T x ≠ false} {x | T x ≠ true}
    haveI := Measure.isProbabilityMeasure_map (μ := gaussianReal 0 1) hconst.aemeasurable
    rw [hU, measure_univ] at hle
    have := ENNReal.add_lt_add h1 h2
    rw [ENNReal.add_halves] at this
    exact lt_irrefl _ (lt_of_le_of_lt hle this)
