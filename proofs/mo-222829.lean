import OMAStatements.S_mo_222829
import Mathlib

open OMA.S_mo_222829
open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_222829.main := by
  intro h
  have hX : IsCompact ({(2 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := isCompact_singleton
  have hf : ContinuousOn (fun _ : Fin 1 → ℝ => (1:ℝ)) {2} := continuous_const.continuousOn
  let p : ℕ → MvPolynomial (Fin 1) ℝ := fun _ => 0
  have hp : ∀ n : ℕ, 1 ≤ n → (p n).totalDegree ≤ n ∧
      ∀ q : MvPolynomial (Fin 1) ℝ, q.totalDegree ≤ n →
        (∫ x, |MvPolynomial.eval x (p n) - (fun _ => (1:ℝ)) x| ∂(volume.restrict ({2} : Set (Fin 1 → ℝ)))) ≤
          ∫ x, |MvPolynomial.eval x q - (fun _ => (1:ℝ)) x| ∂(volume.restrict ({2} : Set (Fin 1 → ℝ))) := by
    intro n hn
    constructor
    · simp [p]
    · intro q hq
      have hzero : (∫ x, |MvPolynomial.eval x (p n) - (1:ℝ)| ∂(volume.restrict ({2} : Set (Fin 1 → ℝ)))) = 0 := by
        simp [p]
      rw [hzero]
      exact integral_nonneg (fun x => abs_nonneg _)
  have ht := h 1 ({2} : Set (Fin 1 → ℝ)) hX (fun _ => 1) hf p hp
  rw [Metric.tendstoUniformlyOn_iff] at ht
  have hε := ht (1/2) (by norm_num)
  rw [Filter.eventually_atTop] at hε
  obtain ⟨N, hN⟩ := hε
  have hdist := hN N le_rfl (2 : Fin 1 → ℝ) (by simp)
  simp [p] at hdist
  norm_num at hdist

