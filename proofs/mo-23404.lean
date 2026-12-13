import OMAStatements.S_mo_23404
import Mathlib

open MeasureTheory Set OMA.S_mo_23404
open scoped ENNReal

theorem mo23404_uint (g : ℝ → ℝ) (hg : Continuous g) : Integrable g uniform := by
  unfold uniform
  apply Integrable.smul_measure _ (by simp)
  exact (hg.integrableOn_Icc (a := -1) (b := 1)).mono_set Ioc_subset_Icc_self

theorem mo23404_uid : ∫ x, x ∂uniform = 0 := by
  unfold uniform
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

theorem mo23404_usq : ∫ x, x ^ 2 ∂uniform = 1 / 3 := by
  unfold uniform
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
  norm_num

theorem mo23404_comp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hf : MeasurePreserving f μ uniform) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun w => g (f w)) μ ∧ ∫ w, g (f w) ∂μ = ∫ x, g x ∂uniform := by
  refine ⟨hf.integrable_comp_of_integrable (mo23404_uint g hg), ?_⟩
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

theorem mo23404_nsq {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (u : Fin m → ℝ) :
    ‖differences known target u‖ ^ 2 =
      ∑ j, known j ^ 2 + ∑ i, (target i - u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [differences, Fintype.sum_sum_type]

theorem mo23404_inner {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (u : Fin m → ℝ) :
    inner ℝ (differences known target 0) (differences known target u) =
      ∑ j, known j ^ 2 + ∑ i, target i * (target i - u i) := by
  simp [differences, PiLp.inner_apply, Fintype.sum_sum_type, sq, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  have hI : ∀ i, Integrable (fun w => U w i) μ := fun i =>
    (mo23404_comp μ _ (hU i) id continuous_id).1
  have hE : ∀ i, ∫ w, U w i ∂μ = 0 := fun i => by
    have := (mo23404_comp μ _ (hU i) id continuous_id).2
    simp only [id] at this
    rw [this, mo23404_uid]
  have hI2 : ∀ i, Integrable (fun w => U w i ^ 2) μ := fun i =>
    (mo23404_comp μ _ (hU i) (fun x => x ^ 2) (continuous_pow 2)).1
  have hE2 : ∀ i, ∫ w, U w i ^ 2 ∂μ = 1 / 3 := fun i => by
    rw [(mo23404_comp μ _ (hU i) (fun x => x ^ 2) (continuous_pow 2)).2, mo23404_usq]
  set Sk := ∑ j, known j ^ 2
  set N : Ω → ℝ := fun w => ‖differences known target (U w)‖ with hNdef
  have hN2 : ∀ w, N w ^ 2 = Sk + ∑ i, (target i - U w i) ^ 2 := fun w => mo23404_nsq _ _ _
  have hterm : ∀ i, Integrable (fun w => (target i - U w i) ^ 2) μ ∧
      ∫ w, (target i - U w i) ^ 2 ∂μ = target i ^ 2 + 1 / 3 := by
    intro i
    have e : (fun w => (target i - U w i) ^ 2) =
        fun w => (target i ^ 2 - 2 * target i * U w i) + U w i ^ 2 := by
      funext w; ring
    have i1 : Integrable (fun w => target i ^ 2 - 2 * target i * U w i) μ :=
      (integrable_const _).sub ((hI i).const_mul _)
    rw [e]
    refine ⟨i1.add (hI2 i), ?_⟩
    rw [integral_add i1 (hI2 i), integral_sub (integrable_const _) ((hI i).const_mul _),
      integral_const_mul, hE i, hE2 i, integral_const]
    simp
  have hsumI : Integrable (fun w => Sk + ∑ i, (target i - U w i) ^ 2) μ :=
    (integrable_const _).add (integrable_finsetSum _ fun i _ => (hterm i).1)
  have hN2I : Integrable (fun w => N w ^ 2) μ := by
    simp_rw [hN2]; exact hsumI
  have hN2E : ∫ w, N w ^ 2 ∂μ = ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
    simp_rw [hN2]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => (hterm i).1),
      integral_finsetSum _ fun i _ => (hterm i).1, integral_const, mo23404_nsq]
    simp only [(fun i => (hterm i).2), Finset.sum_add_distrib, Pi.zero_apply, sub_zero]
    simp
    ring
  have hNm : AEStronglyMeasurable N μ := by
    have e : N = fun w => Real.sqrt (N w ^ 2) := by
      funext w; rw [Real.sqrt_sq (norm_nonneg _)]
    rw [e]
    exact hN2I.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  have hNI : Integrable N μ := by
    refine Integrable.mono' ((integrable_const 1).add hN2I) hNm ?_
    filter_upwards with w
    show ‖N w‖ ≤ 1 + N w ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ N w from norm_nonneg _)]
    nlinarith [sq_nonneg (N w - 1)]
  set c := ∫ w, N w ∂μ
  have hc0 : 0 ≤ c := integral_nonneg fun w => norm_nonneg _
  constructor
  · -- lower bound
    set d := ‖differences known target 0‖
    have hti : ∀ i, Integrable (fun w => target i * (target i - U w i)) μ := fun i =>
      ((integrable_const (target i)).sub (hI i)).const_mul (target i)
    have hinI : Integrable (fun w => Sk + ∑ i, target i * (target i - U w i)) μ :=
      (integrable_const _).add (integrable_finsetSum _ fun i _ => hti i)
    have hinE : ∫ w, (Sk + ∑ i, target i * (target i - U w i)) ∂μ = d ^ 2 := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hti i),
        integral_finsetSum _ fun i _ => hti i,
        integral_const, mo23404_nsq]
      simp only [integral_const_mul, integral_sub (integrable_const _) (hI _), hE,
        integral_const]
      simp [Sk, sq]
    have hle : ∫ w, (Sk + ∑ i, target i * (target i - U w i)) ∂μ ≤ ∫ w, d * N w ∂μ := by
      apply integral_mono hinI (hNI.const_mul d)
      intro w
      show Sk + _ ≤ d * N w
      have h := mo23404_inner known target (U w)
      have h2 := real_inner_le_norm (differences known target 0) (differences known target (U w))
      rw [h] at h2
      exact h2
    rw [hinE, integral_const_mul] at hle
    have hd0 : 0 ≤ d := norm_nonneg _
    rcases hd0.eq_or_lt with h | h
    · rw [← h]; exact hc0
    · nlinarith
  · -- upper bound
    have hvar : 0 ≤ ∫ w, (N w - c) ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
    have e : (fun w => (N w - c) ^ 2) = fun w => (N w ^ 2 - 2 * c * N w) + c ^ 2 := by
      funext w; ring
    have hA : Integrable (fun w => N w ^ 2 - 2 * c * N w) μ := hN2I.sub (hNI.const_mul _)
    have hB : Integrable (fun w => 2 * c * N w) μ := hNI.const_mul _
    rw [e, integral_add hA (integrable_const _),
      integral_sub hN2I hB, integral_const_mul, integral_const] at hvar
    rw [hN2E, probReal_univ, one_smul] at hvar
    have hcc : (∫ a, N a ∂μ) = c := rfl
    rw [hcc] at hvar
    have hsq : c ^ 2 ≤ ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by nlinarith
    exact le_trans (le_abs_self c) (Real.abs_le_sqrt hsq)
