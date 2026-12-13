import OMAStatements.S_mo_314102

open OMA.S_mo_314102
open MeasureTheory Metric Set
open scoped ENNReal

namespace OMA.P_mo_314102

lemma cint_cont {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (m : Measure K) [IsFiniteMeasure m] :
    Continuous (fun f : C(K, ℝ) => ∫ z, f z ∂m) := by
  apply LipschitzWith.continuous (K := (m univ).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h := norm_integral_le_of_norm_le_const (μ := m)
    (f := fun z => f z - g z) (C := ‖f - g‖)
    (Filter.Eventually.of_forall fun z => (f - g).norm_coe_le_norm z)
  simpa [measureReal_def, ENNReal.coe_toNNReal_eq_toReal, mul_comm] using h

lemma moments_det (m n : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure m]
    [IsFiniteMeasure n]
    (h : ∀ k : ℕ, ∫ z, (z : ℝ) ^ k ∂m = ∫ z, (z : ℝ) ^ k ∂n) :
    m = n := by
  let s := Icc (0 : ℝ) 1
  have hp : ∀ p : Polynomial ℝ,
      (∫ z : s, p.eval (z : ℝ) ∂m) = ∫ z : s, p.eval (z : ℝ) ∂n := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hi (r : Polynomial ℝ) (u : Measure s) [IsFiniteMeasure u] :
          Integrable (fun z : s => r.eval (z : ℝ)) u :=
        (r.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp only [Polynomial.eval_add]
      rw [integral_add (hi p m) (hi q m), integral_add (hi p n) (hi q n), ihp, ihq]
    | monomial k a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul a (fun z : s => (z : ℝ) ^ k),
        integral_const_mul a (fun z : s => (z : ℝ) ^ k), h k]
  have hc : IsClosed {f : C(s, ℝ) | (∫ z, f z ∂m) = ∫ z, f z ∂n} :=
    isClosed_eq (cint_cont m) (cint_cont n)
  have hs : (polynomialFunctions s : Set C(s, ℝ)) ⊆
      {f : C(s, ℝ) | (∫ z, f z ∂m) = ∫ z, f z ∂n} := by
    rw [polynomialFunctions_coe]
    rintro f ⟨p, rfl⟩
    exact hp p
  have hall (f : C(s, ℝ)) : (∫ z, f z ∂m) = ∫ z, f z ∂n := by
    apply closure_minimal hs hc
    rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]
    trivial
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => hall f.toContinuousMap

end OMA.P_mo_314102

open OMA.P_mo_314102

theorem OMA.solution : type_of% @OMA.S_mo_314102.main := by
  intro X _ _ _ _ μ _
  constructor
  · intro h r x y
    let f (a : X) (z : X) : Icc (0 : ℝ) 1 :=
      ⟨Real.exp (-(dist a z) ^ 2), Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
    have hf (a : X) : Continuous (f a) := by
      apply Continuous.subtype_mk
      fun_prop
    have hmap : μ.map (f x) = μ.map (f y) := by
      apply moments_det
      intro k
      have hpow : Measurable (fun z : Icc (0 : ℝ) 1 => (z : ℝ) ^ k) := by
        fun_prop
      rw [integral_map (hf x).measurable.aemeasurable hpow.aestronglyMeasurable,
        integral_map (hf y).measurable.aemeasurable hpow.aestronglyMeasurable]
      cases k with
      | zero => simp
      | succ k =>
        have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
        have he (a z : X) :
            ((f a z : Icc (0 : ℝ) 1) : ℝ) ^ (k + 1) =
              Real.exp (-(dist a z) ^ 2 / (1 / ((k + 1 : ℕ) : ℝ))) := by
          change Real.exp (-(dist a z) ^ 2) ^ (k + 1) = _
          rw [← Real.exp_nat_mul]
          congr 1
          rw [div_div_eq_mul_div, div_one]
          ring
        simp_rw [he]
        exact h _ (by positivity) x y
    by_cases hr : 0 ≤ r
    · let A : Set (Icc (0 : ℝ) 1) := {z | Real.exp (-r ^ 2) ≤ (z : ℝ)}
      have hA : MeasurableSet A := isClosed_le continuous_const continuous_subtype_val |>.measurableSet
      have hpre (a : X) : f a ⁻¹' A = closedBall a r := by
        ext z
        change Real.exp (-r ^ 2) ≤ Real.exp (-(dist a z) ^ 2) ↔ z ∈ closedBall a r
        rw [Real.exp_le_exp, mem_closedBall']
        constructor <;> intro hh <;> nlinarith [dist_nonneg (x := a) (y := z)]
      have heq := congrArg (fun m : Measure (Icc (0 : ℝ) 1) => m A) hmap
      rw [Measure.map_apply (hf x).measurable hA, Measure.map_apply (hf y).measurable hA,
        hpre x, hpre y] at heq
      exact heq
    · simp [closedBall_eq_empty.mpr (lt_of_not_ge hr)]
  · intro h t ht x y
    have hm (a : X) : Measurable (fun z => dist a z) := by
      apply Continuous.measurable
      fun_prop
    have heq : μ.map (fun z => dist x z) = μ.map (fun z => dist y z) := by
      apply Measure.ext_of_Iic
      intro r
      rw [Measure.map_apply (hm x) measurableSet_Iic, Measure.map_apply (hm y) measurableSet_Iic]
      have hp (a : X) : (fun z => dist a z) ⁻¹' Iic r = closedBall a r := by
        ext z
        exact mem_closedBall'.symm
      rw [hp x, hp y, h]
    have hg : Measurable (fun u : ℝ => Real.exp (-u ^ 2 / t)) := by
      apply Continuous.measurable
      fun_prop
    have hx := integral_map (μ := μ) (hm x).aemeasurable
      (hg.aestronglyMeasurable (μ := μ.map (fun z => dist x z)))
    have hy := integral_map (μ := μ) (hm y).aemeasurable
      (hg.aestronglyMeasurable (μ := μ.map (fun z => dist y z)))
    rw [heq] at hx
    exact hx.symm.trans hy
