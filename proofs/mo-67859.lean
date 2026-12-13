import OMAStatements.S_mo_67859
import Mathlib

namespace OMA.P67859
open MeasureTheory Filter ProbabilityTheory OMA.S_mo_67859
open scoped NNReal Topology

noncomputable def u (i : ℕ) : ℝ := if i = 0 then 1 else -1

noncomputable def Cm (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun i j => u i.val * u j.val + if (i = j ∧ i.val ≠ 0) then 1 else 0

noncomputable def g (z : ℝ) : ℕ → ℝ := fun j => if j = 0 then z else 0

lemma sum_u (k : ℕ) (x : Fin (k+1) → ℝ) :
    ∑ j, u j.val * x j = x 0 - ∑ j : Fin k, x j.succ := by
  rw [Fin.sum_univ_succ]
  simp [u, Finset.sum_neg_distrib]
  ring

lemma mulVec_eq (k : ℕ) (x : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    (Cm k).mulVec x i
      = u i.val * (x 0 - ∑ j : Fin k, x j.succ) + if i.val ≠ 0 then x i else 0 := by
  rw [← sum_u]
  simp only [Matrix.mulVec, dotProduct, Cm]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  congr 1
  by_cases hi : i.val = 0
  · simp [hi]
  · simp [hi]

lemma posDef (k : ℕ) : (Cm k).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, Cm, star_trivial]
    by_cases h : i = j
    · subst h; ring
    · have h' : ¬ j = i := fun e => h e.symm
      simp [h, h', mul_comm]
  · intro x hx
    simp only [star_trivial, dotProduct, mulVec_eq]
    have key : ∑ i, x i * (u i.val * (x 0 - ∑ j : Fin k, x j.succ)
          + if i.val ≠ 0 then x i else 0)
        = (x 0 - ∑ j : Fin k, x j.succ)^2 + ∑ j : Fin k, (x j.succ)^2 := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · have h1 : ∑ i, x i * (u i.val * (x 0 - ∑ j : Fin k, x j.succ))
            = (x 0 - ∑ j : Fin k, x j.succ) * ∑ i, u i.val * x i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        rw [h1, sum_u]; ring
      · rw [Fin.sum_univ_succ]
        simp [sq]
    rw [key]
    by_contra hneg
    have h0 : 0 ≤ (x 0 - ∑ j : Fin k, x j.succ)^2 := sq_nonneg _
    have h1 : 0 ≤ ∑ j : Fin k, (x j.succ)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h2 : ∑ j : Fin k, (x j.succ)^2 = 0 := by linarith
    have h3 : (x 0 - ∑ j : Fin k, x j.succ)^2 = 0 := by linarith
    have h4 : ∀ j : Fin k, x j.succ = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 j
        (Finset.mem_univ _)
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have h5 : x 0 = 0 := by
      have := (pow_eq_zero_iff two_ne_zero).mp h3
      simpa [h4] using this
    apply hx; funext i; exact Fin.cases h5 h4 i

lemma inv_mulVec (k : ℕ) (z : ℝ) :
    ((Cm k)⁻¹).mulVec (fun j : Fin (k+1) => g z j.val)
      = fun j : Fin (k+1) => if j.val = 0 then ((k:ℝ)+1) * z else z := by
  have hdet : IsUnit (Cm k).det := (Matrix.isUnit_iff_isUnit_det _).mp (posDef k).isUnit
  have hy : (Cm k).mulVec (fun j : Fin (k+1) => if j.val = 0 then ((k:ℝ)+1) * z else z)
      = (fun j : Fin (k+1) => g z j.val) := by
    funext i
    rw [mulVec_eq]
    simp only [g, u]
    by_cases hi : i.val = 0 <;> simp [hi] <;> ring
  rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

lemma theta_eq (n : ℕ) (z : ℝ) : theta Cm 0 n (g z) = ((n:ℝ)+1) * z := by
  unfold theta
  change ((Cm n)⁻¹).mulVec (fun j : Fin (n+1) => g z j.val) ⟨0, by omega⟩ = _
  rw [inv_mulVec]; simp

lemma meas_g : Measurable g := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = 0
  · simp only [g, h, if_true]; exact measurable_id
  · simp only [g, h, if_false]; exact measurable_const

lemma meas_theta (n : ℕ) : Measurable (fun x : ℕ → ℝ => theta Cm 0 n x) := by
  unfold theta
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (measurable_pi_apply _).const_mul _

end OMA.P67859

open MeasureTheory Filter ProbabilityTheory OMA.S_mo_67859 OMA.P67859 in
open scoped NNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_67859.main := by
  refine ⟨(gaussianReal 0 1).map g, Measure.isProbabilityMeasure_map meas_g.aemeasurable, ?_,
    Cm, posDef, ?_, 0, ?_⟩
  · intro k v
    refine ⟨(.mk ((v 0)^2) (sq_nonneg _) : ℝ≥0) * 1, ?_⟩
    rw [Measure.map_map (by fun_prop) meas_g]
    have e : ((fun x : ℕ → ℝ => ∑ j : Fin (k+1), v j * x j.val) ∘ g) = (fun z => v 0 * z) := by
      funext z
      simp only [Function.comp, g]
      rw [Fin.sum_univ_succ]; simp
    rw [e, gaussianReal_map_const_mul, mul_zero]
  · intro k i j
    simp [Cm]
  · rintro ⟨ν, hν, hlim⟩
    obtain ⟨f, hf⟩ : ∃ f : BoundedContinuousFunction ℝ ℝ, ∀ y, f y = 1 / (1 + y^2) :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun y => 1 / (1 + y^2))
        (continuous_const.div (by fun_prop) (fun y => by positivity)) 1
        (by
          intro y
          rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
          nlinarith [sq_nonneg y]), fun y => rfl⟩
    have h1 := hlim f
    have h2 : ∀ n : ℕ, ∫ x, f (theta Cm 0 n x) ∂((gaussianReal 0 1).map g)
        = ∫ z, 1 / (1 + (((n:ℝ)+1) * z)^2) ∂(gaussianReal 0 1) := by
      intro n
      rw [integral_map meas_g.aemeasurable]
      · simp only [theta_eq, hf]
      · exact (f.continuous.measurable.comp (meas_theta n)).aestronglyMeasurable
    have h3 : Tendsto (fun n : ℕ => ∫ z, 1 / (1 + (((n:ℝ)+1) * z)^2) ∂(gaussianReal 0 1))
        atTop (𝓝 (∫ z, (0:ℝ) ∂(gaussianReal 0 1))) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · intro n
        exact (continuous_const.div (by fun_prop) (fun z => by positivity) :
          Continuous fun z : ℝ => 1 / (1 + (((n:ℝ)+1) * z)^2)).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        refine Eventually.of_forall (fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
        nlinarith [sq_nonneg (((n:ℝ)+1) * z)]
      · have hne : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ 0 := by
          have inst := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
          rw [ae_iff]; simp
        filter_upwards [hne] with z hz
        have hz2 : 0 < z^2 := by positivity
        have ht : Tendsto (fun n : ℕ => (n:ℝ) * z^2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hz2
        have ht2 : Tendsto (fun n : ℕ => 1 + (((n:ℝ)+1) * z)^2) atTop atTop := by
          apply tendsto_atTop_mono _ ht
          intro n
          have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg (mul_nonneg hn0 hn0) hz2.le, mul_nonneg hn0 hz2.le]
        have ht3 := ht2.inv_tendsto_atTop
        simp only [one_div]
        exact ht3
    rw [integral_zero] at h3
    have h4 : ∫ y, f y ∂ν = 0 := tendsto_nhds_unique (h1.congr h2) h3
    have h5 : 0 < ∫ y, f y ∂ν := by
      have hs : Function.support (fun y => f y) = Set.univ := by
        ext y
        simp only [Function.mem_support, Set.mem_univ, iff_true, hf]
        positivity
      rw [integral_pos_iff_support_of_nonneg
        (fun y => by show (0:ℝ) ≤ f y; rw [hf]; positivity)
        (BoundedContinuousFunction.integrable ν f), hs]
      simp
    linarith
