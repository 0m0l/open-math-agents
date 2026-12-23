import OMAReductions.R_mo_136801_R1
import Mathlib

namespace MO136801H1

open MeasureTheory Set
open OMA.S_mo_136801

example : (volume : Measure ℂ).IsAddHaarMeasure := inferInstance

local instance matrixVolumeHaar (m k : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Fin m → Fin k → ℂ)) := by
  change Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin m =>
    Measure.pi fun _ : Fin k => (volume : Measure ℂ))
  exact Measure.pi.isAddHaarMeasure _

theorem det_null (k : ℕ) :
    (volume : Measure (Fin k → Fin k → ℂ)) {A | Matrix.det A = 0} = 0 := by
  classical
  let I : Fin k → Fin k → ℂ := fun i j => if i = j then 1 else 0
  have hcont : Continuous (fun A : Fin k → Fin k → ℂ => Matrix.det A) :=
    continuous_id.matrix_det
  let W := {p : (Fin k → Fin k → ℂ) × ℂ | Matrix.det (p.1 + p.2 • I) = 0}
  have hW : MeasurableSet W :=
    (isClosed_eq (hcont.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
      continuous_const).measurableSet
  have h1 : ((volume : Measure (Fin k → Fin k → ℂ)).prod (volume : Measure ℂ)) W = 0 := by
    rw [Measure.prod_apply hW]
    have hA : ∀ A : Fin k → Fin k → ℂ, volume (Prod.mk A ⁻¹' W) = 0 := by
      intro A
      apply Set.Finite.measure_zero
      have hp : Matrix.charpoly (-(Matrix.of A)) ≠ 0 :=
        (Matrix.charpoly_monic _).ne_zero
      refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
      intro t ht
      simp only [mem_preimage, mem_setOf_eq, W] at ht
      show Polynomial.IsRoot _ t
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      rw [← ht]
      congr 1
      funext i j
      by_cases hij : i = j <;> simp [I, Matrix.scalar_apply, Matrix.one_apply, hij, add_comm]
    simp [hA]
  have h2 : ((volume : Measure (Fin k → Fin k → ℂ)).prod (volume : Measure ℂ)) W =
      volume {A : Fin k → Fin k → ℂ | Matrix.det A = 0} * volume (univ : Set ℂ) := by
    rw [Measure.prod_apply_symm hW]
    have ht : ∀ t : ℂ, volume ((fun A => (A, t)) ⁻¹' W) =
        volume {A : Fin k → Fin k → ℂ | Matrix.det A = 0} := by
      intro t
      have : (fun A => (A, t)) ⁻¹' W =
          (fun A => A + t • I) ⁻¹' {A : Fin k → Fin k → ℂ | Matrix.det A = 0} := rfl
      rw [this, measure_preimage_add_right]
    simp only [ht, lintegral_const]
  rw [h2] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact h
  · exfalso
    simp at h

noncomputable def g (z : ℂ) : ℝ := Real.exp (-Complex.normSq z) / Real.pi

theorem integral_g : ∫ z : ℂ, g z = 1 := by
  have h := Complex.integral_exp_neg_rpow (p := 2) (by norm_num)
  have e : (fun x : ℂ => Real.exp (-‖x‖ ^ (2:ℝ))) = fun z => Real.exp (-Complex.normSq z) := by
    funext z; rw [Real.rpow_two, Complex.sq_norm]
  rw [e] at h
  unfold g
  rw [integral_div, h]
  norm_num [Real.Gamma_two]

theorem integrable_g : Integrable g := .of_integral_ne_zero (by rw [integral_g]; norm_num)

theorem g_nonneg (z : ℂ) : 0 ≤ g z := div_nonneg (Real.exp_pos _).le Real.pi_pos.le

theorem rowint (k : ℕ) : ∫ r : Fin k → ℂ, ∏ j, g (r j) = 1 := by
  rw [integral_fintype_prod_volume_eq_pow, integral_g, one_pow]

theorem matint (m k : ℕ) : ∫ A : Fin m → Fin k → ℂ, ∏ i, ∏ j, g (A i j) = 1 := by
  rw [integral_fintype_prod_volume_eq_pow (fun r : Fin k → ℂ => ∏ j, g (r j)), rowint, one_pow]

instance sfin (m k : ℕ) : SFinite (matrixVolume m k) := by
  exact (inferInstance : SFinite (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k =>
    (volume : Measure ℂ)))

theorem row_integrable (k : ℕ) :
    Integrable (fun r : Fin k → ℂ => ∏ j, g (r j)) (Measure.pi fun _ => volume) :=
  Integrable.fintype_prod (f := fun (_ : Fin k) z => g z) (μ := fun _ => volume)
    (fun _ => integrable_g)

theorem matint_integrable (m k : ℕ) :
    Integrable (fun A : ComplexMatrix m k => ∏ i, ∏ j, g (A i j)) (matrixVolume m k) :=
  Integrable.fintype_prod (f := fun (_ : Fin m) (r : Fin k → ℂ) => ∏ j, g (r j))
    (μ := fun _ => Measure.pi fun _ => volume) (fun _ => row_integrable k)

theorem prod_g (a b : ℕ) (M : ComplexMatrix a b) :
    ∏ i, ∏ j, g (M i j) =
      Real.exp (-(∑ i, ∑ j, Complex.normSq (M i j))) / Real.pi ^ (a * b) := by
  simp only [g, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← pow_mul, Finset.sum_neg_distrib]
  rw [mul_comm b a]

theorem dens_eq (k m : ℕ) (p : ComplexMatrix k k × ComplexMatrix m k) :
    Real.exp (-(energy p.1 + energy p.2)) / Real.pi ^ (k * (k + m)) =
      (∏ i, ∏ j, g (p.1 i j)) * ∏ i, ∏ j, g (p.2 i j) := by
  rw [prod_g, prod_g]
  unfold energy
  rw [neg_add, Real.exp_add, mul_add, pow_add, mul_comm m k]
  field_simp

theorem mass (k m : ℕ) :
    ((matrixVolume k k).prod (matrixVolume m k)).withDensity
      (fun p : ComplexMatrix k k × ComplexMatrix m k =>
        ENNReal.ofReal (Real.exp (-(energy p.1 + energy p.2)) / Real.pi ^ (k * (k + m)))) univ
      = 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [dens_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_prod_mul (fun A : ComplexMatrix k k => ∏ i, ∏ j, g (A i j))
      (fun B : ComplexMatrix m k => ∏ i, ∏ j, g (B i j))]
    have h1 := matint k k
    have h2 := matint m k
    change ∫ A, (∏ i, ∏ j, g (A i j)) ∂(matrixVolume k k) = 1 at h1
    change ∫ A, (∏ i, ∏ j, g (A i j)) ∂(matrixVolume m k) = 1 at h2
    rw [h1, h2]
    simp
  · exact (matint_integrable k k).mul_prod (matint_integrable m k)
  · exact Filter.Eventually.of_forall fun p =>
      mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => g_nonneg _)
        (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => g_nonneg _)

theorem meas_f (k m : ℕ) :
    Measurable (fun p : ComplexMatrix k k × ComplexMatrix m k => p.2 * p.1⁻¹) := by
  have hd : Continuous (fun A : Fin k → Fin k → ℂ => Matrix.det A) := continuous_id.matrix_det
  have ha : ∀ l j : Fin k, Continuous (fun A : Fin k → Fin k → ℂ => Matrix.adjugate A l j) :=
    fun l j => (continuous_id.matrix_adjugate).matrix_elem l j
  refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
  simp only [Matrix.mul_apply, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv,
    smul_eq_mul]
  refine Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
  · exact (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)
  · exact (hd.measurable.comp measurable_fst).inv
  · exact (ha l j).measurable.comp measurable_fst

theorem H1 : ∀ (k m : ℕ), 0 < k → 0 < m → IsProbabilityMeasure (haarChart k m) := by
  intro k m _ _
  constructor
  unfold haarChart
  simp only []
  rw [Measure.map_apply (meas_f k m) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
  rw [← mass k m]
  apply measure_congr
  rw [ae_eq_univ]
  have hnull : ((matrixVolume k k).prod (matrixVolume m k))
      {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det = 0} = 0 := by
    have e : {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det = 0} =
        {A : ComplexMatrix k k | A.det = 0} ×ˢ univ := by ext; simp
    rw [e, Measure.prod_prod]
    rw [show matrixVolume k k {A : ComplexMatrix k k | A.det = 0} = 0 from det_null k]
    simp
  have e2 : {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det ≠ 0}ᶜ =
      {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det = 0} := by ext; simp
  rw [e2]
  exact withDensity_absolutelyContinuous _ _ hnull

end MO136801H1

theorem OMA.solution : OMA.R_mo_136801_R1.H1 := by
  unfold OMA.R_mo_136801_R1.H1
  exact MO136801H1.H1
