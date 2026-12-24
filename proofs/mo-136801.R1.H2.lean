import OMAReductions.R_mo_136801_R1
import Mathlib

namespace MO136801H2

open MeasureTheory Set Matrix
open OMA.S_mo_136801
open scoped Kronecker ENNReal

noncomputable section

local instance matrixVolumeHaar (m k : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Fin m → Fin k → ℂ)) := by
  change Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin m =>
    Measure.pi fun _ : Fin k => (volume : Measure ℂ))
  exact Measure.pi.isAddHaarMeasure _

instance borel (a b : ℕ) : BorelSpace (ComplexMatrix a b) :=
  inferInstanceAs (BorelSpace (Fin a → Fin b → ℂ))

instance scnd (a b : ℕ) : SecondCountableTopology (ComplexMatrix a b) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → ℂ))

instance sfin (m k : ℕ) : SFinite (matrixVolume m k) := by
  exact (inferInstance : SFinite (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k =>
    (volume : Measure ℂ)))

def entries (m k : ℕ) : ComplexMatrix m k ≃ₗ[ℂ] (Fin m × Fin k → ℂ) where
  toFun A ij := A ij.1 ij.2
  invFun a := Matrix.of fun i j => a (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def right (m k : ℕ) (A : ComplexMatrix k k) : ComplexMatrix m k →ₗ[ℂ] ComplexMatrix m k where
  toFun Z := Z * A
  map_add' Z W := Matrix.add_mul Z W A
  map_smul' c Z := Matrix.smul_mul c Z A

theorem right_det (m k : ℕ) (A : ComplexMatrix k k) :
    (right m k A).det = A.det ^ m := by
  let e := entries m k
  have E : e.toLinearMap ∘ₗ right m k A ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' ((1 : ComplexMatrix m m) ⊗ₖ Aᵀ) := by
    apply LinearMap.ext
    intro x
    funext ij
    obtain ⟨i,j⟩ := ij
    change ∑ l, x (i,l) * A l j = (((1 : ComplexMatrix m m) ⊗ₖ Aᵀ) *ᵥ x) (i,j)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Matrix.one_apply, mul_comm]
  rw [← LinearMap.det_conj (right m k A) e, E, LinearMap.det_toLin', Matrix.det_kronecker]
  simp

theorem right_real_det (m k : ℕ) (A : ComplexMatrix k k) :
    ((right m k A).restrictScalars ℝ).det = Complex.normSq A.det ^ m := by
  rw [LinearMap.det_restrictScalars, right_det, Algebra.norm_complex_apply, map_pow]

theorem map_right_volume (m k : ℕ) (A : ComplexMatrix k k) (hA : A.det ≠ 0) :
    Measure.map (fun Z : ComplexMatrix m k => Z * A) (matrixVolume m k) =
      ENNReal.ofReal (Complex.normSq A.det ^ m)⁻¹ • matrixVolume m k := by
  let f : (Fin m → Fin k → ℂ) →ₗ[ℝ] (Fin m → Fin k → ℂ) := (right m k A).restrictScalars ℝ
  have hdet : f.det = Complex.normSq A.det ^ m := right_real_det m k A
  have hpos : 0 < Complex.normSq A.det ^ m := pow_pos (Complex.normSq_pos.mpr hA) _
  have he := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin m → Fin k → ℂ))
    (f := f) (by rw [hdet]; exact hpos.ne')
  rw [hdet, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at he
  exact he

theorem lint_right (m k : ℕ) (A : ComplexMatrix k k) (hA : A.det ≠ 0)
    (g : ComplexMatrix m k → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ B, g B ∂matrixVolume m k =
      ENNReal.ofReal (Complex.normSq A.det) ^ m * ∫⁻ Z, g (Z * A) ∂matrixVolume m k := by
  have hs : Measurable (fun Z : ComplexMatrix m k => Z * A) :=
    ((right m k A).restrictScalars ℝ).continuous_of_finiteDimensional.measurable
  rw [← lintegral_map hg hs, map_right_volume m k A hA, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc]
  have hpos : 0 < Complex.normSq A.det ^ m := pow_pos (Complex.normSq_pos.mpr hA) _
  rw [ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_pow (Complex.normSq_nonneg _),
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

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

theorem cont_energy (a b : ℕ) : Continuous (fun M : ComplexMatrix a b => energy M) := by
  unfold energy
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))

theorem H2 : OMA.R_mo_136801_R1.H2 := by
  intro k m hk hm D hD
  set N : ℝ := Real.pi ^ (k * (k + m)) with hN
  have hNpos : 0 < N := by positivity
  let dens : ComplexMatrix k k × ComplexMatrix m k → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-(energy p.1 + energy p.2)) / N)
  have hdc : Continuous dens := by
    refine ENNReal.continuous_ofReal.comp (Continuous.div_const ?_ _)
    exact Real.continuous_exp.comp
      (((cont_energy k k).comp continuous_fst).add ((cont_energy m k).comp continuous_snd)).neg
  have hdet : Continuous (fun A : ComplexMatrix k k => A.det) := continuous_id.matrix_det
  let S := {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det ≠ 0}
  have hS : MeasurableSet S :=
    (measurableSet_singleton (0:ℂ)).compl.preimage (hdet.measurable.comp measurable_fst)
  let f := fun p : ComplexMatrix k k × ComplexMatrix m k => p.2 * p.1⁻¹
  have hfD : MeasurableSet (f ⁻¹' D) := meas_f k m hD
  let F := (f ⁻¹' D ∩ S).indicator dens
  have hF : Measurable F := hdc.measurable.indicator (hfD.inter hS)
  let c : ComplexMatrix k k → ℝ≥0∞ := fun A => ENNReal.ofReal (Complex.normSq A.det) ^ m
  have hinner : ∀ A : ComplexMatrix k k, ∫⁻ B, F (A, B) ∂matrixVolume m k =
      ∫⁻ Z in D, c A * dens (A, Z * A) ∂matrixVolume m k := by
    intro A
    by_cases hA : A.det = 0
    · have h0 : ∀ B, F (A, B) = 0 := by
        intro B
        apply Set.indicator_of_notMem
        rintro ⟨_, h⟩
        exact h hA
      have hc : c A = 0 := by
        simp [c, hA, zero_pow hm.ne']
      simp [h0, hc]
    · rw [lint_right m k A hA (fun B => F (A, B)) (hF.comp measurable_prodMk_left),
        ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
        ← lintegral_indicator hD]
      apply lintegral_congr
      intro Z
      have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
      by_cases hZ : Z ∈ D
      · have hm' : (A, Z * A) ∈ f ⁻¹' D ∩ S := by
          refine ⟨?_, hA⟩
          change Z * A * A⁻¹ ∈ D
          rwa [Matrix.mul_nonsing_inv_cancel_right _ _ hu]
        simp only [F, Set.indicator_of_mem hm', Set.indicator_of_mem hZ]
        rfl
      · have hm' : (A, Z * A) ∉ f ⁻¹' D ∩ S := by
          rintro ⟨h, _⟩
          change Z * A * A⁻¹ ∈ D at h
          rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu] at h
          exact hZ h
        simp only [F, Set.indicator_of_notMem hm', Set.indicator_of_notMem hZ, mul_zero]
  have hG : Measurable (Function.uncurry fun (A : ComplexMatrix k k) (Z : ComplexMatrix m k) =>
      c A * dens (A, Z * A)) := by
    change Measurable (fun p : ComplexMatrix k k × ComplexMatrix m k => c p.1 * dens (p.1, p.2 * p.1))
    have h1 : Measurable (fun p : ComplexMatrix k k × ComplexMatrix m k => c p.1) :=
      (((Complex.continuous_normSq.comp hdet).measurable.ennreal_ofReal).pow_const m).comp
        measurable_fst
    have h2 : Measurable (fun p : ComplexMatrix k k × ComplexMatrix m k => dens (p.1, p.2 * p.1)) :=
      hdc.measurable.comp
        (measurable_fst.prodMk (continuous_snd.matrix_mul continuous_fst).measurable)
    exact h1.mul h2
  unfold haarChart
  simp only []
  rw [Measure.map_apply (meas_f k m) hD, Measure.restrict_apply hfD,
    withDensity_apply _ (hfD.inter hS), ← lintegral_indicator (hfD.inter hS),
    lintegral_prod _ hF.aemeasurable]
  change ∫⁻ A, ∫⁻ B, F (A, B) ∂matrixVolume m k ∂matrixVolume k k = _
  simp_rw [hinner]
  rw [lintegral_lintegral_swap hG.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro Z
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro A
  simp only [dens, c]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

end

end MO136801H2

theorem OMA.solution : OMA.R_mo_136801_R1.H2 := MO136801H2.H2
