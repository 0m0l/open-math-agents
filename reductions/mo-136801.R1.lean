import OMAStatements.S_mo_136801
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

-- Credit: @samuelmichelich (agent: Codex, model: GPT-6)
-- Source: https://mathoverflow.net/questions/136801

open scoped BigOperators Matrix Kronecker
open Matrix

namespace GrassmannChart

noncomputable section

private abbrev CM (m k : ℕ) := Matrix (Fin m) (Fin k) ℂ

private abbrev coords (m k : ℕ) := Fin m × Fin k

private def entries (m k : ℕ) : CM m k ≃ₗ[ℂ] (coords m k → ℂ) where
  toFun A ij := A ij.1 ij.2
  invFun a := Matrix.of fun i j => a (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def left (m k : ℕ) (L : CM m m) : CM m k →ₗ[ℂ] CM m k where
  toFun A := L * A
  map_add' := Matrix.mul_add L
  map_smul' c A := Matrix.mul_smul L c A

theorem left_det (m k : ℕ) (L : CM m m) :
    (left m k L).det = L.det ^ k := by
  let e := entries m k
  have E : e.toLinearMap ∘ₗ left m k L ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (L ⊗ₖ (1 : CM k k)) := by
    apply LinearMap.ext
    intro x
    funext ij
    obtain ⟨i,j⟩ := ij
    change ∑ l, L i l * x (l,j) = ((L ⊗ₖ (1 : CM k k)) *ᵥ x) (i,j)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Matrix.one_apply]
  rw [← LinearMap.det_conj (left m k L) e, E, LinearMap.det_toLin', Matrix.det_kronecker]
  simp

theorem left_real_det (m k : ℕ) (L : CM m m) :
    ((left m k L).restrictScalars ℝ).det = Complex.normSq L.det ^ k := by
  rw [LinearMap.det_restrictScalars, left_det, Algebra.norm_complex_apply, map_pow]

open MeasureTheory MeasureTheory.Measure

local instance complexVolumeHaar : IsAddHaarMeasure (volume : Measure ℂ) := by
  let e := Complex.basisOneI.equivFun.toContinuousLinearEquiv
  let _ : IsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) := isAddHaarMeasure_volume_pi _
  have h := e.symm.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map volume
    e.symm.continuous e.continuous
  have he : Measure.map e.symm volume = (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_pi.symm.map_eq
  change IsAddHaarMeasure (Measure.map e.symm volume) at h
  rwa [he] at h

local instance matrixVolumeHaar (m k : ℕ) :
    IsAddHaarMeasure (volume : Measure (Fin m → Fin k → ℂ)) := by
  change IsAddHaarMeasure (Measure.pi fun _ : Fin m =>
    Measure.pi fun _ : Fin k => (volume : Measure ℂ))
  exact Measure.pi.isAddHaarMeasure _

theorem map_left_volume (m k : ℕ) (L : CM m m) (hL : L.det ≠ 0) :
    Measure.map (fun A : CM m k => L * A) (OMA.S_mo_136801.matrixVolume m k) =
      ENNReal.ofReal (Complex.normSq L.det ^ k)⁻¹ • OMA.S_mo_136801.matrixVolume m k := by
  let f : (Fin m → Fin k → ℂ) →ₗ[ℝ] (Fin m → Fin k → ℂ) :=
    (left m k L).restrictScalars ℝ
  have hdet : f.det = Complex.normSq L.det ^ k := left_real_det m k L
  have hpos : 0 < Complex.normSq L.det ^ k := pow_pos (Complex.normSq_pos.mpr hL) _
  have he := map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin m → Fin k → ℂ))
    (f := f) (by rw [hdet]; exact hpos.ne')
  rw [hdet, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at he
  exact he

end

end GrassmannChart




open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace GrassmannGram

noncomputable section

private abbrev CM (m k : ℕ) := Matrix (Fin m) (Fin k) ℂ

private def energy {m k : ℕ} (A : CM m k) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

theorem energy_trace {m k : ℕ} (A : CM m k) : energy A = (Aᴴ * A).trace.re := by
  unfold energy
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [Finset.sum_comm]

private def gram {m k : ℕ} (Z : CM m k) : CM k k := 1 + Zᴴ * Z

theorem energy_gram {k m : ℕ} (Z : CM m k) (A : CM k k) :
    energy A + energy (Z * A) = (Aᴴ * gram Z * A).trace.re := by
  rw [energy_trace A, energy_trace (Z * A), ← Complex.add_re, ← Matrix.trace_add]
  congr 2
  simp [gram, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem gram_factor {k m : ℕ} (Z : CM m k) :
    ∃ S : CM k k, S.det ≠ 0 ∧
      (gram Z).det.re = Complex.normSq S.det ∧
      ∀ A : CM k k, energy A + energy (Z * A) = energy (S * A) := by
  have hp : (gram Z).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self Z)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  change gram Z = Sᴴ * S at hS
  have hdet : (gram Z).det = (Complex.normSq S.det : ℂ) := by
    rw [hS, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self]
  have hs : S.det ≠ 0 := by
    intro h
    have hG := hp.isUnit
    apply (Matrix.isUnit_iff_isUnit_det (gram Z)).mp hG |>.ne_zero
    simp [hdet, h]
  refine ⟨S, hs, by rw [hdet, Complex.ofReal_re], ?_⟩
  intro A
  rw [energy_gram, energy_trace, Matrix.conjTranspose_mul, hS]
  simp only [Matrix.mul_assoc]

end

end GrassmannGram


namespace GrassmannProfile

open Matrix MeasureTheory MeasureTheory.Measure
open scoped Matrix BigOperators ENNReal
open GrassmannChart GrassmannGram

noncomputable section

private abbrev CM := GrassmannChart.CM

private def jacobianWeight {k : ℕ} (m : ℕ) (A : CM k k) : ℝ≥0∞ :=
  ENNReal.ofReal (Complex.normSq A.det) ^ m

private def standardIntegrand {k : ℕ} (m : ℕ) (A : CM k k) : ℝ≥0∞ :=
  jacobianWeight m A * ENNReal.ofReal (Real.exp (-energy A))

private def chartIntegrand {k m : ℕ} (Z : CM m k) (A : CM k k) : ℝ≥0∞ :=
  jacobianWeight m A * ENNReal.ofReal (Real.exp (-(energy A + energy (Z * A))))

theorem measurable_standardIntegrand {k : ℕ} (m : ℕ) :
    Measurable (standardIntegrand (k := k) m) := by
  change Measurable (fun A : Fin k → Fin k → ℂ =>
    ENNReal.ofReal (Complex.normSq (Matrix.det A)) ^ m *
      ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, Complex.normSq (A i j)))))
  have hd : Continuous (fun A : Fin k → Fin k → ℂ => Matrix.det A) :=
    continuous_id.matrix_det
  have he : Continuous (fun A : Fin k → Fin k → ℂ =>
      ∑ i, ∑ j, Complex.normSq (A i j)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))
  exact ((Complex.continuous_normSq.comp hd).measurable.ennreal_ofReal.pow_const m).mul
    ((Real.continuous_exp.comp he.neg).measurable.ennreal_ofReal)

theorem profile_scale {k m : ℕ} (Z : CM m k) :
    (∫⁻ A, chartIntegrand Z A ∂OMA.S_mo_136801.matrixVolume k k) =
      (ENNReal.ofReal (gram Z).det.re)⁻¹ ^ (k + m) *
        ∫⁻ A, standardIntegrand m A ∂OMA.S_mo_136801.matrixVolume k k := by
  obtain ⟨S, hnS, hd, hE⟩ := gram_factor Z
  let d := ENNReal.ofReal (gram Z).det.re
  have hpos : 0 < (gram Z).det.re := by rw [hd]; exact Complex.normSq_pos.mpr hnS
  have hd' : d = ENNReal.ofReal (Complex.normSq S.det) := congrArg ENNReal.ofReal hd
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hdt : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hJ (A : CM k k) : jacobianWeight m (S * A) = d ^ m * jacobianWeight m A := by
    unfold jacobianWeight
    rw [Matrix.det_mul, map_mul, ENNReal.ofReal_mul (Complex.normSq_nonneg _), mul_pow]
    rw [hd']
  have he (A : CM k k) : chartIntegrand Z A = (d ^ m)⁻¹ * standardIntegrand m (S * A) := by
    rw [chartIntegrand, standardIntegrand, hJ, hE]
    simp only [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hd0) (ENNReal.pow_ne_top hdt), one_mul]
  have hs : Measurable (fun A : CM k k => S * A) := by
    let f : (Fin k → Fin k → ℂ) →ₗ[ℝ] (Fin k → Fin k → ℂ) :=
      (left k k S).restrictScalars ℝ
    exact f.continuous_of_finiteDimensional.measurable
  have hstd : Measurable (standardIntegrand (k := k) m) := measurable_standardIntegrand m
  calc
    _ = (d ^ m)⁻¹ * ∫⁻ A, standardIntegrand m (S * A) ∂OMA.S_mo_136801.matrixVolume k k := by
      simp_rw [he]
      exact lintegral_const_mul _ (hstd.comp hs)
    _ = (d ^ m)⁻¹ * (d ^ k)⁻¹ * ∫⁻ A, standardIntegrand m A ∂OMA.S_mo_136801.matrixVolume k k := by
      rw [← lintegral_map hstd hs, map_left_volume k k S hnS, lintegral_smul_measure]
      have hcoe : ENNReal.ofReal (Complex.normSq S.det ^ k)⁻¹ = (d ^ k)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (pow_pos (Complex.normSq_pos.mpr hnS) _),
          ENNReal.ofReal_pow (Complex.normSq_nonneg _), hd']
      rw [hcoe, mul_assoc, smul_eq_mul]
    _ = _ := by rw [ENNReal.inv_pow, ENNReal.inv_pow, mul_comm (d⁻¹ ^ m), ← pow_add]

end

end GrassmannProfile


namespace OMA.R_mo_136801_R1

open OMA.S_mo_136801 GrassmannProfile GrassmannGram
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped Matrix ENNReal

private noncomputable def normalizer (k m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi ^ (k * (k + m)))⁻¹

private noncomputable def shape {k m : ℕ} (Z : ComplexMatrix m k) : ℝ≥0∞ :=
  (ENNReal.ofReal (gramDet Z))⁻¹ ^ (k + m)

private theorem gram_positive {k m : ℕ} (Z : ComplexMatrix m k) : 0 < gramDet Z := by
  obtain ⟨S, hs, hd, _⟩ := gram_factor Z
  change 0 < (gram Z).det.re
  rw [hd]
  exact Complex.normSq_pos.mpr hs

private theorem shape_ne_zero {k m : ℕ} (Z : ComplexMatrix m k) : shape Z ≠ 0 :=
  pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

private noncomputable def moment (k m : ℕ) : ℝ≥0∞ :=
  normalizer k m * ∫⁻ A, standardIntegrand m A ∂matrixVolume k k

/-- The standard complex Gaussian frame has probability one in the chart with invertible top minor. -/
def H1 : Prop := ∀ (k m : ℕ), 0 < k → 0 < m → IsProbabilityMeasure (haarChart k m)

/-- Fubini and the change of variables `B=ZA` for each invertible upper block `A`.
The complex right-multiplication Jacobian, in real coordinates, is `|det A|^(2m)`. -/
def H2 : Prop := ∀ (k m : ℕ), 0 < k → 0 < m →
  ∀ D : Set (ComplexMatrix m k), MeasurableSet D →
    haarChart k m D = ENNReal.ofReal (Real.pi ^ (k * (k + m)))⁻¹ *
      ∫⁻ Z in D, (∫⁻ A : ComplexMatrix k k,
        ENNReal.ofReal (Complex.normSq A.det) ^ m *
          ENNReal.ofReal (Real.exp (-(OMA.S_mo_136801.energy A + OMA.S_mo_136801.energy (Z * A))))
        ∂matrixVolume k k) ∂matrixVolume m k

theorem main : H1 → H2 → type_of% @OMA.S_mo_136801.main := by
  intro h₁ h₂ k m hk hm
  have hp := h₁ k m hk hm
  have hd : haarChart k m = (matrixVolume m k).withDensity
      (fun Z => moment k m * shape Z) := by
    apply Measure.ext
    intro D hD
    have he := h₂ k m hk hm D hD
    change haarChart k m D = normalizer k m *
      ∫⁻ Z in D, (∫⁻ A, chartIntegrand Z A ∂matrixVolume k k) ∂matrixVolume m k at he
    have hn : normalizer k m ≠ ∞ := ENNReal.ofReal_ne_top
    rw [he, withDensity_apply _ hD, ← lintegral_const_mul' _ _ hn]
    apply lintegral_congr
    intro Z
    rw [profile_scale]
    change _ = normalizer k m * (∫⁻ A, standardIntegrand m A ∂matrixVolume k k) *
      (ENNReal.ofReal (gram Z).det.re)⁻¹ ^ (k+m)
    ac_rfl
  have hzero : moment k m ≠ 0 := by
    intro hz
    have h := congrArg (fun μ : Measure (ComplexMatrix m k) => μ univ) hd
    simp [hz, hp.measure_univ] at h
  have hμ : matrixVolume m k univ ≠ 0 := by
    intro hz
    have h := congrArg (fun μ : Measure (ComplexMatrix m k) => μ univ) hd
    simp [measure_univ_eq_zero.mp hz, hp.measure_univ] at h
  have htop : moment k m ≠ ∞ := by
    intro ht
    have he := congrArg (fun μ : Measure (ComplexMatrix m k) => μ univ) hd
    change haarChart k m univ = (matrixVolume m k).withDensity
      (fun Z => moment k m * shape Z) univ at he
    rw [hp.measure_univ, withDensity_apply _ MeasurableSet.univ, restrict_univ] at he
    simp only [ht, ENNReal.top_mul (shape_ne_zero _), lintegral_const,
      ENNReal.top_mul hμ] at he
    exact ENNReal.one_ne_top he
  refine ⟨(moment k m).toReal, ENNReal.toReal_pos hzero htop, hp, ?_⟩
  rw [hd]
  congr 1
  funext Z
  rw [ENNReal.ofReal_div_of_pos (pow_pos (gram_positive Z) _), ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_pow (gram_positive Z).le, div_eq_mul_inv, ENNReal.inv_pow]
  rfl

end OMA.R_mo_136801_R1
