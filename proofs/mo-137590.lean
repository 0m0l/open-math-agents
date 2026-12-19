import OMAStatements.S_mo_137590
import Mathlib

namespace OMA.Aux137590

open MeasureTheory OMA.S_mo_137590
open scoped Interval Matrix Matrix.Norms.Elementwise

theorem coeff_cont {n : ℕ} (u : V → M n) (hu : ContDiff ℝ ⊤ u) (hdet : ∀ s, (u s).det = 1) :
    Continuous (coeff u) := by
  have hinv : Continuous (fun s => (u s)⁻¹) := by
    have e : (fun s => (u s)⁻¹) = fun s => (u s).adjugate := by
      funext s
      rw [Matrix.inv_def, hdet s, Ring.inverse_one, one_smul]
    rw [e]
    exact hu.continuous.matrix_adjugate
  have hfd : ∀ v : V, Continuous (fun s => (u s)⁻¹ * (fderiv ℝ u s v)) := fun v =>
    hinv.matrix_mul ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have a := hfd (1, 0, 0)
  have b := hfd (0, 1, 0)
  have c := hfd (0, 0, 1)
  unfold coeff
  have x1 := (a.matrix_mul b).matrix_mul c
  have x2 := (b.matrix_mul c).matrix_mul a
  have x3 := (c.matrix_mul a).matrix_mul b
  have x4 := (a.matrix_mul c).matrix_mul b
  have x5 := (b.matrix_mul a).matrix_mul c
  have x6 := (c.matrix_mul b).matrix_mul a
  have x7 := ((((x1.add x2).add x3).sub x4).sub x5).sub x6
  exact Continuous.matrix_trace x7

end OMA.Aux137590

open MeasureTheory OMA.S_mo_137590 OMA.Aux137590 in
open scoped Interval Matrix Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu hJ
  have hc : Continuous (coeff u) := coeff_cont u hu (fun s => (hJ s).2)
  refine ⟨?_, ?_, ?_⟩
  · show Continuous (fun s : V => ∫ r in (0 : ℝ)..s.1, coeff u (r, s.2))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (s : V) (r : ℝ) => coeff u (r, s.2))
      (hc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst
  · intro t z
    exact ((hc.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt 0
      t).hasDerivAt
  · simp [F, H]
