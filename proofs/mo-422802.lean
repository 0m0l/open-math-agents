import OMAStatements.S_mo_422802
import Mathlib.Tactic

open OMA.S_mo_422802 in
theorem OMA.solution : type_of% @OMA.S_mo_422802.main := by
  intro d A χ hA hχ μ ν x
  constructor
  · have hdχ : Differentiable ℝ (fderiv ℝ χ) :=
      (hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have key : ∀ a : Fin d, fderiv ℝ (gaugeTransform A χ a) x =
        fderiv ℝ (A a) x + (fderiv ℝ (fderiv ℝ χ) x).flip (Pi.single a 1) := by
      intro a
      have h1 : HasFDerivAt (A a) (fderiv ℝ (A a) x) x :=
        ((hA a).differentiable (by norm_num) x).hasFDerivAt
      have h2 : HasFDerivAt (fun y => fderiv ℝ χ y (Pi.single a 1))
          ((fderiv ℝ (fderiv ℝ χ) x).flip (Pi.single a 1)) x := by
        have := (hdχ x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single a (1:ℝ)) x)
        simpa using this
      exact (h1.add h2).fderiv
    simp only [fieldStrength, partialD]
    rw [key, key]
    have hsym : IsSymmSndFDerivAt ℝ χ x := hχ.contDiffAt.isSymmSndFDerivAt (by simp)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply]
    rw [hsym.eq (Pi.single ν 1) (Pi.single μ 1)]
    ring
  · simp only [fieldStrength]
    ring
