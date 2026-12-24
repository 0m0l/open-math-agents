import OMAStatements.S_mo_422802

open OMA.S_mo_422802

namespace OMA.GaugeProof

private theorem partialD_hasFDerivAt {d : ℕ} {χ : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (h : DifferentiableAt ℝ (fderiv ℝ χ) x) (ν : Fin d) :
    HasFDerivAt (partialD ν χ)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single ν 1)).comp
        (fderiv ℝ (fderiv ℝ χ) x)) x := by
  unfold partialD
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single ν 1)).hasFDerivAt.comp x h.hasFDerivAt

end OMA.GaugeProof

theorem OMA.solution : type_of% @OMA.S_mo_422802.main := by
  intro d A χ hA hχ μ ν x
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiable_one.differentiableAt
  have hsym : IsSymmSndFDerivAt ℝ χ x :=
    hχ.contDiffAt.isSymmSndFDerivAt (by simp)
  have hg (i j : Fin d) :
      partialD i (gaugeTransform A χ j) x =
        partialD i (A j) x +
          fderiv ℝ (fderiv ℝ χ) x (Pi.single i 1) (Pi.single j 1) := by
    have hAj := (hA j).differentiable_one.differentiableAt (x := x)
    have hχj := OMA.GaugeProof.partialD_hasFDerivAt hd j
    change fderiv ℝ (A j + partialD j χ) x (Pi.single i 1) = _
    rw [fderiv_add hAj hχj.differentiableAt, hχj.fderiv]
    rfl
  constructor
  · rw [fieldStrength, hg μ ν, hg ν μ, hsym (Pi.single μ 1) (Pi.single ν 1)]
    unfold fieldStrength
    ring
  · unfold fieldStrength
    ring
