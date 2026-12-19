import OMAStatements.S_mo_185670

open OMA.S_mo_185670

namespace OMA.P_mo_185670

noncomputable def conn (a : ℝ) (X Y : ℂ → ℂ) (x : ℂ) : ℂ :=
  fderiv ℝ Y x (X x) + (a * (X x).re) • (Complex.I * Y x)

theorem conn_herm (a : ℝ) : IsHermConn (conn a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    unfold conn
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Y) :=
      hY.fderiv_right (by simp)
    have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x => (X x).re) :=
      Complex.reCLM.contDiff.comp hX
    exact (hd.clm_apply hX).add
      ((contDiff_const.mul hr).smul (contDiff_const.mul hY))
  · intro X X' Y hX hX' hY
    funext x
    simp only [conn, map_add]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring
  · intro f X Y hf hX hY
    funext x
    simp only [conn, map_smul]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring
  · intro X Y Y' hX hY hY'
    funext x
    unfold conn
    rw [fderiv_fun_add (hY.differentiable (by simp) x)
      (hY'.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.add_apply]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring
  · intro f X Y hf hX hY
    funext x
    unfold conn
    rw [fderiv_fun_smul (hf.differentiable (by simp) x)
      (hY.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring
  · intro X Y Z hX hY hZ x
    rw [fderiv_inner_apply ℝ (hY.differentiable (by simp) x)
      (hZ.differentiable (by simp) x)]
    simp [conn, Complex.mul_re, Complex.mul_im] <;> ring
  · intro X Y hX hY
    funext x
    unfold conn
    rw [fderiv_const_mul (hY.differentiable (by simp) x) Complex.I]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring

end OMA.P_mo_185670

open OMA.P_mo_185670

theorem OMA.solution : type_of% @OMA.S_mo_185670.main := by
  refine ⟨conn 1, conn 0, conn_herm 1, conn_herm 0,
    fun _ => 1, fun _ => 1, contDiff_const, contDiff_const, 0, ?_⟩
  intro h
  have hi := congrArg Complex.im h
  simp [potential, conn] at hi
