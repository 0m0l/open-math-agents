import OMAStatements.S_mo_269865

namespace OMA.Schrodinger
open OMA.S_mo_269865 Matrix MeasureTheory
open scoped Matrix
noncomputable section

private def rot (t : ℝ) : G := ⟨!![Real.cos t,Real.sin t;-Real.sin t,Real.cos t],by
  rw [det_fin_two]
  simp
  nlinarith [Real.sin_sq_add_cos_sq t]⟩

private theorem rotZero : rot 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot,Matrix.one_apply]

private theorem rotAdd (t s : ℝ) : rot (t+s) = rot t * rot s := by
  apply Subtype.ext
  change (rot (t+s)).val = (rot t).val * (rot s).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot,Matrix.mul_apply,Fin.sum_univ_two,Real.cos_add,Real.sin_add] <;> ring

private theorem rotPeriod : rot (2*Real.pi) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot,Matrix.one_apply]

private theorem rotTangent (i j : Fin 2) : HasDerivAt (fun t => (rot t).val i j)
    (!![(0:ℝ),1;-1,-0] i j) 0 := by
  fin_cases i <;> fin_cases j
  · simpa [rot] using Real.hasDerivAt_cos 0
  · simpa [rot] using Real.hasDerivAt_sin 0
  · simpa [rot] using! (Real.hasDerivAt_sin 0).neg
  · simpa [rot] using Real.hasDerivAt_cos 0

private theorem groundDer (x : ℝ) :
    HasDerivAt (wave 1) (-(x:ℂ) * wave 1 x) x := by
  have d := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).ofReal_comp
  convert! d using 1
  · funext y; simp [wave]
  · simp [wave]; push_cast; ring
private theorem eigen (x : ℝ) : generator 0 1 (-1) (wave 1) x = Complex.I/2 * wave 1 x := by
  have df : deriv (wave 1) = fun y : ℝ => -(y:ℂ) * wave 1 y := funext fun y => (groundDer y).deriv
  have ddf : deriv (deriv (wave 1)) x = ((x:ℂ)^2-1)*wave 1 x := by
    rw [df]
    have h : HasDerivAt (fun t : ℝ => -(t:ℂ) * wave 1 t) _ x :=
      ((Complex.ofRealCLM.hasDerivAt (x:=x)).neg.mul (groundDer x))
    rw [h.deriv]; simp; ring
  rw [generator,ddf]
  push_cast
  ring

private theorem obstruct (ρ : G →* (H →L[ℂ] H)) (v : H) (nz : v ≠ 0)
    (dh : HasDerivAt (fun t => ρ (rot t) v) ((Complex.I/2) • v) 0) : False := by
  let k : ℂ := Complex.I/2
  let f (t : ℝ) := ρ (rot t) v
  have df (t : ℝ) : HasDerivAt f (k • f t) t := by
    let B := (ρ (rot t)).restrictScalars ℝ
    have h := B.hasFDerivAt.comp_hasDerivAt 0 dh
    have h0 : HasDerivAt (fun s => f (t+s)) (k • f t) 0 := by
      convert! h using 1
      · funext s
        simp [f,B,Function.comp_def,rotAdd,ContinuousLinearMap.mul_apply]
      · simp [B,k,f]
    have h' : HasDerivAt (fun s => f (t+s)) (k • f t) (t-t) := by simpa using h0
    simpa only [add_sub_cancel] using h'.comp_sub_const t t
  let g (t : ℝ) := Complex.exp (-k*(t:ℂ)) • f t
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have h : HasDerivAt (fun t : ℝ => -k*(t:ℂ)) (-k) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (-k)
    have hp := h.cexp.smul (df t)
    simpa only [smul_smul,mul_neg,neg_smul,add_neg_cancel] using! hp
  have eq := is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt)
    (fun t => (dg t).deriv) (2*Real.pi) 0
  have arg : -k*(((2*Real.pi : ℝ):ℂ)) = -((Real.pi : ℂ)*Complex.I) := by dsimp [k]; push_cast; ring
  change Complex.exp (-k*(((2*Real.pi:ℝ):ℂ))) • f (2*Real.pi) = _ at eq
  rw [arg,Complex.exp_neg_pi_mul_I] at eq
  have hv : -v = v := by simpa [g,f,rotPeriod,rotZero] using eq
  exact nz ((smul_eq_zero.mp (show (2:ℂ) • v = 0 by rw [two_smul]; nth_rw 1 [← hv]; exact neg_add_cancel v)).resolve_left (by norm_num))

end
end OMA.Schrodinger

open OMA.S_mo_269865 OMA.Schrodinger MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269865.main) := by
  rintro ⟨ρ,_,_,smooth⟩
  obtain ⟨v,hv,act⟩ := smooth 1
  obtain ⟨w,hw,dw⟩ := act 0 1 (-1)
  have wv : w = (Complex.I/2) • v := by
    apply Lp.ext
    filter_upwards [hw,hv,Lp.coeFn_smul (Complex.I/2) v] with x hx hy hz
    rw [hx,hz]
    change generator 0 1 (-1) (wave 1) x = Complex.I/2 * v x
    rw [hy,eigen]
  have nz : v ≠ 0 := by
    rintro rfl
    have hf : ∀ᵐ x : ℝ ∂volume, False := by
      filter_upwards [hv,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hz
      have ne : wave 1 x ≠ 0 := by simp [wave,Real.exp_ne_zero]
      exact ne (hx.symm.trans hz)
    exact hf.exists.elim (fun _ h => h)
  exact obstruct ρ v nz (wv ▸ dw rot rotZero rotTangent)

