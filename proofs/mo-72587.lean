import OMAStatements.S_mo_72587
import Mathlib

-- Problem: mo-72587
-- Upstream: https://mathoverflow.net/questions/72587
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_72587
open OMA.S_mo_72587 Real
open scoped ContDiff

noncomputable def G : PlaneLieGroup where
  mul p q := (p.1 + q.1, p.2 + exp p.1 * q.2)
  inv p := (-p.1, -exp (-p.1) * p.2)
  one := (0,0)
  assoc p q r := by simp [exp_add]; ring_nf; trivial
  one_mul p := by simp
  mul_one p := by simp
  inv_mul p := by simp
  mul_inv p := by
    simp [← mul_assoc, ← exp_add]
  smooth_mul := by fun_prop
  smooth_inv := by fun_prop

lemma left (p q v : Plane) :
    fderiv ℝ (G.mul p) q v = (v.1, exp p.1 * v.2) := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add p.1).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_smul (exp p.1) |>.const_add p.2)
  exact congrArg (fun A : Plane →L[ℝ] Plane => A v) h.fderiv

lemma right (p q v : Plane) :
    fderiv ℝ (fun r => G.mul r q) p v =
      (v.1, v.2 + q.2 * (exp p.1 * v.1)) := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const q.1).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).exp.mul (hasFDerivAt_const q.2 p)))
  have he : fderiv ℝ (fun r => G.mul r q) p = _ := h.fderiv
  rw [he]
  simp

noncomputable def B : MultiplicativeBivector G where
  coeff p := exp p.1 - 1
  smooth_coeff := by fun_prop
  multiplicative p q := by
    unfold determinant
    rw [left, left, right, right]
    simp [G, e₁, e₂, exp_add]
    ring

noncomputable def A : OneForm := fun p => exp (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma invA : SmoothLeftInvariant G A := by
  refine ⟨?_, ?_, fun p q v => ?_⟩
  · simp [A, e₁]
    fun_prop
  · simp [A, e₂]
    fun_prop
  · rw [left]
    simp [A, G, ← mul_assoc, ← exp_add]

lemma incomplete : ¬ OMA.S_mo_72587.Complete (fun p => sharp (B.coeff p) (A p)) := by
  intro h
  obtain ⟨c, hc, hd⟩ := h (log (1/2), 0)
  let f := fun t => exp t * (exp (c t).1 - 1)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hx : HasDerivAt (fun s => (c s).1)
        (-(exp (c t).1 - 1) * exp (-(c t).1)) t := by
      simpa [sharp, B, A, e₂, Function.comp_def] using
        (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hd t)
    convert (Real.hasDerivAt_exp t).mul (hx.exp.sub_const 1) using 1 <;> try rfl
    rw [exp_neg]
    field_simp
    ring
  have he := is_const_of_deriv_eq_zero (f := f) (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) 0 (log (1/2))
  simp only [f, hc, exp_zero, one_mul, Real.exp_log (by norm_num : (0:ℝ) < 1/2)] at he
  linarith [exp_pos (c (log (1/2))).1]

lemma nonham : ¬ Hamiltonian B (fun p => sharp (B.coeff p) (A p)) := by
  rintro ⟨H, hs, h⟩
  let p : Plane := (1,0)
  have he : fderiv ℝ H =ᶠ[nhds p] A := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < p.1 by norm_num [p]))] with q hq
    have hn : B.coeff q ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_exp_iff.mpr hq))
    have h₁ := mul_left_cancel₀ hn (congrArg Prod.snd (h q))
    have h₂ := mul_left_cancel₀ (neg_ne_zero.mpr hn) (congrArg Prod.fst (h q))
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • e₁ + v.2 • e₂ := by simp [e₁, e₂]
    rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₁, h₂]
  have sym := (hs.contDiffAt (x := p)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) e₁ e₂
  have da := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg.exp.smul_const
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv
  simp only [Pi.neg_apply] at da
  unfold A at he
  rw [he.fderiv_eq, da] at sym
  simp [e₁, e₂, Real.exp_ne_zero] at sym

end OMA.Aux_mo_72587

open OMA.Aux_mo_72587 in
theorem OMA.solution : type_of% @OMA.S_mo_72587.main := by
  exact ⟨G, B, A, invA, incomplete, nonham⟩
