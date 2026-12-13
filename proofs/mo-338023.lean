import OMAStatements.S_mo_338023

open OMA.S_mo_338023

namespace OMA.Mo338023

noncomputable def act : Bool → ℂ →L[ℝ] ℂ
  | false => ContinuousLinearMap.id ℝ ℂ
  | true => Complex.conjCLE.toContinuousLinearMap

@[simp] lemma act_false (z : ℂ) : act false z = z := rfl

@[simp] lemma act_true (z : ℂ) : act true z = (starRingEnd ℂ) z := rfl

lemma act_xor (a b : Bool) (z : ℂ) :
    act (a ^^ b) z = act a (act b z) := by
  cases a <;> cases b <;> simp

noncomputable def mul (a _b : Bool) (x y : ℂ) : ℂ :=
  x + act a y

noncomputable def inverse (a : Bool) (x : ℂ) : ℂ :=
  -act a x

lemma deriv_left (a b : Bool) (x y : ℂ) :
    fderiv ℝ (mul a b x) y = act a := by
  exact (((act a).hasFDerivAt (x := y)).const_add x).fderiv

lemma deriv_right (a b : Bool) (x y : ℂ) :
    fderiv ℝ (fun t => mul a b t y) x = ContinuousLinearMap.id ℝ ℂ := by
  exact ((hasFDerivAt_id x).add_const (act a y)).fderiv

lemma field_eq (v : ℂ) : field mul v = fun _ => v := by
  funext x
  simp [field, deriv_left]

end OMA.Mo338023

open OMA.Mo338023

theorem OMA.solution : type_of% @OMA.S_mo_338023.main := by
  refine ⟨mul, inverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c x y z
    simp [mul, act_xor, map_add, add_assoc]
  · intro a x
    have h : act a (act a x) = x := by
      cases a <;> simp
    simp [mul, inverse, h]
  · intro a b
    change ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.1 + act a p.2)
    exact contDiff_fst.add ((act a).contDiff.comp contDiff_snd)
  · intro a
    exact (act a).contDiff.neg
  · intro v w
    simp [bracket, field_eq, VectorField.lieBracket]
  · rintro ⟨J, hJ, _, hl, hr⟩
    have hright : Complex.I = J true 0 1 := by
      simpa [deriv_right, mul, hJ] using hr false true 0 0 1
    have hleft : (starRingEnd ℂ) Complex.I = J true 0 1 := by
      simpa [deriv_left, mul, hJ] using hl true false 0 0 1
    have h := congrArg Complex.im (hleft.trans hright.symm)
    norm_num at h
