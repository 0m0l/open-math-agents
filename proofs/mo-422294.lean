import OMAStatements.S_mo_422294
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp

open Complex OMA.S_mo_422294

theorem OMA.solution : type_of% @OMA.S_mo_422294.main := by
  constructor
  · intro V E u v hu hv du dv
    have hw (x : ℝ) : HasDerivAt (wronskian u v) 0 x := by
      convert! ((hu x).hasDerivAt.mul (dv x)).sub
        ((du x).mul (hv x).hasDerivAt) using 1
      ring
    exact is_const_of_deriv_eq_zero (fun x => (hw x).differentiableAt)
      (fun x => (hw x).deriv)
  · intro V E hE hV k l R T f g
    have hk : 0 < k := Real.sqrt_pos.2 hE
    have hl : 0 < l := Real.sqrt_pos.2 (sub_pos.mpr hV)
    have hs := add_pos hk hl
    have hR : 1 + R = T := by
      unfold R T
      field_simp
      ring
    have hT : k - R * k = T * l := by
      unfold R T
      field_simp
      ring
    let a := I * (k : ℂ)
    let b := I * (l : ℂ)
    have ha : a ^ 2 = -(E : ℂ) := by
      unfold a k
      rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hE.le, neg_one_mul]
    have hb : b ^ 2 = (V : ℂ) - E := by
      unfold b l
      rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hV.le), ofReal_sub]
      ring
    have lin (c : ℂ) (x : ℝ) : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using ((hasDerivAt_id' (x : ℂ)).const_mul c).comp_ofReal
    have df : deriv f = fun x : ℝ =>
        exp (a * x) * a + R * (exp (-(a * x)) * (-a)) := by
      funext x
      exact ((lin a x).cexp.add (((lin a x).neg.cexp).const_mul (R : ℂ))).deriv
    have dg : deriv g = fun x : ℝ => (T : ℂ) * (exp (b * x) * b) := by
      funext x
      exact ((lin b x).cexp.const_mul (T : ℂ)).deriv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [df, ← ha]
      convert! ((lin a x).cexp.mul_const a).add
        ((((lin a x).neg.cexp).mul_const (-a)).const_mul (R : ℂ)) using 1
      change a ^ 2 * (exp (a * x) + (R : ℂ) * exp (-(a * x))) = _
      simp only [Pi.neg_apply]
      ring
    · intro x
      rw [dg, ← hb]
      convert! (((lin b x).cexp.mul_const b).const_mul (T : ℂ)) using 1
      change b ^ 2 * ((T : ℂ) * exp (b * x)) = _
      ring
    · simp [f, g, ← hR]
    · rw [df, dg]
      simp [a, b]
      have ht := congrArg Complex.ofReal hT
      push_cast at ht
      calc
        _ = I * ((k : ℂ) - R * (k : ℂ)) := by ring
        _ = _ := by rw [ht]; ring
    · unfold R T
      field_simp
      ring
