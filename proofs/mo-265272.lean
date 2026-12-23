import OMAStatements.S_mo_265272
import Mathlib

-- Problem: mo-265272
-- Upstream: https://mathoverflow.net/questions/265272
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


open OMA.S_mo_265272

theorem OMA.solution : type_of% @OMA.S_mo_265272.main := by
  intro d u p q z lap
  have hm : m u ≠ 0 := by unfold m; positivity
  have mom : ∀ e, px d e u p q z = p ∧ py d e u p q z = q := by
    intro e
    unfold px py L
    constructor
    · convert (((((hasDerivAt_id' p).fun_pow 2).add_const (q^2)).div_const 2).sub_const
        (2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u) |>.add_const
        (z*((d.ax + d.by' - m u*d.Hx)^2 + (d.bx - d.ay - m u*d.Hy)^2))).deriv using 1
      norm_num
    · convert (((((hasDerivAt_id' q).fun_pow 2).const_add (p^2)).div_const 2).sub_const
        (2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u) |>.add_const
        (z*((d.ax + d.by' - m u*d.Hx)^2 + (d.bx - d.ay - m u*d.Hy)^2))).deriv using 1
      norm_num
  have hz : deriv (L d 1 u p q) z = 0 ↔ codazzi d u := by
    have h := ((hasDerivAt_id' z).mul_const
      ((d.ax + d.by' - m u*d.Hx)^2 + (d.bx - d.ay - m u*d.Hy)^2)).const_add
      ((p^2+q^2)/2 - (2*m u*d.H^2 + 1*2*(d.a^2+d.b^2)/m u))
    change HasDerivAt (L d 1 u p q) _ z at h
    rw [h.deriv, one_mul, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp only [codazzi, sq_eq_zero_iff, sub_eq_zero]
  have du (e t : ℝ) (ht : codazzi d u ∨ t = 0) :
      deriv (fun r => L d e r p q t) u =
        -(2*m u*d.H^2) + e*2*(d.a^2+d.b^2)/m u := by
    have dm : HasDerivAt m (m u) u := (Real.hasDerivAt_exp u).const_mul 4
    have h := ((((dm.const_mul 2).mul_const (d.H^2)).fun_add
      ((hasDerivAt_const u (e*2*(d.a^2+d.b^2))).fun_div dm hm)).const_sub
      ((p^2+q^2)/2)).fun_add
      (((((dm.mul_const d.Hx).const_sub (d.ax+d.by')).fun_pow 2).fun_add
        (((dm.mul_const d.Hy).const_sub (d.bx-d.ay)).fun_pow 2)).const_mul t)
    change HasDerivAt (fun r => L d e r p q t) _ u at h
    rw [h.deriv]
    rcases ht with ⟨ha,hb⟩ | rfl
    · rw [ha,hb]
      field_simp
      ring
    · field_simp
      ring
  refine ⟨mom, ?_, ?_, ?_⟩
  · rw [hz]
    apply and_congr_left
    intro hc
    rw [du 1 z (.inl hc)]
    unfold detS
    field_simp
    constructor <;> intro h <;> linarith
  · intro hc
    have hl (e : ℝ) : L d e u p q z =
        (p^2+q^2)/2 - (2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u) := by
      unfold L
      rcases hc with ⟨ha,hb⟩ | h
      · simp [ha,hb]
      · simp [h]
    have aux (e W : ℝ) (hw : L d e u p q z = m u*(2*spinSq u p q - W)) :
        meaning d e u p q z W := by
      refine ⟨hw, fun X Y => ?_⟩
      unfold stress
      rw [(mom e).1, (mom e).2, hw]
      unfold spinSq
      field_simp
      ring
    constructor
    · apply aux
      rw [hl]
      unfold shapeSq spinSq
      field_simp
      ring
    · apply aux
      rw [hl]
      unfold detS spinSq
      field_simp
      ring
  · intro A2 hH hA e
    rw [du e 0 (.inr rfl), hH, hA, Real.exp_neg]
    unfold m
    field_simp
    constructor <;> intro h <;> linarith
