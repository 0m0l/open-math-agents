import OMAStatements.S_mo_304781
import Mathlib

-- Problem: mo-304781
-- Upstream: https://mathoverflow.net/questions/304781
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_304781

theorem OMA.solution : type_of% @OMA.S_mo_304781.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ L ha hb hc
    simp only [frickePoly, lambdaToTrace]
    field_simp
    ring
  · intro L ha hb hc
    simp only [lambdaToTrace]
    refine ⟨(lt_div_iff₀ (mul_pos hb hc)).2 ?_, (lt_div_iff₀ (mul_pos hc ha)).2 ?_,
      (lt_div_iff₀ (mul_pos ha hb)).2 ?_⟩
    · nlinarith [sq_nonneg (L.b - L.c)]
    · nlinarith [sq_nonneg (L.c - L.a)]
    · nlinarith [sq_nonneg (L.a - L.b)]
  · intro F _ L ha hb hc hd hs
    have hd2 : L.b ^ 2 + L.c ^ 2 ≠ 0 := by simpa only [sq] using hd
    have hx : (lambdaToTrace L).x ≠ 0 := div_ne_zero hs (mul_ne_zero hb hc)
    have he : (lambdaToTrace L).y * (lambdaToTrace L).y +
        (lambdaToTrace L).z * (lambdaToTrace L).z ≠ 0 := by
      simp only [lambdaToTrace]
      field_simp
      have hs2 : L.a ^ 2 + L.b ^ 2 + L.c ^ 2 ≠ 0 := by simpa only [sq] using hs
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs2) hd2)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)) (pow_ne_zero 2 hc))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mutateA1, lambdaToTrace, mutateT1, TraceTriple.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    · exact mul_div_cancel₀ _ hx
    · simp only [mutateT1, lambdaToTrace]
      field_simp
      ring
    · cases L
      simp only [mutateA1, LambdaTriple.mk.injEq, and_true]
      simp only at ha hd hd2
      field_simp
    · unfold mutateT1
      simp only [div_div_eq_mul_div, mul_div_cancel_left₀ _ he]
  · intro F _ L ha hb hc
    simp only [shearFromLambda, lambdaToTrace]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro F _ T h
    unfold frickePoly at h
    constructor
    · simp only [frickePoly, dehnTwist1]
      linear_combination h
    · intro hy
      simp only [dehnTwist1, TraceTriple.mk.injEq, true_and]
      apply (eq_div_iff hy).2
      linear_combination -h
  · intro F _ L ha hb hd
    have hd2 : L.b ^ 2 + L.c ^ 2 ≠ 0 := by simpa only [sq] using hd
    simp only [mutateA1, mutateA2]
    field_simp
    ring
