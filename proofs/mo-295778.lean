import OMAStatements.S_mo_295778
import Mathlib

/-!
Multiply each direction by its linear divisor and differentiate twice.
At a critical point the resulting equations give the interpolation values
and both derivatives. The third derivative terms cancel in the variation.
-/

open Polynomial OMA.S_mo_295778 in
theorem OMA.solution : type_of% @OMA.S_mo_295778.main := by
  intro n hn p _ hp _ q h hq h₂ hinj hh
  let D := fun j => canonicalDirection p (q j)
  have diff : ∀ i j, i ≠ j → q i - q j ≠ 0 := by
    intro i j hij
    exact sub_ne_zero.mpr (fun e => hij (hinj (congrArg (fun z => p.eval z) e)))
  have base (j : Fin n) : (X - C (q j)) * D j =
      C ((p.derivative.derivative.eval (q j))⁻¹) * p.derivative := by
    have e : (X - C (q j)) * (p.derivative /ₘ (X - C (q j))) = p.derivative :=
      mul_divByMonic_eq_iff_isRoot.mpr (hq j)
    unfold D canonicalDirection
    rw [mul_left_comm, e]
  have one (j : Fin n) : D j + (X - C (q j)) * (D j).derivative =
      C ((p.derivative.derivative.eval (q j))⁻¹) * p.derivative.derivative := by
    have e := congrArg (derivative (R := ℂ)) (base j)
    rw [derivative_C_mul, derivative_mul, derivative_X_sub_C, one_mul] at e
    exact e
  have val (i j : Fin n) : (D j).eval (q i) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst i
      have e := congrArg (eval (q j)) (one j)
      simpa [h₂ j] using e
    · rw [if_neg hij]
      apply (mul_eq_zero.mp (show (q i - q j) * (D j).eval (q i) = 0 from by
        simpa [hq i] using congrArg (eval (q i)) (base j))).resolve_left (diff i j hij)
  constructor
  · intro j
    refine ⟨lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_, fun i => val i j⟩
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    have := natDegree_derivative_le p
    omega
  intro i j
  unfold deformationMatrix
  split
  · rfl
  next hij =>
    have hd := diff i j hij
    have ha := h₂ i
    have hb : h j ≠ 0 := by
      intro hz
      have e := hh j
      simp [hz] at e
      exact h₂ j e.symm
    have e := congrArg (eval (q i)) (one j)
    rw [eval_add, val, if_neg hij, zero_add, eval_mul, eval_sub, eval_X, eval_C,
      eval_mul, eval_C, ← hh j] at e
    have f := congrArg (derivative (R := ℂ)) (one j)
    rw [map_add, derivative_C_mul, derivative_mul, derivative_X_sub_C, one_mul] at f
    have g := congrArg (eval (q i)) f
    rw [eval_add, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_mul, eval_C,
      ← hh j] at g
    have u := (eq_div_iff hd).mpr ((mul_comm _ _).trans e)
    have v := (eq_div_iff hd).mpr ((mul_comm _ _).trans
      (show (q i - q j) * (D j).derivative.derivative.eval (q i) =
        h j ^ 2 * p.derivative.derivative.derivative.eval (q i) -
          2 * (D j).derivative.eval (q i) by linear_combination g))
    unfold frameVariation hessianVariation
    change _ * (-(h i * ((D j).derivative.derivative.eval (q i) -
      p.derivative.derivative.derivative.eval (q i) *
      ((D j).derivative.eval (q i) / p.derivative.derivative.eval (q i)))) /
      (2 * p.derivative.derivative.eval (q i)) / h j) = _
    rw [v, u]
    field_simp
    ring
