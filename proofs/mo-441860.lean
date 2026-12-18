import OMAStatements.S_mo_441860
import Mathlib

open OMA.S_mo_441860

theorem OMA.solution : type_of% @OMA.S_mo_441860.main := by
  intro p _ hp2 ξ
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχdef
  set ψ' : AddChar (ZMod p) ℂ := (ZMod.stdAddChar (N := p)).mulShift (-ξ) with hψdef
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hχ1 : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr (quadraticChar_ne_one hF)
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic _).comp _
  have hterm : ∀ x : ZMod p, fLeg p x * ZMod.stdAddChar (-(ξ * x))
      = χ x * ψ' x + (if x = 0 then 1 else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [fLeg, χ]
    · simp only [fLeg, hx, if_false, add_zero, χ, ψ', MulChar.ringHomComp_apply, AddChar.mulShift_apply,
        eq_intCast]
      congr 2; ring
  have hsum : ∑ x : ZMod p, fLeg p x * ZMod.stdAddChar (-(ξ * x)) = gaussSum χ ψ' + 1 := by
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [gaussSum]
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  by_cases hξ : ξ = 0
  · have : gaussSum χ ψ' = 0 := by
      simp only [gaussSum, ψ', hξ, neg_zero, AddChar.mulShift_apply, zero_mul, AddChar.map_zero_eq_one, mul_one]
      exact MulChar.sum_eq_zero_of_ne_one hχ1
    rw [this, norm_zero]; exact Real.sqrt_nonneg _
  · have hprim : ψ'.IsPrimitive :=
      AddChar.IsPrimitive.of_ne_one ((ZMod.isPrimitive_stdAddChar p) (neg_ne_zero.mpr hξ))
    have hsq := gaussSum_sq hχ1 hχ2 hprim
    have hn1 : ‖χ (-1)‖ = 1 := by
      have h := quadraticChar_dichotomy (F := ZMod p) (a := -1) (neg_ne_zero.mpr one_ne_zero)
      simp only [χ, MulChar.ringHomComp_apply, eq_intCast]
      rcases h with h | h <;> rw [h] <;> simp
    have hn : ‖gaussSum χ ψ'‖ ^ 2 = p := by
      rw [← norm_pow, hsq, norm_mul, hn1, one_mul, ZMod.card]; simp
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
