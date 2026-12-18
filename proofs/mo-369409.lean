import OMAStatements.S_mo_369409

open OMA.S_mo_369409
open scoped CStarAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_369409.main := by
  intro A _ p q hp hq
  constructor
  · rintro ⟨x, y, hxy, hyx⟩
    have hpp : p * p = p := hp.isIdempotentElem
    have hqq : q * q = q := hq.isIdempotentElem
    have hsP : star p = p := hp.isSelfAdjoint.star_eq
    have hsQ : star q = q := hq.isSelfAdjoint.star_eq
    have hx : x * p = q * x := by rw [← hyx, ← hxy, mul_assoc]
    have hy : y * q = p * y := by rw [← hxy, ← hyx, mul_assoc]
    let X := x * p
    let Y := y * q
    have hXY : X * Y = q := by
      calc
        X * Y = x * ((p * y) * q) := by simp only [X, Y, mul_assoc]
        _ = x * ((y * q) * q) := by rw [← hy]
        _ = q := by rw [mul_assoc y, hqq, ← mul_assoc, hxy, hqq]
    have hYX : Y * X = p := by
      calc
        Y * X = y * ((q * x) * p) := by simp only [X, Y, mul_assoc]
        _ = y * ((x * p) * p) := by rw [← hx]
        _ = p := by rw [mul_assoc x, hpp, ← mul_assoc, hyx, hpp]
    have hYq : Y * q = Y := by simp only [Y, mul_assoc, hqq]
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    let b := Y * star Y
    let c := star X * X
    have hbc : b * c = p := by
      calc
        b * c = Y * (star (X * Y) * X) := by simp only [b, c, star_mul, mul_assoc]
        _ = p := by rw [hXY, hsQ, ← mul_assoc, hYq, hYX]
    have hcb : c * b = p := by
      simpa only [b, c, star_mul, star_star, hsP] using congrArg star hbc
    have hcomm : Commute b c := hbc.trans hcb.symm
    let s := CFC.sqrt b
    have hs : s * s = b := CFC.sqrt_mul_sqrt_self b (mul_star_self_nonneg Y)
    have hss : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)).star_eq
    have hsc : s * c = c * s := hcomm.cfcₙ_nnreal NNReal.sqrt
    refine ⟨X * s, ?_, ?_⟩
    · calc
        star (X * s) * (X * s) = s * c * s := by simp only [star_mul, hss, c, mul_assoc]
        _ = c * b := by rw [hsc, mul_assoc, hs]
        _ = p := hcb
    · calc
        (X * s) * star (X * s) = X * (s * s) * star X := by simp only [star_mul, hss, mul_assoc]
        _ = X * b * star X := by rw [hs]
        _ = (X * Y) * star (X * Y) := by simp only [b, star_mul, mul_assoc]
        _ = q := by rw [hXY, hsQ, hqq]
  · rintro ⟨v, hvp, hvq⟩
    exact ⟨v, star v, hvq, hvp⟩
