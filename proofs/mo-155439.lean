import OMAStatements.S_mo_155439
import Mathlib

-- Problem: mo-155439
-- Upstream: https://mathoverflow.net/questions/155439
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_155439
open OMA.S_mo_155439 Polynomial WeierstrassCurve

lemma eqn (W : Affine ℚ) (i : RatFunc ℚ →+* CurveField model) (y : CurveField model) :
    (equation W).eval₂ i y =
    y^2 + (i (RatFunc.C W.a₁) * i RatFunc.X + i (RatFunc.C W.a₃)) * y -
    (i RatFunc.X ^ 3 + i (RatFunc.C W.a₂) * i RatFunc.X ^ 2 +
      i (RatFunc.C W.a₄) * i RatFunc.X + i (RatFunc.C W.a₆)) := by
  simp [equation, Affine.polynomial, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]

lemma simplifySource (i : RatFunc ℚ →+* CurveField model) (y : CurveField model)
    (h : (equation model).eval₂ i y = 0) :
    y^2-y = i RatFunc.X ^3-i RatFunc.X ^2-10*i RatFunc.X-20 := by
  rw [eqn] at h
  norm_num [model, map_ofNat] at h
  linear_combination h

lemma source :
    yCoord model ^ 2 - yCoord model =
    xCoord model ^ 3 - xCoord model ^ 2 - 10*xCoord model - 20 := by
  exact simplifySource (algebraMap (RatFunc ℚ) (CurveField model)) _ (AdjoinRoot.eval₂_root _)

lemma identity {K : Type} [Field K] (z : K) (h : z-5 ≠ 0) (k : z-16 ≠ 0) :
    (4*(z^3-z^2-10*z-20)+1)*mapXDerivative z ^ 2 =
    4*(mapX z ^ 3 - mapX z ^ 2 - 7820*mapX z - 263580)+1 := by
  unfold mapXDerivative mapX
  field_simp
  ring

lemma poles (n : ℕ) : (RatFunc.X : RatFunc ℚ) - n ≠ 0 := by
  intro e
  have h := RatFunc.algebraMap_injective ℚ (a₁ := (X : ℚ[X]) - n) (a₂ := 0)
  have he := h (by simpa [RatFunc.algebraMap_X] using e)
  simpa using congrArg (fun p : ℚ[X] => p.coeff 1) he

noncomputable section
local instance ratAlg : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
lemma transX : Transcendental ℚ (mapX (RatFunc.X : RatFunc ℚ)) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  have h : (RatFunc.X : RatFunc ℚ) - 5 ≠ 0 := by simpa using poles 5
  have k : (RatFunc.X : RatFunc ℚ) - 16 ≠ 0 := by simpa using poles 16
  let p : ℚ[X] := (X-C c)*(X-5)^2*(X-16)^2 + 110*(X-5)*(X-16)^2 +
    121*(X-16)^2 + 1452*(X-5)^2*(X-16) + 14641*(X-5)^2
  have hp : p = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [p, map_zero, map_add, map_sub, map_pow, map_mul, map_ofNat, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    unfold mapX at hc
    field_simp at hc
    linear_combination hc
  have := congrArg (eval (5 : ℚ)) hp
  norm_num [p] at this

lemma denom : jDenominator (xCoord model) (yCoord model) ≠ 0 := by
  have ht : Transcendental ℚ (xCoord model) := by
    unfold xCoord
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc ℚ) (CurveField model)).injective]
    exact RatFunc.transcendental_X
  let z := xCoord model
  let w := yCoord model
  have aux (a b : ℚ[X]) (hne : eval 0 a ^ 2 + eval 0 a * eval 0 b +
      20 * eval 0 b ^ 2 ≠ 0) : aeval z a + aeval z b * w ≠ 0 := by
    intro he
    let p := a^2+a*b-b^2*(X^3-X^2-10*X-20)
    have hp : p = 0 := by
      apply transcendental_iff_injective.mp ht
      change aeval z p = aeval z (0 : ℚ[X])
      simp [p, map_ofNat]
      have hs : w^2-w = z^3-z^2-10*z-20 := source
      rw [← hs]
      linear_combination (aeval z a + aeval z b - aeval z b * w) * he
    apply hne
    simpa [p, mul_comm] using congrArg (eval (0 : ℚ)) hp
  unfold jDenominator
  apply mul_ne_zero
  · have h := aux (-5*X+19) 1 (by norm_num)
    simp [map_ofNat, z, w] at h
    convert h using 1
    ring
  · apply pow_ne_zero
    have h := aux (4*X^2-29*X+51) (4-X) (by norm_num)
    simp [map_ofNat, z, w] at h
    convert h using 1
    ring

lemma baseMap : ∃ i : RatFunc ℚ →+* CurveField model, i RatFunc.X = mapX (xCoord model) := by
  let f := mapX (RatFunc.X : RatFunc ℚ)
  let e := RatFunc.algEquivOfTranscendental f transX
  let j := algebraMap (RatFunc ℚ) (CurveField model)
  refine ⟨j.comp ((IntermediateField.adjoin ℚ {f}).subtype.comp e.toRingHom), ?_⟩
  change j (↑(e RatFunc.X) : RatFunc ℚ) = _
  rw [show (↑(e RatFunc.X) : RatFunc ℚ) = f from RatFunc.algEquivOfTranscendental_X f transX]
  simp [f, mapX, xCoord, j, map_ofNat]

lemma imageEq (i : RatFunc ℚ →+* CurveField model) (hi : i RatFunc.X = mapX (xCoord model)) :
    (equation target).eval₂ i (mapY (xCoord model) (yCoord model)) = 0 := by
  rw [eqn, hi]
  norm_num [target, map_ofNat]
  have hn (n : ℕ) : xCoord model - n ≠ 0 := by
    have h := (algebraMap (RatFunc ℚ) (CurveField model)).injective.ne (poles n)
    simpa [xCoord] using h
  have h := identity (xCoord model) (by simpa using hn 5) (by simpa using hn 16)
  rw [← source] at h
  have : CharZero (CurveField model) := charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) (CurveField model)).injective
  unfold mapY
  linear_combination h / 4

end
end OMA.Aux_mo_155439

open OMA.S_mo_155439 OMA.Aux_mo_155439

theorem OMA.solution : type_of% @OMA.S_mo_155439.main := by
  obtain ⟨i, hi⟩ := baseMap
  have h := imageEq i hi
  refine ⟨denom, (AdjoinRoot.lift i _ h).toRatAlgHom, ?_, ?_⟩
  · exact (AdjoinRoot.lift_of h).trans hi
  · exact AdjoinRoot.lift_root h
