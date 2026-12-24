import OMAStatements.S_oeis_a135925
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a135925.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  let Q : ℚ⟦X⟧ := -16*X + 184*X^2 - 720*X^3 + 1016*X^4 - 72*X^5 - 640*X^6 + 72*X^7 + 48*X^8
  have hD : G = 16*X - 216*X^2 + 1056*X^3 - 2152*X^4 + 1240*X^5 + 1024*X^6 - 824*X^7 - 160*X^8 + 16*X^9 + Q*S := by
    dsimp [Q]
    linear_combination (1)*h2 + (-1 + 24*X - 161*X^2 + 405*X^3 - 306*X^4 - 165*X^5 + 188*X^6 + 32*X^7 + (2 - 24*X + 94*X^2 - 134*X^3 + 20*X^4 + 70*X^5 - 12*X^6)*S + (-1 + 8*X - 21*X^2 + 17*X^3 + 6*X^4 - 9*X^5)*S^2)*h1
  have htwo : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by
    simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h
  have eS := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at eS
  have hS : (1-4*X)*d⁄dX ℚ S = -2*S :=
    mul_left_cancel₀ htwo (by linear_combination S*eS - 2*d⁄dX ℚ S*h1)
  have eS' := congrArg (d⁄dX ℚ) hS
  simp [Derivation.leibniz, z] at eS'
  have hS' : (1-4*X)^2 * (d⁄dX ℚ) (d⁄dX ℚ S) = -4*S := by
    linear_combination (1-4*X)*eS' + 2*hS
  have eG := congrArg (d⁄dX ℚ) hD
  have eG' := congrArg (d⁄dX ℚ) eG
  let A : ℚ⟦X⟧ := 30715031990396*X^2 - 291262905844111*X^3 + 805570866653979*X^4 - 393057731655406*X^5 - 539125155360312*X^6
  let B : ℚ⟦X⟧ := -402839205741004*X + 3871921961915520*X^2 - 10908349380844896*X^3 + 5543128323534662*X^4 + 7817032085282484*X^5
  let C₀ : ℚ⟦X⟧ := 402839205741004 - 8480945375678382*X + 34105003812730494*X^2 - 22430197569055514*X^3 - 32075544070681224*X^4
  have h : (d⁄dX ℚ) (d⁄dX ℚ G)*A + d⁄dX ℚ G*B + G*C₀ = 17483921103890240*X^6 - 96203187527862528*X^7 + 26860851665524032*X^8 + 267411638401515712*X^9 + 107522236010828544*X^10 - 82029355854002112*X^11 - 56627815207112768*X^12 - 8628263825301312*X^13 := by
    refine mul_left_cancel₀ (a := (1-4*X)^2) (pow_ne_zero _ fun h => ?_) ?_
    · simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h
    linear_combination (norm := (dsimp [A, B, C₀, Q]; simp [Derivation.leibniz,
      Derivation.leibniz_pow, z]; ring))
      (1-4*X)^2*(A*eG' + B*eG + C₀*hD) + (1-4*X)*(2*A*d⁄dX ℚ Q+B*Q)*hS + A*Q*hS'
  dsimp [A, B, C₀] at h
  have h := congrArg (coeff (m+14)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
