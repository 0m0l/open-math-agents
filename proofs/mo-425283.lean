import OMAStatements.S_mo_425283

namespace OMA.S_mo_425283

open PowerSeries

private theorem input_unit {R : Type} [CommRing R] (h : PowerSeries R) :
    IsUnit (coeff 1 (reversionInput h)) := by
  change IsUnit (coeff (0 + 1) (X * invOfUnit h 1))
  simp [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit]

private theorem input_const {R : Type} [CommRing R] (h : PowerSeries R) :
    (reversionInput h).constantCoeff = 0 := by simp [reversionInput]

private theorem shifted_inverse {R : Type} [CommRing R] (h : PowerSeries R) :
    X * narayanaTransform h = (reversionInput h).substInvOfIsUnit (input_unit h) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp [coeff_succ_X_mul, narayanaTransform]

private noncomputable def compose {R : Type} [CommRing R] (p q : PowerSeries R) : PowerSeries R :=
  PowerSeries.subst (R := R) (S := R) (τ := Unit) q p

private theorem compose_assoc {R : Type} [CommRing R] (p a b : PowerSeries R)
    (ha : HasSubst a) (hb : HasSubst b) : compose (compose p a) b = compose p (compose a b) :=
  PowerSeries.subst_comp_subst_apply (R := R) (S := R) (T := R) (a := a) (b := b) ha hb p

private theorem compose_X_mul {R : Type} [CommRing R] (p b : PowerSeries R)
    (hb : HasSubst b) : compose (X * p) b = b * compose p b := by
  unfold compose
  rw [subst_mul hb, subst_X hb]

private theorem compose_pow {R : Type} [CommRing R] (p b : PowerSeries R)
    (hb : HasSubst b) (n : ℕ) : compose (p ^ n) b = compose p b ^ n :=
  subst_pow (R := R) (S := R) hb p n

private theorem compose_X {R : Type} [CommRing R] (b : PowerSeries R)
    (hb : HasSubst b) : compose X b = b := subst_X hb

private theorem has_X_mul {R : Type} [CommRing R] (a : PowerSeries R) :
    HasSubst ((X : PowerSeries R) * a) := .of_constantCoeff_zero (by
  change (X * a).constantCoeff = 0
  simp)

private theorem transform_spec {R : Type} [CommRing R] (h : PowerSeries R)
    (hh : h.constantCoeff = 1) (a : PowerSeries R) :
    a = narayanaTransform h ↔ a = compose h (X * a) := by
  let P := reversionInput h
  let Q := P.substInvOfIsUnit (input_unit h)
  let b := X * a
  have hb : HasSubst b := has_X_mul a
  have hP : HasSubst P := .of_constantCoeff_zero (input_const h)
  have hP' : compose P Q = X := subst_substInvOfIsUnit_right P (input_const h) (input_unit h)
  have hQ' : compose Q P = X := subst_substInvOfIsUnit_left P (input_const h) (input_unit h)
  have hinv : invOfUnit h 1 * h = 1 := invOfUnit_mul h 1 (by simpa using hh)
  have hmul : compose (invOfUnit h 1) b * compose h b = 1 := by
    unfold compose
    rw [← subst_mul hb, hinv, ← coe_substAlgHom hb, map_one]
  have hpb : compose P b = b * compose (invOfUnit h 1) b := compose_X_mul _ _ hb
  constructor
  · intro ha
    have hbq : b = Q := by rw [show b = X * a from rfl, ha, shifted_inverse]
    have hb' : b * compose (invOfUnit h 1) b = X := by rw [← hpb, hbq, hP']
    apply X_mul_injective
    change b = X * compose h b
    calc
      b = (b * compose (invOfUnit h 1) b) * compose h b := by rw [mul_assoc, hmul, mul_one]
      _ = _ := by rw [hb']
  · intro ha
    have hb' : compose P b = X := by
      rw [hpb]
      calc
        b * compose (invOfUnit h 1) b = (X * compose h b) * compose (invOfUnit h 1) b :=
          congrArg (fun z => X * z * compose (invOfUnit h 1) b) ha
        _ = X := by rw [mul_assoc, mul_comm (compose h b), hmul, mul_one]
    apply X_mul_injective
    change b = X * narayanaTransform h
    rw [shifted_inverse]
    change b = Q
    calc
      b = compose X b := (compose_X b hb).symm
      _ = compose (compose Q P) b := by rw [hQ']
      _ = compose Q (compose P b) := compose_assoc Q P b hP hb
      _ = Q := by
        rw [hb']
        unfold compose
        rw [← map_algebraMap_eq_subst_X]
        simp

private theorem transform_constant {R : Type} [CommRing R] (h : PowerSeries R) :
    (narayanaTransform h).constantCoeff = 1 := by
  have hu : (input_unit h).unit = 1 := by
    apply Units.ext
    change (↑(input_unit h).unit : R) = 1
    rw [IsUnit.unit_spec]
    change coeff (0 + 1) (X * invOfUnit h 1) = 1
    simp [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit]
  rw [← coeff_zero_eq_constantCoeff, ← coeff_succ_X_mul 0, shifted_inverse]
  change coeff 1 ((reversionInput h).substInvOfIsUnit (input_unit h)) = 1
  rw [coeff_one_substInvOfIsUnit, hu]
  simp

private theorem twice_fixed {R : Type} [CommRing R] (h H J : PowerSeries R)
    (hH : H = compose h (X * H)) (hJ : J = compose H (X * J)) :
    J = compose h (X * J ^ 2) := by
  have hU := has_X_mul J
  calc
    J = compose H (X * J) := hJ
    _ = compose (compose h (X * H)) (X * J) := congrArg (fun p => compose p (X * J)) hH
    _ = compose h (compose (X * H) (X * J)) := compose_assoc h _ _ (has_X_mul H) hU
    _ = compose h (X * J ^ 2) := by
      rw [compose_X_mul H _ hU, ← hJ, mul_assoc, ← pow_two]

private theorem aerate_fixed {R : Type} [CommRing R] (h J : PowerSeries R)
    (hJ : J = compose h (X * J ^ 2)) :
    compose J (X ^ 2) = compose (compose h (X ^ 2)) (X * compose J (X ^ 2)) := by
  have h₂ : HasSubst ((X : PowerSeries R) ^ 2) := .X_pow (by decide : (2 : ℕ) ≠ 0)
  let C := compose J (X ^ 2)
  have hC := has_X_mul C
  have hprod : compose (X * J ^ 2) (X ^ 2) = (X * C) ^ 2 := by
    rw [compose_X_mul (J ^ 2) _ h₂, compose_pow J _ h₂, mul_pow]
  calc
    compose J (X ^ 2) = compose (compose h (X * J ^ 2)) (X ^ 2) :=
      congrArg (fun p => compose p (X ^ 2)) hJ
    _ = compose h (compose (X * J ^ 2) (X ^ 2)) :=
      compose_assoc h _ _ (has_X_mul (J ^ 2)) h₂
    _ = compose h ((X * C) ^ 2) := congrArg (compose h) hprod
    _ = compose (compose h (X ^ 2)) (X * C) := by
      rw [compose_assoc h _ _ h₂ hC, compose_pow X _ hC, compose_X _ hC]

private theorem transform_comp_sq {R : Type} [CommRing R] (h : PowerSeries R)
    (hh : h.constantCoeff = 1) :
    (narayanaTransform (narayanaTransform h)).subst ((X : PowerSeries R) ^ 2) =
      narayanaTransform (h.subst ((X : PowerSeries R) ^ 2)) := by
  let H := narayanaTransform h
  let J := narayanaTransform H
  let X₂ : PowerSeries R := X ^ 2
  have hfp : H = compose h (X * H) := (transform_spec h hh H).1 rfl
  have hj : J = compose H (X * J) := (transform_spec H (transform_constant h) J).1 rfl
  have hc : (h.subst X₂).constantCoeff = 1 := by
    change PowerSeries.constantCoeff (PowerSeries.subst (R := R) (S := R) ((X : PowerSeries R) ^ 2) h) = 1
    rw [constantCoeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0), hh]
    simp
  change J.subst X₂ = narayanaTransform (h.subst X₂)
  exact (transform_spec _ hc _).2 (aerate_fixed h J (twice_fixed h H J hfp hj))

end OMA.S_mo_425283

open PowerSeries OMA.S_mo_425283 in
theorem OMA.solution : type_of% @OMA.S_mo_425283.main := by
  intro n
  change narayana n (fun k => narayana k (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)) = _
  let c : ℕ → MvPolynomial ℕ ℤ := MvPolynomial.X
  let h := weightSeries c
  have hh : h.constantCoeff = 1 := by simp [h, weightSeries]
  have houter : weightSeries (fun k => narayana k c) = narayanaTransform h := by
    apply PowerSeries.ext
    intro k
    cases k <;> simp [weightSeries, narayana, h, coeff_zero_eq_constantCoeff, transform_constant]
  have heven : weightSeries (fun k => if 2 ∣ k then c (k / 2) else 0) =
      h.subst ((X : PowerSeries (MvPolynomial ℕ ℤ)) ^ 2) := by
    apply PowerSeries.ext
    intro k
    cases k with
    | zero => simp [weightSeries, h]
    | succ k =>
      rw [weightSeries, coeff_mk, if_neg (Nat.succ_ne_zero _), coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      split
      · rename_i hk
        have hk' : (k + 1) / 2 ≠ 0 := by omega
        simp [h, weightSeries, hk']
      · rfl
  change coeff n (narayanaTransform (weightSeries (fun k => narayana k c))) =
    coeff (2 * n) (narayanaTransform (weightSeries (fun k => if 2 ∣ k then c (k / 2) else 0)))
  rw [houter, heven, ← transform_comp_sq h hh, coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  simp
