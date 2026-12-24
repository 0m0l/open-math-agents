import OMAReductions.R_wpc_lang_trotter_conjecture_R1_H2_R1
import Mathlib

/-!
# Rank-Two Torsion of Elliptic Curves over the Algebraic Closure of `ℚ`

We prove `OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1.H1`: for every elliptic curve `E` over `ℚ`
and every `n : ℕ`, the `n!`-torsion subgroup `E(ℚ̄)[n!]` is isomorphic as an additive group to
`Fin 2 → ZMod n!`.

Architecture:
1. Admissible variable changes (`variableChangePointAddEquiv`): any `VariableChange F` of an
   elliptic Weierstrass curve over a field `F` induces an `AddEquiv` on affine points.
2. Surjectivity of the modular `j`-invariant (`jFun_surjective`): using `Δ = (E₄³ - E₆²) / 1728`,
   `SL(2, ℤ)`-invariance, compactness of the truncated fundamental domain, and the maximum modulus
   principle on the upper half-plane, `E₄(τ)³ / Δ(τ)` attains every complex value.
3. Lattice matching (`exists_periodPair_curve_j_eq`): for `L_τ = ℤ·τ + ℤ·1`, the lattice Eisenstein
   invariants satisfy `g₂ = (4 π⁴ / 3) E₄(τ)` and `g₃ = (8 π⁶ / 27) E₆(τ)`, so the short Weierstrass
   curve `E_L : Y² = X³ - (g₂ / 4) X - g₃ / 4` is elliptic with `E_L.j = E₄(τ)³ / Δ(τ)`.
4. Complex uniformization (`weierstrassPointAddEquiv`): for `L_τ`, the Weierstrass map
   `z ↦ (℘(z), ℘'(z) / 2)` descends to an additive group isomorphism `ℂ ⧸ L_τ ≃+ E_L(ℂ)`, proved
   via the parallelogram Cauchy theorem, single-pole log-FTC evaluation, meromorphic zero count for
   `℘(z) - c`, Liouville's theorem for the addition law, and continuity for boundary cases.
5. Complex torsion and Lefschetz descent (`torsion_equiv_fin2_zmod`): `(ℂ ⧸ L_τ)[m] ≃+ (Fin 2 → ZMod m)`
   gives `E(ℂ)[m] ≃+ (Fin 2 → ZMod m)` for every elliptic curve `E / ℚ` and `m ≠ 0`. Transcendental
   shift embeddings `x ↦ x + k` (`k : ℤ`) show every `m`-torsion point of `E(ℂ)` has algebraic
   coordinates and hence lies in the image of `E(ℚ̄)[m] ↪ E(ℂ)[m]`.
-/

namespace OMA.P_wpc_lang_trotter_conjecture_R1_H2_R1_H1

open Filter Complex UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open OMA.S_wpc_lang_trotter_conjecture
open scoped Topology BigOperators WeierstrassCurve PeriodPair

-- ## Stage 1: Variable changes induce additive group isomorphisms on affine points

private lemma toAffine_a1 {R : Type*} [CommRing R] (W : WeierstrassCurve R) : W.toAffine.a₁ = W.a₁ := rfl
private lemma toAffine_a2 {R : Type*} [CommRing R] (W : WeierstrassCurve R) : W.toAffine.a₂ = W.a₂ := rfl
private lemma toAffine_a3 {R : Type*} [CommRing R] (W : WeierstrassCurve R) : W.toAffine.a₃ = W.a₃ := rfl
private lemma toAffine_a4 {R : Type*} [CommRing R] (W : WeierstrassCurve R) : W.toAffine.a₄ = W.a₄ := rfl
private lemma toAffine_a6 {R : Type*} [CommRing R] (W : WeierstrassCurve R) : W.toAffine.a₆ = W.a₆ := rfl

section VariableChangeEquiv

variable {F : Type*} [Field F]

private def vcX (C : WeierstrassCurve.VariableChange F) (x' : F) : F :=
  (C.u : F) ^ 2 * x' + C.r

private def vcY (C : WeierstrassCurve.VariableChange F) (x' y' : F) : F :=
  (C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t

private lemma vc_equation_iff (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    (x' y' : F) :
    W.toAffine.Equation (vcX C x') (vcY C x' y') ↔ (C • W).toAffine.Equation x' y' := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
  dsimp only [vcX, vcY]
  rw [toAffine_a1, toAffine_a2, toAffine_a3, toAffine_a4, toAffine_a6,
    toAffine_a1, toAffine_a2, toAffine_a3, toAffine_a4, toAffine_a6]
  have hdiff :
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x' + C.r) * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) -
        (((C.u : F) ^ 2 * x' + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x' + C.r) ^ 2 +
          W.a₄ * ((C.u : F) ^ 2 * x' + C.r) + W.a₆) =
      (C.u : F) ^ 6 *
        (y' ^ 2 + (C • W).a₁ * x' * y' + (C • W).a₃ * y' -
          (x' ^ 3 + (C • W).a₂ * x' ^ 2 + (C • W).a₄ * x' + (C • W).a₆)) := by
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
    field_simp [hu]
    ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero, pow_eq_zero_iff (by decide : 6 ≠ 0),
    or_iff_right hu, sub_eq_zero]

private lemma vc_negY (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    (x' y' : F) :
    W.toAffine.negY (vcX C x') (vcY C x' y') =
      vcY C x' ((C • W).toAffine.negY x' y') := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, vcX, vcY, toAffine_a1, toAffine_a3,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma vc_X_eq_iff (C : WeierstrassCurve.VariableChange F) (x₁' x₂' : F) :
    vcX C x₁' = vcX C x₂' ↔ x₁' = x₂' := by
  have hu2 : (C.u : F) ^ 2 ≠ 0 := pow_ne_zero 2 C.u.ne_zero
  simp only [vcX, add_left_inj, mul_eq_mul_left_iff, hu2, or_false]

private lemma vc_Y_eq_negY_iff (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    {x₁' x₂' y₁' y₂' : F} (hx : x₁' = x₂') :
    vcY C x₁' y₁' = W.toAffine.negY (vcX C x₂') (vcY C x₂' y₂') ↔
      y₁' = (C • W).toAffine.negY x₂' y₂' := by
  subst hx
  rw [vc_negY]
  have hu3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero 3 C.u.ne_zero
  simp only [vcY, add_left_inj, mul_eq_mul_left_iff, hu3, or_false]

private lemma vc_slope [DecidableEq F] (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    {x₁' x₂' y₁' y₂' : F}
    (h₁' : (C • W).toAffine.Equation x₁' y₁') (h₂' : (C • W).toAffine.Equation x₂' y₂')
    (hxy : ¬(x₁' = x₂' ∧ y₁' = (C • W).toAffine.negY x₂' y₂')) :
    W.toAffine.slope (vcX C x₁') (vcX C x₂') (vcY C x₁' y₁') (vcY C x₂' y₂') =
      (C.u : F) * (C • W).toAffine.slope x₁' x₂' y₁' y₂' + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁' = x₂'
  · have hy : y₁' ≠ (C • W).toAffine.negY x₂' y₂' := fun h => hxy ⟨hx, h⟩
    have hx' : vcX C x₁' = vcX C x₂' := (vc_X_eq_iff C x₁' x₂').mpr hx
    have hy' : vcY C x₁' y₁' ≠ W.toAffine.negY (vcX C x₂') (vcY C x₂' y₂') :=
      mt (vc_Y_eq_negY_iff C W hx).mp hy
    rw [WeierstrassCurve.Affine.slope_of_Y_ne hx' hy',
      WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
    subst hx
    have hy12 : y₁' = y₂' := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁' h₂' rfl hy
    subst hy12
    have hden' : y₁' - (C • W).toAffine.negY x₁' y₁' ≠ 0 := sub_ne_zero.mpr hy
    have hden : vcY C x₁' y₁' - W.toAffine.negY (vcX C x₁') (vcY C x₁' y₁') =
        (C.u : F) ^ 3 * (y₁' - (C • W).toAffine.negY x₁' y₁') := by
      rw [vc_negY]; dsimp only [vcY]; ring
    rw [hden]
    set D' := y₁' - (C • W).toAffine.negY x₁' y₁'
    have hcancel :
        ((C.u : F) * ((3 * x₁' ^ 2 + 2 * (C • W).toAffine.a₂ * x₁' + (C • W).toAffine.a₄ -
            (C • W).toAffine.a₁ * y₁') / D') + C.s) * ((C.u : F) ^ 3 * D') =
        (C.u : F) ^ 4 * (3 * x₁' ^ 2 + 2 * (C • W).toAffine.a₂ * x₁' + (C • W).toAffine.a₄ -
            (C • W).toAffine.a₁ * y₁') + C.s * (C.u : F) ^ 3 * D' := by
      field_simp [hden']
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hu) hden'), hcancel]
    simp only [D', WeierstrassCurve.Affine.negY, vcX, vcY, toAffine_a1, toAffine_a2, toAffine_a3,
      toAffine_a4, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      Units.val_inv_eq_inv_val]
    field_simp [hu]
    ring
  · have hx' : vcX C x₁' ≠ vcX C x₂' := mt (vc_X_eq_iff C x₁' x₂').mp hx
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hsubx : vcX C x₁' - vcX C x₂' = (C.u : F) ^ 2 * (x₁' - x₂') := by
      dsimp only [vcX]; ring
    have hsuby : vcY C x₁' y₁' - vcY C x₂' y₂' =
        (C.u : F) ^ 3 * (y₁' - y₂') + (C.u : F) ^ 2 * C.s * (x₁' - x₂') := by
      dsimp only [vcY]; ring
    rw [hsubx, hsuby]
    have hxsub : x₁' - x₂' ≠ 0 := sub_ne_zero.mpr hx
    field_simp [hu, hxsub]

private lemma vc_addX (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    (x₁' x₂' ℓ' : F) :
    W.toAffine.addX (vcX C x₁') (vcX C x₂') ((C.u : F) * ℓ' + C.s) =
      vcX C ((C • W).toAffine.addX x₁' x₂' ℓ') := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, vcX, toAffine_a1, toAffine_a2,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma vc_addY (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    (x₁' x₂' y₁' ℓ' : F) :
    W.toAffine.addY (vcX C x₁') (vcX C x₂') (vcY C x₁' y₁') ((C.u : F) * ℓ' + C.s) =
      vcY C ((C • W).toAffine.addX x₁' x₂' ℓ') ((C • W).toAffine.addY x₁' x₂' y₁' ℓ') := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY, vc_addX]
  have hnegAdd :
      ((C.u : F) * ℓ' + C.s) * (vcX C ((C • W).toAffine.addX x₁' x₂' ℓ') - vcX C x₁') +
        vcY C x₁' y₁' =
      vcY C ((C • W).toAffine.addX x₁' x₂' ℓ')
        (ℓ' * ((C • W).toAffine.addX x₁' x₂' ℓ' - x₁') + y₁') := by
    dsimp only [vcX, vcY]
    ring
  rw [hnegAdd, vc_negY]

private def vcPointFun (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x' y' h' =>
    .some (vcX C x') (vcY C x' y')
      ((W.toAffine.equation_iff_nonsingular).mp
        ((vc_equation_iff C W x' y').mpr ((C • W).toAffine.equation_iff_nonsingular.mpr h')))

private lemma vcPointFun_add [DecidableEq F] (C : WeierstrassCurve.VariableChange F)
    (W : WeierstrassCurve F) [W.IsElliptic] (P Q : (C • W).toAffine.Point) :
    vcPointFun C W (P + Q) = vcPointFun C W P + vcPointFun C W Q := by
  cases P with
  | zero =>
    change vcPointFun C W (0 + Q) = 0 + vcPointFun C W Q
    rw [zero_add, zero_add]
  | some x₁' y₁' h₁' =>
    cases Q with
    | zero =>
      change vcPointFun C W (.some x₁' y₁' h₁' + 0) = vcPointFun C W (.some x₁' y₁' h₁') + 0
      rw [add_zero, add_zero]
    | some x₂' y₂' h₂' =>
      by_cases hxy : x₁' = x₂' ∧ y₁' = (C • W).toAffine.negY x₂' y₂'
      · rcases hxy with ⟨hx, hy⟩
        have hx' : vcX C x₁' = vcX C x₂' := (vc_X_eq_iff C x₁' x₂').mpr hx
        have hy' : vcY C x₁' y₁' = W.toAffine.negY (vcX C x₂') (vcY C x₂' y₂') :=
          (vc_Y_eq_negY_iff C W hx).mpr hy
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
        change (0 : W.toAffine.Point) =
          .some (vcX C x₁') (vcY C x₁' y₁') _ + .some (vcX C x₂') (vcY C x₂' y₂') _
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx' hy']
      · have hxy' : ¬(vcX C x₁' = vcX C x₂' ∧
            vcY C x₁' y₁' = W.toAffine.negY (vcX C x₂') (vcY C x₂' y₂')) := by
          rintro ⟨hx', hy'⟩
          have hx : x₁' = x₂' := (vc_X_eq_iff C x₁' x₂').mp hx'
          exact hxy ⟨hx, (vc_Y_eq_negY_iff C W hx).mp hy'⟩
        rw [WeierstrassCurve.Affine.Point.add_some hxy]
        dsimp only [vcPointFun]
        rw [WeierstrassCurve.Affine.Point.add_some hxy']
        have heq₁ : (C • W).toAffine.Equation x₁' y₁' :=
          (C • W).toAffine.equation_iff_nonsingular.mpr h₁'
        have heq₂ : (C • W).toAffine.Equation x₂' y₂' :=
          (C • W).toAffine.equation_iff_nonsingular.mpr h₂'
        congr 1
        · rw [vc_slope C W heq₁ heq₂ hxy, vc_addX]
        · rw [vc_slope C W heq₁ heq₂ hxy, vc_addY]

private noncomputable def variableChangePointAddEquiv [DecidableEq F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] :
    (C • W).toAffine.Point ≃+ W.toAffine.Point := by
  let hom : (C • W).toAffine.Point →+ W.toAffine.Point :=
    { toFun := vcPointFun C W
      map_zero' := rfl
      map_add' := vcPointFun_add C W }
  refine AddEquiv.ofBijective hom ⟨?_, ?_⟩
  · intro P Q hPQ
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => cases hPQ
    | some x₁' y₁' h₁' =>
      cases Q with
      | zero => cases hPQ
      | some x₂' y₂' h₂' =>
        change vcPointFun C W (.some x₁' y₁' h₁') = vcPointFun C W (.some x₂' y₂' h₂') at hPQ
        dsimp only [vcPointFun] at hPQ
        rw [WeierstrassCurve.Affine.Point.some.injEq] at hPQ
        have hx : x₁' = x₂' := (vc_X_eq_iff C x₁' x₂').mp hPQ.1
        subst hx
        have hy : y₁' = y₂' := by
          have hu3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
          have h2 := hPQ.2
          dsimp only [vcY] at h2
          have h3 : (C.u : F) ^ 3 * y₁' = (C.u : F) ^ 3 * y₂' := by linear_combination h2
          exact mul_left_cancel₀ hu3 h3
        subst hy
        rfl
  · intro P
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      let x' : F := ((C.u : F) ^ 2)⁻¹ * (x - C.r)
      let y' : F := ((C.u : F) ^ 3)⁻¹ * (y - C.s * (x - C.r) - C.t)
      have hx' : vcX C x' = x := by
        dsimp only [vcX, x']; field_simp [hu]; ring
      have hy' : vcY C x' y' = y := by
        dsimp only [vcY, x', y']; field_simp [hu]; ring
      have hns' : (C • W).toAffine.Nonsingular x' y' := by
        rw [← (C • W).toAffine.equation_iff_nonsingular, ← vc_equation_iff C W x' y', hx', hy']
        exact W.toAffine.equation_iff_nonsingular.mpr h
      refine ⟨.some x' y' hns', ?_⟩
      change vcPointFun C W (.some x' y' hns') = .some x y h
      dsimp only [vcPointFun]
      congr 1

end VariableChangeEquiv

-- ## Stage 2: Surjectivity of the modular `j`-invariant on the upper half-plane

section ModularJSurjective

private noncomputable def jFun (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

private lemma jFun_sl_inv (γ : SL(2, ℤ)) (τ : ℍ) : jFun (γ • τ) = jFun τ := by
  have hγ : (γ : GL (Fin 2) ℝ) ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range := ⟨γ, rfl⟩
  have hE4 : (E₄ : ℍ → ℂ) (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ hγ τ
  have hΔ : (ModularForm.discriminant : ℍ → ℂ) (γ • τ) =
      denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  dsimp only [jFun]
  rw [hE4, hΔ]
  have hden' : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ τ
  have hpow : (denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ)) ^ 3 =
      denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) := by
    norm_cast
    ring
  rw [mul_pow, hpow]
  have hden12 : denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) ≠ 0 := zpow_ne_zero _ hden'
  exact mul_div_mul_left _ _ hden12

private lemma tendsto_E4_atImInfty : Tendsto (fun τ : ℍ => E₄ τ) atImInfty (𝓝 (1 : ℂ)) := by
  have hcusp_cont : ContinuousAt (UpperHalfPlane.cuspFunction (1 : ℝ) E₄) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos
      one_mem_strictPeriods_SL).continuousAt
  have hval : UpperHalfPlane.cuspFunction (1 : ℝ) E₄ 0 = 1 := by
    have h0 := UpperHalfPlane.qExpansion_coeff (h := (1 : ℝ)) (E₄ : ℍ → ℂ) 0
    have h1 := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] at h0
    rw [← h0]
    exact h1
  have hq : Tendsto (fun τ : ℍ => Function.Periodic.qParam (1 : ℝ) τ) atImInfty (𝓝 (0 : ℂ)) :=
    UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  have hcomp := hcusp_cont.tendsto.comp hq
  rw [hval] at hcomp
  refine hcomp.congr fun τ => ?_
  exact SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero

private lemma tendsto_inv_jFun_sub_atImInfty (c : ℂ) :
    Tendsto (fun τ : ℍ => (jFun τ - c)⁻¹) atImInfty (𝓝 (0 : ℂ)) := by
  have hΔ0 : Tendsto (fun τ : ℍ => ModularForm.discriminant τ) atImInfty (𝓝 (0 : ℂ)) :=
    ModularForm.discriminant_isZeroAtImInfty
  have hE4_3 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 (1 : ℂ)) := by
    simpa using tendsto_E4_atImInfty.pow 3
  have hnum : Tendsto (fun τ : ℍ => ModularForm.discriminant τ) atImInfty (𝓝 (0 : ℂ)) := hΔ0
  have hden : Tendsto (fun τ : ℍ => E₄ τ ^ 3 - c * ModularForm.discriminant τ) atImInfty (𝓝 (1 : ℂ)) := by
    simpa using hE4_3.sub (tendsto_const_nhds.mul hΔ0)
  have hdiv : Tendsto (fun τ : ℍ =>
      ModularForm.discriminant τ / (E₄ τ ^ 3 - c * ModularForm.discriminant τ))
      atImInfty (𝓝 (0 : ℂ)) := by
    simpa [Pi.div_def] using hnum.div hden (one_ne_zero : (1 : ℂ) ≠ 0)
  refine hdiv.congr fun τ => ?_
  have hΔne : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  dsimp only [jFun]
  rw [div_sub' hΔne, inv_div]
  congr 1
  ring

private lemma jFun_surjective (c : ℂ) : ∃ τ : ℍ, jFun τ = c := by
  by_contra hno
  push Not at hno
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro a ha b hb u v hu hv huv
    change 0 < a.im at ha
    change 0 < b.im at hb
    change 0 < (u • a + v • b).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have : v = 1 := by linarith
      subst this; linarith
    · nlinarith
  let f : ℂ → ℂ := fun z => (jFun (ofComplex z) - c)⁻¹
  have hf_diff : DifferentiableOn ℂ f U := by
    have hE4_diff : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) U :=
      UpperHalfPlane.mdifferentiable_iff.mp E₄.holo'
    have hΔ_diff : DifferentiableOn ℂ (fun z => ModularForm.discriminant (ofComplex z)) U :=
      UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
    intro z hz
    have hof : ofComplex z = ⟨z, hz⟩ := ofComplex_apply_of_im_pos hz
    have hΔne : ModularForm.discriminant (ofComplex z) ≠ 0 := by
      rw [hof]; exact ModularForm.discriminant_ne_zero ⟨z, hz⟩
    have hsubne : jFun (ofComplex z) - c ≠ 0 := by
      rw [hof]; exact sub_ne_zero.mpr (hno ⟨z, hz⟩)
    have hj_diff : DifferentiableWithinAt ℂ (fun w => jFun (ofComplex w)) U z :=
      ((hE4_diff z hz).pow 3).div (hΔ_diff z hz) hΔne
    exact (hj_diff.sub (differentiableWithinAt_const c)).inv hsubne
  have hI_mem : Complex.I ∈ U := by simp [U]
  have hI_pos : 0 < ‖f Complex.I‖ := by
    rw [norm_pos_iff]
    dsimp only [f]
    rw [ofComplex_apply_of_im_pos hI_mem]
    exact inv_ne_zero (sub_ne_zero.mpr (hno ⟨Complex.I, hI_mem⟩))
  have htend := tendsto_inv_jFun_sub_atImInfty c
  have hball : Metric.ball (0 : ℂ) ‖f Complex.I‖ ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hI_pos
  have hev : {τ : ℍ | (jFun τ - c)⁻¹ ∈ Metric.ball (0 : ℂ) ‖f Complex.I‖} ∈ UpperHalfPlane.atImInfty :=
    htend hball
  rw [UpperHalfPlane.atImInfty_mem] at hev
  obtain ⟨A, hA⟩ := hev
  let Y : ℝ := max A 2
  have hY_ge_A : A ≤ Y := le_max_left A 2
  have hY_ge_2 : 2 ≤ Y := le_max_right A 2
  have hf_small : ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ < ‖f Complex.I‖ := by
    intro τ hτ
    have hmem := hA τ (hY_ge_A.trans hτ)
    rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hmem
    simpa only [f, ofComplex_apply] using hmem
  let K : Set ℂ := ((↑) '' ModularGroup.fd : Set ℂ) ∩ {z : ℂ | z.im ≤ Y}
  have hK_closed : IsClosed K :=
    ModularGroup.isClosed_coe_fd.inter (isClosed_le Complex.continuous_im continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨1 + Y, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hz with ⟨hzfd, hzim⟩
    change z.im ≤ Y at hzim
    rw [ModularGroup.coe_fd] at hzfd
    have hre : |z.re| ≤ 1 / 2 := hzfd.2.2
    have him0 : 0 ≤ z.im := hzfd.1.le
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = |z.re| + z.im := by rw [abs_of_nonneg him0]
      _ ≤ 1 + Y := by linarith
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_sub_U : K ⊆ U := by
    intro z hz
    have hzfd := hz.1
    rw [ModularGroup.coe_fd] at hzfd
    exact hzfd.1
  have hI_in_K : Complex.I ∈ K := by
    refine ⟨⟨UpperHalfPlane.I, ModularGroup.I_mem_fd, rfl⟩, ?_⟩
    change (Complex.I).im ≤ Y
    simp only [Complex.I_im]
    linarith
  have hf_cont_K : ContinuousOn (fun z => ‖f z‖) K :=
    (hf_diff.continuousOn.mono hK_sub_U).norm
  obtain ⟨z₀, hz₀_K, hz₀_max⟩ := hK_compact.exists_isMaxOn ⟨Complex.I, hI_in_K⟩ hf_cont_K
  have hz₀_U : z₀ ∈ U := hK_sub_U hz₀_K
  have hz₀_global : IsMaxOn (fun z => ‖f z‖) U z₀ := by
    intro z hz
    let τ : ℍ := ⟨z, hz⟩
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
    let τ' : ℍ := γ • τ
    have hfeq : f (τ' : ℂ) = f z := by
      dsimp only [f, τ']
      rw [ofComplex_apply, ofComplex_apply_of_im_pos hz]
      exact congrArg (fun w => (w - c)⁻¹) (jFun_sl_inv γ τ)
    show ‖f z‖ ≤ ‖f z₀‖
    rw [← hfeq]
    by_cases him : τ'.im ≤ Y
    · exact hz₀_max ⟨⟨τ', hγ, rfl⟩, him⟩
    · have hlt := hf_small τ' (le_of_not_ge him)
      have hle1 : ‖f (τ' : ℂ)‖ ≤ ‖f Complex.I‖ := hlt.le
      have hle2 : ‖f Complex.I‖ ≤ ‖f z₀‖ := hz₀_max hI_in_K
      exact hle1.trans hle2
  have hconst : Set.EqOn f (Function.const ℂ (f z₀)) U :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conv.isPreconnected hU_open hf_diff hz₀_U
      hz₀_global
  let τY : ℍ := ⟨(Y : ℂ) * Complex.I, by simp; linarith⟩
  have hτY_U : (τY : ℂ) ∈ U := τY.im_pos
  have heqY : f τY = f z₀ := hconst hτY_U
  have hsmallY : ‖f τY‖ < ‖f Complex.I‖ := hf_small τY (by simp [τY])
  have hgeI : ‖f Complex.I‖ ≤ ‖f z₀‖ := hz₀_max hI_in_K
  rw [heqY] at hsmallY
  linarith

end ModularJSurjective

-- ## Stage 3: Matching `L_τ` lattice invariants with `E₄`, `E₆`, and `Δ`

section LatticeMatching

private noncomputable def upperPeriodPair (τ : ℍ) : PeriodPair where
  ω₁ := (τ : ℂ)
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.one_re, mul_zero, zero_mul, add_zero,
      Complex.zero_im] at him
    have ha : a = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    subst ha
    have hre := congrArg Complex.re hab
    simp at hre
    exact ⟨rfl, hre⟩

private lemma upperPeriodPair_G_eq (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (upperPeriodPair τ).G k =
      2 * riemannZeta (k : ℂ) * (ModularForm.E hk τ) := by
  let L := upperPeriodPair τ
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    { toFun := fun v =>
        ⟨(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ),
          PeriodPair.mem_lattice.mpr ⟨v 0, v 1, by simp [L, upperPeriodPair]⟩⟩
      invFun := fun l =>
        let p := L.latticeEquivProd l
        ![p.1, p.2]
      left_inv := fun v => by
        have hl : L.latticeEquivProd.symm (v 0, v 1) =
            ⟨(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ),
              PeriodPair.mem_lattice.mpr ⟨v 0, v 1, by simp [L, upperPeriodPair]⟩⟩ := by
          ext
          simpa [L, upperPeriodPair, zsmul_eq_mul] using L.latticeEquiv_symm_apply (v 0, v 1)
        have h1 : L.latticeEquivProd
            ⟨(v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ),
              PeriodPair.mem_lattice.mpr ⟨v 0, v 1, by simp [L, upperPeriodPair]⟩⟩ = (v 0, v 1) := by
          rw [← hl, L.latticeEquivProd.apply_symm_apply]
        funext i
        fin_cases i <;> simp [h1]
      right_inv := fun l => by
        ext
        have h1 := L.latticeEquiv_symm_apply (L.latticeEquivProd l)
        have h2 : L.latticeEquivProd.symm (L.latticeEquivProd l) = l :=
          L.latticeEquivProd.symm_apply_apply l
        rw [h2] at h1
        simpa [L, upperPeriodPair, zsmul_eq_mul] using h1.symm }
  have hG : L.G k = ∑' v : Fin 2 → ℤ, eisSummand (k : ℤ) v τ := by
    rw [PeriodPair.G, ← e.tsum_eq]
    refine tsum_congr fun v => ?_
    simp [e, eisSummand, zpow_natCast]
  rw [hG, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ]
  have hE : ModularForm.E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := by
    change ((1 / 2 : ℂ) • eisensteinSeriesMF (mod_cast hk) (0 : Fin 2 → ZMod 1)) τ = _
    rfl
  rw [hE]
  ring

private lemma riemannZeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  have h6 : (2 * (3 : ℕ) : ℂ) = 6 := by norm_num
  rw [h6] at h
  have hb5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have hb6 : bernoulli 6 = 1 / 42 := by
    have hc : Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 ∧
        Nat.choose 6 5 = 6 := by decide
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, hb5, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  rw [h, hb6]
  norm_num [Nat.factorial]
  ring

private lemma upperPeriodPair_g2 (τ : ℍ) :
    (upperPeriodPair τ).g₂ = (4 * (Real.pi : ℂ) ^ 4 / 3) * E₄ τ := by
  rw [PeriodPair.g₂, upperPeriodPair_G_eq τ (k := 4) (by norm_num)]
  have h4 : riemannZeta (4 : ℂ) = (Real.pi : ℂ) ^ 4 / 90 := by
    simpa using riemannZeta_four
  rw [show ((4 : ℕ) : ℂ) = 4 by norm_num, h4]
  ring

private lemma upperPeriodPair_g3 (τ : ℍ) :
    (upperPeriodPair τ).g₃ = (8 * (Real.pi : ℂ) ^ 6 / 27) * E₆ τ := by
  rw [PeriodPair.g₃, upperPeriodPair_G_eq τ (k := 6) (by norm_num)]
  rw [show ((6 : ℕ) : ℂ) = 6 by norm_num, riemannZeta_six]
  ring

private noncomputable def latticeCurve (L : PeriodPair) : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -L.g₂ / 4
  a₆ := -L.g₃ / 4

private lemma latticeCurve_Δ (L : PeriodPair) :
    (latticeCurve L).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, latticeCurve]
  ring

private lemma latticeCurve_c4 (L : PeriodPair) :
    (latticeCurve L).c₄ = 12 * L.g₂ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, latticeCurve]
  ring

private lemma upperPeriodPair_latticeCurve_Δ (τ : ℍ) :
    (latticeCurve (upperPeriodPair τ)).Δ =
      (64 * (Real.pi : ℂ) ^ 12 / 27) * 1728 * ModularForm.discriminant τ := by
  rw [latticeCurve_Δ, upperPeriodPair_g2, upperPeriodPair_g3,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ]
  ring

private lemma upperPeriodPair_latticeCurve_Δ_ne_zero (τ : ℍ) :
    (latticeCurve (upperPeriodPair τ)).Δ ≠ 0 := by
  rw [upperPeriodPair_latticeCurve_Δ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (64 * (Real.pi : ℂ) ^ 12 / 27) * 1728 ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 hpi)) (by norm_num))
      (by norm_num)
  exact mul_ne_zero h1 (ModularForm.discriminant_ne_zero τ)

private noncomputable instance upperPeriodPair_latticeCurve_isElliptic (τ : ℍ) :
    (latticeCurve (upperPeriodPair τ)).IsElliptic :=
  ⟨Units.mk0 _ (upperPeriodPair_latticeCurve_Δ_ne_zero τ), rfl⟩

private lemma upperPeriodPair_latticeCurve_j (τ : ℍ) :
    (latticeCurve (upperPeriodPair τ)).j = jFun τ := by
  have hΔ : (latticeCurve (upperPeriodPair τ)).Δ ≠ 0 :=
    upperPeriodPair_latticeCurve_Δ_ne_zero τ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hDne : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', latticeCurve_c4,
    upperPeriodPair_g2, upperPeriodPair_latticeCurve_Δ]
  dsimp only [jFun]
  field_simp [hpi, hDne]
  ring

end LatticeMatching

-- ## Stage 4: Complex uniformization `ℂ ⧸ L_τ ≃+ E_{L_τ}(ℂ)`

section ComplexUniformization

private noncomputable def paraInt (z₀ τ : ℂ) (g : ℂ → ℂ) : ℂ :=
  (∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ))) +
  τ * (∫ t in (0 : ℝ)..1, g (z₀ + 1 + (t : ℂ) * τ)) -
  (∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ) + τ)) -
  τ * (∫ t in (0 : ℝ)..1, g (z₀ + (t : ℂ) * τ))

private lemma paraInt_periodic {z₀ τ : ℂ} {g : ℂ → ℂ}
    (h1 : ∀ z, g (z + 1) = g z) (hτ : ∀ z, g (z + τ) = g z) :
    paraInt z₀ τ g = 0 := by
  dsimp only [paraInt]
  have e1 : (∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ) + τ)) =
      ∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ)) :=
    intervalIntegral.integral_congr fun s _ => hτ (z₀ + (s : ℂ))
  have e2 : (∫ t in (0 : ℝ)..1, g (z₀ + 1 + (t : ℂ) * τ)) =
      ∫ t in (0 : ℝ)..1, g (z₀ + (t : ℂ) * τ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : z₀ + 1 + (t : ℂ) * τ = (z₀ + (t : ℂ) * τ) + 1 := by ring
    rw [this, h1]
  rw [e1, e2]
  ring

private lemma paraInt_sub {z₀ τ : ℂ} {f g : ℂ → ℂ}
    (hf1 : IntervalIntegrable (fun s : ℝ => f (z₀ + (s : ℂ))) MeasureTheory.volume 0 1)
    (hf2 : IntervalIntegrable (fun t : ℝ => f (z₀ + 1 + (t : ℂ) * τ)) MeasureTheory.volume 0 1)
    (hf3 : IntervalIntegrable (fun s : ℝ => f (z₀ + (s : ℂ) + τ)) MeasureTheory.volume 0 1)
    (hf4 : IntervalIntegrable (fun t : ℝ => f (z₀ + (t : ℂ) * τ)) MeasureTheory.volume 0 1)
    (hg1 : IntervalIntegrable (fun s : ℝ => g (z₀ + (s : ℂ))) MeasureTheory.volume 0 1)
    (hg2 : IntervalIntegrable (fun t : ℝ => g (z₀ + 1 + (t : ℂ) * τ)) MeasureTheory.volume 0 1)
    (hg3 : IntervalIntegrable (fun s : ℝ => g (z₀ + (s : ℂ) + τ)) MeasureTheory.volume 0 1)
    (hg4 : IntervalIntegrable (fun t : ℝ => g (z₀ + (t : ℂ) * τ)) MeasureTheory.volume 0 1) :
    paraInt z₀ τ (fun z => f z - g z) = paraInt z₀ τ f - paraInt z₀ τ g := by
  dsimp only [paraInt]
  rw [intervalIntegral.integral_sub hf1 hg1, intervalIntegral.integral_sub hf2 hg2,
    intervalIntegral.integral_sub hf3 hg3, intervalIntegral.integral_sub hf4 hg4]
  ring

private lemma paraInt_sum {ι : Type*} (s : Finset ι) {z₀ τ : ℂ} (f : ι → ℂ → ℂ)
    (h1 : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ => f i (z₀ + (x : ℂ))) MeasureTheory.volume 0 1)
    (h2 : ∀ i ∈ s, IntervalIntegrable (fun t : ℝ => f i (z₀ + 1 + (t : ℂ) * τ)) MeasureTheory.volume 0 1)
    (h3 : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ => f i (z₀ + (x : ℂ) + τ)) MeasureTheory.volume 0 1)
    (h4 : ∀ i ∈ s, IntervalIntegrable (fun t : ℝ => f i (z₀ + (t : ℂ) * τ)) MeasureTheory.volume 0 1) :
    paraInt z₀ τ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, paraInt z₀ τ (f i) := by
  dsimp only [paraInt]
  rw [intervalIntegral.integral_finsetSum h1, intervalIntegral.integral_finsetSum h2,
    intervalIntegral.integral_finsetSum h3, intervalIntegral.integral_finsetSum h4,
    Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma paraInt_const_mul {z₀ τ c : ℂ} (g : ℂ → ℂ) :
    paraInt z₀ τ (fun z => c * g z) = c * paraInt z₀ τ g := by
  dsimp only [paraInt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma hasDerivAt_comp_real {g : ℂ → ℂ} {h : ℝ → ℂ} {g' h' : ℂ} {t : ℝ}
    (hh : HasDerivAt h h' t) (hg : HasDerivAt g g' (h t)) :
    HasDerivAt (fun x : ℝ => g (h x)) (h' * g') t := by
  have hc := ((hg.hasFDerivAt.restrictScalars ℝ).comp t hh.hasFDerivAt).hasDerivAt
  refine hc.congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply, mul_comm]

private lemma paraInt_eq_zero_of_differentiableOn {z₀ τ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, z₀ + (s : ℂ) + (t : ℂ) * τ ∈ U) :
    paraInt z₀ τ g = 0 := by
  let φ : ℝ × ℝ → ℂ := fun p => z₀ + (p.1 : ℂ) + (p.2 : ℂ) * τ
  have hφ_cont : Continuous φ := by fun_prop
  have hS_comp : IsCompact ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hpre_open : IsOpen (φ ⁻¹' U) := hU.preimage hφ_cont
  have hS_sub : (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1) ⊆ φ ⁻¹' U := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩; exact hP s hs t ht
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    hS_comp.exists_thickening_subset_open hpre_open hS_sub
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  let B : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-δ) (1 + δ)
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_sub : B ⊆ φ ⁻¹' U := by
    intro p hp
    apply hε_sub
    rw [Metric.mem_thickening_iff]
    let q : ℝ × ℝ := (p.1, max 0 (min 1 p.2))
    refine ⟨q, ⟨hp.1, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    rcases hp.2 with ⟨hp_lo, hp_hi⟩
    have hq_abs : |p.2 - max 0 (min 1 p.2)| ≤ δ := by
      by_cases h0 : p.2 ≤ 0
      · have : max 0 (min 1 p.2) = 0 := by
          rw [min_eq_right (by linarith), max_eq_left h0]
        rw [this, sub_zero, abs_of_nonpos h0]; linarith
      · push Not at h0
        by_cases h1 : p.2 ≤ 1
        · have : max 0 (min 1 p.2) = p.2 := by
            rw [min_eq_right h1, max_eq_right h0.le]
          rw [this, sub_self, abs_zero]; linarith
        · push Not at h1
          have : max 0 (min 1 p.2) = 1 := by
            rw [min_eq_left h1.le, max_eq_right (by norm_num)]
          rw [this, abs_of_nonneg (by linarith)]; linarith
    dsimp only [q]
    linarith [show δ < ε by dsimp only [δ]; linarith]
  have hg_an : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  have hdg_cont : ContinuousOn (deriv g) U := (hg_an.deriv).continuousOn
  have hK_comp : IsCompact (φ '' B) := hB_comp.image hφ_cont
  have hK_sub : φ '' B ⊆ U := Set.image_subset_iff.mpr hB_sub
  obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn ((hdg_cont.mono hK_sub).norm)).isBounded.subset_closedBall (0 : ℝ)
  have hM_bound : ∀ p ∈ B, ‖deriv g (φ p)‖ ≤ M := by
    intro p hp
    have hmem := hM ⟨φ p, ⟨p, hp, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem
  let H : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ) + (t : ℂ) * τ)
  have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt H (τ * (g (z₀ + 1 + (t : ℂ) * τ) - g (z₀ + (t : ℂ) * τ))) t := by
    intro t₀ ht₀
    have hs_nhds : Set.Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hsub_B : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ s ∈ Set.Icc (0 : ℝ) 1, (s, t) ∈ B := by
      intro t ht s hs
      exact ⟨hs, by linarith [ht₀.1, ht.1], by linarith [ht₀.2, ht.2]⟩
    have hF_meas : ∀ᶠ (t : ℝ) in 𝓝 t₀,
        MeasureTheory.AEStronglyMeasurable
          (fun s : ℝ => g (z₀ + (s : ℂ) + (t : ℂ) * τ))
          (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
      refine Filter.mem_of_superset hs_nhds fun t ht => ?_
      have hcont : ContinuousOn (fun s : ℝ => g (z₀ + (s : ℂ) + (t : ℂ) * τ)) (Set.Icc 0 1) := by
        refine (hg.continuousOn).comp (by fun_prop) fun s hs => ?_
        exact hB_sub (hsub_B t ht s hs)
      exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
    have hF_int : IntervalIntegrable (fun s : ℝ => g (z₀ + (s : ℂ) + (t₀ : ℂ) * τ))
        MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hg.continuousOn).comp (by fun_prop) fun s hs => hP s hs t₀ ht₀
    have hF'_cont : ContinuousOn (fun s : ℝ => τ * deriv g (z₀ + (s : ℂ) + (t₀ : ℂ) * τ))
        (Set.Icc 0 1) := by
      exact continuousOn_const.mul ((hdg_cont).comp (by fun_prop) fun s hs => hP s hs t₀ ht₀)
    have hF'_meas : MeasureTheory.AEStronglyMeasurable
        (fun s : ℝ => τ * deriv g (z₀ + (s : ℂ) + (t₀ : ℂ) * τ))
        (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
      (hF'_cont.aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
    have h_bound : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
          ‖τ * deriv g (z₀ + (s : ℂ) + (t : ℂ) * τ)‖ ≤ ‖τ‖ * M := by
      refine Filter.Eventually.of_forall fun s hs t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM_bound (s, t) (hsub_B t ht s (Set.Ioc_subset_Icc_self hs)))
        (norm_nonneg τ)
    have h_diff : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
          HasDerivAt (fun x : ℝ => g (z₀ + (s : ℂ) + (x : ℂ) * τ))
            (τ * deriv g (z₀ + (s : ℂ) + (t : ℂ) * τ)) t := by
      refine Filter.Eventually.of_forall fun s hs t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hmem : z₀ + (s : ℂ) + (t : ℂ) * τ ∈ U :=
        hB_sub (hsub_B t ht s (Set.Ioc_subset_Icc_self hs))
      have hg_d : HasDerivAt g (deriv g (z₀ + (s : ℂ) + (t : ℂ) * τ))
          (z₀ + (s : ℂ) + (t : ℂ) * τ) :=
        (hg.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => z₀ + (s : ℂ) + (x : ℂ) * τ) τ t := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        simpa using ((h1.mul_const τ).const_add (z₀ + (s : ℂ)))
      exact hasDerivAt_comp_real hlin hg_d
    have hd1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    have hftc : (∫ s in (0 : ℝ)..1, τ * deriv g (z₀ + (s : ℂ) + (t₀ : ℂ) * τ)) =
        τ * (g (z₀ + 1 + (t₀ : ℂ) * τ) - g (z₀ + (t₀ : ℂ) * τ)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hds : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => g (z₀ + (x : ℂ) + (t₀ : ℂ) * τ))
            (deriv g (z₀ + (s : ℂ) + (t₀ : ℂ) * τ)) s := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hmem : z₀ + (s : ℂ) + (t₀ : ℂ) * τ ∈ U := hP s hs t₀ ht₀
        have hg_d : HasDerivAt g (deriv g (z₀ + (s : ℂ) + (t₀ : ℂ) * τ))
            (z₀ + (s : ℂ) + (t₀ : ℂ) * τ) :=
          (hg.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun x : ℝ => z₀ + (x : ℂ) + (t₀ : ℂ) * τ) 1 s := by
          have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
          simpa using ((h1.const_add z₀).add_const ((t₀ : ℂ) * τ))
        simpa using hasDerivAt_comp_real hlin hg_d
      have hint : IntervalIntegrable (fun s : ℝ => deriv g (z₀ + (s : ℂ) + (t₀ : ℂ) * τ))
          MeasureTheory.volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le zero_le_one]
        exact hdg_cont.comp (by fun_prop) fun s hs => hP s hs t₀ ht₀
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hds hint
      simpa using heq
    rw [hftc] at hd1
    exact hd1
  have hHint : IntervalIntegrable
      (fun t : ℝ => τ * (g (z₀ + 1 + (t : ℂ) * τ) - g (z₀ + (t : ℂ) * τ)))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.mul ((hg.continuousOn.comp (by fun_prop) fun t ht => ?_).sub
      (hg.continuousOn.comp (by fun_prop) fun t ht => ?_))
    · simpa using hP 1 ⟨zero_le_one, le_rfl⟩ t ht
    · simpa using hP 0 ⟨le_rfl, zero_le_one⟩ t ht
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hH_deriv t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) hHint
  have hint1 : IntervalIntegrable (fun t : ℝ => g (z₀ + 1 + (t : ℂ) * τ)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact hg.continuousOn.comp (by fun_prop) fun t ht => by simpa using hP 1 ⟨zero_le_one, le_rfl⟩ t ht
  have hint2 : IntervalIntegrable (fun t : ℝ => g (z₀ + (t : ℂ) * τ)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact hg.continuousOn.comp (by fun_prop) fun t ht => by simpa using hP 0 ⟨le_rfl, zero_le_one⟩ t ht
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2] at hmain
  dsimp only [paraInt, H] at hmain ⊢
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hmain
  have hmain' : τ * (∫ t in (0 : ℝ)..1, g (z₀ + 1 + (t : ℂ) * τ)) -
      τ * (∫ t in (0 : ℝ)..1, g (z₀ + (t : ℂ) * τ)) =
      (∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ) + τ)) - (∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ))) := by
    linear_combination hmain
  linear_combination hmain'

private lemma seg_inv_integral {p q : ℂ} (hpos : 0 < p.re * q.im - p.im * q.re) :
    let I := (q - p) * ∫ t in (0 : ℝ)..1, (p + (t : ℂ) * (q - p))⁻¹
    Complex.exp I = q / p ∧ 0 < I.im ∧ I.im < Real.pi := by
  intro I
  have hp_ne : p ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hq_ne : q ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hqp_ne : q - p ≠ 0 := by
    intro h; have heq : q = p := sub_eq_zero.mp h; rw [heq] at hpos; linarith
  let u : ℂ := Complex.I * star (q - p)
  have hu_ne : u ≠ 0 := mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr hqp_ne)
  have hu_re : ∀ t : ℝ, (u * (p + (t : ℂ) * (q - p))).re = p.re * q.im - p.im * q.re := by
    intro t
    simp only [u, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hu_im : (u * q).im - (u * p).im = ‖q - p‖ ^ 2 := by
    simp only [u, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hseg_ne : ∀ t : ℝ, p + (t : ℂ) * (q - p) ≠ 0 := by
    intro t ht
    have h0 := hu_re t
    rw [ht, mul_zero, Complex.zero_re] at h0
    linarith
  have hlog_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.log (u * (p + (x : ℂ) * (q - p))))
        ((q - p) * (p + (t : ℂ) * (q - p))⁻¹) t := by
    intro t _
    have hslit : u * (p + (t : ℂ) * (q - p)) ∈ Complex.slitPlane :=
      Or.inl (by rw [hu_re t]; exact hpos)
    have hlin : HasDerivAt (fun x : ℝ => u * (p + (x : ℂ) * (q - p))) (u * (q - p)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using ((h1.mul_const (q - p)).const_add p).const_mul u
    have hcomp := hasDerivAt_comp_real hlin (Complex.hasDerivAt_log hslit)
    convert hcomp using 1
    field_simp [hu_ne, hseg_ne t]
  have hint : IntervalIntegrable (fun t : ℝ => (q - p) * (p + (t : ℂ) * (q - p))⁻¹)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul
      ((by fun_prop : ContinuousOn (fun t : ℝ => p + (t : ℂ) * (q - p)) _).inv₀ fun t _ => hseg_ne t)
  have hI_eq : I = Complex.log (u * q) - Complex.log (u * p) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simpa [I] using hftc
  refine ⟨?_, ?_, ?_⟩
  · rw [hI_eq, Complex.exp_sub, Complex.exp_log (mul_ne_zero hu_ne hq_ne),
      Complex.exp_log (mul_ne_zero hu_ne hp_ne)]
    exact mul_div_mul_left q p hu_ne
  · rw [hI_eq, Complex.sub_im, Complex.log_im, Complex.log_im]
    have hre_p : 0 < (u * p).re := by
      have h0 := hu_re 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      linarith
    have hre_q : 0 < (u * q).re := by
      have h1 := hu_re 1
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at h1
      linarith
    have hre_eq : (u * q).re = (u * p).re := by
      have h0 := hu_re 0; have h1 := hu_re 1
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at h1
      linarith
    have hp_lt : |Complex.arg (u * p)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_p)
    have hq_lt : |Complex.arg (u * q)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_q)
    have harg_p : Complex.arg (u * p) = Real.arctan ((u * p).im / (u * p).re) := by
      rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp hp_lt).1 (abs_lt.mp hp_lt).2]
    have harg_q : Complex.arg (u * q) = Real.arctan ((u * q).im / (u * q).re) := by
      rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp hq_lt).1 (abs_lt.mp hq_lt).2]
    rw [harg_p, harg_q, hre_eq]
    have him_lt : (u * p).im < (u * q).im := by
      have : 0 < ‖q - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqp_ne)
      linarith
    have hdiv_lt : (u * p).im / (u * p).re < (u * q).im / (u * p).re :=
      div_lt_div_of_pos_right him_lt hre_p
    linarith [Real.arctan_strictMono hdiv_lt]
  · rw [hI_eq, Complex.sub_im, Complex.log_im, Complex.log_im]
    have hre_p : 0 < (u * p).re := by
      have h0 := hu_re 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      linarith
    have hre_q : 0 < (u * q).re := by
      have h1 := hu_re 1
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at h1
      linarith
    have hp_lt : |Complex.arg (u * p)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_p)
    have hq_lt : |Complex.arg (u * q)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_q)
    rw [abs_lt] at hp_lt hq_lt
    linarith

private lemma paraInt_inv_sub_eq_two_pi_I {z₀ : ℂ} (τ : ℍ) {s₀ t₀ : ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (ht0 : 0 < t₀) (ht1 : t₀ < 1) :
    paraInt z₀ (τ : ℂ) (fun z => (z - (z₀ + (s₀ : ℂ) + (t₀ : ℂ) * (τ : ℂ)))⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let a : ℂ := z₀ + (s₀ : ℂ) + (t₀ : ℂ) * (τ : ℂ)
  let v₀ : ℂ := z₀ - a
  let v₁ : ℂ := z₀ + 1 - a
  let v₂ : ℂ := z₀ + 1 + (τ : ℂ) - a
  let v₃ : ℂ := z₀ + (τ : ℂ) - a
  have hτim : 0 < (τ : ℂ).im := τ.im_pos
  have hv0_eq : v₀ = -(s₀ : ℂ) - (t₀ : ℂ) * (τ : ℂ) := by dsimp only [v₀, a]; ring
  have hv1_eq : v₁ = ((1 - s₀ : ℝ) : ℂ) - (t₀ : ℂ) * (τ : ℂ) := by
    dsimp only [v₁, a]; push_cast; ring
  have hv2_eq : v₂ = ((1 - s₀ : ℝ) : ℂ) + ((1 - t₀ : ℝ) : ℂ) * (τ : ℂ) := by
    dsimp only [v₂, a]; push_cast; ring
  have hv3_eq : v₃ = -(s₀ : ℂ) + ((1 - t₀ : ℝ) : ℂ) * (τ : ℂ) := by
    dsimp only [v₃, a]; push_cast; ring
  have hpos0 : 0 < v₀.re * v₁.im - v₀.im * v₁.re := by
    rw [hv0_eq, hv1_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  have hpos1 : 0 < v₁.re * v₂.im - v₁.im * v₂.re := by
    rw [hv1_eq, hv2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  have hpos2 : 0 < v₂.re * v₃.im - v₂.im * v₃.re := by
    rw [hv2_eq, hv3_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  have hpos3 : 0 < v₃.re * v₀.im - v₃.im * v₀.re := by
    rw [hv3_eq, hv0_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  have hs_0 := seg_inv_integral hpos0
  have hs_1 := seg_inv_integral hpos1
  have hs_2 := seg_inv_integral hpos2
  have hs_3 := seg_inv_integral hpos3
  let I₀ := (v₁ - v₀) * ∫ t in (0 : ℝ)..1, (v₀ + (t : ℂ) * (v₁ - v₀))⁻¹
  let I₁ := (v₂ - v₁) * ∫ t in (0 : ℝ)..1, (v₁ + (t : ℂ) * (v₂ - v₁))⁻¹
  let I₂ := (v₃ - v₂) * ∫ t in (0 : ℝ)..1, (v₂ + (t : ℂ) * (v₃ - v₂))⁻¹
  let I₃ := (v₀ - v₃) * ∫ t in (0 : ℝ)..1, (v₃ + (t : ℂ) * (v₀ - v₃))⁻¹
  have hI0 : I₀ = ∫ s in (0 : ℝ)..1, (z₀ + (s : ℂ) - a)⁻¹ := by
    have hdiff : v₁ - v₀ = 1 := by dsimp only [v₁, v₀]; ring
    dsimp only [I₀]; rw [hdiff, one_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 1; dsimp only [v₀]; ring
  have hI1 : I₁ = (τ : ℂ) * ∫ t in (0 : ℝ)..1, (z₀ + 1 + (t : ℂ) * (τ : ℂ) - a)⁻¹ := by
    have hdiff : v₂ - v₁ = (τ : ℂ) := by dsimp only [v₂, v₁]; ring
    dsimp only [I₁]; rw [hdiff]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1; dsimp only [v₁]; ring
  have hI2 : I₂ = -(∫ s in (0 : ℝ)..1, (z₀ + (s : ℂ) + (τ : ℂ) - a)⁻¹) := by
    have hdiff : v₃ - v₂ = -1 := by dsimp only [v₃, v₂]; ring
    dsimp only [I₂]; rw [hdiff, neg_one_mul]
    congr 1
    have hrev := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => (z₀ + (s : ℂ) + (τ : ℂ) - a)⁻¹) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hrev
    rw [← hrev]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 1; dsimp only [v₂]; push_cast; ring
  have hI3 : I₃ = -((τ : ℂ) * ∫ t in (0 : ℝ)..1, (z₀ + (t : ℂ) * (τ : ℂ) - a)⁻¹) := by
    have hdiff : v₀ - v₃ = -(τ : ℂ) := by dsimp only [v₀, v₃]; ring
    dsimp only [I₃]; rw [hdiff, neg_mul]
    congr 1; congr 1
    have hrev := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => (z₀ + (t : ℂ) * (τ : ℂ) - a)⁻¹) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hrev
    rw [← hrev]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1; dsimp only [v₃]; push_cast; ring
  have hsum_eq : paraInt z₀ (τ : ℂ) (fun z => (z - a)⁻¹) = I₀ + I₁ + I₂ + I₃ := by
    dsimp only [paraInt]; rw [hI0, hI1, hI2, hI3]; ring
  rw [hsum_eq]
  have hv0_ne : v₀ ≠ 0 := by intro h; rw [h] at hpos0; simp at hpos0
  have hv1_ne : v₁ ≠ 0 := by intro h; rw [h] at hpos0; simp at hpos0
  have hv2_ne : v₂ ≠ 0 := by intro h; rw [h] at hpos1; simp at hpos1
  have hv3_ne : v₃ ≠ 0 := by intro h; rw [h] at hpos2; simp at hpos2
  have hexp : Complex.exp (I₀ + I₁ + I₂ + I₃) = 1 := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, hs_0.1, hs_1.1, hs_2.1, hs_3.1]
    field_simp [hv0_ne, hv1_ne, hv2_ne, hv3_ne]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have him_lo : 0 < (I₀ + I₁ + I₂ + I₃).im := by
    simp only [Complex.add_im]; linarith [hs_0.2.1, hs_1.2.1, hs_2.2.1, hs_3.2.1]
  have him_hi : (I₀ + I₁ + I₂ + I₃).im < 4 * Real.pi := by
    simp only [Complex.add_im]; linarith [hs_0.2.2, hs_1.2.2, hs_2.2.2, hs_3.2.2]
  have hk_im : (I₀ + I₁ + I₂ + I₃).im = (k : ℝ) * (2 * Real.pi) := by
    rw [hk]
    simp only [Complex.mul_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  rw [hk_im] at him_lo him_hi
  have hk1 : k = 1 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hhi : (k : ℝ) < 2 := by nlinarith
    have hlo' : (0 : ℤ) < k := by exact_mod_cast hlo
    have hhi' : k < 2 := by exact_mod_cast hhi
    omega
  rw [hk, hk1]
  simp

private lemma weierstrassP_surjective (L : PeriodPair) (x : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x := by
  by_contra hno
  push Not at hno
  classical
  let h : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have hh_per : ∀ z : ℂ, ∀ l : L.lattice, h (z + l) = h z := by
    intro z l
    dsimp only [h]
    have hiff : z + (l : ℂ) ∈ L.lattice ↔ z ∈ L.lattice := by
      simpa using L.lattice.toAddSubgroup.add_mem_cancel_right (y := z) l.2
    rw [if_congr hiff rfl (by rw [L.weierstrassP_add_coe])]
  have hh_an : ∀ z : ℂ, AnalyticAt ℂ h z := by
    intro z
    by_cases hz : z ∈ L.lattice
    · let den : ℂ → ℂ := fun w =>
        (w - z) ^ 2 * ℘[L - z] w + 1 - (w - z) ^ 2 / z ^ 2 - x * (w - z) ^ 2
      have hden_an : AnalyticAt ℂ den z := by
        have h1 : AnalyticAt ℂ ℘[L - z] z := L.analyticAt_weierstrassPExcept z
        have h2 : AnalyticAt ℂ (fun w => (w - z) ^ 2 / z ^ 2) z := by
          by_cases hz0 : z = 0
          · simpa [hz0] using analyticAt_const
          · fun_prop (disch := simpa)
        dsimp only [den]
        fun_prop
      have hden_val : den z = 1 := by simp [den]
      have hloc : h =ᶠ[𝓝 z] fun w => (w - z) ^ 2 / den w := by
        filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with w hw
        by_cases hwz : w = z
        · subst hwz; simp [h, hz, hden_val]
        · have hwL : w ∉ L.lattice := by simp_all
          have hsub_ne : (w - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hwz)
          have hmul : (w - z) ^ 2 * (℘[L] w - x) = den w := by
            have hite := L.ite_eq_one_sub_sq_mul_weierstrassP z hz w
            rw [if_neg hwz] at hite
            dsimp only [den]
            linear_combination hite
          have hpx_ne : ℘[L] w - x ≠ 0 := sub_ne_zero.mpr (hno w hwL)
          have hden_ne : den w ≠ 0 := by rw [← hmul]; exact mul_ne_zero hsub_ne hpx_ne
          dsimp only [h]
          rw [if_neg hwL, ← hmul]
          field_simp [hsub_ne, hpx_ne]
      exact (AnalyticAt.div (by fun_prop) hden_an (by rw [hden_val]; exact one_ne_zero)).congr
        hloc.symm
    · have hp_an : AnalyticAt ℂ ℘[L] z := L.analyticOnNhd_weierstrassP z hz
      have hloc : h =ᶠ[𝓝 z] fun w => (℘[L] w - x)⁻¹ := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
        have hw' : w ∉ L.lattice := hw
        simp [h, hw']
      exact ((hp_an.sub analyticAt_const).inv (sub_ne_zero.mpr (hno z hz))).congr hloc.symm
  have hh_diff : Differentiable ℂ h := fun z => (hh_an z).differentiableAt
  have hh_bdd : Bornology.IsBounded (Set.range h) :=
    (IsZLattice.isCompact_range_of_periodic L.lattice h hh_diff.continuous
      fun z w hw => hh_per z ⟨w, hw⟩).isBounded
  have hh_zero : h (L.ω₁ / 2) = h 0 := hh_diff.apply_eq_apply_of_bounded hh_bdd (L.ω₁ / 2) 0
  have h0_val : h 0 = 0 := by simp [h, L.lattice.zero_mem]
  have hw_not : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hw_val : h (L.ω₁ / 2) = (℘[L] (L.ω₁ / 2) - x)⁻¹ := by simp [h, hw_not]
  rw [hw_val, h0_val] at hh_zero
  exact inv_ne_zero (sub_ne_zero.mpr (hno (L.ω₁ / 2) hw_not)) hh_zero

private lemma upperPeriodPair_coords_unique (τ : ℍ) {s₁ t₁ s₂ t₂ : ℝ}
    (h : (s₁ : ℂ) + (t₁ : ℂ) * (τ : ℂ) = (s₂ : ℂ) + (t₂ : ℂ) * (τ : ℂ)) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, zero_add] at him
  have ht : t₁ = t₂ := mul_right_cancel₀ τ.im_pos.ne' him
  subst ht
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  exact ⟨by linarith, rfl⟩

private lemma upperPeriodPair_coords_exists (τ : ℍ) (z : ℂ) :
    ∃ s t : ℝ, z = (s : ℂ) + (t : ℂ) * (τ : ℂ) := by
  refine ⟨z.re - (z.im / (τ : ℂ).im) * (τ : ℂ).re, z.im / (τ : ℂ).im, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, zero_add]
    exact (div_mul_cancel₀ z.im τ.im_pos.ne').symm

private lemma upperPeriodPair_mem_lattice_iff (τ : ℍ) {s t : ℝ} :
    (s : ℂ) + (t : ℂ) * (τ : ℂ) ∈ (upperPeriodPair τ).lattice ↔
      (∃ m : ℤ, s = m) ∧ (∃ n : ℤ, t = n) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨n, m, h⟩
    have h' : (m : ℂ) + (n : ℂ) * (τ : ℂ) = (s : ℂ) + (t : ℂ) * (τ : ℂ) := by
      dsimp only [upperPeriodPair] at h
      linear_combination h
    have heq := upperPeriodPair_coords_unique τ (by exact_mod_cast h')
    exact ⟨⟨m, heq.1.symm⟩, ⟨n, heq.2.symm⟩⟩
  · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    exact ⟨n, m, by dsimp only [upperPeriodPair]; push_cast; ring⟩

private lemma exists_shift_avoiding_countable (τ : ℍ) {S : Set ℂ} (hS : S.Countable) :
    ∃ s₀ t₀ : ℝ, ∀ z ∈ S, ∀ s t : ℝ, z = (s : ℂ) + (t : ℂ) * (τ : ℂ) →
      (∀ m : ℤ, s ≠ s₀ + m) ∧ (∀ n : ℤ, t ≠ t₀ + n) := by
  let badS : Set ℝ := ⋃ z ∈ S, ⋃ m : ℤ, {z.re - (z.im / (τ : ℂ).im) * (τ : ℂ).re - (m : ℝ)}
  let badT : Set ℝ := ⋃ z ∈ S, ⋃ n : ℤ, {z.im / (τ : ℂ).im - (n : ℝ)}
  have hbadS : badS.Countable :=
    hS.biUnion fun _ _ => Set.countable_iUnion fun _ => Set.countable_singleton _
  have hbadT : badT.Countable :=
    hS.biUnion fun _ _ => Set.countable_iUnion fun _ => Set.countable_singleton _
  have hneS : badSᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have h1 : (Set.univ : Set ℝ).Countable := h ▸ hbadS
    exact not_countable (Set.countable_univ_iff.mp h1)
  have hneT : badTᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have h1 : (Set.univ : Set ℝ).Countable := h ▸ hbadT
    exact not_countable (Set.countable_univ_iff.mp h1)
  obtain ⟨s₀, hs₀⟩ := hneS
  obtain ⟨t₀, ht₀⟩ := hneT
  refine ⟨s₀, t₀, fun z hz s t hst => ?_⟩
  have hcoords : s = z.re - (z.im / (τ : ℂ).im) * (τ : ℂ).re ∧ t = z.im / (τ : ℂ).im := by
    have h2 : ((z.re - (z.im / (τ : ℂ).im) * (τ : ℂ).re : ℝ) : ℂ) +
        ((z.im / (τ : ℂ).im : ℝ) : ℂ) * (τ : ℂ) = z := by
      apply Complex.ext
      · simp
      · simp [div_mul_cancel₀ z.im τ.im_pos.ne']
    exact upperPeriodPair_coords_unique τ (by rw [← hst, h2])
  refine ⟨fun m hm => hs₀ ?_, fun n hn => ht₀ ?_⟩
  · refine Set.mem_biUnion hz (Set.mem_iUnion.mpr ⟨m, ?_⟩)
    rw [Set.mem_singleton_iff]
    linarith [hcoords.1]
  · refine Set.mem_biUnion hz (Set.mem_iUnion.mpr ⟨n, ?_⟩)
    rw [Set.mem_singleton_iff]
    linarith [hcoords.2]

private lemma weierstrassP_preimage_eq_or_neg (τ : ℍ) (c : ℂ) :
    let L := upperPeriodPair τ
    (∀ z w : ℂ, z ∉ L.lattice → w ∉ L.lattice → ℘[L] z = c → ℘[L] w = c →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice) ∧
    (∀ z : ℂ, z ∉ L.lattice → ℘[L] z = c → ℘'[L] z = 0 → 2 * z ∈ L.lattice) := by
  intro L
  let f : ℂ → ℂ := fun z => ℘[L] z - c
  let S : Set ℂ := (L.lattice : Set ℂ) ∪ {z : ℂ | z ∉ L.lattice ∧ f z = 0}
  -- Show S is discrete in ℂ (every point of S is isolated), hence countable and locally finite
  have hS_iso : ∀ a ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball a r, z ∈ S → z = a := by
    intro a ha
    rcases ha with haL | ⟨haNL, hfa⟩
    · -- Near a ∈ L.lattice, |(z-a)^2 * ℘[L] z| → 1, so |℘[L] z - c| > 0 for z near a, z ≠ a
      have hcont : ContinuousAt (fun z => (z - a) ^ 2 * ℘[L - a] z + 1 - (z - a) ^ 2 / a ^ 2 - c * (z - a) ^ 2) a := by
        have h1 : AnalyticAt ℂ ℘[L - a] a := L.analyticAt_weierstrassPExcept a
        have h2 : AnalyticAt ℂ (fun z => (z - a) ^ 2 / a ^ 2) a := by
          by_cases ha0 : a = 0
          · simpa [ha0] using analyticAt_const
          · fun_prop (disch := simpa)
        exact ((by fun_prop : AnalyticAt ℂ (fun z => (z - a) ^ 2 * ℘[L - a] z + 1 - (z - a) ^ 2 / a ^ 2 - c * (z - a) ^ 2) a)).continuousAt
      have hne0 : ((a - a) ^ 2 * ℘[L - a] a + 1 - (a - a) ^ 2 / a ^ 2 - c * (a - a) ^ 2) ≠ 0 := by simp
      have hev1 : ∀ᶠ z in 𝓝 a,
          ((z - a) ^ 2 * ℘[L - a] z + 1 - (z - a) ^ 2 / a ^ 2 - c * (z - a) ^ 2) ≠ 0 :=
        hcont.eventually_ne hne0
      have hev2 : ∀ᶠ z in 𝓝 a, z ∉ (L.lattice : Set ℂ) \ {a} :=
        L.compl_lattice_sdiff_singleton_mem_nhds a
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
      refine ⟨r, hr, fun z hz hzS => ?_⟩
      by_contra hza
      have ⟨h1, h2⟩ := hball z hz
      rcases hzS with hzL | ⟨hzNL, hfz⟩
      · exact h2 ⟨hzL, hza⟩
      · have hite := L.ite_eq_one_sub_sq_mul_weierstrassP a haL z
        rw [if_neg hza] at hite
        have hmul : (z - a) ^ 2 * f z =
            (z - a) ^ 2 * ℘[L - a] z + 1 - (z - a) ^ 2 / a ^ 2 - c * (z - a) ^ 2 := by
          dsimp only [f]; linear_combination hite
        rw [hfz, mul_zero] at hmul
        exact h1 hmul.symm
    · have hf_an : AnalyticAt ℂ f a := (L.analyticOnNhd_weierstrassP a haNL).sub analyticAt_const
      -- f is not identically zero near a because f is analytic on connected Lᶜ and unbounded near 0
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 a, f z = 0 := by
        intro hzero
        have hconn : IsPreconnected ((L.lattice : Set ℂ)ᶜ) := by
          have hcnt : (L.lattice : Set ℂ).Countable := by
            have : Countable L.lattice := Equiv.countable_iff L.latticeEquivProd.toEquiv |>.mpr inferInstance
            exact Set.countable_coe_iff.mp this
          exact hcnt.isConnected_compl_of_one_lt_rank
            (by rw [Complex.rank_real_complex]; norm_num) |>.isPreconnected
        have hf_on : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ :=
          fun w hw => (L.analyticOnNhd_weierstrassP w hw).sub analyticAt_const
        have hfreq : ∃ᶠ z in 𝓝[≠] a, f z = 0 :=
          (hzero.filter_mono nhdsWithin_le_nhds).frequently
        have hall : Set.EqOn f 0 (L.lattice : Set ℂ)ᶜ :=
          hf_on.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn haNL hfreq
        have hsurj := weierstrassP_surjective L (c + 1)
        obtain ⟨z₁, hz₁, hp1⟩ := hsurj
        have h0 : f z₁ = 0 := hall hz₁
        dsimp only [f] at h0
        rw [hp1] at h0
        norm_num at h0
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.eventually_nhds_iff_ball.mp (L.isClosed_lattice.isOpen_compl.mem_nhds haNL)
      have hiso := hf_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_zero
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hiso
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz hzS => ?_⟩
      by_contra hza
      have hz1 : z ∉ L.lattice := hball₁ z (Metric.ball_subset_ball (min_le_left _ _) hz)
      have hz2 : f z ≠ 0 := hball₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hza⟩
      rcases hzS with hzL | ⟨_, hfz⟩
      · exact hz1 hzL
      · exact hz2 hfz
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro a ha
    have haNL : a ∉ L.lattice := fun h => ha (Or.inl h)
    have hfa : f a ≠ 0 := fun h => ha (Or.inr ⟨haNL, h⟩)
    have hcont : ContinuousAt f a := (L.analyticOnNhd_weierstrassP a haNL).continuousAt.sub continuousAt_const
    have h1_ev : ∀ᶠ z in 𝓝 a, z ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds haNL
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (h1_ev.and (hcont.eventually_ne hfa))
    refine ⟨r, hr, fun z hz hzS => ?_⟩
    have ⟨h1, h2⟩ := hball z hz
    rcases hzS with hzL | ⟨_, hfz⟩
    · exact h1 hzL
    · exact h2 hfz
  have hS_compact_fin : ∀ K : Set ℂ, IsCompact K → (S ∩ K).Finite := by
    intro K hK
    have hSK_comp : IsCompact (S ∩ K) := hK.inter_left hS_closed
    have hopen : ∀ a ∈ S ∩ K, ∃ U : Set ℂ, IsOpen U ∧ U ∩ (S ∩ K) = {a} := by
      intro a ha
      obtain ⟨r, hr, hball⟩ := hS_iso a ha.1
      refine ⟨Metric.ball a r, Metric.isOpen_ball, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzb, hzS, _⟩; exact hball z hzb hzS
      · rintro rfl; exact ⟨Metric.mem_ball_self hr, ha⟩
    choose U hU_open hU_eq using hopen
    have hcov : S ∩ K ⊆ ⋃ a : ↥(S ∩ K), U a.1 a.2 := fun a ha => by
      refine Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
      have : a ∈ U a ha ∩ (S ∩ K) := by rw [hU_eq a ha]; exact rfl
      exact this.1
    obtain ⟨t, ht⟩ := hSK_comp.elim_finite_subcover (fun a : ↥(S ∩ K) => U a.1 a.2)
      (fun a => hU_open a.1 a.2) hcov
    have hsub : S ∩ K ⊆ (t.image Subtype.val : Set ℂ) := by
      intro z hz
      have hzm := ht hz
      simp only [Set.mem_iUnion] at hzm
      obtain ⟨a, ha_t, hza⟩ := hzm
      have hza' : z ∈ U a.1 a.2 ∩ (S ∩ K) := ⟨hza, hz⟩
      rw [hU_eq a.1 a.2] at hza'
      rw [Set.mem_singleton_iff.mp hza']
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha_t)
    exact (Finset.finite_toSet _).subset hsub
  have hS_countable : S.Countable := by
    have hunion : S = ⋃ n : ℕ, S ∩ Metric.closedBall (0 : ℂ) (n : ℝ) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hz; obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖; exact ⟨n, hz, hn⟩
      · rintro ⟨_, hz, _⟩; exact hz
    rw [hunion]
    exact Set.countable_iUnion fun n => (hS_compact_fin _ (isCompact_closedBall 0 n)).countable
  obtain ⟨s₀, t₀, hshift⟩ := exists_shift_avoiding_countable τ hS_countable
  let z₀ : ℂ := (s₀ : ℂ) + (t₀ : ℂ) * (τ : ℂ)
  let Pbar : Set ℂ := (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hPbar_comp : IsCompact Pbar :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hSP_fin : (S ∩ Pbar).Finite := hS_compact_fin Pbar hPbar_comp
  let Z : Finset ℂ := hSP_fin.toFinset
  have hZ_interior : ∀ a ∈ Z, ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      a = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) := by
    intro a ha
    have ha' : a ∈ S ∩ Pbar := hSP_fin.mem_toFinset.mp ha
    rcases ha'.2 with ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
    have havoid := hshift _ ha'.1 (s₀ + s) (t₀ + t) (by dsimp only [z₀]; push_cast; ring)
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (fun h => havoid.1 0 (by push_cast; linarith))
    have hs_lt : s < 1 := lt_of_le_of_ne hs1 (fun h => havoid.1 1 (by push_cast; linarith))
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h => havoid.2 0 (by push_cast; linarith))
    have ht_lt : t < 1 := lt_of_le_of_ne ht1 (fun h => havoid.2 1 (by push_cast; linarith))
    exact ⟨s, t, hs_pos, hs_lt, ht_pos, ht_lt, rfl⟩
  -- For each a ∈ Z, extract integer order k a and local holomorphic remainder of f'/f - k a / (z - a)
  have horder_data : ∀ a ∈ Z, ∃ k : ℤ,
      (a ∈ L.lattice → k = -2) ∧
      (a ∉ L.lattice → 1 ≤ k ∧ (℘'[L] a = 0 → 2 ≤ k)) ∧
      ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧
        ∀ᶠ z in 𝓝[≠] a, deriv f z / f z - (k : ℂ) * (z - a)⁻¹ = r z := by
    intro a ha
    have haS : a ∈ S := (hSP_fin.mem_toFinset.mp ha).1
    rcases haS with haL | ⟨haNL, hfa⟩
    · refine ⟨-2, fun _ => rfl, fun h => absurd haL h, ?_⟩
      let h_a : ℂ → ℂ := fun z =>
        (z - a) ^ 2 * ℘[L - a] z + 1 - (z - a) ^ 2 / a ^ 2 - c * (z - a) ^ 2
      have hha_an : AnalyticAt ℂ h_a a := by
        have h1 : AnalyticAt ℂ ℘[L - a] a := L.analyticAt_weierstrassPExcept a
        have h2 : AnalyticAt ℂ (fun z => (z - a) ^ 2 / a ^ 2) a := by
          by_cases ha0 : a = 0
          · simpa [ha0] using analyticAt_const
          · fun_prop (disch := simpa)
        dsimp only [h_a]
        fun_prop
      have hha_val : h_a a = 1 := by simp [h_a]
      refine ⟨fun z => deriv h_a z / h_a z,
        hha_an.deriv.div hha_an (by rw [hha_val]; exact one_ne_zero), ?_⟩
      have hev_nhd : ∀ᶠ z in 𝓝[≠] a, z ∉ L.lattice ∧ h_a z ≠ 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds a),
          self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hha_an.continuousAt.eventually_ne (by rw [hha_val]; exact one_ne_zero))]
          with z hz1 hz2 hz3
        exact ⟨fun hL => hz1 ⟨hL, hz2⟩, hz3⟩
      have hfeq : ∀ᶠ z in 𝓝[≠] a, f z = (z - a) ^ (-2 : ℤ) * h_a z := by
        filter_upwards [self_mem_nhdsWithin] with z (hza : z ≠ a)
        have hite := L.ite_eq_one_sub_sq_mul_weierstrassP a haL z
        rw [if_neg hza] at hite
        have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
        have hmul : (z - a) ^ 2 * f z = h_a z := by
          dsimp only [f, h_a]; linear_combination hite
        rw [zpow_neg, zpow_ofNat, ← hmul]
        field_simp [hsub]
      filter_upwards [hev_nhd, self_mem_nhdsWithin] with z ⟨hzNL, hhaz⟩ (hza : z ≠ a)
      have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      have hf_eq_loc : f =ᶠ[𝓝 z] fun w => (w - a) ^ (-2 : ℤ) * h_a w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hza] with w (hwa : w ≠ a)
        have hite := L.ite_eq_one_sub_sq_mul_weierstrassP a haL w
        rw [if_neg hwa] at hite
        have hsubw : w - a ≠ 0 := sub_ne_zero.mpr hwa
        have hmul : (w - a) ^ 2 * f w = h_a w := by
          dsimp only [f, h_a]; linear_combination hite
        rw [zpow_neg, zpow_ofNat, ← hmul]
        field_simp [hsubw]
      have hdf : deriv f z = deriv (fun w => (w - a) ^ (-2 : ℤ) * h_a w) z :=
        hf_eq_loc.deriv_eq
      have h1 : HasDerivAt (fun w : ℂ => (w - a) ^ (-2 : ℤ)) ((-2 : ℂ) * (z - a) ^ (-3 : ℤ)) z := by
        have hlin : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
        have hzpow := (hasDerivAt_zpow (-2) (z - a) (Or.inl hsub)).comp z hlin
        exact hzpow.congr_deriv (by norm_num)
      have h2 : HasDerivAt h_a (deriv h_a z) z := by
        have hloc_an : AnalyticAt ℂ h_a z := by
          have h1' : AnalyticAt ℂ ℘[L - a] z := L.analyticOnNhd_weierstrassPExcept a z (by simp [hzNL])
          have h2' : AnalyticAt ℂ (fun w => (w - a) ^ 2 / a ^ 2) z := by
            by_cases ha0 : a = 0
            · simpa [ha0] using analyticAt_const
            · fun_prop (disch := simpa)
          dsimp only [h_a]
          fun_prop
        exact hloc_an.differentiableAt.hasDerivAt
      have hprod : deriv (fun w => (w - a) ^ (-2 : ℤ) * h_a w) z =
          ((-2 : ℂ) * (z - a) ^ (-3 : ℤ)) * h_a z + (z - a) ^ (-2 : ℤ) * deriv h_a z :=
        (h1.mul h2).deriv
      have hf_val : f z = (z - a) ^ (-2 : ℤ) * h_a z := hf_eq_loc.self_of_nhds
      rw [hdf, hprod, hf_val]
      have hz2 : (z - a) ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero _ hsub
      have hz3 : (z - a) ^ (-3 : ℤ) = (z - a) ^ (-2 : ℤ) * (z - a)⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add₀ hsub]
        norm_num
      rw [hz3]
      push_cast
      field_simp [hz2, hhaz, hsub]
      ring
    · have hf_an : AnalyticAt ℂ f a := (L.analyticOnNhd_weierstrassP a haNL).sub analyticAt_const
      obtain ⟨p, hp⟩ := hf_an
      have hp_ne : p ≠ 0 := by
        intro hp0
        have hzero : ∀ᶠ z in 𝓝 a, f z = 0 := by
          obtain ⟨r, hr⟩ := hp
          rw [hp0] at hr
          filter_upwards [Metric.eball_mem_nhds a hr.r_pos] with z hz
          have hz' : z - a ∈ Metric.eball (0 : ℂ) r := by
            rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero]
            rwa [Metric.mem_eball, edist_eq_enorm_sub] at hz
          have hsum := hr.hasSum hz'
          simp only [add_sub_cancel, FormalMultilinearSeries.zero_apply] at hsum
          exact hsum.unique hasSum_zero
        have hconn : IsPreconnected ((L.lattice : Set ℂ)ᶜ) := by
          have hcnt : (L.lattice : Set ℂ).Countable := by
            have : Countable L.lattice := Equiv.countable_iff L.latticeEquivProd.toEquiv |>.mpr inferInstance
            exact Set.countable_coe_iff.mp this
          exact hcnt.isConnected_compl_of_one_lt_rank
            (by rw [Complex.rank_real_complex]; norm_num) |>.isPreconnected
        have hf_on : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ :=
          fun w hw => (L.analyticOnNhd_weierstrassP w hw).sub analyticAt_const
        have hall := hf_on.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn haNL
          (hzero.filter_mono nhdsWithin_le_nhds).frequently
        obtain ⟨z₁, hz₁, hp1⟩ := weierstrassP_surjective L (c + 1)
        have h0 : f z₁ = 0 := hall hz₁
        dsimp only [f] at h0; rw [hp1] at h0; norm_num at h0
      let n : ℕ := p.order
      let h_a : ℂ → ℂ := (Function.swap dslope a)^[n] f
      have hha_an : AnalyticAt ℂ h_a a :=
        ⟨FormalMultilinearSeries.fslope^[n] p,
          HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n hp⟩
      have hha_ne : h_a a ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
      have hfeq : ∀ z, f z = (z - a) ^ n * h_a z := by
        intro z
        simpa [n, h_a, smul_eq_mul] using hp.eq_pow_order_mul_iterate_dslope z
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        have hfa' := hfeq a
        rw [hn0, pow_zero, one_mul] at hfa'
        exact hha_ne (hfa'.symm.trans hfa)
      have hn2 : ℘'[L] a = 0 → 2 ≤ n := by
        intro hdp0
        by_contra hlt
        have hn_eq : n = 1 := by omega
        have hderiv_f : deriv f a = 0 := by
          have h1 : deriv f a = deriv ℘[L] a := by
            dsimp only [f]; exact deriv_sub_const c
          rw [h1, L.deriv_weierstrassP]
          exact hdp0
        have hderiv_prod : deriv f a = h_a a := by
          have hfun : f = fun z => (z - a) * h_a z := by
            funext z; simpa [hn_eq] using hfeq z
          rw [hfun]
          have hd1 : HasDerivAt (fun z => z - a) 1 a := (hasDerivAt_id a).sub_const a
          have hd2 : HasDerivAt h_a (deriv h_a a) a := hha_an.differentiableAt.hasDerivAt
          have hmul : HasDerivAt (fun z => (z - a) * h_a z) (1 * h_a a + (a - a) * deriv h_a a) a :=
            hd1.mul hd2
          simpa using hmul.deriv
        rw [hderiv_f] at hderiv_prod
        exact hha_ne hderiv_prod.symm
      refine ⟨(n : ℤ), fun hL => absurd hL haNL, fun _ => ⟨by exact_mod_cast hn1, fun h => by exact_mod_cast hn2 h⟩,
        fun z => deriv h_a z / h_a z, hha_an.deriv.div hha_an hha_ne, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hha_an.continuousAt.eventually_ne hha_ne),
        mem_nhdsWithin_of_mem_nhds hha_an.eventually_analyticAt] with z (hza : z ≠ a) hhaz hha_z
      have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      have hfun : f = fun w => (w - a) ^ n * h_a w := funext hfeq
      have hd1 : HasDerivAt (fun w => (w - a) ^ n) ((n : ℂ) * (z - a) ^ (n - 1)) z := by
        have hlin : HasDerivAt (fun w => w - a) 1 z := (hasDerivAt_id z).sub_const a
        exact ((hasDerivAt_pow n (z - a)).comp z hlin).congr_deriv (by ring)
      have hd2 : HasDerivAt h_a (deriv h_a z) z := hha_z.differentiableAt.hasDerivAt
      have hdf : deriv f z = (n : ℂ) * (z - a) ^ (n - 1) * h_a z + (z - a) ^ n * deriv h_a z := by
        rw [hfun]
        have hmul : HasDerivAt (fun w => (w - a) ^ n * h_a w)
            ((n : ℂ) * (z - a) ^ (n - 1) * h_a z + (z - a) ^ n * deriv h_a z) z := hd1.mul hd2
        exact hmul.deriv
      rw [hdf, hfeq z]
      have hpow : (z - a) ^ n = (z - a) * (z - a) ^ (n - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, hm⟩
        rw [hm]; simp [pow_succ']
      have hpow_ne : (z - a) ^ (n - 1) ≠ 0 := pow_ne_zero _ hsub
      rw [hpow]
      push_cast
      field_simp [hsub, hpow_ne, hhaz]
      ring
  classical
  choose k hkL hkNL rem hrem_an hrem_eq using horder_data
  let kExt : ℂ → ℤ := fun a => if ha : a ∈ Z then k a ha else 0
  let logDeriv : ℂ → ℂ := fun z => deriv f z / f z
  let g : ℂ → ℂ := fun z =>
    if hz : z ∈ Z then
      rem z hz z - ∑ b ∈ Z.erase z, (kExt b : ℂ) * (z - b)⁻¹
    else
      logDeriv z - ∑ b ∈ Z, (kExt b : ℂ) * (z - b)⁻¹
  -- g is analytic on an open neighborhood U of Pbar
  have hg_an : ∀ z ∈ Pbar, AnalyticAt ℂ g z := by
    intro z hzP
    by_cases hzZ : z ∈ Z
    · have hsum_an : AnalyticAt ℂ (fun w => ∑ b ∈ Z.erase z, (kExt b : ℂ) * (w - b)⁻¹) z := by
        refine Finset.analyticAt_fun_sum _ fun b hb => ?_
        have hne : z - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
        exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hne)
      have hloc : g =ᶠ[𝓝 z] fun w => rem z hzZ w - ∑ b ∈ Z.erase z, (kExt b : ℂ) * (w - b)⁻¹ := by
        have hZfin : ∀ᶠ w in 𝓝[≠] z, w ∉ Z := by
          have : ((Z : Set ℂ) \ {z})ᶜ ∈ 𝓝 z :=
            ((Finset.finite_toSet Z).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
          filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with w hw hne hwZ
          exact hw ⟨hwZ, hne⟩
        have hnhd := (hrem_eq z hzZ).and hZfin
        rw [Filter.eventually_iff_exists_mem] at hnhd
        obtain ⟨V, hV, hVprop⟩ := hnhd
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
        obtain ⟨W, hW, hWV⟩ := hV
        filter_upwards [hW] with w hw
        by_cases hwz : w = z
        · subst hwz; simp [g, hzZ]
        · have ⟨h1, h2⟩ := hVprop w (hWV ⟨hw, hwz⟩)
          have hsum_split : ∑ b ∈ Z, (kExt b : ℂ) * (w - b)⁻¹ =
              (k z hzZ : ℂ) * (w - z)⁻¹ + ∑ b ∈ Z.erase z, (kExt b : ℂ) * (w - b)⁻¹ := by
            rw [← Finset.add_sum_erase Z _ hzZ]
            simp [kExt, hzZ]
          dsimp only [g, logDeriv]
          rw [dif_neg h2, hsum_split]
          linear_combination h1
      exact ((hrem_an z hzZ).sub hsum_an).congr hloc.symm
    · have hzS : z ∉ S := fun h => hzZ (hSP_fin.mem_toFinset.mpr ⟨h, hzP⟩)
      have hzNL : z ∉ L.lattice := fun h => hzS (Or.inl h)
      have hfz : f z ≠ 0 := fun h => hzS (Or.inr ⟨hzNL, h⟩)
      have hf_an : AnalyticAt ℂ f z := (L.analyticOnNhd_weierstrassP z hzNL).sub analyticAt_const
      have hld_an : AnalyticAt ℂ logDeriv z := hf_an.deriv.div hf_an hfz
      have hsum_an : AnalyticAt ℂ (fun w => ∑ b ∈ Z, (kExt b : ℂ) * (w - b)⁻¹) z := by
        refine Finset.analyticAt_fun_sum _ fun b hb => ?_
        have hne : z - b ≠ 0 := sub_ne_zero.mpr fun h => hzZ (h ▸ hb)
        exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hne)
      have hloc : g =ᶠ[𝓝 z] fun w => logDeriv w - ∑ b ∈ Z, (kExt b : ℂ) * (w - b)⁻¹ := by
        have hopen : (Z : Set ℂ)ᶜ ∈ 𝓝 z := (Finset.finite_toSet Z).isClosed.isOpen_compl.mem_nhds hzZ
        filter_upwards [hopen] with w hw
        have hw' : w ∉ Z := hw
        simp [g, hw']
      exact (hld_an.sub hsum_an).congr hloc.symm
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ g z}
  have hU_open : IsOpen U := isOpen_analyticAt ℂ g
  have hg_diff : DifferentiableOn ℂ g U := fun z hz => hz.differentiableAt.differentiableWithinAt
  have hg_para : paraInt z₀ (τ : ℂ) g = 0 :=
    paraInt_eq_zero_of_differentiableOn hU_open hg_diff
      (fun s hs t ht => hg_an _ ⟨(s, t), ⟨hs, ht⟩, rfl⟩)
  -- On the boundary of Pbar, no point lies in S (hence not in Z), so logDeriv = g + ∑ k_b / (z - b)
  have hbdry_not_S : ∀ z : ℂ,
      (∃ s ∈ Set.Icc (0 : ℝ) 1, z = z₀ + (s : ℂ)) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = z₀ + 1 + (t : ℂ) * (τ : ℂ)) ∨
      (∃ s ∈ Set.Icc (0 : ℝ) 1, z = z₀ + (s : ℂ) + (τ : ℂ)) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = z₀ + (t : ℂ) * (τ : ℂ)) → z ∉ S := by
    rintro z (⟨s, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨s, _, rfl⟩ | ⟨t, _, rfl⟩) hzS
    · exact (hshift _ hzS (s₀ + s) t₀ (by dsimp only [z₀]; push_cast; ring)).2 0 (by simp)
    · exact (hshift _ hzS (s₀ + 1) (t₀ + t) (by dsimp only [z₀]; push_cast; ring)).1 1 (by simp)
    · exact (hshift _ hzS (s₀ + s) (t₀ + 1) (by dsimp only [z₀]; push_cast; ring)).2 1 (by simp)
    · exact (hshift _ hzS s₀ (t₀ + t) (by dsimp only [z₀]; push_cast; ring)).1 0 (by simp)
  have hbdry_eq : ∀ z : ℂ, z ∉ Z → g z = logDeriv z - ∑ b ∈ Z, (kExt b : ℂ) * (z - b)⁻¹ := by
    intro z hz; simp [g, hz]
  have hld_per1 : ∀ z, logDeriv (z + 1) = logDeriv z := by
    intro z
    have h1 : f (z + 1) = f z := by
      dsimp only [f]; simpa [L, upperPeriodPair] using congrArg (· - c) (L.weierstrassP_add_coe z ⟨1, L.ω₂_mem_lattice⟩)
    have h2 : deriv f (z + 1) = deriv f z := by
      have hfun : (fun w => f (w + 1)) = f := funext fun w => by
        dsimp only [f]; simpa [L, upperPeriodPair] using congrArg (· - c) (L.weierstrassP_add_coe w ⟨1, L.ω₂_mem_lattice⟩)
      have := congrArg (fun φ => deriv φ z) hfun
      simpa [deriv_comp_add_const] using this
    dsimp only [logDeriv]; rw [h1, h2]
  have hld_perτ : ∀ z, logDeriv (z + (τ : ℂ)) = logDeriv z := by
    intro z
    have h1 : f (z + (τ : ℂ)) = f z := by
      dsimp only [f]; simpa [L, upperPeriodPair] using congrArg (· - c) (L.weierstrassP_add_coe z ⟨(τ : ℂ), L.ω₁_mem_lattice⟩)
    have h2 : deriv f (z + (τ : ℂ)) = deriv f z := by
      have hfun : (fun w => f (w + (τ : ℂ))) = f := funext fun w => by
        dsimp only [f]; simpa [L, upperPeriodPair] using congrArg (· - c) (L.weierstrassP_add_coe w ⟨(τ : ℂ), L.ω₁_mem_lattice⟩)
      have := congrArg (fun φ => deriv φ z) hfun
      simpa [deriv_comp_add_const] using this
    dsimp only [logDeriv]; rw [h1, h2]
  have hld_para : paraInt z₀ (τ : ℂ) logDeriv = 0 := paraInt_periodic hld_per1 hld_perτ
  have hcont_ld : ContinuousOn logDeriv (Sᶜ) := by
    intro z hz
    have hzNL : z ∉ L.lattice := fun h => hz (Or.inl h)
    have hfz : f z ≠ 0 := fun h => hz (Or.inr ⟨hzNL, h⟩)
    exact (((L.analyticOnNhd_weierstrassP z hzNL).sub analyticAt_const).deriv.div
      ((L.analyticOnNhd_weierstrassP z hzNL).sub analyticAt_const) hfz).continuousAt.continuousWithinAt
  have hInt_ld1 : IntervalIntegrable (fun s : ℝ => logDeriv (z₀ + (s : ℂ))) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact hcont_ld.comp (by fun_prop) fun s hs => hbdry_not_S _ (Or.inl ⟨s, hs, rfl⟩)
  have hInt_ld2 : IntervalIntegrable (fun t : ℝ => logDeriv (z₀ + 1 + (t : ℂ) * (τ : ℂ))) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact hcont_ld.comp (by fun_prop) fun t ht => hbdry_not_S _ (Or.inr (Or.inl ⟨t, ht, rfl⟩))
  have hInt_ld3 : IntervalIntegrable (fun s : ℝ => logDeriv (z₀ + (s : ℂ) + (τ : ℂ))) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact hcont_ld.comp (by fun_prop) fun s hs => hbdry_not_S _ (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩)))
  have hInt_ld4 : IntervalIntegrable (fun t : ℝ => logDeriv (z₀ + (t : ℂ) * (τ : ℂ))) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact hcont_ld.comp (by fun_prop) fun t ht => hbdry_not_S _ (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))
  have hInt_pole : ∀ b ∈ Z,
      IntervalIntegrable (fun s : ℝ => (kExt b : ℂ) * (z₀ + (s : ℂ) - b)⁻¹) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ => (kExt b : ℂ) * (z₀ + 1 + (t : ℂ) * (τ : ℂ) - b)⁻¹) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (fun s : ℝ => (kExt b : ℂ) * (z₀ + (s : ℂ) + (τ : ℂ) - b)⁻¹) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ => (kExt b : ℂ) * (z₀ + (t : ℂ) * (τ : ℂ) - b)⁻¹) MeasureTheory.volume 0 1 := by
    intro b hb
    have hbS : b ∈ S := (hSP_fin.mem_toFinset.mp hb).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((by fun_prop : ContinuousOn _ _).inv₀ fun s hs h0 =>
        hbdry_not_S _ (Or.inl ⟨s, hs, rfl⟩) (sub_eq_zero.mp h0 ▸ hbS))
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((by fun_prop : ContinuousOn _ _).inv₀ fun t ht h0 =>
        hbdry_not_S _ (Or.inr (Or.inl ⟨t, ht, rfl⟩)) (sub_eq_zero.mp h0 ▸ hbS))
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((by fun_prop : ContinuousOn _ _).inv₀ fun s hs h0 =>
        hbdry_not_S _ (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))) (sub_eq_zero.mp h0 ▸ hbS))
    · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((by fun_prop : ContinuousOn _ _).inv₀ fun t ht h0 =>
        hbdry_not_S _ (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩))) (sub_eq_zero.mp h0 ▸ hbS))
  have hg_eq_diff : paraInt z₀ (τ : ℂ) g =
      paraInt z₀ (τ : ℂ) (fun z => logDeriv z - ∑ b ∈ Z, (kExt b : ℂ) * (z - b)⁻¹) := by
    dsimp only [paraInt]
    have c1 : (∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ))) =
        ∫ s in (0 : ℝ)..1, (logDeriv (z₀ + (s : ℂ)) - ∑ b ∈ Z, (kExt b : ℂ) * (z₀ + (s : ℂ) - b)⁻¹) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact hbdry_eq _ fun hZ => hbdry_not_S _ (Or.inl ⟨s, hs, rfl⟩) (hSP_fin.mem_toFinset.mp hZ).1
    have c2 : (∫ t in (0 : ℝ)..1, g (z₀ + 1 + (t : ℂ) * (τ : ℂ))) =
        ∫ t in (0 : ℝ)..1, (logDeriv (z₀ + 1 + (t : ℂ) * (τ : ℂ)) -
          ∑ b ∈ Z, (kExt b : ℂ) * (z₀ + 1 + (t : ℂ) * (τ : ℂ) - b)⁻¹) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact hbdry_eq _ fun hZ => hbdry_not_S _ (Or.inr (Or.inl ⟨t, ht, rfl⟩)) (hSP_fin.mem_toFinset.mp hZ).1
    have c3 : (∫ s in (0 : ℝ)..1, g (z₀ + (s : ℂ) + (τ : ℂ))) =
        ∫ s in (0 : ℝ)..1, (logDeriv (z₀ + (s : ℂ) + (τ : ℂ)) -
          ∑ b ∈ Z, (kExt b : ℂ) * (z₀ + (s : ℂ) + (τ : ℂ) - b)⁻¹) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact hbdry_eq _ fun hZ => hbdry_not_S _ (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))) (hSP_fin.mem_toFinset.mp hZ).1
    have c4 : (∫ t in (0 : ℝ)..1, g (z₀ + (t : ℂ) * (τ : ℂ))) =
        ∫ t in (0 : ℝ)..1, (logDeriv (z₀ + (t : ℂ) * (τ : ℂ)) -
          ∑ b ∈ Z, (kExt b : ℂ) * (z₀ + (t : ℂ) * (τ : ℂ) - b)⁻¹) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact hbdry_eq _ fun hZ => hbdry_not_S _ (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩))) (hSP_fin.mem_toFinset.mp hZ).1
    rw [c1, c2, c3, c4]
  have hInt_sum (φ : ℂ → ℝ → ℂ)
      (hφ : ∀ b ∈ Z, IntervalIntegrable (φ b) MeasureTheory.volume 0 1) :
      IntervalIntegrable (fun x => ∑ b ∈ Z, φ b x) MeasureTheory.volume 0 1 := by
    have h := IntervalIntegrable.sum Z hφ
    have heq : (∑ b ∈ Z, φ b) = fun x => ∑ b ∈ Z, φ b x := by ext x; simp
    rwa [heq] at h
  rw [hg_para] at hg_eq_diff
  rw [paraInt_sub hInt_ld1 hInt_ld2 hInt_ld3 hInt_ld4
    (hInt_sum _ fun b hb => (hInt_pole b hb).1)
    (hInt_sum _ fun b hb => (hInt_pole b hb).2.1)
    (hInt_sum _ fun b hb => (hInt_pole b hb).2.2.1)
    (hInt_sum _ fun b hb => (hInt_pole b hb).2.2.2),
    hld_para, zero_sub,
    paraInt_sum Z _ (fun b hb => (hInt_pole b hb).1) (fun b hb => (hInt_pole b hb).2.1)
      (fun b hb => (hInt_pole b hb).2.2.1) (fun b hb => (hInt_pole b hb).2.2.2)] at hg_eq_diff
  have hsum_zero_C : (∑ b ∈ Z, (kExt b : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    have hterm : ∀ b ∈ Z, paraInt z₀ (τ : ℂ) (fun z => (kExt b : ℂ) * (z - b)⁻¹) =
        (kExt b : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      intro b hb
      obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := hZ_interior b hb
      rw [paraInt_const_mul, paraInt_inv_sub_eq_two_pi_I τ hs0 hs1 ht0 ht1]
    rw [Finset.sum_mul, ← Finset.sum_congr rfl hterm]
    exact neg_eq_zero.mp hg_eq_diff.symm
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsum_k_zero : ∑ b ∈ Z, kExt b = 0 := by
    have h1 : ((∑ b ∈ Z, kExt b : ℤ) : ℂ) = 0 := by
      push_cast
      exact (mul_eq_zero.mp hsum_zero_C).resolve_right h2piI
    exact_mod_cast h1
  -- Unique lattice point in Z: l₀ = ⌈s₀⌉ + ⌈t₀⌉ * τ
  let m₀ : ℤ := ⌊s₀⌋ + 1
  let n₀ : ℤ := ⌊t₀⌋ + 1
  let l₀ : ℂ := (m₀ : ℂ) + (n₀ : ℂ) * (τ : ℂ)
  have hl₀_L : l₀ ∈ L.lattice := (upperPeriodPair_mem_lattice_iff τ).mpr ⟨⟨m₀, rfl⟩, ⟨n₀, rfl⟩⟩
  have hl₀_Pbar : l₀ ∈ Pbar := by
    refine ⟨((m₀ : ℝ) - s₀, (n₀ : ℝ) - t₀), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · dsimp only [m₀]; push_cast; linarith [Int.lt_floor_add_one s₀]
    · dsimp only [m₀]; push_cast; linarith [Int.floor_le s₀]
    · dsimp only [n₀]; push_cast; linarith [Int.lt_floor_add_one t₀]
    · dsimp only [n₀]; push_cast; linarith [Int.floor_le t₀]
    · dsimp only [z₀, l₀]; push_cast; ring
  have hl₀_Z : l₀ ∈ Z := hSP_fin.mem_toFinset.mpr ⟨Or.inl hl₀_L, hl₀_Pbar⟩
  have hunique_L : ∀ a ∈ Z, a ∈ L.lattice → a = l₀ := by
    intro a ha haL
    obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := hZ_interior a ha
    have ha' : ((s₀ + s : ℝ) : ℂ) + ((t₀ + t : ℝ) : ℂ) * (τ : ℂ) ∈ L.lattice := by
      have heq : ((s₀ + s : ℝ) : ℂ) + ((t₀ + t : ℝ) : ℂ) * (τ : ℂ) =
          z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) := by dsimp only [z₀]; push_cast; ring
      rwa [heq]
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (upperPeriodPair_mem_lattice_iff τ).mp ha'
    have hm_eq : m = m₀ := by
      have h1 : (⌊s₀⌋ : ℝ) < (m : ℝ) := by linarith [Int.floor_le s₀]
      have h2 : (m : ℝ) < (⌊s₀⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one s₀]
      have h1' : ⌊s₀⌋ < m := by exact_mod_cast h1
      have h2' : m < ⌊s₀⌋ + 2 := by exact_mod_cast h2
      omega
    have hn_eq : n = n₀ := by
      have h1 : (⌊t₀⌋ : ℝ) < (n : ℝ) := by linarith [Int.floor_le t₀]
      have h2 : (n : ℝ) < (⌊t₀⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one t₀]
      have h1' : ⌊t₀⌋ < n := by exact_mod_cast h1
      have h2' : n < ⌊t₀⌋ + 2 := by exact_mod_cast h2
      omega
    dsimp only [z₀, l₀]
    rw [← hm_eq, ← hn_eq]
    have hms : (s₀ : ℂ) + (s : ℂ) = (m : ℂ) := by rw [← Complex.ofReal_add, hm]; simp
    have hnt : (t₀ : ℂ) + (t : ℂ) = (n : ℂ) := by rw [← Complex.ofReal_add, hn]; simp
    linear_combination hms + hnt * (τ : ℂ)
  have hsum_zeros : ∑ b ∈ Z.erase l₀, kExt b = 2 := by
    have h1 := Finset.add_sum_erase Z kExt hl₀_Z
    have hkl0 : kExt l₀ = -2 := by simp [kExt, hl₀_Z, hkL l₀ hl₀_Z hl₀_L]
    linarith
  have hk_ge_one : ∀ b ∈ Z.erase l₀, 1 ≤ kExt b := by
    intro b hb
    have hbZ : b ∈ Z := Finset.mem_of_mem_erase hb
    have hbNL : b ∉ L.lattice := fun h => (Finset.ne_of_mem_erase hb) (hunique_L b hbZ h)
    simp only [kExt, dif_pos hbZ]
    exact (hkNL b hbZ hbNL).1
  -- Map any zero z of f into Z.erase l₀
  have hshift_zero : ∀ z : ℂ, z ∉ L.lattice → ℘[L] z = c →
      ∃ b ∈ Z.erase l₀, z - b ∈ L.lattice := by
    intro z hzNL hzp
    obtain ⟨s, t, rfl⟩ := upperPeriodPair_coords_exists τ z
    let dm : ℤ := ⌊s - s₀⌋
    let dn : ℤ := ⌊t - t₀⌋
    let b : ℂ := ((s - dm : ℝ) : ℂ) + ((t - dn : ℝ) : ℂ) * (τ : ℂ)
    have hzb_L : ((s : ℂ) + (t : ℂ) * (τ : ℂ)) - b ∈ L.lattice := by
      have : ((s : ℂ) + (t : ℂ) * (τ : ℂ)) - b = (dm : ℂ) + (dn : ℂ) * (τ : ℂ) := by
        dsimp only [b]; push_cast; ring
      rw [this]
      exact (upperPeriodPair_mem_lattice_iff τ).mpr ⟨⟨dm, rfl⟩, ⟨dn, rfl⟩⟩
    have hbNL : b ∉ L.lattice := fun hbL => by
      have h1 : (s : ℂ) + (t : ℂ) * (τ : ℂ) = (((s : ℂ) + (t : ℂ) * (τ : ℂ)) - b) + b := by ring
      rw [h1] at hzNL
      exact hzNL (L.lattice.add_mem hzb_L hbL)
    have hbp : ℘[L] b = c := by
      have h1 : b = ((s : ℂ) + (t : ℂ) * (τ : ℂ)) - (((s : ℂ) + (t : ℂ) * (τ : ℂ)) - b) := by ring
      rw [h1, L.weierstrassP_sub_coe _ ⟨_, hzb_L⟩, hzp]
    have hbP : b ∈ Pbar := by
      refine ⟨(s - dm - s₀, t - dn - t₀), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · dsimp only [dm]; linarith [Int.floor_le (s - s₀)]
      · dsimp only [dm]; linarith [Int.lt_floor_add_one (s - s₀)]
      · dsimp only [dn]; linarith [Int.floor_le (t - t₀)]
      · dsimp only [dn]; linarith [Int.lt_floor_add_one (t - t₀)]
      · dsimp only [z₀, b]; push_cast; ring
    have hbZ : b ∈ Z := hSP_fin.mem_toFinset.mpr ⟨Or.inr ⟨hbNL, sub_eq_zero.mpr hbp⟩, hbP⟩
    have hb_ne : b ≠ l₀ := fun h => hbNL (h ▸ hl₀_L)
    exact ⟨b, Finset.mem_erase.mpr ⟨hb_ne, hbZ⟩, hzb_L⟩
  have hcard_le_two : (Z.erase l₀).card ≤ 2 := by
    have hle : ((Z.erase l₀).card : ℤ) ≤ ∑ b ∈ Z.erase l₀, kExt b := by
      calc ((Z.erase l₀).card : ℤ) = ∑ _b ∈ Z.erase l₀, (1 : ℤ) := by simp
        _ ≤ ∑ b ∈ Z.erase l₀, kExt b := Finset.sum_le_sum hk_ge_one
    linarith
  have hge2_unique : ∀ b ∈ Z.erase l₀, 2 ≤ kExt b → ∀ b' ∈ Z.erase l₀, b' = b := by
    intro b hb hkb b' hb'
    by_contra hne
    have hsub : ({b, b'} : Finset ℂ) ⊆ Z.erase l₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => le_trans (by norm_num) (hk_ge_one x hx)
    rw [Finset.sum_pair (Ne.symm hne)] at hle
    linarith [hk_ge_one b' hb']
  constructor
  · intro z w hzNL hwNL hzp hwp
    obtain ⟨bz, hbz, hzb_L⟩ := hshift_zero z hzNL hzp
    obtain ⟨bw, hbw, hwb_L⟩ := hshift_zero w hwNL hwp
    have hneg_NL : -z ∉ L.lattice := fun h => hzNL (by simpa using L.lattice.neg_mem h)
    have hneg_p : ℘[L] (-z) = c := by rw [L.weierstrassP_neg, hzp]
    obtain ⟨bnz, hbnz, hnzb_L⟩ := hshift_zero (-z) hneg_NL hneg_p
    by_cases h2z : 2 * z ∈ L.lattice
    · have hdpz : ℘'[L] z = 0 := by
        have h1 : -z + (2 * z) = z := by ring
        have h2 : ℘'[L] z = ℘'[L] (-z) := by
          conv_lhs => rw [← h1]
          exact L.derivWeierstrassP_add_coe (-z) ⟨2 * z, h2z⟩
        rw [L.derivWeierstrassP_neg] at h2
        have : (2 : ℂ) * ℘'[L] z = 0 := by linear_combination h2
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      have hdpbz : ℘'[L] bz = 0 := by
        have h1 : bz = z - (z - bz) := by ring
        rw [h1, L.derivWeierstrassP_sub_coe z ⟨z - bz, hzb_L⟩, hdpz]
      have hkbz : 2 ≤ kExt bz := by
        have hbzZ := Finset.mem_of_mem_erase hbz
        have hbzNL : bz ∉ L.lattice := fun h => (Finset.ne_of_mem_erase hbz) (hunique_L bz hbzZ h)
        simp only [kExt, dif_pos hbzZ]
        exact (hkNL bz hbzZ hbzNL).2 hdpbz
      have heq : bw = bz := hge2_unique bz hbz hkbz bw hbw
      left
      have : z - w = (z - bz) - (w - bw) := by rw [heq]; ring
      rw [this]
      exact L.lattice.sub_mem hzb_L hwb_L
    · have hne_bz_bnz : bz ≠ bnz := by
        intro heq
        have h1 : 2 * z = (z - bz) - (-z - bnz) := by rw [heq]; ring
        rw [h1] at h2z
        exact h2z (L.lattice.sub_mem hzb_L hnzb_L)
      have hpair : Z.erase l₀ = {bz, bnz} := by
        have hsub : ({bz, bnz} : Finset ℂ) ⊆ Z.erase l₀ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard : ({bz, bnz} : Finset ℂ).card = 2 := Finset.card_pair hne_bz_bnz
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hbw
      rcases hbw with rfl | rfl
      · left
        have : z - w = (z - bw) - (w - bw) := by ring
        rw [this]
        exact L.lattice.sub_mem hzb_L hwb_L
      · right
        have : z + w = (w - bw) - (-z - bw) := by ring
        rw [this]
        exact L.lattice.sub_mem hwb_L hnzb_L
  · intro z hzNL hzp hdpz
    by_contra h2z
    obtain ⟨bz, hbz, hzb_L⟩ := hshift_zero z hzNL hzp
    have hneg_NL : -z ∉ L.lattice := fun h => hzNL (by simpa using L.lattice.neg_mem h)
    have hneg_p : ℘[L] (-z) = c := by rw [L.weierstrassP_neg, hzp]
    obtain ⟨bnz, hbnz, hnzb_L⟩ := hshift_zero (-z) hneg_NL hneg_p
    have hdpbz : ℘'[L] bz = 0 := by
      have h1 : bz = z - (z - bz) := by ring
      rw [h1, L.derivWeierstrassP_sub_coe z ⟨z - bz, hzb_L⟩, hdpz]
    have hkbz : 2 ≤ kExt bz := by
      have hbzZ := Finset.mem_of_mem_erase hbz
      have hbzNL : bz ∉ L.lattice := fun h => (Finset.ne_of_mem_erase hbz) (hunique_L bz hbzZ h)
      simp only [kExt, dif_pos hbzZ]
      exact (hkNL bz hbzZ hbzNL).2 hdpbz
    have heq : bnz = bz := hge2_unique bz hbz hkbz bnz hbnz
    have h1 : 2 * z = (z - bz) - (-z - bnz) := by rw [heq]; ring
    rw [h1] at h2z
    exact h2z (L.lattice.sub_mem hzb_L hnzb_L)

private lemma derivWeierstrassP_eq_zero_iff (τ : ℍ) {z : ℂ} (hz : z ∉ (upperPeriodPair τ).lattice) :
    ℘'[upperPeriodPair τ] z = 0 ↔ 2 * z ∈ (upperPeriodPair τ).lattice := by
  let L := upperPeriodPair τ
  constructor
  · exact (weierstrassP_preimage_eq_or_neg τ (℘[L] z)).2 z hz rfl
  · intro h2z
    have h1 : -z + (2 * z) = z := by ring
    have h2 : ℘'[L] z = ℘'[L] (-z) := by
      conv_lhs => rw [← h1]
      exact L.derivWeierstrassP_add_coe (-z) ⟨2 * z, h2z⟩
    rw [L.derivWeierstrassP_neg] at h2
    have : (2 : ℂ) * ℘'[L] z = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero

private lemma weierstrassP_eq_iff (τ : ℍ) {z w : ℂ}
    (hz : z ∉ (upperPeriodPair τ).lattice) (hw : w ∉ (upperPeriodPair τ).lattice) :
    ℘[upperPeriodPair τ] z = ℘[upperPeriodPair τ] w ↔
      z - w ∈ (upperPeriodPair τ).lattice ∨ z + w ∈ (upperPeriodPair τ).lattice := by
  let L := upperPeriodPair τ
  constructor
  · intro heq
    exact (weierstrassP_preimage_eq_or_neg τ (℘[L] w)).1 z w hz hw heq rfl
  · rintro (hsub | hadd)
    · have : z = w + (z - w) := by ring
      rw [this, L.weierstrassP_add_coe w ⟨z - w, hsub⟩]
    · have : z = -w + (z + w) := by ring
      rw [this, L.weierstrassP_add_coe (-w) ⟨z + w, hadd⟩, L.weierstrassP_neg]

-- Addition theorem for ℘ and ℘' (generic case: 2v ∉ L and u ∉ L ∪ (v + L) ∪ (-v + L))
private lemma weierstrassP_add_formula_generic (τ : ℍ) {v : ℂ}
    (hv : v ∉ (upperPeriodPair τ).lattice) (h2v : 2 * v ∉ (upperPeriodPair τ).lattice) :
    let L := upperPeriodPair τ
    ∀ u : ℂ, u ∉ L.lattice → u - v ∉ L.lattice → u + v ∉ L.lattice →
      let lam := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
      ℘[L] (u + v) = lam ^ 2 / 4 - ℘[L] u - ℘[L] v ∧
      ℘'[L] (u + v) = -lam * (℘[L] (u + v) - ℘[L] u) - ℘'[L] u := by
  intro L
  have hdpv_ne : ℘'[L] v ≠ 0 := by
    intro h0; exact h2v ((derivWeierstrassP_eq_zero_iff τ hv).mp h0)
  let badU : Set ℂ :=
    (L.lattice : Set ℂ) ∪ ((fun z => z + v) '' (L.lattice : Set ℂ)) ∪
      ((fun z => z - v) '' (L.lattice : Set ℂ))
  have hbadU_mem (u : ℂ) : u ∈ badU ↔ u ∈ L.lattice ∨ u - v ∈ L.lattice ∨ u + v ∈ L.lattice := by
    simp only [badU, Set.mem_union, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ((h | ⟨l, hl, rfl⟩) | ⟨l, hl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa using hl))
      · exact Or.inr (Or.inr (by simpa using hl))
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨u - v, h, by ring⟩)
      · exact Or.inr ⟨u + v, h, by ring⟩
  -- Define doubly-periodic entire function F_v(u) = ℘(u+v) + ℘(u) + ℘(v) - lam^2 / 4
  -- Wait: first compute analytic expressions at u = 0, u = v, u = -v
  let rawF : ℂ → ℂ := fun u =>
    ℘[L] (u + v) + ℘[L] u + ℘[L] v - ((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) ^ 2 / 4
  have hrawF_per : ∀ u : ℂ, ∀ l : L.lattice, rawF (u + l) = rawF u := by
    intro u l
    dsimp only [rawF]
    have h1 : u + (l : ℂ) + v = (u + v) + (l : ℂ) := by ring
    rw [h1, L.weierstrassP_add_coe (u + v) l, L.weierstrassP_add_coe u l,
      L.derivWeierstrassP_add_coe u l]
  -- Local analytic extension at u = 0
  let A0 : ℂ → ℂ := ℘[L - (0 : ℂ)]
  let B0 : ℂ → ℂ := ℘'[L - (0 : ℂ)]
  have hA0_an : AnalyticAt ℂ A0 0 := L.analyticAt_weierstrassPExcept 0
  have hB0_an : AnalyticAt ℂ B0 0 := L.analyticAt_derivWeierstrassPExcept 0
  have hA0_0 : A0 0 = 0 := by
    have := L.iteratedDeriv_weierstrassPExcept_self 0 (n := 0)
    simp [A0] at this ⊢
  have hB0_0 : B0 0 = 0 := by
    have := L.iteratedDeriv_derivWeierstrassPExcept_self 0 (n := 0)
    simp [B0] at this ⊢
  let F_at_0 : ℂ → ℂ := fun u =>
    ℘[L] (u + v) + A0 u + ℘[L] v +
      (2 * (A0 u - ℘[L] v) + u ^ 2 * (A0 u - ℘[L] v) ^ 2 + u * (B0 u - ℘'[L] v) -
        u ^ 4 * (B0 u - ℘'[L] v) ^ 2 / 4) / (1 + u ^ 2 * (A0 u - ℘[L] v)) ^ 2
  have hF0_an : AnalyticAt ℂ F_at_0 0 := by
    have hpv_an : AnalyticAt ℂ (fun u => ℘[L] (u + v)) 0 := by
      have h1 : AnalyticAt ℂ ℘[L] (0 + v) := L.analyticOnNhd_weierstrassP (0 + v) (by simpa using hv)
      exact h1.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) 0) rfl
    have hden0 : (1 + (0 : ℂ) ^ 2 * (A0 0 - ℘[L] v)) ^ 2 ≠ 0 := by norm_num
    dsimp only [F_at_0]
    fun_prop (disch := exact hden0)
  have hF0_val : F_at_0 0 = 0 := by
    simp [F_at_0, hA0_0]
    ring
  have hF0_eq : ∀ᶠ u in 𝓝[≠] (0 : ℂ), rawF u = F_at_0 u := by
    have hnhd : badUᶜ ∈ 𝓝[≠] (0 : ℂ) := by
      have h1 : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
        L.compl_lattice_sdiff_singleton_mem_nhds 0
      have h2 : ((fun z => z + v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
        have hcl : IsClosed ((fun z => z + v) '' (L.lattice : Set ℂ)) :=
          (Homeomorph.addRight v).isClosed_image.mpr L.isClosed_lattice
        refine hcl.isOpen_compl.mem_nhds ?_
        rintro ⟨l, hl, heq⟩
        have hvL : v = -l := by linear_combination heq
        exact hv (hvL ▸ L.lattice.neg_mem hl)
      have h3 : ((fun z => z - v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
        have hcl : IsClosed ((fun z => z - v) '' (L.lattice : Set ℂ)) :=
          (Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice
        refine hcl.isOpen_compl.mem_nhds ?_
        rintro ⟨l, hl, heq⟩
        have hvL : v = l := by linear_combination -heq
        exact hv (hvL ▸ hl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3)),
        self_mem_nhdsWithin] with u ⟨hu1, hu2, hu3⟩ hu0 hubad
      rcases hubad with (huL | hu2') | hu3'
      · exact hu1 ⟨huL, hu0⟩
      · exact hu2 hu2'
      · exact hu3 hu3'
    filter_upwards [hnhd, self_mem_nhdsWithin] with u hu (hu0 : u ≠ 0)
    have hu_not := (hbadU_mem u).not.mp hu
    push Not at hu_not
    have hp_ne : ℘[L] u - ℘[L] v ≠ 0 := by
      intro h0
      rcases (weierstrassP_eq_iff τ hu_not.1 hv).mp (sub_eq_zero.mp h0) with h | h
      · exact hu_not.2.1 h
      · exact hu_not.2.2 h
    have hp_eq : ℘[L] u = A0 u + 1 / u ^ 2 := by
      have hdef := L.weierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
      simp only [zero_pow two_ne_zero, div_zero, zero_sub, sub_zero] at hdef
      dsimp only [A0]
      linear_combination -hdef
    have hdp_eq : ℘'[L] u = B0 u - 2 / u ^ 3 := by
      have hdef := L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
      simp only [sub_zero] at hdef
      dsimp only [B0]
      linear_combination -hdef
    have hden_ne : 1 + u ^ 2 * (A0 u - ℘[L] v) ≠ 0 := by
      intro h0
      apply hp_ne
      rw [hp_eq]
      have h1 : u ^ 2 * (A0 u + 1 / u ^ 2 - ℘[L] v) = 1 + u ^ 2 * (A0 u - ℘[L] v) := by
        rw [mul_sub, mul_add, mul_one_div_cancel (pow_ne_zero 2 hu0)]
        ring
      exact (mul_eq_zero.mp (h1.trans h0)).resolve_left (pow_ne_zero 2 hu0)
    have hp_frac : ℘[L] u - ℘[L] v = (1 + u ^ 2 * (A0 u - ℘[L] v)) / u ^ 2 := by
      rw [hp_eq]; field_simp [hu0]; ring
    have hdp_frac : ℘'[L] u - ℘'[L] v = (-2 + u ^ 3 * (B0 u - ℘'[L] v)) / u ^ 3 := by
      rw [hdp_eq]; field_simp [hu0]; ring
    have hlam_eq : (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v) =
        (-2 + u ^ 3 * (B0 u - ℘'[L] v)) / (u * (1 + u ^ 2 * (A0 u - ℘[L] v))) := by
      rw [hp_frac, hdp_frac]
      field_simp [hu0, hden_ne]
    dsimp only [rawF, F_at_0]
    rw [hlam_eq, hp_eq]
    field_simp [hu0, hden_ne]
    ring
  -- Local analytic extension at u = v
  let q1 : ℂ → ℂ := dslope ℘[L] v
  let q2 : ℂ → ℂ := dslope ℘'[L] v
  have hq1_an : AnalyticAt ℂ q1 v := by
    obtain ⟨p, hp⟩ := L.analyticOnNhd_weierstrassP v hv
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hq2_an : AnalyticAt ℂ q2 v := by
    obtain ⟨p, hp⟩ := L.analyticOnNhd_derivWeierstrassP v hv
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hq1_val : q1 v = ℘'[L] v := by
    simp [q1, dslope_same, L.deriv_weierstrassP]
  let F_at_v : ℂ → ℂ := fun u =>
    ℘[L] (u + v) + ℘[L] u + ℘[L] v - (q2 u / q1 u) ^ 2 / 4
  have hFv_an : AnalyticAt ℂ F_at_v v := by
    have h1 : AnalyticAt ℂ (fun u => ℘[L] (u + v)) v :=
      (L.analyticOnNhd_weierstrassP (v + v) (by simpa [two_mul] using h2v)).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) v) rfl
    have h2 : AnalyticAt ℂ ℘[L] v := L.analyticOnNhd_weierstrassP v hv
    dsimp only [F_at_v]
    have hq1ne : q1 v ≠ 0 := by rw [hq1_val]; exact hdpv_ne
    fun_prop (disch := exact hq1ne)
  have hFv_eq : ∀ᶠ u in 𝓝[≠] v, rawF u = F_at_v u := by
    filter_upwards [self_mem_nhdsWithin] with u (huv : u ≠ v)
    have h1 : (u - v) * q1 u = ℘[L] u - ℘[L] v := by
      simpa [q1, smul_eq_mul] using sub_smul_dslope ℘[L] v u
    have h2 : (u - v) * q2 u = ℘'[L] u - ℘'[L] v := by
      simpa [q2, smul_eq_mul] using sub_smul_dslope ℘'[L] v u
    have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    dsimp only [rawF, F_at_v]
    rw [← h1, ← h2, mul_div_mul_left _ _ hne]
  -- Local analytic extension at u = -v
  let f1 : ℂ → ℂ := fun w => ℘[L] (w - v) - ℘[L] v
  let f2 : ℂ → ℂ := fun w => ℘'[L] (w - v) - ℘'[L] v
  have hf1_an : AnalyticAt ℂ f1 0 :=
    ((L.analyticOnNhd_weierstrassP (0 - v) (by simpa using L.lattice.neg_mem_iff.not.mpr hv)).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - v) 0) rfl).sub analyticAt_const
  have hf2_an : AnalyticAt ℂ f2 0 :=
    ((L.analyticOnNhd_derivWeierstrassP (0 - v) (by simpa using L.lattice.neg_mem_iff.not.mpr hv)).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - v) 0) rfl).sub analyticAt_const
  have hf1_0 : f1 0 = 0 := by simp [f1, L.weierstrassP_neg]
  have hf2_0 : f2 0 = -2 * ℘'[L] v := by simp [f2, L.derivWeierstrassP_neg]; ring
  let h1 : ℂ → ℂ := dslope f1 0
  have hh1_an : AnalyticAt ℂ h1 0 := by
    obtain ⟨p, hp⟩ := hf1_an; exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hh1_0 : h1 0 = -℘'[L] v := by
    dsimp only [h1]
    rw [dslope_same]
    have hd : HasDerivAt f1 (℘'[L] (-v)) 0 := by
      have hp : HasDerivAt ℘[L] (℘'[L] (-v)) (0 - v) := by
        rw [zero_sub, ← L.deriv_weierstrassP]
        exact (L.analyticOnNhd_weierstrassP (-v) (L.lattice.neg_mem_iff.not.mpr hv)).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun w => w - v) 1 0 := (hasDerivAt_id 0).sub_const v
      simpa [f1, Function.comp_def] using (hp.comp 0 hlin).sub_const (℘[L] v)
    rw [hd.deriv, L.derivWeierstrassP_neg]
  let gdiff : ℂ → ℂ := fun w => 2 * h1 w - f2 w
  have hgdiff_an : AnalyticAt ℂ gdiff 0 := (analyticAt_const.mul hh1_an).sub hf2_an
  have hgdiff_0 : gdiff 0 = 0 := by simp [gdiff, hh1_0, hf2_0]
  have hderiv_gdiff_0 : deriv gdiff 0 = 0 := by
    -- Compute deriv h1 0 = (1/2) * deriv (deriv f1) 0 and deriv f2 0 = deriv (deriv f1) 0
    have hf1_eq : f1 = fun w => w * h1 w := funext fun w => by
      have := sub_smul_dslope_of_zero hf1_0 w
      simpa [h1, smul_eq_mul] using this.symm
    have hd_f1 : deriv f1 =ᶠ[𝓝 0] fun w => h1 w + w * deriv h1 w := by
      filter_upwards [hh1_an.eventually_analyticAt] with w hw
      rw [hf1_eq]
      have hd1 : HasDerivAt (fun x : ℂ => x) 1 w := hasDerivAt_id w
      have hd2 : HasDerivAt h1 (deriv h1 w) w := hw.differentiableAt.hasDerivAt
      have hmul : HasDerivAt (fun x : ℂ => x * h1 x) (1 * h1 w + w * deriv h1 w) w := hd1.mul hd2
      simpa using hmul.deriv
    have hd2_f1_0 : deriv (deriv f1) 0 = 2 * deriv h1 0 := by
      rw [hd_f1.deriv_eq]
      have hd1 : HasDerivAt h1 (deriv h1 0) 0 := hh1_an.differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun w : ℂ => w * deriv h1 w) (deriv h1 0) 0 := by
        have h_id : HasDerivAt (fun w : ℂ => w) 1 0 := hasDerivAt_id 0
        have h_dh : HasDerivAt (deriv h1) (deriv (deriv h1) 0) 0 :=
          hh1_an.deriv.differentiableAt.hasDerivAt
        have hmul : HasDerivAt (fun w : ℂ => w * deriv h1 w)
            (1 * deriv h1 0 + 0 * deriv (deriv h1) 0) 0 := h_id.mul h_dh
        simpa using hmul
      have hadd : HasDerivAt (fun w : ℂ => h1 w + w * deriv h1 w) (deriv h1 0 + deriv h1 0) 0 :=
        hd1.add hd2
      linear_combination hadd.deriv
    have hf2_eq_df1 : f2 =ᶠ[𝓝 0] fun w => deriv f1 w - ℘'[L] v := by
      filter_upwards [(L.isClosed_lattice.isOpen_compl.preimage (continuous_sub_right v)).mem_nhds
        (by simpa using L.lattice.neg_mem_iff.not.mpr hv)] with w hw
      have hp : HasDerivAt ℘[L] (℘'[L] (w - v)) (w - v) := by
        rw [← L.deriv_weierstrassP]
        exact (L.analyticOnNhd_weierstrassP (w - v) hw).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun x => x - v) 1 w := (hasDerivAt_id w).sub_const v
      have hdf1 : deriv f1 w = ℘'[L] (w - v) := by
        have hcomp : HasDerivAt f1 (℘'[L] (w - v)) w := by
          simpa [f1, Function.comp_def] using (hp.comp w hlin).sub_const (℘[L] v)
        exact hcomp.deriv
      simp [f2, hdf1]
    have hdf2_0 : deriv f2 0 = deriv (deriv f1) 0 := by
      rw [hf2_eq_df1.deriv_eq, deriv_sub_const]
    have hdg : deriv gdiff 0 = 2 * deriv h1 0 - deriv f2 0 := by
      have hd1 : HasDerivAt (fun w => 2 * h1 w) (2 * deriv h1 0) 0 :=
        hh1_an.differentiableAt.hasDerivAt.const_mul 2
      have hd2 : HasDerivAt f2 (deriv f2 0) 0 := hf2_an.differentiableAt.hasDerivAt
      exact (hd1.sub hd2).deriv
    rw [hdg, hdf2_0, hd2_f1_0, sub_self]
  let r1 : ℂ → ℂ := dslope gdiff 0
  let r2 : ℂ → ℂ := dslope r1 0
  have hr1_an : AnalyticAt ℂ r1 0 := by
    obtain ⟨p, hp⟩ := hgdiff_an; exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hr2_an : AnalyticAt ℂ r2 0 := by
    obtain ⟨p, hp⟩ := hr1_an; exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hr1_0 : r1 0 = 0 := by simp [r1, dslope_same, hderiv_gdiff_0]
  have hgdiff_factor : ∀ w, gdiff w = w ^ 2 * r2 w := by
    intro w
    have h1' : w * r1 w = gdiff w := by
      simpa [r1, smul_eq_mul] using sub_smul_dslope_of_zero hgdiff_0 w
    have h2' : w * r2 w = r1 w := by
      simpa [r2, smul_eq_mul] using sub_smul_dslope_of_zero hr1_0 w
    rw [← h1', ← h2']; ring
  let F_at_negv : ℂ → ℂ := fun u =>
    let w := u + v
    A0 w + ℘[L] u + ℘[L] v + (2 * h1 w + f2 w) * r2 w / (4 * h1 w ^ 2)
  have hFnv_an : AnalyticAt ℂ F_at_negv (-v) := by
    have hw0 : (-v) + v = 0 := neg_add_cancel v
    have hh1_ne : 4 * h1 ((-v) + v) ^ 2 ≠ 0 := by
      rw [hw0, hh1_0]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (neg_ne_zero.mpr hdpv_ne))
    have hcomp_A0 : AnalyticAt ℂ (fun u => A0 (u + v)) (-v) :=
      hA0_an.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) (-v)) hw0
    have hcomp_h1 : AnalyticAt ℂ (fun u => h1 (u + v)) (-v) :=
      hh1_an.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) (-v)) hw0
    have hcomp_f2 : AnalyticAt ℂ (fun u => f2 (u + v)) (-v) :=
      hf2_an.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) (-v)) hw0
    have hcomp_r2 : AnalyticAt ℂ (fun u => r2 (u + v)) (-v) :=
      hr2_an.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) (-v)) hw0
    have hp_an : AnalyticAt ℂ ℘[L] (-v) :=
      L.analyticOnNhd_weierstrassP (-v) (L.lattice.neg_mem_iff.not.mpr hv)
    dsimp only [F_at_negv]
    exact ((hcomp_A0.add hp_an).add analyticAt_const).add
      ((((analyticAt_const.mul hcomp_h1).add hcomp_f2).mul hcomp_r2).div
        (analyticAt_const.mul (hcomp_h1.pow 2)) hh1_ne)
  have hFnv_eq : ∀ᶠ u in 𝓝[≠] (-v), rawF u = F_at_negv u := by
    have hnhd_h1 : ∀ᶠ u in 𝓝 (-v), h1 (u + v) ≠ 0 := by
      have hcont : ContinuousAt (fun u => h1 (u + v)) (-v) :=
        (hh1_an.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) (-v))
          (neg_add_cancel v)).continuousAt
      exact hcont.eventually_ne (by rw [neg_add_cancel, hh1_0]; exact neg_ne_zero.mpr hdpv_ne)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhd_h1]
      with u (huv : u ≠ -v) hh1u
    have hw_ne : u + v ≠ 0 := fun h => huv (eq_neg_of_add_eq_zero_left h)
    have hpw : ℘[L] (u + v) = A0 (u + v) + 1 / (u + v) ^ 2 := by
      have hdef := L.weierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ (u + v)
      simp only [zero_pow two_ne_zero, div_zero, zero_sub, sub_zero] at hdef
      dsimp only [A0]
      linear_combination -hdef
    have hf1_u : ℘[L] u - ℘[L] v = (u + v) * h1 (u + v) := by
      have h1' : (u + v) * h1 (u + v) = f1 (u + v) := by
        simpa [h1, smul_eq_mul] using sub_smul_dslope_of_zero hf1_0 (u + v)
      simpa [f1] using h1'.symm
    have hf2_u : ℘'[L] u - ℘'[L] v = f2 (u + v) := by simp [f2]
    have hfact := hgdiff_factor (u + v)
    dsimp only [gdiff] at hfact
    dsimp only [rawF, F_at_negv]
    rw [hpw, hf1_u, hf2_u]
    have hnum_eq : 4 * h1 (u + v) ^ 2 - f2 (u + v) ^ 2 =
        (2 * h1 (u + v) + f2 (u + v)) * ((u + v) ^ 2 * r2 (u + v)) := by
      rw [← hfact]; ring
    field_simp [hw_ne, hh1u]
    linear_combination hnum_eq
  -- Assemble the entire doubly-periodic function F_ext
  classical
  let F_ext : ℂ → ℂ := fun u =>
    if u ∈ L.lattice then 0
    else if u - v ∈ L.lattice then F_at_v v
    else if u + v ∈ L.lattice then F_at_negv (-v)
    else rawF u
  have hFext_per : ∀ u : ℂ, ∀ l : L.lattice, F_ext (u + l) = F_ext u := by
    intro u l
    have h1 : u + (l : ℂ) ∈ L.lattice ↔ u ∈ L.lattice := by
      simpa using L.lattice.toAddSubgroup.add_mem_cancel_right (y := u) l.2
    have h2 : (u + (l : ℂ)) - v ∈ L.lattice ↔ u - v ∈ L.lattice := by
      rw [show (u + (l : ℂ)) - v = (u - v) + (l : ℂ) by ring]
      simpa using L.lattice.toAddSubgroup.add_mem_cancel_right (y := u - v) l.2
    have h3 : (u + (l : ℂ)) + v ∈ L.lattice ↔ u + v ∈ L.lattice := by
      rw [show (u + (l : ℂ)) + v = (u + v) + (l : ℂ) by ring]
      simpa using L.lattice.toAddSubgroup.add_mem_cancel_right (y := u + v) l.2
    dsimp only [F_ext]
    rw [if_congr h1 rfl (if_congr h2 rfl (if_congr h3 rfl (hrawF_per u l)))]
  have hFext_an : ∀ u : ℂ, AnalyticAt ℂ F_ext u := by
    intro u
    by_cases huL : u ∈ L.lattice
    · have hshift : F_ext = fun w => F_ext (w - u) := funext fun w => by
        have h := hFext_per (w - u) ⟨u, huL⟩
        change F_ext ((w - u) + u) = F_ext (w - u) at h
        rw [sub_add_cancel] at h
        exact h
      rw [hshift]
      have hloc0 : F_ext =ᶠ[𝓝 0] F_at_0 := by
        have hnhd_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∉ badU := by
          have h1 : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
          have hcl2 : IsClosed ((fun z => z + v) '' (L.lattice : Set ℂ)) :=
            (Homeomorph.addRight v).isClosed_image.mpr L.isClosed_lattice
          have h2 : ((fun z => z + v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
            refine hcl2.isOpen_compl.mem_nhds ?_
            rintro ⟨l, hl, heq⟩
            exact hv (by rw [eq_neg_of_add_eq_zero_right heq]; exact L.lattice.neg_mem hl)
          have hcl3 : IsClosed ((fun z => z - v) '' (L.lattice : Set ℂ)) :=
            (Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice
          have h3 : ((fun z => z - v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
            refine hcl3.isOpen_compl.mem_nhds ?_
            rintro ⟨l, hl, heq⟩
            exact hv (by rw [← sub_eq_zero.mp heq]; exact hl)
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3)),
            self_mem_nhdsWithin] with w ⟨hw1, hw2, hw3⟩ hw0 hwb
          rcases hwb with (hwL | hw2') | hw3'
          · exact hw1 ⟨hwL, hw0⟩
          · exact hw2 hw2'
          · exact hw3 hw3'
        have hcomb := hF0_eq.and hnhd_ne
        rw [Filter.eventually_iff_exists_mem] at hcomb
        obtain ⟨V, hV, hVp⟩ := hcomb
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
        obtain ⟨W, hW, hWV⟩ := hV
        filter_upwards [hW] with w hw
        by_cases hw0 : w = 0
        · subst hw0; simp [F_ext, L.lattice.zero_mem, hF0_val]
        · have ⟨h1, h2⟩ := hVp w (hWV ⟨hw, hw0⟩)
          have hnot := (hbadU_mem w).not.mp h2
          push Not at hnot
          simp [F_ext, hnot.1, hnot.2.1, hnot.2.2, h1]
      exact (hF0_an.congr hloc0.symm).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - u) u) (sub_self u)
    · by_cases huv : u - v ∈ L.lattice
      · have hshift : F_ext = fun w => F_ext (w - (u - v)) := funext fun w => by
          have h := hFext_per (w - (u - v)) ⟨u - v, huv⟩
          change F_ext ((w - (u - v)) + (u - v)) = F_ext (w - (u - v)) at h
          rw [sub_add_cancel] at h
          exact h
        rw [hshift]
        have hlocv : F_ext =ᶠ[𝓝 v] F_at_v := by
          have hnhd_ne : ∀ᶠ w in 𝓝[≠] v, w ∉ badU := by
            have h1 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v := L.isClosed_lattice.isOpen_compl.mem_nhds hv
            have h2 : (((fun z => z + v) '' (L.lattice : Set ℂ)) \ {v})ᶜ ∈ 𝓝 v := by
              have h0 := L.compl_lattice_sdiff_singleton_mem_nhds 0
              have : (fun w => w - v) ⁻¹' (((L.lattice : Set ℂ) \ {0})ᶜ) ∈ 𝓝 v :=
                (continuous_sub_right v).continuousAt.preimage_mem_nhds (by simpa using h0)
              filter_upwards [this] with w hw ⟨⟨l, hl, heq⟩, hne⟩
              exact hw ⟨by simpa [← heq] using hl, sub_ne_zero.mpr hne⟩
            have hcl3 : IsClosed ((fun z => z - v) '' (L.lattice : Set ℂ)) :=
              (Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice
            have h3 : ((fun z => z - v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 v := by
              refine hcl3.isOpen_compl.mem_nhds ?_
              rintro ⟨l, hl, heq⟩
              exact h2v (by rw [show 2 * v = l by linear_combination -heq]; exact hl)
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3)),
              self_mem_nhdsWithin] with w ⟨hw1, hw2, hw3⟩ hwv hwb
            rcases hwb with (hwL | hw2') | hw3'
            · exact hw1 hwL
            · exact hw2 ⟨hw2', hwv⟩
            · exact hw3 hw3'
          have hcomb := hFv_eq.and hnhd_ne
          rw [Filter.eventually_iff_exists_mem] at hcomb
          obtain ⟨V, hV, hVp⟩ := hcomb
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
          obtain ⟨W, hW, hWV⟩ := hV
          filter_upwards [hW] with w hw
          by_cases hwv : w = v
          · rcases hwv with rfl
            have hvsub : w - w ∈ L.lattice := by simp [L.lattice.zero_mem]
            dsimp only [F_ext]
            rw [if_neg hv, if_pos hvsub]
          · have ⟨h1, h2⟩ := hVp w (hWV ⟨hw, hwv⟩)
            have hnot := (hbadU_mem w).not.mp h2
            push Not at hnot
            simp [F_ext, hnot.1, hnot.2.1, hnot.2.2, h1]
        have harg : u - (u - v) = v := by ring
        exact (hFv_an.congr hlocv.symm).comp_of_eq
          (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - (u - v)) u) harg
      · by_cases hunv : u + v ∈ L.lattice
        · have hshift : F_ext = fun w => F_ext (w - (u + v)) := funext fun w => by
            have h := hFext_per (w - (u + v)) ⟨u + v, hunv⟩
            change F_ext ((w - (u + v)) + (u + v)) = F_ext (w - (u + v)) at h
            rw [sub_add_cancel] at h
            exact h
          rw [hshift]
          have hlocnv : F_ext =ᶠ[𝓝 (-v)] F_at_negv := by
            have hnvL : -v ∉ L.lattice := L.lattice.neg_mem_iff.not.mpr hv
            have hnhd_ne : ∀ᶠ w in 𝓝[≠] (-v), w ∉ badU := by
              have h1 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (-v) := L.isClosed_lattice.isOpen_compl.mem_nhds hnvL
              have hcl2 : IsClosed ((fun z => z + v) '' (L.lattice : Set ℂ)) :=
                (Homeomorph.addRight v).isClosed_image.mpr L.isClosed_lattice
              have h2 : ((fun z => z + v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (-v) := by
                refine hcl2.isOpen_compl.mem_nhds ?_
                rintro ⟨l, hl, heq⟩
                exact h2v (by rw [show 2 * v = -l by linear_combination heq]; exact L.lattice.neg_mem hl)
              have h3 : (((fun z => z - v) '' (L.lattice : Set ℂ)) \ {-v})ᶜ ∈ 𝓝 (-v) := by
                have h0 := L.compl_lattice_sdiff_singleton_mem_nhds 0
                have : (fun w => w + v) ⁻¹' (((L.lattice : Set ℂ) \ {0})ᶜ) ∈ 𝓝 (-v) :=
                  (continuous_add_const v).continuousAt.preimage_mem_nhds (by simpa using h0)
                filter_upwards [this] with w hw ⟨⟨l, hl, heq⟩, hne⟩
                exact hw ⟨by simpa [← heq] using hl, fun h => hne (eq_neg_of_add_eq_zero_left h)⟩
              filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3)),
                self_mem_nhdsWithin] with w ⟨hw1, hw2, hw3⟩ hwnv hwb
              rcases hwb with (hwL | hw2') | hw3'
              · exact hw1 hwL
              · exact hw2 hw2'
              · exact hw3 ⟨hw3', hwnv⟩
            have hcomb := hFnv_eq.and hnhd_ne
            rw [Filter.eventually_iff_exists_mem] at hcomb
            obtain ⟨V, hV, hVp⟩ := hcomb
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
            obtain ⟨W, hW, hWV⟩ := hV
            filter_upwards [hW] with w hw
            by_cases hwnv : w = -v
            · subst hwnv
              have hnot2 : -v - v ∉ L.lattice := by
                intro h; apply h2v; simpa [two_mul] using L.lattice.neg_mem h
              have hadd0 : -v + v ∈ L.lattice := by simp [L.lattice.zero_mem]
              dsimp only [F_ext]
              rw [if_neg hnvL, if_neg hnot2, if_pos hadd0]
            · have ⟨h1, h2⟩ := hVp w (hWV ⟨hw, hwnv⟩)
              have hnot := (hbadU_mem w).not.mp h2
              push Not at hnot
              simp [F_ext, hnot.1, hnot.2.1, hnot.2.2, h1]
          have harg : u - (u + v) = -v := by ring
          exact (hFnv_an.congr hlocnv.symm).comp_of_eq
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - (u + v)) u) harg
        · have hbad_cl : IsClosed badU :=
            (L.isClosed_lattice.union ((Homeomorph.addRight v).isClosed_image.mpr L.isClosed_lattice)).union
              ((Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice)
          have hu_nbad : u ∉ badU := by rw [hbadU_mem]; tauto
          have hloc : F_ext =ᶠ[𝓝 u] rawF := by
            filter_upwards [hbad_cl.isOpen_compl.mem_nhds hu_nbad] with w hw
            have hnot := (hbadU_mem w).not.mp hw; push Not at hnot
            simp [F_ext, hnot.1, hnot.2.1, hnot.2.2]
          have hraw_an : AnalyticAt ℂ rawF u := by
            have hp1 : AnalyticAt ℂ (fun w => ℘[L] (w + v)) u :=
              (L.analyticOnNhd_weierstrassP (u + v) hunv).comp_of_eq
                (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) u) rfl
            have hp2 : AnalyticAt ℂ ℘[L] u := L.analyticOnNhd_weierstrassP u huL
            have hdp2 : AnalyticAt ℂ ℘'[L] u := L.analyticOnNhd_derivWeierstrassP u huL
            have hne : ℘[L] u - ℘[L] v ≠ 0 := by
              intro h0
              rcases (weierstrassP_eq_iff τ huL hv).mp (sub_eq_zero.mp h0) with h | h
              · exact huv h
              · exact hunv h
            dsimp only [rawF]
            fun_prop (disch := exact hne)
          exact hraw_an.congr hloc.symm
  have hFext_diff : Differentiable ℂ F_ext := fun u => (hFext_an u).differentiableAt
  have hFext_zero : ∀ u : ℂ, F_ext u = 0 := by
    have hbdd := (IsZLattice.isCompact_range_of_periodic L.lattice F_ext hFext_diff.continuous
      fun u w hw => hFext_per u ⟨w, hw⟩).isBounded
    intro u
    simpa [F_ext, L.lattice.zero_mem] using hFext_diff.apply_eq_apply_of_bounded hbdd u 0
  have hx_formula : ∀ u ∉ badU,
      ℘[L] (u + v) = ((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) ^ 2 / 4 - ℘[L] u - ℘[L] v := by
    intro u hu
    have hnot := (hbadU_mem u).not.mp hu; push Not at hnot
    have h0 := hFext_zero u
    simp only [F_ext, hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte, rawF] at h0
    linear_combination h0
  -- Now prove the y-coordinate formula G_v(u) = 0 on the connected open set badUᶜ
  let G1 : ℂ → ℂ := fun u =>
    let lam := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
    ℘'[L] (u + v) + lam * (℘[L] (u + v) - ℘[L] u) + ℘'[L] u
  let G2 : ℂ → ℂ := fun u =>
    let lam := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
    ℘'[L] (u + v) - lam * (℘[L] (u + v) - ℘[L] u) - ℘'[L] u
  have hG12_prod : ∀ u ∉ badU, G1 u * G2 u = 0 := by
    intro u hu
    have hnot := (hbadU_mem u).not.mp hu; push Not at hnot
    have hne : ℘[L] u - ℘[L] v ≠ 0 := by
      intro h0
      rcases (weierstrassP_eq_iff τ hnot.1 hv).mp (sub_eq_zero.mp h0) with h | h
      · exact hnot.2.1 h
      · exact hnot.2.2 h
    have hx3 := hx_formula u hu
    have hy1 := L.derivWeierstrassP_sq u hnot.1
    have hy2 := L.derivWeierstrassP_sq v hv
    have hy3 := L.derivWeierstrassP_sq (u + v) hnot.2.2
    dsimp only [G1, G2]
    set lam := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
    have hlam : lam * (℘[L] u - ℘[L] v) = ℘'[L] u - ℘'[L] v := div_mul_cancel₀ _ hne
    have hsq_eq : ℘'[L] (u + v) ^ 2 = (lam * (℘[L] (u + v) - ℘[L] u) + ℘'[L] u) ^ 2 := by
      have h0 : 4 * (℘[L] u ^ 2 + ℘[L] u * ℘[L] v + ℘[L] v ^ 2) - L.g₂ =
          (℘'[L] u + ℘'[L] v) * lam := by
        apply mul_left_cancel₀ hne
        linear_combination -hy1 + hy2 - (℘'[L] u + ℘'[L] v) * hlam
      have hpoly :
          (4 * (lam ^ 2 / 4 - ℘[L] u - ℘[L] v) ^ 3 - L.g₂ * (lam ^ 2 / 4 - ℘[L] u - ℘[L] v) - L.g₃) -
          (lam * ((lam ^ 2 / 4 - ℘[L] u - ℘[L] v) - ℘[L] u) + ℘'[L] u) ^ 2 = 0 := by
        linear_combination (lam ^ 2 / 4 - 2 * ℘[L] u - ℘[L] v) * (h0 + lam * hlam) - hy1
      rw [hy3, hx3]
      linear_combination hpoly
    linear_combination hsq_eq
  -- Check that badU is countable, so badUᶜ is connected
  have hbadU_cnt : badU.Countable := by
    have hLcnt : (L.lattice : Set ℂ).Countable :=
      Set.countable_coe_iff.mp (Equiv.countable_iff L.latticeEquivProd.toEquiv |>.mpr inferInstance)
    exact (hLcnt.union (hLcnt.image _)).union (hLcnt.image _)
  have hbadU_conn : IsPreconnected badUᶜ :=
    (hbadU_cnt.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hG1_an : AnalyticOnNhd ℂ G1 badUᶜ := by
    intro u hu
    have hnot := (hbadU_mem u).not.mp hu; push Not at hnot
    have hne : ℘[L] u - ℘[L] v ≠ 0 := by
      intro h0
      rcases (weierstrassP_eq_iff τ hnot.1 hv).mp (sub_eq_zero.mp h0) with h | h
      · exact hnot.2.1 h
      · exact hnot.2.2 h
    have hp1 : AnalyticAt ℂ (fun w => ℘[L] (w + v)) u :=
      (L.analyticOnNhd_weierstrassP (u + v) hnot.2.2).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) u) rfl
    have hdp1 : AnalyticAt ℂ (fun w => ℘'[L] (w + v)) u :=
      (L.analyticOnNhd_derivWeierstrassP (u + v) hnot.2.2).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) u) rfl
    have hp2 : AnalyticAt ℂ ℘[L] u := L.analyticOnNhd_weierstrassP u hnot.1
    have hdp2 : AnalyticAt ℂ ℘'[L] u := L.analyticOnNhd_derivWeierstrassP u hnot.1
    dsimp only [G1]
    fun_prop (disch := exact hne)
  have hG2_an : AnalyticOnNhd ℂ G2 badUᶜ := by
    intro u hu
    have hnot := (hbadU_mem u).not.mp hu; push Not at hnot
    have hne : ℘[L] u - ℘[L] v ≠ 0 := by
      intro h0
      rcases (weierstrassP_eq_iff τ hnot.1 hv).mp (sub_eq_zero.mp h0) with h | h
      · exact hnot.2.1 h
      · exact hnot.2.2 h
    have hp1 : AnalyticAt ℂ (fun w => ℘[L] (w + v)) u :=
      (L.analyticOnNhd_weierstrassP (u + v) hnot.2.2).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) u) rfl
    have hdp1 : AnalyticAt ℂ (fun w => ℘'[L] (w + v)) u :=
      (L.analyticOnNhd_derivWeierstrassP (u + v) hnot.2.2).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) u) rfl
    have hp2 : AnalyticAt ℂ ℘[L] u := L.analyticOnNhd_weierstrassP u hnot.1
    have hdp2 : AnalyticAt ℂ ℘'[L] u := L.analyticOnNhd_derivWeierstrassP u hnot.1
    dsimp only [G2]
    fun_prop (disch := exact hne)
  -- Show G2(u) → 2 * ℘'[L] v ≠ 0 as u → 0, hence G2 is NOT identically 0 on badUᶜ
  have hG2_tendsto : Tendsto G2 (𝓝[≠] (0 : ℂ)) (𝓝 (2 * ℘'[L] v)) := by
    let expr : ℂ → ℂ := fun u =>
      ℘'[L] (u + v) -
        ((-2 + u ^ 3 * (B0 u - ℘'[L] v)) * (u ^ 2 * (℘[L] (u + v) - A0 u) - 1) +
          (u ^ 3 * B0 u - 2) * (1 + u ^ 2 * (A0 u - ℘[L] v))) /
        (u ^ 3 * (1 + u ^ 2 * (A0 u - ℘[L] v)))
    -- Simplify numerator of lam * (℘(u+v) - ℘(u)) + ℘'(u):
    -- = ( (-2 + u^3 (B0 - pv')) * (u^2 (℘(u+v) - A0) - 1) + (-2 + u^3 B0) * (1 + u^2 (A0 - pv)) ) / (u^3 (1 + u^2 (A0 - pv)))
    -- = ( -2 u^2 (℘(u+v) - pv) + u^3 (B0 - pv') (u^2 (℘(u+v) - A0) - 1) + u^3 B0 (1 + u^2 (A0 - pv)) ) / (u^3 (...))
    -- Wait: u^2 * (℘(u+v) - pv) = u^3 * dslope (fun w => ℘(w+v)) 0 u!!
    let dpv_slope : ℂ → ℂ := dslope (fun w => ℘[L] (w + v)) 0
    have hdpv_an : AnalyticAt ℂ dpv_slope 0 := by
      have hpv_an : AnalyticAt ℂ (fun w => ℘[L] (w + v)) 0 :=
        (L.analyticOnNhd_weierstrassP (0 + v) (by simpa using hv)).comp_of_eq
          (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) 0) rfl
      obtain ⟨p, hp⟩ := hpv_an
      exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
    have hdpv_0 : dpv_slope 0 = ℘'[L] v := by
      dsimp only [dpv_slope]
      rw [dslope_same]
      have hp : HasDerivAt ℘[L] (℘'[L] v) (0 + v) := by
        rw [zero_add, ← L.deriv_weierstrassP]
        exact (L.analyticOnNhd_weierstrassP v hv).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => w + v) 1 0 := (hasDerivAt_id 0).add_const v
      have hcomp : HasDerivAt (fun w : ℂ => ℘[L] (w + v)) (℘'[L] v) 0 := by
        simpa [Function.comp_def] using hp.comp 0 hlin
      exact hcomp.deriv
    let G2_loc : ℂ → ℂ := fun u =>
      ℘'[L] (u + v) -
        (-2 * dpv_slope u + (B0 u - ℘'[L] v) * (u ^ 2 * (℘[L] (u + v) - A0 u) - 1) +
          B0 u * (1 + u ^ 2 * (A0 u - ℘[L] v))) / (1 + u ^ 2 * (A0 u - ℘[L] v))
    have hG2_loc_cont : ContinuousAt G2_loc 0 := by
      have h1 : ContinuousAt (fun u => ℘'[L] (u + v)) 0 :=
        ((L.analyticOnNhd_derivWeierstrassP (0 + v) (by simpa using hv)).comp_of_eq
          (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) 0) rfl).continuousAt
      have h2 : ContinuousAt (fun u => ℘[L] (u + v)) 0 :=
        ((L.analyticOnNhd_weierstrassP (0 + v) (by simpa using hv)).comp_of_eq
          (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u + v) 0) rfl).continuousAt
      have h3 : ContinuousAt A0 0 := hA0_an.continuousAt
      have h4 : ContinuousAt B0 0 := hB0_an.continuousAt
      have h5 : ContinuousAt dpv_slope 0 := hdpv_an.continuousAt
      have hden : (1 + (0 : ℂ) ^ 2 * (A0 0 - ℘[L] v)) ≠ 0 := by norm_num
      dsimp only [G2_loc]
      fun_prop (disch := exact hden)
    have hG2_loc_0 : G2_loc 0 = 2 * ℘'[L] v := by
      simp [G2_loc, hdpv_0, hB0_0]
    have hG2_eq : G2 =ᶠ[𝓝[≠] (0 : ℂ)] G2_loc := by
      have hnhd : badUᶜ ∈ 𝓝[≠] (0 : ℂ) := by
        have h1 : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
        have hcl2 : IsClosed ((fun z => z + v) '' (L.lattice : Set ℂ)) :=
          (Homeomorph.addRight v).isClosed_image.mpr L.isClosed_lattice
        have h2 : ((fun z => z + v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
          refine hcl2.isOpen_compl.mem_nhds ?_
          rintro ⟨l, hl, heq⟩
          exact hv (by rw [eq_neg_of_add_eq_zero_right heq]; exact L.lattice.neg_mem hl)
        have hcl3 : IsClosed ((fun z => z - v) '' (L.lattice : Set ℂ)) :=
          (Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice
        have h3 : ((fun z => z - v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
          refine hcl3.isOpen_compl.mem_nhds ?_
          rintro ⟨l, hl, heq⟩
          exact hv (by rw [← sub_eq_zero.mp heq]; exact hl)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3)),
          self_mem_nhdsWithin] with u ⟨hu1, hu2, hu3⟩ hu0 hub
        rcases hub with (huL | hu2') | hu3'
        · exact hu1 ⟨huL, hu0⟩
        · exact hu2 hu2'
        · exact hu3 hu3'
      filter_upwards [hnhd, self_mem_nhdsWithin] with u hu (hu0 : u ≠ 0)
      have hnot := (hbadU_mem u).not.mp hu; push Not at hnot
      have hp_ne : ℘[L] u - ℘[L] v ≠ 0 := by
        intro h0
        rcases (weierstrassP_eq_iff τ hnot.1 hv).mp (sub_eq_zero.mp h0) with h | h
        · exact hnot.2.1 h
        · exact hnot.2.2 h
      have hp_eq : ℘[L] u = A0 u + 1 / u ^ 2 := by
        have hdef := L.weierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
        simp only [zero_pow two_ne_zero, div_zero, zero_sub, sub_zero] at hdef
        dsimp only [A0]; linear_combination -hdef
      have hdp_eq : ℘'[L] u = B0 u - 2 / u ^ 3 := by
        have hdef := L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
        simp only [sub_zero] at hdef
        dsimp only [B0]; linear_combination -hdef
      have hden_ne : 1 + u ^ 2 * (A0 u - ℘[L] v) ≠ 0 := by
        intro h0; apply hp_ne; rw [hp_eq]
        have h1 : u ^ 2 * (A0 u + 1 / u ^ 2 - ℘[L] v) = 1 + u ^ 2 * (A0 u - ℘[L] v) := by
          rw [mul_sub, mul_add, mul_one_div_cancel (pow_ne_zero 2 hu0)]; ring
        exact (mul_eq_zero.mp (h1.trans h0)).resolve_left (pow_ne_zero 2 hu0)
      have hp_frac : ℘[L] u - ℘[L] v = (1 + u ^ 2 * (A0 u - ℘[L] v)) / u ^ 2 := by
        rw [hp_eq]; field_simp [hu0]; ring
      have hdp_frac : ℘'[L] u - ℘'[L] v = (-2 + u ^ 3 * (B0 u - ℘'[L] v)) / u ^ 3 := by
        rw [hdp_eq]; field_simp [hu0]; ring
      have hlam_eq : (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v) =
          (-2 + u ^ 3 * (B0 u - ℘'[L] v)) / (u * (1 + u ^ 2 * (A0 u - ℘[L] v))) := by
        rw [hp_frac, hdp_frac]
        field_simp [hu0, hden_ne]
      have hdpv_eq : u * dpv_slope u = ℘[L] (u + v) - ℘[L] v := by
        simpa [dpv_slope, smul_eq_mul] using sub_smul_dslope (fun w => ℘[L] (w + v)) 0 u
      dsimp only [G2, G2_loc]
      rw [hlam_eq, hp_eq, hdp_eq]
      field_simp [hu0, hden_ne]
      linear_combination -2 * u ^ 2 * hdpv_eq
    have h1 : Tendsto G2_loc (𝓝[≠] (0 : ℂ)) (𝓝 (2 * ℘'[L] v)) := by
      rw [← hG2_loc_0]
      exact hG2_loc_cont.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.congr' hG2_eq.symm
  have hG1_zero : ∀ u ∉ badU, G1 u = 0 := by
    have h2ne : 2 * ℘'[L] v ≠ 0 := mul_ne_zero two_ne_zero hdpv_ne
    have hev_G2_ne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), G2 u ≠ 0 :=
      hG2_tendsto.eventually_ne h2ne
    have hnhd_bad : badUᶜ ∈ 𝓝[≠] (0 : ℂ) := by
      have h1 : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
      have hcl2 : IsClosed ((fun z => z + v) '' (L.lattice : Set ℂ)) :=
        (Homeomorph.addRight v).isClosed_image.mpr L.isClosed_lattice
      have h2 : ((fun z => z + v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
        refine hcl2.isOpen_compl.mem_nhds ?_
        rintro ⟨l, hl, heq⟩
        exact hv (by rw [eq_neg_of_add_eq_zero_right heq]; exact L.lattice.neg_mem hl)
      have hcl3 : IsClosed ((fun z => z - v) '' (L.lattice : Set ℂ)) :=
        (Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice
      have h3 : ((fun z => z - v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 (0 : ℂ) := by
        refine hcl3.isOpen_compl.mem_nhds ?_
        rintro ⟨l, hl, heq⟩
        exact hv (by rw [← sub_eq_zero.mp heq]; exact hl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3)),
        self_mem_nhdsWithin] with u ⟨hu1, hu2, hu3⟩ hu0 hub
      rcases hub with (huL | hu2') | hu3'
      · exact hu1 ⟨huL, hu0⟩
      · exact hu2 hu2'
      · exact hu3 hu3'
    have hev_G1_zero : ∀ᶠ u in 𝓝[≠] (0 : ℂ), G1 u = 0 := by
      filter_upwards [hev_G2_ne, hnhd_bad] with u h2 hu
      exact (mul_eq_zero.mp (hG12_prod u hu)).resolve_right h2
    -- Pick a point u₀ ∈ badUᶜ near 0 where G1 vanishes on an entire neighborhood of u₀
    have hbad_cl : IsClosed badU :=
      (L.isClosed_lattice.union ((Homeomorph.addRight v).isClosed_image.mpr L.isClosed_lattice)).union
        ((Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hev_G1_zero.and hnhd_bad)
    let u₀ : ℂ := ((r / 2 : ℝ) : ℂ)
    have hu₀_ne : u₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hu₀_dist : u₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hu₀_nbad : u₀ ∉ badU := (hball ⟨hu₀_dist, hu₀_ne⟩).2
    have hG1_nhd_u0 : ∀ᶠ u in 𝓝 u₀, G1 u = 0 := by
      have hsub : Metric.ball u₀ (r / 4) ⊆ Metric.ball (0 : ℂ) r ∩ ({(0 : ℂ)}ᶜ) := by
        intro u hu
        rw [Metric.mem_ball] at hu
        have hdist : u ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball]
          calc dist u 0 ≤ dist u u₀ + dist u₀ 0 := dist_triangle u u₀ 0
            _ < r / 4 + r / 2 := by
              have : dist u₀ 0 = r / 2 := by
                rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
              linarith
            _ < r := by linarith
        have hne : u ≠ 0 := by
          intro h0; subst h0
          have : dist (0 : ℂ) u₀ = r / 2 := by
            rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        exact ⟨hdist, hne⟩
      filter_upwards [Metric.ball_mem_nhds u₀ (by linarith : (0 : ℝ) < r / 4)] with u hu
      exact (hball (hsub hu)).1
    have hfreq : ∃ᶠ u in 𝓝[≠] u₀, G1 u = 0 :=
      (hG1_nhd_u0.filter_mono nhdsWithin_le_nhds).frequently
    have hall := hG1_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hbadU_conn hu₀_nbad hfreq
    intro u hu
    exact hall hu
  intro u huL huv hunv
  have hu_nbad : u ∉ badU := by rw [hbadU_mem]; tauto
  refine ⟨hx_formula u hu_nbad, ?_⟩
  have h0 := hG1_zero u hu_nbad
  dsimp only [G1] at h0
  linear_combination h0

private noncomputable def phiL (τ : ℍ) (z : ℂ) :
    (latticeCurve (upperPeriodPair τ)).toAffine.Point :=
  letI := Classical.propDecidable
  if hz : z ∈ (upperPeriodPair τ).lattice then 0
  else
    .some (℘[upperPeriodPair τ] z) (℘'[upperPeriodPair τ] z / 2)
      ((latticeCurve (upperPeriodPair τ)).toAffine.equation_iff_nonsingular.mp (by
        rw [WeierstrassCurve.Affine.equation_iff]
        have hsq := (upperPeriodPair τ).derivWeierstrassP_sq z hz
        simp only [toAffine_a1, toAffine_a2,
          toAffine_a3, toAffine_a4,
          toAffine_a6, latticeCurve]
        linear_combination hsq / 4))

private lemma phiL_add_lattice (τ : ℍ) (z : ℂ) (l : (upperPeriodPair τ).lattice) :
    phiL τ (z + l) = phiL τ z := by
  let L := upperPeriodPair τ
  have hiff : z + (l : ℂ) ∈ L.lattice ↔ z ∈ L.lattice := by
    simpa using L.lattice.toAddSubgroup.add_mem_cancel_right (y := z) l.2
  dsimp only [phiL]
  by_cases hz : z ∈ L.lattice
  · rw [dif_pos (hiff.mpr hz), dif_pos hz]
  · rw [dif_neg (mt hiff.mp hz), dif_neg hz]
    congr 1
    · exact L.weierstrassP_add_coe z l
    · rw [L.derivWeierstrassP_add_coe z l]

private lemma phiL_neg (τ : ℍ) (z : ℂ) : phiL τ (-z) = -phiL τ z := by
  let L := upperPeriodPair τ
  have hiff : -z ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.neg_mem_iff
  dsimp only [phiL]
  by_cases hz : z ∈ L.lattice
  · rw [dif_pos (hiff.mpr hz), dif_pos hz, neg_zero]
  · rw [dif_neg (mt hiff.mp hz), dif_neg hz, WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    · exact L.weierstrassP_neg z
    · simp only [WeierstrassCurve.Affine.negY, toAffine_a1,
        toAffine_a3, latticeCurve, (upperPeriodPair τ).derivWeierstrassP_neg z]
      ring

private lemma phiL_add (τ : ℍ) (u v : ℂ) : phiL τ (u + v) = phiL τ u + phiL τ v := by
  let L := upperPeriodPair τ
  let E := latticeCurve L
  by_cases hu : u ∈ L.lattice
  · have h1 : phiL τ u = 0 := by dsimp only [phiL]; rw [dif_pos hu]
    rw [h1, zero_add, add_comm, phiL_add_lattice τ v ⟨u, hu⟩]
  · by_cases hv : v ∈ L.lattice
    · have h1 : phiL τ v = 0 := by dsimp only [phiL]; rw [dif_pos hv]
      rw [h1, add_zero, phiL_add_lattice τ u ⟨v, hv⟩]
    · by_cases huv : u + v ∈ L.lattice
      · have h1 : phiL τ (u + v) = 0 := by dsimp only [phiL]; rw [dif_pos huv]
        have hu_eq : u = -v + (u + v) := by ring
        rw [h1, hu_eq, phiL_add_lattice τ (-v) ⟨u + v, huv⟩, phiL_neg, neg_add_cancel]
      · -- u ∉ L, v ∉ L, u + v ∉ L
        have hE_negY (x y : ℂ) : E.toAffine.negY x y = -y := by
          simp [E, latticeCurve, WeierstrassCurve.Affine.negY]
        -- Helper for the generic case: 2v ∉ L and u - v ∉ L
        have hgeneric : ∀ u' v' : ℂ,
            u' ∉ L.lattice → v' ∉ L.lattice → u' + v' ∉ L.lattice →
            u' - v' ∉ L.lattice → 2 * v' ∉ L.lattice →
            phiL τ (u' + v') = phiL τ u' + phiL τ v' := by
          intro u' v' hu' hv' huv' hsub' h2v'
          have hform := weierstrassP_add_formula_generic τ hv' h2v' u' hu' hsub' huv'
          have hx_ne : ℘[L] u' ≠ ℘[L] v' := by
            intro heq
            rcases (weierstrassP_eq_iff τ hu' hv').mp heq with h | h
            · exact hsub' h
            · exact huv' h
          dsimp only [phiL]
          rw [dif_neg huv', dif_neg hu', dif_neg hv', WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
          congr 1
          · rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
            simp only [WeierstrassCurve.Affine.addX, toAffine_a1,
              toAffine_a2, latticeCurve]
            have hlam_eq : (℘'[L] u' / 2 - ℘'[L] v' / 2) / (℘[L] u' - ℘[L] v') =
                ((℘'[L] u' - ℘'[L] v') / (℘[L] u' - ℘[L] v')) / 2 := by ring
            rw [hlam_eq]
            linear_combination hform.1
          · rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
            simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
              toAffine_a1, toAffine_a2,
              toAffine_a3, latticeCurve]
            have hlam_eq : (℘'[L] u' / 2 - ℘'[L] v' / 2) / (℘[L] u' - ℘[L] v') =
                ((℘'[L] u' - ℘'[L] v') / (℘[L] u' - ℘[L] v')) / 2 := by ring
            rw [hlam_eq]
            have h1 := hform.1
            have h2 := hform.2
            linear_combination h2 / 2 - ((℘'[L] u' - ℘'[L] v') / (℘[L] u' - ℘[L] v')) / 2 * h1
        by_cases hsub : u - v ∈ L.lattice
        · -- Doubling case: u ≡ v (mod L), so 2v ∉ L (since u + v = 2v + (u - v) ∉ L)
          have h2v : 2 * v ∉ L.lattice := by
            intro h2
            have : u + v = (u - v) + 2 * v := by ring
            rw [this] at huv
            exact huv (L.lattice.add_mem hsub h2)
          have hu_eq : u = v + (u - v) := by ring
          rw [hu_eq]
          have h1 : v + (u - v) + v = (v + v) + (u - v) := by ring
          rw [h1, phiL_add_lattice τ (v + v) ⟨u - v, hsub⟩, phiL_add_lattice τ v ⟨u - v, hsub⟩]
          -- Prove phiL τ (v + v) = phiL τ v + phiL τ v by continuity of w → v
          have h2v' : v + v ∉ L.lattice := by simpa [two_mul] using h2v
          have hdpv_ne : ℘'[L] v ≠ 0 := fun h => h2v ((derivWeierstrassP_eq_zero_iff τ hv).mp h)
          have hy_ne : ℘'[L] v / 2 ≠ E.toAffine.negY (℘[L] v) (℘'[L] v / 2) := by
            rw [hE_negY]
            intro h0; apply hdpv_ne; linear_combination h0
          dsimp only [phiL]
          rw [dif_neg h2v', dif_neg hv, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
          -- Compute the limit of (℘(w + v), ℘'(w + v)) as w → v along w ≠ v
          have hslope_tendsto :
              Tendsto (fun w : ℂ => (℘'[L] w - ℘'[L] v) / (℘[L] w - ℘[L] v))
                (𝓝[≠] v) (𝓝 (deriv ℘'[L] v / ℘'[L] v)) := by
            have h1 : Tendsto (fun w => slope ℘'[L] v w) (𝓝[≠] v) (𝓝 (deriv ℘'[L] v)) :=
              hasDerivAt_iff_tendsto_slope.mp
                (L.analyticOnNhd_derivWeierstrassP v hv).differentiableAt.hasDerivAt
            have h2 : Tendsto (fun w => slope ℘[L] v w) (𝓝[≠] v) (𝓝 (℘'[L] v)) := by
              rw [← L.deriv_weierstrassP]
              exact hasDerivAt_iff_tendsto_slope.mp
                (L.analyticOnNhd_weierstrassP v hv).differentiableAt.hasDerivAt
            have hdiv := h1.div h2 hdpv_ne
            refine hdiv.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with w (hwv : w ≠ v)
            have hne : w - v ≠ 0 := sub_ne_zero.mpr hwv
            simp only [Pi.div_apply, slope_def_field]
            rw [div_div_div_cancel_right₀ hne]
          -- Also compute deriv ℘'[L] v = 6 * ℘[L] v ^ 2 - L.g₂ / 2 by differentiating (℘')^2 = 4 ℘^3 - g₂ ℘ - g₃
          have hddp : deriv ℘'[L] v = 6 * ℘[L] v ^ 2 - L.g₂ / 2 := by
            have hloc : (fun w => ℘'[L] w ^ 2) =ᶠ[𝓝 v] (fun w => 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃) := by
              filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hv] with w hw
              exact L.derivWeierstrassP_sq w hw
            have hdL : HasDerivAt (fun w => ℘'[L] w ^ 2) (2 * ℘'[L] v * deriv ℘'[L] v) v := by
              have h := (L.analyticOnNhd_derivWeierstrassP v hv).differentiableAt.hasDerivAt
              exact (h.pow 2).congr_deriv (by ring)
            have hdR : HasDerivAt (fun w => 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃)
                ((12 * ℘[L] v ^ 2 - L.g₂) * ℘'[L] v) v := by
              have h : HasDerivAt ℘[L] (℘'[L] v) v := by
                rw [← L.deriv_weierstrassP]
                exact (L.analyticOnNhd_weierstrassP v hv).differentiableAt.hasDerivAt
              have h1 := ((h.pow 3).const_mul 4).sub (h.const_mul L.g₂) |>.sub_const L.g₃
              exact h1.congr_deriv (by ring)
            have heq : 2 * ℘'[L] v * deriv ℘'[L] v = (12 * ℘[L] v ^ 2 - L.g₂) * ℘'[L] v := by
              rw [← hdL.deriv, hloc.deriv_eq, hdR.deriv]
            have h2dp : 2 * ℘'[L] v ≠ 0 := mul_ne_zero two_ne_zero hdpv_ne
            have hfac : 2 * ℘'[L] v * (deriv ℘'[L] v - (6 * ℘[L] v ^ 2 - L.g₂ / 2)) = 0 := by
              linear_combination heq
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2dp)
          have hgood_w : ∀ᶠ w in 𝓝[≠] v,
              w ∉ L.lattice ∧ w - v ∉ L.lattice ∧ w + v ∉ L.lattice := by
            have h1 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v := L.isClosed_lattice.isOpen_compl.mem_nhds hv
            have h2 : (((fun z => z + v) '' (L.lattice : Set ℂ)) \ {v})ᶜ ∈ 𝓝 v := by
              have h0 := L.compl_lattice_sdiff_singleton_mem_nhds 0
              have : (fun w => w - v) ⁻¹' (((L.lattice : Set ℂ) \ {0})ᶜ) ∈ 𝓝 v :=
                (continuous_sub_right v).continuousAt.preimage_mem_nhds (by simpa using h0)
              filter_upwards [this] with w hw ⟨⟨l, hl, heq⟩, hne⟩
              exact hw ⟨by simpa [← heq] using hl, sub_ne_zero.mpr hne⟩
            have hcl3 : IsClosed ((fun z => z - v) '' (L.lattice : Set ℂ)) :=
              (Homeomorph.subRight v).isClosed_image.mpr L.isClosed_lattice
            have h3 : ((fun z => z - v) '' (L.lattice : Set ℂ))ᶜ ∈ 𝓝 v := by
              refine hcl3.isOpen_compl.mem_nhds ?_
              rintro ⟨l, hl, heq⟩
              exact h2v (by rw [show 2 * v = l by linear_combination -heq]; exact hl)
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3)),
              self_mem_nhdsWithin] with w ⟨hw1, hw2, hw3⟩ hwv
            refine ⟨hw1, fun h => hw2 ⟨⟨w - v, h, by ring⟩, hwv⟩,
              fun h => hw3 ⟨w + v, h, by ring⟩⟩
          have hxp_eq : ℘[L] (v + v) = (deriv ℘'[L] v / ℘'[L] v) ^ 2 / 4 - ℘[L] v - ℘[L] v := by
            have hL : Tendsto (fun w => ℘[L] (w + v)) (𝓝[≠] v) (𝓝 (℘[L] (v + v))) :=
              ((L.analyticOnNhd_weierstrassP (v + v) h2v').comp_of_eq
                (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) v) rfl).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hR : Tendsto (fun w => ((℘'[L] w - ℘'[L] v) / (℘[L] w - ℘[L] v)) ^ 2 / 4 - ℘[L] w - ℘[L] v)
                (𝓝[≠] v) (𝓝 ((deriv ℘'[L] v / ℘'[L] v) ^ 2 / 4 - ℘[L] v - ℘[L] v)) := by
              have hp_t : Tendsto ℘[L] (𝓝[≠] v) (𝓝 (℘[L] v)) :=
                (L.analyticOnNhd_weierstrassP v hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              exact (((hslope_tendsto.pow 2).div_const 4).sub hp_t).sub tendsto_const_nhds
            have hev : (fun w => ℘[L] (w + v)) =ᶠ[𝓝[≠] v]
                (fun w => ((℘'[L] w - ℘'[L] v) / (℘[L] w - ℘[L] v)) ^ 2 / 4 - ℘[L] w - ℘[L] v) := by
              filter_upwards [hgood_w] with w ⟨hw1, hw2, hw3⟩
              exact (weierstrassP_add_formula_generic τ hv h2v w hw1 hw2 hw3).1
            exact tendsto_nhds_unique hL (hR.congr' hev.symm)
          have hyp_eq : ℘'[L] (v + v) =
              -(deriv ℘'[L] v / ℘'[L] v) * (℘[L] (v + v) - ℘[L] v) - ℘'[L] v := by
            have hL : Tendsto (fun w => ℘'[L] (w + v)) (𝓝[≠] v) (𝓝 (℘'[L] (v + v))) :=
              ((L.analyticOnNhd_derivWeierstrassP (v + v) h2v').comp_of_eq
                (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) v) rfl).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hR : Tendsto (fun w =>
                -((℘'[L] w - ℘'[L] v) / (℘[L] w - ℘[L] v)) * (℘[L] (w + v) - ℘[L] w) - ℘'[L] w)
                (𝓝[≠] v) (𝓝 (-(deriv ℘'[L] v / ℘'[L] v) * (℘[L] (v + v) - ℘[L] v) - ℘'[L] v)) := by
              have hp1 : Tendsto (fun w => ℘[L] (w + v)) (𝓝[≠] v) (𝓝 (℘[L] (v + v))) :=
                ((L.analyticOnNhd_weierstrassP (v + v) h2v').comp_of_eq
                  (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + v) v) rfl).continuousAt.tendsto.mono_left
                  nhdsWithin_le_nhds
              have hp2 : Tendsto ℘[L] (𝓝[≠] v) (𝓝 (℘[L] v)) :=
                (L.analyticOnNhd_weierstrassP v hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have hdp2 : Tendsto ℘'[L] (𝓝[≠] v) (𝓝 (℘'[L] v)) :=
                (L.analyticOnNhd_derivWeierstrassP v hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              exact ((hslope_tendsto.neg).mul (hp1.sub hp2)).sub hdp2
            have hev : (fun w => ℘'[L] (w + v)) =ᶠ[𝓝[≠] v]
                (fun w => -((℘'[L] w - ℘'[L] v) / (℘[L] w - ℘[L] v)) * (℘[L] (w + v) - ℘[L] w) - ℘'[L] w) := by
              filter_upwards [hgood_w] with w ⟨hw1, hw2, hw3⟩
              exact (weierstrassP_add_formula_generic τ hv h2v w hw1 hw2 hw3).2
            exact tendsto_nhds_unique hL (hR.congr' hev.symm)
          have hslope_eq : E.toAffine.slope (℘[L] v) (℘[L] v) (℘'[L] v / 2) (℘'[L] v / 2) =
              (deriv ℘'[L] v / ℘'[L] v) / 2 := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, hddp]
            simp only [E, WeierstrassCurve.Affine.negY, toAffine_a1,
              toAffine_a2, toAffine_a3,
              toAffine_a4, latticeCurve]
            field_simp [hdpv_ne]
            ring
          congr 1
          · rw [hslope_eq]
            simp only [E, WeierstrassCurve.Affine.addX, toAffine_a1,
              toAffine_a2, latticeCurve]
            linear_combination hxp_eq
          · rw [hslope_eq]
            simp only [E, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
              toAffine_a1, toAffine_a2,
              toAffine_a3, latticeCurve]
            linear_combination hyp_eq / 2 -
              ((deriv ℘'[L] v / ℘'[L] v) / 2) * hxp_eq
        · -- u - v ∉ L
          by_cases h2v : 2 * v ∈ L.lattice
          · by_cases h2u : 2 * u ∈ L.lattice
            · -- Both 2u ∈ L and 2v ∈ L, u ∉ L, v ∉ L, u - v ∉ L, u + v ∉ L: pass to limit w → v
              have hx_ne : ℘[L] u ≠ ℘[L] v := by
                intro heq
                rcases (weierstrassP_eq_iff τ hu hv).mp heq with h | h
                · exact hsub h
                · exact huv h
              have hgood_w : ∀ᶠ w in 𝓝[≠] v,
                  w ∉ L.lattice ∧ u + w ∉ L.lattice ∧ u - w ∉ L.lattice ∧ 2 * w ∉ L.lattice := by
                have h1 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v := L.isClosed_lattice.isOpen_compl.mem_nhds hv
                have h2 : (fun w => u + w) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v :=
                  (continuous_const_add u).continuousAt.preimage_mem_nhds
                    (L.isClosed_lattice.isOpen_compl.mem_nhds huv)
                have h3 : (fun w => u - w) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v :=
                  (continuous_sub_left u).continuousAt.preimage_mem_nhds
                    (L.isClosed_lattice.isOpen_compl.mem_nhds hsub)
                have h4 : (fun w => 2 * w) ⁻¹' (((L.lattice : Set ℂ) \ {2 * v})ᶜ) ∈ 𝓝 v :=
                  (continuous_const_mul 2).continuousAt.preimage_mem_nhds
                    (L.compl_lattice_sdiff_singleton_mem_nhds (2 * v))
                filter_upwards [mem_nhdsWithin_of_mem_nhds
                  (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4))),
                  self_mem_nhdsWithin] with w ⟨hw1, hw2, hw3, hw4⟩ hwv
                refine ⟨hw1, hw2, hw3, fun h2w => hw4 ⟨h2w, fun h => hwv (mul_left_cancel₀ two_ne_zero h)⟩⟩
              have hdp_u : ℘'[L] u = 0 := (derivWeierstrassP_eq_zero_iff τ hu).mpr h2u
              have hdp_v : ℘'[L] v = 0 := (derivWeierstrassP_eq_zero_iff τ hv).mpr h2v
              have hxp : ℘[L] (u + v) = -℘[L] u - ℘[L] v := by
                have hL : Tendsto (fun w => ℘[L] (u + w)) (𝓝[≠] v) (𝓝 (℘[L] (u + v))) :=
                  ((L.analyticOnNhd_weierstrassP (u + v) huv).comp_of_eq
                    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => u + w) v) rfl).continuousAt.tendsto.mono_left
                    nhdsWithin_le_nhds
                have hR : Tendsto (fun w => ((℘'[L] u - ℘'[L] w) / (℘[L] u - ℘[L] w)) ^ 2 / 4 - ℘[L] u - ℘[L] w)
                    (𝓝[≠] v) (𝓝 (((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) ^ 2 / 4 - ℘[L] u - ℘[L] v)) := by
                  have hp : Tendsto ℘[L] (𝓝[≠] v) (𝓝 (℘[L] v)) :=
                    (L.analyticOnNhd_weierstrassP v hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                  have hdp : Tendsto ℘'[L] (𝓝[≠] v) (𝓝 (℘'[L] v)) :=
                    (L.analyticOnNhd_derivWeierstrassP v hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                  exact (((((tendsto_const_nhds.sub hdp).div (tendsto_const_nhds.sub hp)
                    (sub_ne_zero.mpr hx_ne)).pow 2).div_const 4).sub tendsto_const_nhds).sub hp
                have hev : (fun w => ℘[L] (u + w)) =ᶠ[𝓝[≠] v]
                    (fun w => ((℘'[L] u - ℘'[L] w) / (℘[L] u - ℘[L] w)) ^ 2 / 4 - ℘[L] u - ℘[L] w) := by
                  filter_upwards [hgood_w] with w ⟨hw1, hw2, hw3, hw4⟩
                  exact (weierstrassP_add_formula_generic τ hw1 hw4 u hu hw3 hw2).1
                have heq := tendsto_nhds_unique hL (hR.congr' hev.symm)
                rw [hdp_u, hdp_v] at heq; simpa using heq
              have hyp : ℘'[L] (u + v) = 0 := by
                have h2uv : 2 * (u + v) ∈ L.lattice := by
                  rw [mul_add]; exact L.lattice.add_mem h2u h2v
                exact (derivWeierstrassP_eq_zero_iff τ huv).mpr h2uv
              dsimp only [phiL]
              rw [dif_neg huv, dif_neg hu, dif_neg hv, WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
              congr 1
              · rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, hdp_u, hdp_v]
                simp [WeierstrassCurve.Affine.addX, latticeCurve]
                exact hxp
              · rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, hdp_u, hdp_v, hyp]
                simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                  WeierstrassCurve.Affine.negAddY, latticeCurve]
            · -- 2u ∉ L: just swap u and v!
              have hsub' : v - u ∉ L.lattice := fun h => hsub (by simpa using L.lattice.neg_mem h)
              have huv' : v + u ∉ L.lattice := by rwa [add_comm]
              rw [add_comm u v, add_comm (phiL τ u) (phiL τ v)]
              exact hgeneric v u hv hu huv' hsub' h2u
          · exact hgeneric u v hu hv huv hsub h2v

private noncomputable def weierstrassPointAddEquiv (τ : ℍ) :
    (ℂ ⧸ (upperPeriodPair τ).lattice.toAddSubgroup) ≃+
      (latticeCurve (upperPeriodPair τ)).toAffine.Point := by
  let L := upperPeriodPair τ
  let E := latticeCurve L
  let φ : ℂ →+ E.toAffine.Point :=
    { toFun := phiL τ
      map_zero' := by dsimp only [phiL]; rw [dif_pos L.lattice.zero_mem]
      map_add' := phiL_add τ }
  have hker : ∀ z ∈ L.lattice.toAddSubgroup, φ z = 0 := fun z hz => by
    change phiL τ z = 0
    have hz' : z ∈ (upperPeriodPair τ).lattice := hz
    dsimp only [phiL]
    rw [dif_pos hz']
  let ψ : (ℂ ⧸ L.lattice.toAddSubgroup) →+ E.toAffine.Point :=
    QuotientAddGroup.lift L.lattice.toAddSubgroup φ hker
  refine AddEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    change phiL τ z = 0 at hq
    have hzL : z ∈ L.lattice := by
      by_contra hz
      dsimp only [phiL] at hq
      rw [dif_neg hz] at hq
      cases hq
    exact (QuotientAddGroup.eq_zero_iff z).mpr hzL
  · intro P
    cases P with
    | zero => exact ⟨0, map_zero ψ⟩
    | some x y hns =>
      obtain ⟨z, hzNL, hzx⟩ := weierstrassP_surjective L x
      have hsq : (℘'[L] z / 2) ^ 2 = y ^ 2 := by
        have h1 := L.derivWeierstrassP_sq z hzNL
        have h2 := E.toAffine.equation_iff_nonsingular.mpr hns
        rw [WeierstrassCurve.Affine.equation_iff] at h2
        simp only [E, toAffine_a1, toAffine_a2,
          toAffine_a3, toAffine_a4,
          toAffine_a6, latticeCurve] at h2
        rw [hzx] at h1
        linear_combination h1 / 4 - h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy | hy
      · refine ⟨QuotientAddGroup.mk z, ?_⟩
        change phiL τ z = .some x y hns
        dsimp only [phiL]
        rw [dif_neg hzNL, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hzx, hy⟩
      · refine ⟨QuotientAddGroup.mk (-z), ?_⟩
        have hnz : -z ∉ L.lattice := L.lattice.neg_mem_iff.not.mpr hzNL
        change phiL τ (-z) = .some x y hns
        dsimp only [phiL]
        rw [dif_neg hnz, WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨by rw [L.weierstrassP_neg, hzx], ?_⟩
        rw [L.derivWeierstrassP_neg]
        linear_combination -hy

end ComplexUniformization

-- ## Stage 5: Complex `m`-torsion isomorphism `E(ℂ)[m] ≃+ (Fin 2 → ZMod m)`

section ComplexTorsion

private noncomputable def addEquivTorsion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) :
    (nsmulAddMonoidHom m : A →+ A).ker ≃+ (nsmulAddMonoidHom m : B →+ B).ker where
  toFun a := ⟨e a.1, by
    change m • e a.1 = 0
    rw [← map_nsmul, show m • a.1 = 0 from a.2, map_zero]⟩
  invFun b := ⟨e.symm b.1, by
    change m • e.symm b.1 = 0
    rw [← map_nsmul, show m • b.1 = 0 from b.2, map_zero]⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_add' a₁ a₂ := Subtype.ext (map_add e a₁.1 a₂.1)

private noncomputable def quotientLatticeTorsionEquiv (τ : ℍ) (m : ℕ) [NeZero m] :
    (Fin 2 → ZMod m) ≃+
      (nsmulAddMonoidHom m :
        (ℂ ⧸ (upperPeriodPair τ).lattice.toAddSubgroup) →+
        (ℂ ⧸ (upperPeriodPair τ).lattice.toAddSubgroup)).ker := by
  let L := upperPeriodPair τ
  let Q := ℂ ⧸ L.lattice.toAddSubgroup
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let raw : (Fin 2 → ZMod m) → ℂ := fun v =>
    ((v 0).val : ℂ) / (m : ℂ) + ((v 1).val : ℂ) / (m : ℂ) * (τ : ℂ)
  have hraw_mem : ∀ v : Fin 2 → ZMod m,
      QuotientAddGroup.mk (s := L.lattice.toAddSubgroup) (raw v) ∈
        (nsmulAddMonoidHom m : Q →+ Q).ker := by
    intro v
    change m • QuotientAddGroup.mk (s := L.lattice.toAddSubgroup) (raw v) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    have heq : m • raw v = (((v 0).val : ℤ) : ℂ) + (((v 1).val : ℤ) : ℂ) * (τ : ℂ) := by
      rw [nsmul_eq_mul]
      dsimp only [raw]
      push_cast
      field_simp [hm_ne]
    rw [heq]
    exact (upperPeriodPair_mem_lattice_iff τ).mpr ⟨⟨((v 0).val : ℤ), by simp⟩, ⟨((v 1).val : ℤ), by simp⟩⟩
  let hom : (Fin 2 → ZMod m) →+ (nsmulAddMonoidHom m : Q →+ Q).ker :=
    { toFun := fun v => ⟨QuotientAddGroup.mk (raw v), hraw_mem v⟩
      map_zero' := by
        apply Subtype.ext
        change QuotientAddGroup.mk (s := L.lattice.toAddSubgroup) (raw 0) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        have : raw 0 = 0 := by simp [raw]
        rw [this]
        exact L.lattice.zero_mem
      map_add' := fun v w => by
        apply Subtype.ext
        change QuotientAddGroup.mk (s := L.lattice.toAddSubgroup) (raw (v + w)) =
          QuotientAddGroup.mk (raw v) + QuotientAddGroup.mk (raw w)
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
        have hstep (i : Fin 2) : ∃ k : ℤ,
            ((v i).val : ℝ) / (m : ℝ) + ((w i).val : ℝ) / (m : ℝ) -
              (((v + w) i).val : ℝ) / (m : ℝ) = (k : ℝ) := by
          have hval : ((v + w) i).val = ((v i).val + (w i).val) % m := by
            simp [Pi.add_apply, ZMod.val_add]
          let q : ℕ := ((v i).val + (w i).val) / m
          refine ⟨(q : ℤ), ?_⟩
          have hdiv : (v i).val + (w i).val = m * q + ((v i).val + (w i).val) % m :=
            (Nat.div_add_mod _ m).symm
          have hdivR : ((v i).val : ℝ) + ((w i).val : ℝ) - (((v + w) i).val : ℝ) =
              (m : ℝ) * (q : ℝ) := by
            rw [hval]
            have : (((v i).val + (w i).val : ℕ) : ℝ) = ((m * q + ((v i).val + (w i).val) % m : ℕ) : ℝ) := by
              exact_mod_cast hdiv
            push_cast at this
            linarith
          have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
          rw [← add_div, ← sub_div, hdivR, mul_div_cancel_left₀ _ hmR]
          simp
        obtain ⟨k₀, hk₀⟩ := hstep 0
        obtain ⟨k₁, hk₁⟩ := hstep 1
        have hdiff : -(raw (v + w)) + (raw v + raw w) = (k₀ : ℂ) + (k₁ : ℂ) * (τ : ℂ) := by
          have hc0 : ((v 0).val : ℂ) / (m : ℂ) + ((w 0).val : ℂ) / (m : ℂ) -
              (((v + w) 0).val : ℂ) / (m : ℂ) = (k₀ : ℂ) := by
            have h := congrArg Complex.ofReal hk₀; push_cast at h; exact h
          have hc1 : ((v 1).val : ℂ) / (m : ℂ) + ((w 1).val : ℂ) / (m : ℂ) -
              (((v + w) 1).val : ℂ) / (m : ℂ) = (k₁ : ℂ) := by
            have h := congrArg Complex.ofReal hk₁; push_cast at h; exact h
          dsimp only [raw]
          linear_combination hc0 + hc1 * (τ : ℂ)
        change -(raw (v + w)) + (raw v + raw w) ∈ L.lattice
        rw [hdiff]
        exact (upperPeriodPair_mem_lattice_iff τ).mpr ⟨⟨k₀, rfl⟩, ⟨k₁, rfl⟩⟩ }
  refine AddEquiv.ofBijective hom ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : QuotientAddGroup.mk (s := L.lattice.toAddSubgroup) (raw v) = 0 :=
      congrArg Subtype.val hv
    rw [QuotientAddGroup.eq_zero_iff] at hv0
    have hraw_real : raw v =
        ((((v 0).val : ℝ) / (m : ℝ) : ℝ) : ℂ) +
          ((((v 1).val : ℝ) / (m : ℝ) : ℝ) : ℂ) * (τ : ℂ) := by
      dsimp only [raw]; push_cast; rfl
    rw [hraw_real] at hv0
    obtain ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩ := (upperPeriodPair_mem_lattice_iff τ).mp hv0
    have hzero (i : Fin 2) (k : ℤ) (hk : ((v i).val : ℝ) / (m : ℝ) = (k : ℝ)) : v i = 0 := by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hlt : (v i).val < m := ZMod.val_lt (v i)
      have hlo : (0 : ℝ) ≤ (k : ℝ) := by rw [← hk]; positivity
      have hhi : (k : ℝ) < 1 := by
        rw [← hk, div_lt_one hmR]; exact_mod_cast hlt
      have hlo' : (0 : ℤ) ≤ k := by exact_mod_cast hlo
      have hhi' : k < 1 := by exact_mod_cast hhi
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, div_eq_zero_iff] at hk
      have hv_val : (v i).val = 0 := by
        have h1 : ((v i).val : ℝ) = 0 := hk.resolve_right hmR.ne'
        exact_mod_cast h1
      exact (ZMod.val_eq_zero (v i)).mp hv_val
    funext i
    fin_cases i
    · exact hzero 0 k₀ hk₀
    · exact hzero 1 k₁ hk₁
  · rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨s, t, rfl⟩ := upperPeriodPair_coords_exists τ z
    change m • QuotientAddGroup.mk (s := L.lattice.toAddSubgroup) ((s : ℂ) + (t : ℂ) * (τ : ℂ)) = 0 at hq
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    have hm_eq : m • ((s : ℂ) + (t : ℂ) * (τ : ℂ)) =
        (((m : ℝ) * s : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * (τ : ℂ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [hm_eq] at hq
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (upperPeriodPair_mem_lattice_iff τ).mp hq
    let v : Fin 2 → ZMod m := ![(a : ZMod m), (b : ZMod m)]
    refine ⟨v, Subtype.ext ?_⟩
    change QuotientAddGroup.mk (s := L.lattice.toAddSubgroup) (raw v) =
      QuotientAddGroup.mk ((s : ℂ) + (t : ℂ) * (τ : ℂ))
    rw [QuotientAddGroup.eq]
    have hcoord (c : ℤ) (r : ℝ) (hcr : (m : ℝ) * r = (c : ℝ)) :
        ∃ k : ℤ, r - (((c : ZMod m).val : ℝ) / (m : ℝ)) = (k : ℝ) := by
      have hdvd : (m : ℤ) ∣ c - ((c : ZMod m).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have hkR : (c : ℝ) - ((c : ZMod m).val : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hr : r = (c : ℝ) / (m : ℝ) := (eq_div_iff hmR).mpr (by linarith)
      rw [hr, ← sub_div, hkR, mul_div_cancel_left₀ _ hmR]
    obtain ⟨k₀, hk₀⟩ := hcoord a s ha
    obtain ⟨k₁, hk₁⟩ := hcoord b t hb
    have hdiff : -(raw v) + ((s : ℂ) + (t : ℂ) * (τ : ℂ)) = (k₀ : ℂ) + (k₁ : ℂ) * (τ : ℂ) := by
      have hc0 : (s : ℂ) - (((a : ZMod m).val : ℂ) / (m : ℂ)) = (k₀ : ℂ) := by
        have h := congrArg Complex.ofReal hk₀; push_cast at h; exact h
      have hc1 : (t : ℂ) - (((b : ZMod m).val : ℂ) / (m : ℂ)) = (k₁ : ℂ) := by
        have h := congrArg Complex.ofReal hk₁; push_cast at h; exact h
      have hv0 : v 0 = (a : ZMod m) := rfl
      have hv1 : v 1 = (b : ZMod m) := rfl
      dsimp only [raw]
      rw [hv0, hv1]
      linear_combination hc0 + hc1 * (τ : ℂ)
    change -(raw v) + ((s : ℂ) + (t : ℂ) * (τ : ℂ)) ∈ L.lattice
    rw [hdiff]
    exact (upperPeriodPair_mem_lattice_iff τ).mpr ⟨⟨k₀, rfl⟩, ⟨k₁, rfl⟩⟩

private noncomputable def weierstrassCurveEqAddEquiv {W₁ W₂ : WeierstrassCurve ℂ}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

private lemma complex_torsion_equiv (E : WeierstrassCurve ℚ) [E.IsElliptic] (m : ℕ) [NeZero m] :
    Nonempty ((nsmulAddMonoidHom m :
      (E.toAffine.baseChange ℂ).Point →+ (E.toAffine.baseChange ℂ).Point).ker ≃+
        (Fin 2 → ZMod m)) := by
  let EC : WeierstrassCurve ℂ := E.baseChange ℂ
  have hEC_ell : EC.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ ℂ)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  obtain ⟨τ, hτ⟩ := jFun_surjective EC.j
  have hj_eq : EC.j = (latticeCurve (upperPeriodPair τ)).j := by
    rw [upperPeriodPair_latticeCurve_j τ, hτ]
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq EC
    (latticeCurve (upperPeriodPair τ)) hj_eq
  have e1 : (C • EC).toAffine.Point ≃+ EC.toAffine.Point := variableChangePointAddEquiv C EC
  have e2 : (latticeCurve (upperPeriodPair τ)).toAffine.Point ≃+ (C • EC).toAffine.Point :=
    weierstrassCurveEqAddEquiv hC.symm
  have e3 : (ℂ ⧸ (upperPeriodPair τ).lattice.toAddSubgroup) ≃+
      (latticeCurve (upperPeriodPair τ)).toAffine.Point := weierstrassPointAddEquiv τ
  have eAll : (ℂ ⧸ (upperPeriodPair τ).lattice.toAddSubgroup) ≃+ (E.toAffine.baseChange ℂ).Point :=
    (e3.trans e2).trans e1
  exact ⟨((addEquivTorsion eAll m).symm).trans (quotientLatticeTorsionEquiv τ m).symm⟩

end ComplexTorsion

-- ## Stage 6: Lefschetz descent from `ℂ` to `AlgebraicClosure ℚ`

section LefschetzDescent

private lemma transcendental_add_int {x : ℂ} (hx : ¬ IsAlgebraic ℚ x) (k : ℤ) :
    ¬ IsAlgebraic ℚ (x + (k : ℂ)) := by
  rintro ⟨p, hp0, hpeval⟩
  apply hx
  let q : Polynomial ℚ := p.comp (Polynomial.X + Polynomial.C (k : ℚ))
  have hq0 : q ≠ 0 := by
    intro h0
    apply hp0
    have hcomp : q.comp (Polynomial.X - Polynomial.C (k : ℚ)) = p := by
      dsimp only [q]
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      simp [Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hcomp
    exact hcomp.symm
  refine ⟨q, hq0, ?_⟩
  dsimp only [q]
  rw [Polynomial.aeval_comp]
  simpa using hpeval

private lemma exists_algHom_adjoin_simple_shift {x : ℂ} (hx : ¬ IsAlgebraic ℚ x) (k : ℤ) :
    ∃ φ : IntermediateField.adjoin ℚ ({x} : Set ℂ) →ₐ[ℚ] ℂ,
      φ ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ = x + (k : ℂ) := by
  have hx_inj : Function.Injective (Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] ℂ) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hx ⟨p, hp0, hp⟩
  have hxk_inj : Function.Injective (Polynomial.aeval (x + (k : ℂ)) : Polynomial ℚ →ₐ[ℚ] ℂ) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact transcendental_add_int hx k ⟨p, hp0, hp⟩
  let ψx : RatFunc ℚ →ₐ[ℚ] ℂ := IsFractionRing.liftAlgHom hx_inj
  let ψxk : RatFunc ℚ →ₐ[ℚ] ℂ := IsFractionRing.liftAlgHom hxk_inj
  have hψx_X : ψx RatFunc.X = x := by
    change IsFractionRing.liftAlgHom hx_inj (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) = x
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp
  have hψxk_X : ψxk RatFunc.X = x + (k : ℂ) := by
    change IsFractionRing.liftAlgHom hxk_inj (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) = _
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp
  let K := IntermediateField.adjoin ℚ ({x} : Set ℂ)
  have hrange : ψx.fieldRange = K := by
    apply le_antisymm
    · rintro z ⟨f, rfl⟩
      obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) f
      have hdiv : ψx (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) q) =
          Polynomial.aeval x p / Polynomial.aeval x q := by
        dsimp only [ψx]
        rw [map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply,
          IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
        rfl
      change ψx (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) q) ∈ K
      rw [hdiv]
      have hmem_poly (r : Polynomial ℚ) : Polynomial.aeval x r ∈ K := by
        induction r using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add]; exact K.add_mem h₁ h₂
        | monomial n a =>
          rw [Polynomial.aeval_monomial]
          exact K.mul_mem (K.algebraMap_mem a)
            (K.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ x) n)
      exact K.div_mem (hmem_poly p) (hmem_poly q)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨RatFunc.X, hψx_X⟩
  let e : RatFunc ℚ ≃ₐ[ℚ] K :=
    (AlgEquiv.ofInjectiveField ψx).trans (IntermediateField.equivOfEq hrange)
  have he_X : e RatFunc.X = ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ := by
    apply Subtype.ext
    exact hψx_X
  refine ⟨ψxk.comp e.symm.toAlgHom, ?_⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [← he_X, e.symm_apply_apply, hψxk_X]

private lemma mem_range_algClosure_lift_of_isAlgebraic
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z) :
    ∃ w : AlgebraicClosure ℚ, ι w = z := by
  let p : Polynomial ℚ := minpoly ℚ z
  have hp_ne : p ≠ 0 := minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp hz)
  have hp_root : Polynomial.aeval z p = 0 := minpoly.aeval ℚ z
  let pA : Polynomial (AlgebraicClosure ℚ) := p.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hpA_ne : pA ≠ 0 := Polynomial.map_ne_zero hp_ne
  have hsplits : pA.Splits := IsAlgClosed.splits pA
  have hprod : pA = Polynomial.C pA.leadingCoeff * (pA.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    hsplits.eq_prod_roots
  have hmap : p.map (algebraMap ℚ ℂ) = pA.map ι.toRingHom := by
    dsimp only [pA]
    rw [Polynomial.map_map]
    congr 1
    exact ι.comp_algebraMap.symm
  have heval : Polynomial.eval z (p.map (algebraMap ℚ ℂ)) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hp_root
  rw [hmap, hprod, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at heval
  have hlc : ι pA.leadingCoeff ≠ 0 := by
    intro h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hpA_ne
      ((injective_iff_map_eq_zero ι).mp ι.injective _ h0)
  have hprod0 : (Multiset.map (Polynomial.eval z)
      (Multiset.map (Polynomial.map ι.toRingHom)
        (Multiset.map (fun r => Polynomial.X - Polynomial.C r) pA.roots))).prod = 0 :=
    (mul_eq_zero.mp heval).resolve_left hlc
  have h0mem : (0 : ℂ) ∈ Multiset.map (Polynomial.eval z)
      (Multiset.map (Polynomial.map ι.toRingHom)
        (Multiset.map (fun r => Polynomial.X - Polynomial.C r) pA.roots)) :=
    Multiset.prod_eq_zero_iff.mp hprod0
  rw [Multiset.mem_map] at h0mem
  obtain ⟨q, hq, hu0⟩ := h0mem
  rw [Multiset.mem_map] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  rw [Multiset.mem_map] at hs
  obtain ⟨w, _, rfl⟩ := hs
  refine ⟨w, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hu0
  exact (sub_eq_zero.mp hu0).symm

private lemma isAlgebraic_of_curve_eq (E : WeierstrassCurve ℚ) {x y : ℂ}
    (hx : IsAlgebraic ℚ x) (heq : (E.toAffine.baseChange ℂ).Equation x y) :
    IsAlgebraic ℚ y := by
  let K := IntermediateField.adjoin ℚ ({x} : Set ℂ)
  have hK_alg : Algebra.IsAlgebraic ℚ K :=
    IntermediateField.isAlgebraic_adjoin_simple (isAlgebraic_iff_isIntegral.mp hx)
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let f : Polynomial K :=
    Polynomial.X ^ 2 + Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X -
      Polynomial.C (xK ^ 3 + algebraMap ℚ K E.a₂ * xK ^ 2 + algebraMap ℚ K E.a₄ * xK + algebraMap ℚ K E.a₆)
  have hf_monic : f.Monic := by
    have hdeg1 : (Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X -
        Polynomial.C (xK ^ 3 + algebraMap ℚ K E.a₂ * xK ^ 2 + algebraMap ℚ K E.a₄ * xK + algebraMap ℚ K E.a₆)).degree <
        (Polynomial.X ^ 2 : Polynomial K).degree := by
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · calc (Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X).degree
            ≤ (Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃)).degree +
                (Polynomial.X : Polynomial K).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 2 := by norm_num
          _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
      · calc (Polynomial.C _ : Polynomial K).degree ≤ 0 := Polynomial.degree_C_le
          _ < 2 := by norm_num
          _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
    have hadd : f = Polynomial.X ^ 2 +
        (Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X -
          Polynomial.C (xK ^ 3 + algebraMap ℚ K E.a₂ * xK ^ 2 + algebraMap ℚ K E.a₄ * xK + algebraMap ℚ K E.a₆)) := by
      dsimp only [f]; ring
    rw [hadd]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
  have hf_root : Polynomial.aeval y f = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    have hq (r : ℚ) : ((algebraMap ℚ K r : K) : ℂ) = algebraMap ℚ ℂ r := rfl
    change y ^ 2 + algebraMap ℚ ℂ E.a₁ * x * y + algebraMap ℚ ℂ E.a₃ * y =
      x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 + algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆ at heq
    simp only [f, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IntermediateField.algebraMap_apply, hq, xK]
    linear_combination heq
  have hy_intK : IsIntegral K y := ⟨f, hf_monic, hf_root⟩
  have hy_algK : IsAlgebraic K y := isAlgebraic_iff_isIntegral.mpr hy_intK
  exact hy_algK.restrictScalars ℚ

private lemma exists_algHom_extend_of_isAlgebraic {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (φ : K →+* ℂ) :
    ∃ ψ : L →+* ℂ, ψ.comp (algebraMap K L) = φ := by
  let _ : Algebra K ℂ := φ.toAlgebra
  let ψ : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, ψ.comp_algebraMap⟩

open Classical in
private noncomputable def torsion_equiv_fin2_zmod (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (m : ℕ) [NeZero m] :
    torsion E m ≃+ (Fin 2 → ZMod m) := by
  have hEll (F : Type) [Field F] [Algebra ℚ F] :
      (E.toAffine.baseChange F).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ F)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  have : (E.toAffine.baseChange ℂ).IsElliptic := hEll ℂ
  have : (E.toAffine.baseChange (AlgebraicClosure ℚ)).IsElliptic := hEll (AlgebraicClosure ℚ)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨p, hp0, hpa⟩ := (AlgebraicClosure.isAlgebraic (k := ℚ)).isAlgebraic a
    refine ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def] at hpa ⊢
    have hrm : ∀ f g : ℚ →+* AlgebraicClosure ℚ, f = g := fun f g =>
      RingHom.ext fun q => by
        simpa only [Rat.cast_id] using (map_ratCast f q).trans (map_ratCast g q).symm
    exact (congrArg (fun f => Polynomial.eval₂ f a p) (hrm _ _)).trans hpa
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let mapι : GeometricPoints E →+ (E.toAffine.baseChange ℂ).Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ι
  have hmap_inj : Function.Injective mapι :=
    WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) ι
  let ψ : torsion E m →+
      (nsmulAddMonoidHom m :
        (E.toAffine.baseChange ℂ).Point →+ (E.toAffine.baseChange ℂ).Point).ker :=
    { toFun := fun P => ⟨mapι P.1, by
        change m • mapι P.1 = 0
        rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero mapι)
      map_add' := fun P Q => Subtype.ext (map_add mapι P.1 Q.1) }
  have hψ_inj : Function.Injective ψ := fun P Q hPQ =>
    Subtype.ext (hmap_inj (congrArg Subtype.val hPQ))
  let eC := Classical.choice (complex_torsion_equiv E m)
  have hfinC : Finite (nsmulAddMonoidHom m :
      (E.toAffine.baseChange ℂ).Point →+ (E.toAffine.baseChange ℂ).Point).ker :=
    Finite.of_equiv (Fin 2 → ZMod m) eC.toEquiv.symm
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨P, hPm⟩
    cases P with
    | zero => exact ⟨0, Subtype.ext (map_zero mapι)⟩
    | some x y hns =>
      have heqC : (E.toAffine.baseChange ℂ).Equation x y :=
        (E.toAffine.baseChange ℂ).equation_iff_nonsingular.mpr hns
      -- Step 1: Prove x is algebraic over ℚ
      have hx_alg : IsAlgebraic ℚ x := by
        by_contra hx_trans
        let K := IntermediateField.adjoin ℚ ({x} : Set ℂ)
        let L := IntermediateField.adjoin K ({y} : Set ℂ)
        have hxK : x ∈ K := IntermediateField.mem_adjoin_simple_self ℚ x
        have hyL : y ∈ L := IntermediateField.mem_adjoin_simple_self K y
        have hxL : x ∈ (L : Set ℂ) := L.algebraMap_mem ⟨x, hxK⟩
        -- y is algebraic over K (satisfies Weierstrass quadratic)
        have hy_intK : IsIntegral K y := by
          let xK : K := ⟨x, hxK⟩
          let f : Polynomial K :=
            Polynomial.X ^ 2 +
              Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X -
              Polynomial.C (xK ^ 3 + algebraMap ℚ K E.a₂ * xK ^ 2 + algebraMap ℚ K E.a₄ * xK +
                algebraMap ℚ K E.a₆)
          refine ⟨f, ?_, ?_⟩
          · have hdeg1 : (Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X -
                Polynomial.C (xK ^ 3 + algebraMap ℚ K E.a₂ * xK ^ 2 + algebraMap ℚ K E.a₄ * xK +
                  algebraMap ℚ K E.a₆)).degree < (Polynomial.X ^ 2 : Polynomial K).degree := by
              refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
              · calc (Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X).degree
                    ≤ (Polynomial.C _).degree + (Polynomial.X : Polynomial K).degree := Polynomial.degree_mul_le _ _
                  _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
                  _ < 2 := by norm_num
                  _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
              · calc (Polynomial.C _ : Polynomial K).degree ≤ 0 := Polynomial.degree_C_le
                  _ < 2 := by norm_num
                  _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
            have hadd : f = Polynomial.X ^ 2 +
                (Polynomial.C (algebraMap ℚ K E.a₁ * xK + algebraMap ℚ K E.a₃) * Polynomial.X -
                  Polynomial.C (xK ^ 3 + algebraMap ℚ K E.a₂ * xK ^ 2 + algebraMap ℚ K E.a₄ * xK +
                    algebraMap ℚ K E.a₆)) := by dsimp only [f]; ring
            rw [hadd]
            exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
          · rw [WeierstrassCurve.Affine.equation_iff] at heqC
            have hq (r : ℚ) : ((algebraMap ℚ K r : K) : ℂ) = algebraMap ℚ ℂ r := rfl
            change y ^ 2 + algebraMap ℚ ℂ E.a₁ * x * y + algebraMap ℚ ℂ E.a₃ * y =
              x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 + algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆ at heqC
            rw [← Polynomial.aeval_def]
            simp only [f, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
              IntermediateField.algebraMap_apply, hq, xK]
            linear_combination heqC
        have hLK_alg : Algebra.IsAlgebraic K L := IntermediateField.isAlgebraic_adjoin_simple hy_intK
        have : (E.toAffine.baseChange L).IsElliptic := hEll L
        -- Lift P to L
        let xL : L := ⟨x, hxL⟩
        let yL : L := ⟨y, hyL⟩
        let embL : L →ₐ[ℚ] ℂ := L.val.restrictScalars ℚ
        have heqL : (E.toAffine.baseChange L).Equation xL yL := by
          rw [WeierstrassCurve.Affine.equation_iff] at heqC ⊢
          apply embL.injective
          change embL (yL ^ 2 + algebraMap ℚ L E.a₁ * xL * yL + algebraMap ℚ L E.a₃ * yL) =
            embL (xL ^ 3 + algebraMap ℚ L E.a₂ * xL ^ 2 + algebraMap ℚ L E.a₄ * xL + algebraMap ℚ L E.a₆)
          change y ^ 2 + algebraMap ℚ ℂ E.a₁ * x * y + algebraMap ℚ ℂ E.a₃ * y =
            x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 + algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆ at heqC
          simpa only [map_add, map_mul, map_pow, AlgHom.commutes, embL,
            AlgHom.restrictScalars_apply, IntermediateField.coe_val, xL, yL] using heqC
        have hnsL : (E.toAffine.baseChange L).Nonsingular xL yL :=
          (E.toAffine.baseChange L).equation_iff_nonsingular.mp heqL
        let PL : (E.toAffine.baseChange L).Point := .some xL yL hnsL
        have hPL_map : WeierstrassCurve.Affine.Point.map (W' := E.toAffine) embL PL =
            .some x y hns := by
          rw [WeierstrassCurve.Affine.Point.map_some]
          rfl
        have hPL_tors : m • PL = 0 := by
          apply WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) embL
          rw [map_nsmul, map_zero, hPL_map]
          exact hPm
        -- Construct infinitely many distinct m-torsion points in E(ℂ) via k ↦ x + k
        have hmk : ∀ k : ℤ, ∃ Q : (nsmulAddMonoidHom m :
            (E.toAffine.baseChange ℂ).Point →+ (E.toAffine.baseChange ℂ).Point).ker,
            ∃ (y' : ℂ) (h' : (E.toAffine.baseChange ℂ).Nonsingular (x + (k : ℂ)) y'),
              Q.1 = .some (x + (k : ℂ)) y' h' := by
          intro k
          obtain ⟨φ, hφx⟩ := exists_algHom_adjoin_simple_shift hx_trans k
          obtain ⟨φL_rh, hφL_comp⟩ := exists_algHom_extend_of_isAlgebraic (K := K) (L := L) φ.toRingHom
          let φL : L →ₐ[ℚ] ℂ :=
            { toRingHom := φL_rh
              commutes' := fun q => by
                have h1 : algebraMap ℚ L q = algebraMap K L (algebraMap ℚ K q) := rfl
                rw [h1]
                have h2 := RingHom.congr_fun hφL_comp (algebraMap ℚ K q)
                exact h2.trans (φ.commutes q) }
          have hφL_x : φL xL = x + (k : ℂ) := by
            have h1 : φL xL = φL_rh (algebraMap K L ⟨x, hxK⟩) := rfl
            rw [h1]
            have h2 := RingHom.congr_fun hφL_comp ⟨x, hxK⟩
            exact h2.trans hφx
          let Qval := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) φL PL
          have hQm : m • Qval = 0 := by
            dsimp only [Qval]; rw [← map_nsmul, hPL_tors, map_zero]
          have hns_map : (E.toAffine.baseChange ℂ).Nonsingular (φL xL) (φL yL) :=
            (E.toAffine.baseChange_nonsingular φL.injective ..).mpr hnsL
          have hQsome : Qval = .some (φL xL) (φL yL) hns_map :=
            WeierstrassCurve.Affine.Point.map_some φL hnsL
          refine ⟨⟨Qval, hQm⟩, φL yL, hφL_x ▸ hns_map, ?_⟩
          change Qval = _
          rw [hQsome, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hφL_x, rfl⟩
        choose Q yQ hnsQ hQeq using hmk
        have hQ_inj : Function.Injective Q := by
          intro k₁ k₂ h12
          have hval : (Q k₁).1 = (Q k₂).1 := congrArg Subtype.val h12
          rw [hQeq k₁, hQeq k₂, WeierstrassCurve.Affine.Point.some.injEq] at hval
          have hkx : (k₁ : ℂ) = (k₂ : ℂ) := by linear_combination hval.1
          exact_mod_cast hkx
        have hfinZ : Finite ℤ := Finite.of_injective Q hQ_inj
        exact not_finite ℤ
      -- Step 2: y is also algebraic over ℚ
      have hy_alg : IsAlgebraic ℚ y := isAlgebraic_of_curve_eq E hx_alg heqC
      -- Step 3: Pull back (x, y) through ι to AlgebraicClosure ℚ
      obtain ⟨x₀, hx₀⟩ := mem_range_algClosure_lift_of_isAlgebraic ι hx_alg
      obtain ⟨y₀, hy₀⟩ := mem_range_algClosure_lift_of_isAlgebraic ι hy_alg
      have heq₀ : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Equation x₀ y₀ := by
        rw [WeierstrassCurve.Affine.equation_iff] at heqC ⊢
        apply ι.injective
        change ι (y₀ ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) E.a₁ * x₀ * y₀ +
            algebraMap ℚ (AlgebraicClosure ℚ) E.a₃ * y₀) =
          ι (x₀ ^ 3 + algebraMap ℚ (AlgebraicClosure ℚ) E.a₂ * x₀ ^ 2 +
            algebraMap ℚ (AlgebraicClosure ℚ) E.a₄ * x₀ + algebraMap ℚ (AlgebraicClosure ℚ) E.a₆)
        change y ^ 2 + algebraMap ℚ ℂ E.a₁ * x * y + algebraMap ℚ ℂ E.a₃ * y =
          x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 + algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆ at heqC
        simpa only [map_add, map_mul, map_pow, AlgHom.commutes, hx₀, hy₀] using heqC
      have hns₀ : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x₀ y₀ :=
        (E.toAffine.baseChange (AlgebraicClosure ℚ)).equation_iff_nonsingular.mp heq₀
      let P₀ : GeometricPoints E := .some x₀ y₀ hns₀
      have hmapP₀ : mapι P₀ = .some x y hns := by
        dsimp only [mapι, P₀]
        rw [WeierstrassCurve.Affine.Point.map_some]
        congr 1
      have hP₀_m : m • P₀ = 0 := by
        apply hmap_inj
        rw [map_nsmul, map_zero, hmapP₀]
        exact hPm
      exact ⟨⟨P₀, hP₀_m⟩, Subtype.ext hmapP₀⟩
  exact (AddEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).trans eC

end LefschetzDescent

end OMA.P_wpc_lang_trotter_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1.H1 := by
  intro E _ n
  have : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  exact ⟨OMA.P_wpc_lang_trotter_conjecture_R1_H2_R1_H1.torsion_equiv_fin2_zmod E n.factorial⟩
