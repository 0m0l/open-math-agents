import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
Arithmetic comparison for `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2`:
reindex `E.LFunction` over `Nat.Primes` and show that for cofinitely many primes `p`,
the local polynomial matches `1 - (p + 1 - #W(ZMod p)) X + p X²` for a fixed integral model `W`.
-/

namespace OMA.LFunctionCompare

open ArithmeticFunction Filter Polynomial IsDedekindDomain NumberField WeierstrassCurve

lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e1 : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e2 : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* IsLocalRing.ResidueField ℤ_[p] :=
    IsLocalRing.ResidueField.mapEquiv e1
  let e3 : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    e2.trans (PadicInt.residueField (p := p))
  rw [Nat.card_congr e3.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

lemma localPolynomial_coeff_zero (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  rw [PowerSeries.constantCoeff_invOfUnit]
  rfl

/-- Map `ofPowerSeries` across `Int.castRingHom ℂ` on `invOfUnit` of a monic-at-0 polynomial. -/
lemma map_intCast_ofPowerSeries_invOfUnit (q : ℕ) (hq : 1 < q) (P : ℤ[X]) (hP : P.coeff 0 = 1) :
    ((ofPowerSeries q (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ArithmeticFunction ℤ) :
      ArithmeticFunction ℂ) =
      ofPowerSeries q (PowerSeries.invOfUnit ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) 1) := by
  have hcoe : ((P : PowerSeries ℤ).map (Int.castRingHom ℂ)) =
      ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) := by
    ext n; simp
  have hmul : ((PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).map (Int.castRingHom ℂ)) *
      ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) = 1 := by
    rw [← hcoe, ← map_mul, PowerSeries.invOfUnit_mul _ 1 (by simp [hP]), map_one]
  have hmul2 : PowerSeries.invOfUnit ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) 1 *
      ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← hcoe, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff]
      simp [hP])
  have hps : (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).map (Int.castRingHom ℂ) =
      PowerSeries.invOfUnit ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) 1 := by
    calc (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).map (Int.castRingHom ℂ)
        = ((PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).map (Int.castRingHom ℂ)) * 1 := (mul_one _).symm
      _ = ((PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).map (Int.castRingHom ℂ)) *
            (((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) *
              PowerSeries.invOfUnit ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) 1) := by
          rw [mul_comm _ (PowerSeries.invOfUnit _ 1), hmul2]
      _ = (((PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).map (Int.castRingHom ℂ)) *
            ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ)) *
            PowerSeries.invOfUnit ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) 1 := by
          rw [mul_assoc]
      _ = PowerSeries.invOfUnit ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) 1 := by
          rw [hmul, one_mul]
  rw [← hps]
  ext n
  change (((ofPowerSeries q (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) n : ℤ) : ℂ)) = _
  rw [ofPowerSeries_apply hq, ofPowerSeries_apply hq]
  by_cases hn : ∃ k, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [(Nat.pow_right_injective hq).extend_apply, (Nat.pow_right_injective hq).extend_apply]
    simp
  · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
    simp

/-- Scale a rational Weierstrass curve to an integral model `W : WeierstrassCurve ℤ` via a scaling
variable change `C = ⟨u, 0, 0, 0⟩` with `u⁻¹ = d : ℤ`, `d > 0`. -/
lemma exists_integral_model (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : WeierstrassCurve ℤ) (d : ℕ) (hd : 0 < d), W.Δ ≠ 0 ∧
      W.map (Int.castRingHom ℚ) =
        (VariableChange.mk (Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))) 0 0 0) • E := by
  let d : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hd : 0 < d := by positivity
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmul_int (q : ℚ) (k : ℕ) (hk : 1 ≤ k) (hdvd : q.den ∣ d) :
      ∃ z : ℤ, (z : ℚ) = (d : ℚ) ^ k * q := by
    obtain ⟨m, hm⟩ := hdvd
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnum : (q.num : ℚ) = (q.den : ℚ) * q := by
      calc (q.num : ℚ) = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := (mul_div_cancel₀ _ hden0).symm
        _ = (q.den : ℚ) * q := by rw [Rat.num_div_den]
    refine ⟨q.num * (m : ℤ) * (d : ℤ) ^ (k - 1), ?_⟩
    calc ((q.num * (m : ℤ) * (d : ℤ) ^ (k - 1) : ℤ) : ℚ)
        = (q.num : ℚ) * (m : ℚ) * (d : ℚ) ^ (k - 1) := by push_cast; rfl
      _ = ((q.den : ℚ) * q) * (m : ℚ) * (d : ℚ) ^ (k - 1) := by rw [hnum]
      _ = (d : ℚ) ^ (k - 1) * ((q.den : ℚ) * (m : ℚ)) * q := by ring
      _ = (d : ℚ) ^ (k - 1) * (d : ℚ) * q := by rw [← Nat.cast_mul, ← hm]
      _ = (d : ℚ) ^ k * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
  obtain ⟨w₁, hw₁⟩ := hmul_int E.a₁ 1 (by omega) (by dsimp [d]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  obtain ⟨w₂, hw₂⟩ := hmul_int E.a₂ 2 (by omega) (by dsimp [d]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  obtain ⟨w₃, hw₃⟩ := hmul_int E.a₃ 3 (by omega) (by dsimp [d]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨w₄, hw₄⟩ := hmul_int E.a₄ 4 (by omega) (by dsimp [d]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨w₆, hw₆⟩ := hmul_int E.a₆ 6 (by omega) (by dsimp [d]; exact dvd_mul_left _ _)
  let W : WeierstrassCurve ℤ := ⟨w₁, w₂, w₃, w₄, w₆⟩
  let C : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero hdq), 0, 0, 0⟩
  have hmap : W.map (Int.castRingHom ℚ) = C • E := by
    ext <;> simp [W, C, hw₁, hw₂, hw₃, hw₄, hw₆, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆]
  have hΔ : W.Δ ≠ 0 := by
    intro h0
    have hq0 : (W.map (Int.castRingHom ℚ)).Δ = 0 := by rw [map_Δ, h0, _root_.map_zero]
    rw [hmap, variableChange_Δ] at hq0
    have hEΔ : E.Δ ≠ 0 := ((WeierstrassCurve.isElliptic_iff (W := E)).mp ‹E.IsElliptic›).ne_zero
    have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 ≠ 0 := pow_ne_zero 12 (Units.ne_zero _)
    exact mul_ne_zero hu hEΔ hq0
  exact ⟨W, d, hd, hΔ, hmap⟩

/-- Any variable change between elliptic Weierstrass curves over a field induces a bijection on
affine points. -/
lemma card_point_variableChange {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have : (C • W).IsElliptic := inferInstance
  have heq_iff (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
      (C • W).toAffine.Equation x y ↔
        W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) := by
    simp only [WeierstrassCurve.Affine.equation_iff, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    constructor <;> intro h
    · have h' := congrArg (fun t => (C.u : F) ^ 6 * t) h
      field_simp [hu] at h' ⊢
      linear_combination h'
    · have h' := congrArg (fun t => ((C.u : F) ^ 6)⁻¹ * t) h
      field_simp [hu] at h' ⊢
      linear_combination h'
  have hns_iff (C : VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] (x y : F) :
      (C • W).toAffine.Nonsingular x y ↔
        W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular]
    exact heq_iff C W x y
  let fwd : (C • W).toAffine.Point → W.toAffine.Point
    | .zero => .zero
    | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) ((hns_iff C W x y).mp h)
  let bwd : W.toAffine.Point → (C • W).toAffine.Point
    | .zero => .zero
    | .some x y h => .some (((C.u : F) ^ 2)⁻¹ * (x - C.r))
        (((C.u : F) ^ 3)⁻¹ * (y - C.s * (x - C.r) - C.t))
        ((hns_iff C W _ _).mpr (by
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          convert h using 1 <;> field_simp [hu] <;> ring))
  apply Nat.card_congr
  refine ⟨fwd, bwd, ?_, ?_⟩
  · intro P; cases P with
    | zero => rfl
    | some x y h =>
      simp only [fwd, bwd]
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      congr 1 <;> field_simp [hu] <;> ring
  · intro P; cases P with
    | zero => rfl
    | some x y h =>
      simp only [fwd, bwd]
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      congr 1 <;> field_simp [hu] <;> ring

/-- A ring isomorphism between fields induces a bijection on affine points of mapped curves. -/
lemma card_point_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] [DecidableEq F₁] [DecidableEq F₂]
    (W : WeierstrassCurve F₁) (e : F₁ ≃+* F₂) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns (x y : F₁) : (W.map e.toRingHom).toAffine.Nonsingular (e x) (e y) ↔
      W.toAffine.Nonsingular x y := by
    simp only [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
    constructor
    · rintro ⟨heq, hd⟩
      refine ⟨e.injective (by simpa [map_add, map_sub, map_mul, map_pow] using heq), ?_⟩
      rcases hd with h1 | h2
      · left; intro h0; apply h1; simpa [map_add, map_sub, map_mul, map_pow, _root_.map_zero, map_ofNat] using congrArg e h0
      · right; intro h0; apply h2; simpa [map_add, map_sub, map_mul, map_pow, _root_.map_zero, map_ofNat] using congrArg e h0
    · rintro ⟨heq, hd⟩
      refine ⟨by simpa [map_add, map_sub, map_mul, map_pow] using congrArg e heq, ?_⟩
      rcases hd with h1 | h2
      · left; intro h0; apply h1; exact e.injective (by simpa [map_add, map_sub, map_mul, map_pow, _root_.map_zero, map_ofNat] using h0)
      · right; intro h0; apply h2; exact e.injective (by simpa [map_add, map_sub, map_mul, map_pow, _root_.map_zero, map_ofNat] using h0)
  let fwd : W.toAffine.Point → (W.map e.toRingHom).toAffine.Point
    | .zero => .zero
    | .some x y h => .some (e x) (e y) ((hns x y).mpr h)
  let bwd : (W.map e.toRingHom).toAffine.Point → W.toAffine.Point
    | .zero => .zero
    | .some x y h => .some (e.symm x) (e.symm y) ((hns (e.symm x) (e.symm y)).mp (by simpa using h))
  exact (Nat.card_congr ⟨fwd, bwd, fun P => by cases P <;> simp [fwd, bwd],
    fun P => by cases P <;> simp [fwd, bwd]⟩).symm

lemma localPolynomial_of_hasGoodReduction (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X +
      C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  exact if_pos h

/-- For any prime `p ∉ {2, 3}` not dividing `d` or `W.Δ`, the local polynomial of `E` at `p`
matches `1 - (p + 1 - #W(ZMod p)) X + p X²`. -/
lemma localPolynomial_good_prime (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (d : ℕ) (hd : 0 < d) (_hΔ : W.Δ ≠ 0)
    (hmap : W.map (Int.castRingHom ℚ) =
      (VariableChange.mk (Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))) 0 0 0) • E)
    (p : Nat.Primes) (hp2 : (p : ℕ) ≠ 2) (hp3 : (p : ℕ) ≠ 3)
    (_hpd : ¬ (p : ℕ) ∣ d) (hpΔ : ¬ ((p : ℕ) : ℤ) ∣ W.Δ) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p
    (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - C (((p : ℕ) : ℤ) + 1 - (Nat.card ((W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point) : ℤ)) * X
        + C ((p : ℕ) : ℤ) * X ^ 2 := by
  intro v
  classical
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have hv_card : Nat.card (IsLocalRing.ResidueField R) = (p : ℕ) := by
    rw [residueField_card_eq_prime]
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
  -- Transfer via `padicIntEquiv : R ≃+* ℤ_[p']` and `ZMod.ringEquivCongr`
  let p' : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact (p' : ℕ).Prime := ⟨p'.2⟩
  have hp'_eq : (p' : ℕ) = (p : ℕ) :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
  let eR : R ≃+* ℤ_[p'] := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let eRes : IsLocalRing.ResidueField R ≃+* ZMod (p : ℕ) :=
    ((IsLocalRing.ResidueField.mapEquiv eR).trans (PadicInt.residueField (p := p'))).trans
      (ZMod.ringEquivCongr hp'_eq)
  -- Helper: the composite `ℤ → R → ResidueField R ≃+* ZMod p` is `Int.castRingHom (ZMod p)`
  have hcomp_int (z : ℤ) : eRes (IsLocalRing.residue R (algebraMap ℤ R z)) = (z : ZMod (p : ℕ)) := by
    have h : eRes.toRingHom.comp ((IsLocalRing.residue R).comp (algebraMap ℤ R)) =
        Int.castRingHom (ZMod (p : ℕ)) := Subsingleton.elim _ _
    change (eRes.toRingHom.comp ((IsLocalRing.residue R).comp (algebraMap ℤ R))) z = _
    rw [h]; rfl
  -- An integer `z` not divisible by `p` is a unit in `R`, hence has DVR valuation `1` in `K`
  have hunit_R (z : ℤ) (hz : ¬ ((p : ℕ) : ℤ) ∣ z) : IsUnit (algebraMap ℤ R z) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    apply hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hcomp_int z]
    have hr0 : IsLocalRing.residue R (algebraMap ℤ R z) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    rw [hr0, _root_.map_zero]
  set val := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hval_unit (r : R) (hr : IsUnit r) : val (algebraMap R K r) = 1 := by
    obtain ⟨u, rfl⟩ := hr
    have h2 : val (algebraMap R K (u.val : R)) * val (algebraMap R K (u.inv : R)) = 1 := by
      rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
    have hle1 : val (algebraMap R K (u.val : R)) ≤ 1 :=
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) u.val
    have hle2 : val (algebraMap R K (u.inv : R)) ≤ 1 :=
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) u.inv
    by_contra hne
    have hlt : val (algebraMap R K (u.val : R)) < 1 := lt_of_le_of_ne hle1 hne
    have hprod_lt : val (algebraMap R K (u.val : R)) * val (algebraMap R K (u.inv : R)) < 1 :=
      calc val (algebraMap R K (u.val : R)) * val (algebraMap R K (u.inv : R))
          ≤ val (algebraMap R K (u.val : R)) * 1 := mul_le_mul_of_nonneg_left hle2 zero_le
        _ = val (algebraMap R K (u.val : R)) := mul_one _
        _ < 1 := hlt
    exact ne_of_lt hprod_lt h2
  have hval_int_le (z : ℤ) : val (z : K) ≤ 1 := by
    have : (z : K) = algebraMap R K (algebraMap ℤ R z) := by simp
    rw [this]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hval_int_eq_one (z : ℤ) (hz : ¬ ((p : ℕ) : ℤ) ∣ z) : val (z : K) = 1 := by
    have : (z : K) = algebraMap R K (algebraMap ℤ R z) := by simp
    rw [this]
    exact hval_unit _ (hunit_R z hz)
  -- `W_K = W.baseChange K` is integral over `R` with `val(W_K.Δ) = 1`
  let W_K : WeierstrassCurve K := W.map (Int.castRingHom K)
  let E_K : WeierstrassCurve K := E.baseChange K
  have hdK : (d : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    exact Nat.cast_ne_zero.mpr hd.ne'
  let C_K : VariableChange K :=
    ⟨Units.mk0 ((d : K)⁻¹) (inv_ne_zero hdK), 0, 0, 0⟩
  have hW_eq : W_K = C_K • E_K := by
    have h := congrArg (WeierstrassCurve.map · (algebraMap ℚ K)) hmap
    rw [WeierstrassCurve.map_map] at h
    have hring : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      Subsingleton.elim _ _
    rw [hring] at h
    change W.map (Int.castRingHom K) = C_K • E_K
    rw [h, ← WeierstrassCurve.map_variableChange]
    congr 1
    ext <;> simp [C_K]
  have hW_int : WeierstrassCurve.IsIntegral R W_K := by
    refine ⟨⟨W.map (Int.castRingHom R), ?_⟩⟩
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    have hr : (algebraMap R K).comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim _ _
    rw [hr]
  have hW_Δ : val W_K.Δ = 1 := by
    rw [WeierstrassCurve.map_Δ]
    exact hval_int_eq_one W.Δ hpΔ
  -- Now compare `W' := E_K.minimal R` with `W_K`: `W' = V • W_K`
  set W' := E_K.minimal R
  have : WeierstrassCurve.IsMinimal R W' := inferInstance
  have hW'_int : WeierstrassCurve.IsIntegral R W' := inferInstance
  let C0 : VariableChange K := (E_K.exists_isMinimal R).choose
  let V : VariableChange K := C0 * C_K⁻¹
  have hW'_eq : W' = V • W_K := by
    rw [hW_eq, ← mul_smul]
    change C0 • E_K = (C0 * C_K⁻¹ * C_K) • E_K
    rw [mul_assoc, inv_mul_cancel, mul_one]
  -- Since `W'` is minimal and `W_K = V⁻¹ • W'` is integral with `val(W_K.Δ) = 1`, we get `val(W'.Δ) = 1`
  have hW'_Δ_le : val W'.Δ ≤ 1 := by
    obtain ⟨r, hr⟩ := WeierstrassCurve.Δ_integral_of_isIntegral R W'
    rw [← hr]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hW'_Δ_ge : 1 ≤ val W'.Δ := by
    have hmax := WeierstrassCurve.IsMinimal.val_Δ_maximal (R := R) (W := W')
    have hVinv : WeierstrassCurve.IsIntegral R (V⁻¹ • W') := by
      rwa [hW'_eq, inv_smul_smul]
    have hle : WeierstrassCurve.valuation_Δ_aux R (V⁻¹ • W') ≤
        WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • W') := by
      rcases le_total (WeierstrassCurve.valuation_Δ_aux R (V⁻¹ • W'))
          (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • W')) with h1 | h2
      · exact h1
      · exact hmax.2 hVinv h2
    have hle' := Subtype.coe_le_coe.mpr hle
    rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hle'
    have h1 : (V⁻¹ • W').Δ = W_K.Δ := by rw [hW'_eq, inv_smul_smul]
    rw [h1, hW_Δ] at hle'
    exact hle'
  have hW'_Δ : val W'.Δ = 1 := le_antisymm hW'_Δ_le hW'_Δ_ge
  have hgood : WeierstrassCurve.HasGoodReduction R W' :=
    { toIsMinimal := inferInstance, goodReduction := hW'_Δ }
  -- Deduce `val(V.u) = 1`, and since `p ≠ 2, 3`, `val(V.s) ≤ 1`, `val(V.r) ≤ 1`, `val(V.t) ≤ 1`!
  have hVu : val (V.u : K) = 1 := by
    have hΔ : val W'.Δ = val (((V.u⁻¹ : Kˣ) : K) ^ 12) * val W_K.Δ := by
      rw [hW'_eq, variableChange_Δ, map_mul]
    rw [hW'_Δ, hW_Δ, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hΔ
    have := congrArg (fun x => x * val (V.u : K) ^ 12) hΔ
    simp at this
    exact this
  have hval2 : val (2 : K) = 1 := hval_int_eq_one 2 (by
    intro hdiv
    have h2 : (p : ℕ) ∣ 2 := Int.ofNat_dvd.mp hdiv
    exact hp2 ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp h2))
  have hval3 : val (3 : K) = 1 := hval_int_eq_one 3 (by
    intro hdiv
    have h3 : (p : ℕ) ∣ 3 := Int.ofNat_dvd.mp hdiv
    exact hp3 ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_three).mp h3))
  have hW'_a1 : val W'.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hW'_a2 : val W'.a₂ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₂_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hW'_a3 : val W'.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hVs : val V.s ≤ 1 := by
    have h1 : W'.a₁ = (V.u : K)⁻¹ * (W_K.a₁ + 2 * V.s) := by
      rw [hW'_eq, variableChange_a₁, Units.val_inv_eq_inv_val]
    have h2s : 2 * V.s = (V.u : K) * W'.a₁ - W_K.a₁ := by
      have hu : (V.u : K) ≠ 0 := V.u.ne_zero
      have h1' := congrArg (fun x => (V.u : K) * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul] at h1'
      linear_combination h1'.symm
    have hv : val (2 * V.s) ≤ 1 := by
      rw [h2s]
      refine (val.map_sub _ _).trans (max_le ?_ (hval_int_le W.a₁))
      rw [map_mul, hVu, one_mul]
      exact hW'_a1
    rw [map_mul, hval2, one_mul] at hv
    exact hv
  have hVr : val V.r ≤ 1 := by
    have h2 : W'.a₂ = (V.u : K)⁻¹ ^ 2 * (W_K.a₂ - V.s * W_K.a₁ + 3 * V.r - V.s ^ 2) := by
      rw [hW'_eq, variableChange_a₂, Units.val_inv_eq_inv_val]
    have h3r : 3 * V.r = (V.u : K) ^ 2 * W'.a₂ - W_K.a₂ + V.s * W_K.a₁ + V.s ^ 2 := by
      have hu : (V.u : K) ≠ 0 := V.u.ne_zero
      have h2' := congrArg (fun x => (V.u : K) ^ 2 * x) h2
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul] at h2'
      linear_combination h2'.symm
    have hv : val (3 * V.r) ≤ 1 := by
      rw [h3r]
      refine (val.map_add _ _).trans (max_le ?_ (by rw [map_pow]; exact pow_le_one₀ zero_le hVs))
      refine (val.map_add _ _).trans (max_le ?_ (by rw [map_mul]; exact mul_le_one' hVs (hval_int_le W.a₁)))
      refine (val.map_sub _ _).trans (max_le ?_ (hval_int_le W.a₂))
      rw [map_mul, map_pow, hVu, one_pow, one_mul]
      exact hW'_a2
    rw [map_mul, hval3, one_mul] at hv
    exact hv
  have hVt : val V.t ≤ 1 := by
    have h3 : W'.a₃ = (V.u : K)⁻¹ ^ 3 * (W_K.a₃ + V.r * W_K.a₁ + 2 * V.t) := by
      rw [hW'_eq, variableChange_a₃, Units.val_inv_eq_inv_val]
    have h2t : 2 * V.t = (V.u : K) ^ 3 * W'.a₃ - W_K.a₃ - V.r * W_K.a₁ := by
      have hu : (V.u : K) ≠ 0 := V.u.ne_zero
      have h3' := congrArg (fun x => (V.u : K) ^ 3 * x) h3
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul] at h3'
      linear_combination h3'.symm
    have hv : val (2 * V.t) ≤ 1 := by
      rw [h2t]
      refine (val.map_sub _ _).trans (max_le ?_ (by rw [map_mul]; exact mul_le_one' hVr (hval_int_le W.a₁)))
      refine (val.map_sub _ _).trans (max_le ?_ (hval_int_le W.a₃))
      rw [map_mul, map_pow, hVu, one_pow, one_mul]
      exact hW'_a3
    rw [map_mul, hval2, one_mul] at hv
    exact hv
  -- Lift `V` to a `VariableChange R` and map to `VariableChange (ZMod p)`
  have hmemR (x : K) (hx : val x ≤ 1) : ∃ y : R, algebraMap R K y = x := by
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun w => ?_
    have hw : w = IsDiscreteValuationRing.maximalIdeal R := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal w.isMaximal
    rw [hw]
    exact hx
  obtain ⟨uR, huR⟩ := hmemR (V.u : K) hVu.le
  obtain ⟨uinvR, huinvR⟩ := hmemR ((V.u⁻¹ : Kˣ) : K) (by rw [Units.val_inv_eq_inv_val, map_inv₀, hVu, inv_one])
  obtain ⟨rR, hrR⟩ := hmemR V.r hVr
  obtain ⟨sR, hsR⟩ := hmemR V.s hVs
  obtain ⟨tR, htR⟩ := hmemR V.t hVt
  let uUnit : Rˣ :=
    { val := uR
      inv := uinvR
      val_inv := IsFractionRing.injective R K (by rw [map_mul, map_one, huR, huinvR, Units.mul_inv])
      inv_val := IsFractionRing.injective R K (by rw [map_mul, map_one, huinvR, huR, Units.inv_mul]) }
  let VR : VariableChange R := ⟨uUnit, rR, sR, tR⟩
  have hVR_eq : WeierstrassCurve.integralModel R W' = VR • (W.map (Int.castRingHom R)) := by
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hmap_eq : (WeierstrassCurve.integralModel R W').baseChange K =
        (VR • (W.map (Int.castRingHom R))).map (algebraMap R K) := by
      rw [WeierstrassCurve.baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange,
        WeierstrassCurve.map_map]
      have hr : (algebraMap R K).comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim _ _
      rw [hr]
      have hVmap : VR.map (algebraMap R K) = V := by
        ext <;> simp [VR, uUnit, huR, hrR, hsR, htR]
      rw [hVmap]
      exact hW'_eq
    apply WeierstrassCurve.ext
    · exact hinj (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁] using congrArg WeierstrassCurve.a₁ hmap_eq)
    · exact hinj (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂] using congrArg WeierstrassCurve.a₂ hmap_eq)
    · exact hinj (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃] using congrArg WeierstrassCurve.a₃ hmap_eq)
    · exact hinj (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄] using congrArg WeierstrassCurve.a₄ hmap_eq)
    · exact hinj (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆] using congrArg WeierstrassCurve.a₆ hmap_eq)
  -- Reduce to `ZMod p` via `eRes ∘ residue R`
  have hred_eq : (W'.reduction R).map eRes.toRingHom =
      (VR.map (eRes.toRingHom.comp (IsLocalRing.residue R))) • (W.map (Int.castRingHom (ZMod (p : ℕ)))) := by
    unfold WeierstrassCurve.reduction
    rw [hVR_eq, WeierstrassCurve.map_map, ← WeierstrassCurve.map_variableChange,
      WeierstrassCurve.map_map]
    have hr : (eRes.toRingHom.comp (IsLocalRing.residue R)).comp (Int.castRingHom R) =
        Int.castRingHom (ZMod (p : ℕ)) := Subsingleton.elim _ _
    rw [hr]
  have : (W.map (Int.castRingHom (ZMod (p : ℕ)))).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero]
    intro h0
    exact hpΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h0)
  have hcard_eq : Nat.card (W'.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point := by
    rw [← card_point_map_ringEquiv (W'.reduction R) eRes, hred_eq, card_point_variableChange]
  have hlp := localPolynomial_of_hasGoodReduction R E_K hgood
  rw [hv_card, hcard_eq] at hlp
  exact hlp

theorem target : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro E _
  obtain ⟨W, d, hd, hΔ, hmap⟩ := exists_integral_model E
  let Q : Nat.Primes → ℂ[X] := fun p =>
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p
    ((E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)).map
      (Int.castRingHom ℂ)
  refine ⟨W, Q, hΔ, ?_, ?_, ?_⟩
  · intro p
    simp only [Q, Polynomial.coeff_map, localPolynomial_coeff_zero, map_one]
  · -- Reindex `E.LFunction` along `primesEquiv : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes`
    classical
    unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    let qH : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
      fun v => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    let fH : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
      fun v => ofPowerSeries (qH v) ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    let fP : Nat.Primes → ArithmeticFunction ℂ :=
      fun p => ofPowerSeries (p : ℕ) (PowerSeries.invOfUnit (Q p : PowerSeries ℂ) 1)
    have hfactor (v : HeightOneSpectrum (𝓞 ℚ)) :
        ((fH v : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) = fP (Rat.HeightOneSpectrum.primesEquiv v) := by
      have hq : qH v = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := residueField_card_eq_prime v
      have hQ : Q (Rat.HeightOneSpectrum.primesEquiv v) =
          ((E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)).map
            (Int.castRingHom ℂ) := by
        dsimp only [Q]
        rw [Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply]
      simp only [fH, fP, hq, hQ, WeierstrassCurve.localPowerSeries]
      exact map_intCast_ofPowerSeries_invOfUnit _ (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt _
        (localPolynomial_coeff_zero _ _)
    have hqH_inj : Function.Injective qH := fun v₁ v₂ h => by
      apply Rat.HeightOneSpectrum.primesEquiv.injective
      apply Subtype.ext
      rw [← residueField_card_eq_prime v₁, ← residueField_card_eq_prime v₂]
      exact h
    have : Northcott qH := ⟨fun B => (Set.finite_le_nat B).preimage hqH_inj.injOn⟩
    have : Northcott (fun p : Nat.Primes => (p : ℕ)) :=
      ⟨fun B => (Set.finite_le_nat B).preimage Subtype.val_injective.injOn⟩
    ext n
    have htH := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qH
      (fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
      (fun v => localPowerSeries_constantCoeff _ _) n
    have htP := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries (fun p : Nat.Primes => (p : ℕ))
      (fun p => PowerSeries.invOfUnit (Q p : PowerSeries ℂ) 1)
      (fun p => by rw [PowerSeries.constantCoeff_invOfUnit]; rfl) n
    obtain ⟨sH, hsH⟩ := Filter.eventually_atTop.mp htH
    obtain ⟨sP, hsP⟩ := Filter.eventually_atTop.mp htP
    let s : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
      sH ∪ sP.image Rat.HeightOneSpectrum.primesEquiv.symm
    have hs1 : (∏ v ∈ s, fH v) n = eulerProduct fH n := hsH s Finset.subset_union_left
    have hs2 : (∏ p ∈ s.image Rat.HeightOneSpectrum.primesEquiv, fP p) n = eulerProduct fP n := by
      apply hsP
      intro p hp
      rw [Finset.mem_image]
      exact ⟨Rat.HeightOneSpectrum.primesEquiv.symm p,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp),
        Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p⟩
    change ((eulerProduct fH n : ℤ) : ℂ) = eulerProduct fP n
    rw [← hs1, ← hs2]
    have hprod_map : (((∏ v ∈ s, fH v) : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
        ∏ v ∈ s, ((fH v : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) := by
      induction s using Finset.induction_on with
      | empty => simp [ArithmeticFunction.intCoe_one]
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat, ArithmeticFunction.intCoe_mul, ih]
    have hcast_eq : (((∏ v ∈ s, fH v) n : ℤ) : ℂ) =
        (∏ v ∈ s, ((fH v : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) n := by
      rw [← hprod_map]; rfl
    rw [hcast_eq]
    congr 1
    rw [Finset.prod_image (fun a _ b _ h => Rat.HeightOneSpectrum.primesEquiv.injective h)]
    exact Finset.prod_congr rfl fun v _ => hfactor v
  · -- Cofinitely many primes avoid `{2, 3}`, `d`, and `W.Δ`
    let bad : Set Nat.Primes :=
      {p | (p : ℕ) = 2 ∨ (p : ℕ) = 3 ∨ (p : ℕ) ∣ d ∨ ((p : ℕ) : ℤ) ∣ W.Δ}
    have hbad_fin : bad.Finite := by
      have h1 : {p : Nat.Primes | (p : ℕ) = 2}.Finite :=
        (Set.finite_singleton 2).preimage Subtype.val_injective.injOn
      have h2 : {p : Nat.Primes | (p : ℕ) = 3}.Finite :=
        (Set.finite_singleton 3).preimage Subtype.val_injective.injOn
      have h3 : {p : Nat.Primes | (p : ℕ) ∣ d}.Finite :=
        ((d.divisors.finite_toSet).preimage Subtype.val_injective.injOn).subset
          fun p hp => Nat.mem_divisors.mpr ⟨hp, hd.ne'⟩
      have h4 : {p : Nat.Primes | ((p : ℕ) : ℤ) ∣ W.Δ}.Finite := by
        have hΔ' : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
        refine ((W.Δ.natAbs.divisors.finite_toSet).preimage Subtype.val_injective.injOn).subset ?_
        intro p hp
        exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hp, hΔ'⟩
      refine (((h1.union h2).union h3).union h4).subset ?_
      intro p hp
      rcases hp with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [Filter.eventually_cofinite]
    refine hbad_fin.subset ?_
    intro p hp
    by_contra hnot
    apply hp
    have hp2 : (p : ℕ) ≠ 2 := fun h => hnot (Or.inl h)
    have hp3 : (p : ℕ) ≠ 3 := fun h => hnot (Or.inr (Or.inl h))
    have hpd : ¬ (p : ℕ) ∣ d := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
    have hpΔ : ¬ ((p : ℕ) : ℤ) ∣ W.Δ := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
    have hloc := localPolynomial_good_prime E W d hd hΔ hmap p hp2 hp3 hpd hpΔ
    dsimp only [Q]
    rw [hloc]
    simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X]

end OMA.LFunctionCompare

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 :=
  OMA.LFunctionCompare.target

