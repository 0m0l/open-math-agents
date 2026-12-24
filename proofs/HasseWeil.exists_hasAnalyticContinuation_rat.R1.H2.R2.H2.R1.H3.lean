import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1
import Mathlib

/-!
# Euler coefficients of semistable rational models

The special-fiber coordinate equivalence and lifting lemmas are adapted from
proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H1.lean, itself
based on proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean.

The unit discriminant or unit c₄ condition bounds the change of scale to the
chosen minimal model. Its translations lift integrally, including at 2 and 3.
This gives the good reduction criterion and point count over the residue field.
The Euler product at p^k then reduces to one inverse polynomial, whose
coefficient identity gives the recurrence.
-/
namespace RationalEuler
open WeierstrassCurve Polynomial

section Points

variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
private lemma nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r)
        (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0
          (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

private lemma point_card_change (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let coord (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
  let e : (F × F) ≃ (F × F) := {
    toFun := coord
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
    right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring }
  apply Nat.card_congr
  exact (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv (nonsingular_coord W C)).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

end Points
section IntegralChange

variable {F : Type*} [Field F]

/-- Subtracting the b₈ transformation from r times the b₆ transformation
gives a monic quartic for r in every characteristic. -/
private lemma r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

/-- A change between integral models whose scale lifts to a unit is integral. -/
private lemma change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h.le
  rw [← ha] at h
  have hau : IsUnit a := notMem_maximalIdeal.mp
    ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp h)
  exact ⟨hau.unit, Units.ext (by simpa using ha)⟩

/-- The special fiber of the chosen minimal model differs from the input
fiber by a change of variables over the residue field. -/
lemma compareModel (B : WeierstrassCurve R) (A : WeierstrassCurve K)
    (hB : B⁄K = A) (hd : A.Δ ≠ 0)
    (hs : residue R B.Δ ≠ 0 ∨ residue R B.c₄ ≠ 0) :
    ∃ C : VariableChange (ResidueField R),
      (A.minimal R).reduction R = C • B.map (residue R) := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let J := (A.exists_isMinimal R).choose
  let M := A.minimal R
  have hj : J • A = M := rfl
  let hA : IsIntegral R A := ⟨⟨B, hB.symm⟩⟩
  have hj' : J⁻¹ • M = A := by rw [← hj, inv_smul_smul]
  let hi : IsIntegral R (J⁻¹ • M) := hj'.symm ▸ hA
  have hle : v A.Δ ≤ v (J • A).Δ := by
    have bound := val_le_minimal R M J⁻¹
    rw [hj'] at bound
    exact bound
  rw [variableChange_Δ, map_mul, map_pow] at hle
  have hu : v ((J.u⁻¹ : Kˣ) : K) ≤ 1 := by
    have unit (x : R) (hx : residue R x ≠ 0) : v (algebraMap R K x) = 1 :=
      (valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mpr
        (mt (residue_eq_zero_iff x).mpr hx)
    rcases hs with h | h
    · have ha : v A.Δ = 1 := by rw [← hB, baseChange, map_Δ]; exact unit _ h
      have hb : v (J • A).Δ ≤ 1 := by
        rw [hj, ← integralModel_Δ_eq R M]
        exact valuation_le_one _ _
      rw [variableChange_Δ, map_mul, map_pow, ha, mul_one] at hb
      exact le_of_not_gt fun ht => (not_lt_of_ge hb) (one_lt_pow₀ ht (by decide))
    · have ha : v A.c₄ = 1 := by rw [← hB, baseChange, map_c₄]; exact unit _ h
      have hb : v (J • A).c₄ ≤ 1 := by
        rw [hj, ← integralModel_c₄_eq R M]
        exact valuation_le_one _ _
      rw [variableChange_c₄, map_mul, map_pow, ha, mul_one] at hb
      exact le_of_not_gt fun ht => (not_lt_of_ge hb) (one_lt_pow₀ ht (by decide))
  have hu' : v ((J.u⁻¹ : Kˣ) : K) = 1 := by
    apply le_antisymm hu
    by_contra! ht
    have pos : 0 < v A.Δ := lt_of_le_of_ne zero_le ((map_ne_zero v).mpr hd).symm
    have hpow : v ((J.u⁻¹ : Kˣ) : K) ^ 12 < 1 := pow_lt_one₀ zero_le ht (by decide)
    exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hpow pos)
  obtain ⟨u, huR⟩ := unit_lifts R J.u (by simpa [v, Units.val_inv_eq_inv_val] using hu')
  obtain ⟨C, hC⟩ := change_lifts B (M.integralModel R) J u (congrArg Units.val huR)
    (by rw [hB, hj, baseChange_integralModel_eq])
  have he : C • B = M.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C • B).map (algebraMap R K) = (M.integralModel R).map (algebraMap R K)
    rw [← map_variableChange, hC]
    change J • B⁄K = (M.integralModel R)⁄K
    rw [hB, hj, baseChange_integralModel_eq]
  exact ⟨C.map (residue R), by rw [map_variableChange, he]; rfl⟩

end Local

lemma card_map {F L : Type} [Field F] [Field L] (e : F ≃+* L) (U : WeierstrassCurve F) :
    Nat.card U.toAffine.Point = Nat.card (U.map e.toRingHom).toAffine.Point := by
  apply Nat.card_congr
  refine U.toAffine.nonsingularPointEquiv.trans (Equiv.trans
    (Equiv.optionCongr (Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv e.toEquiv) ?_))
    (U.map e.toRingHom).toAffine.nonsingularPointEquiv.symm)
  intro x
  exact (WeierstrassCurve.Affine.map_nonsingular U.toAffine
    (f := e.toRingHom) e.injective x.1 x.2).symm

open IsDedekindDomain NumberField Rat.HeightOneSpectrum IsLocalRing

lemma modelFacts (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : ℕ) [hp : Fact p.Prime] (hs : ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (primesEquiv v).val = p) :
    let R := v.adicCompletionIntegers ℚ
    let M := ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal R
    (M.HasGoodReduction R ↔ ¬ (p : ℤ) ∣ W.Δ) ∧
    Nat.card (M.reduction R).toAffine.Point = Nat.card (W.baseChange (ZMod p)).toAffine.Point := by
  subst p
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let B := W.baseChange R
  let A := (W.baseChange ℚ).baseChange K
  let e : ResidueField R ≃+* ZMod (primesEquiv v).val :=
    (IsLocalRing.ResidueField.mapAlgEquiv
      (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv).toRingEquiv.trans PadicInt.residueField
  have hB : B⁄K = A := by
    simp only [B, A, baseChange, WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hd : A.Δ ≠ 0 := by
    simp only [A, baseChange, map_Δ]
    exact (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr (by simpa using hΔ)
  have hcast (a : ℤ) : residue R (algebraMap ℤ R a) = 0 ↔ ((primesEquiv v).val : ℤ) ∣ a := by
    rw [← e.injective.eq_iff, map_zero]
    simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hs' : residue R B.Δ ≠ 0 ∨ residue R B.c₄ ≠ 0 := by
    simp only [B, baseChange, map_Δ, map_c₄, ne_eq, hcast]
    tauto
  obtain ⟨C, hC⟩ := compareModel R B A hB hd hs'
  change ((A.minimal R).HasGoodReduction R ↔ _) ∧
    Nat.card ((A.minimal R).reduction R).toAffine.Point = _
  constructor
  · rw [hasGoodReduction_iff_isElliptic_reduction, isElliptic_iff, hC, variableChange_Δ,
      isUnit_iff_ne_zero, map_Δ]
    simp only [B, baseChange, map_Δ, mul_ne_zero_iff, pow_ne_zero _ (Units.ne_zero _),
      ne_eq, hcast, not_false_eq_true, true_and]
  · rw [hC, point_card_change, card_map e]
    have he : (B.map (residue R)).map e.toRingHom =
        W.baseChange (ZMod (primesEquiv v).val) := by
      simp only [B, baseChange, WeierstrassCurve.map_map]
      congr 1
      exact Subsingleton.elim _ _
    rw [he]

end RationalEuler

namespace RationalFactors

open IsDedekindDomain NumberField ArithmeticFunction Filter
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

/-- Away from p a local factor acts as the identity at p^k. -/
lemma away {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (F : PowerSeries ℤ) (hF : F.constantCoeff = 1) (g : ArithmeticFunction ℤ) (k : ℕ) :
    (ofPowerSeries q F * g) (p ^ k) = g (p ^ k) := by
  rw [mul_apply, Finset.sum_eq_single (1, p ^ k)]
  · simp [ofPowerSeries_apply_one, hF]
  · rintro ⟨a,b⟩ hab hne'
    have he : a * b = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have ha : a ≠ 1 := by
      rintro rfl
      simp at he
      exact hne' (by simp [he])
    change ofPowerSeries q F a * g b = 0
    rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply', Pi.zero_apply, zero_mul]
    rintro ⟨j, rfl⟩
    have hj : j ≠ 0 := by rintro rfl; simp at ha
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (show q ∣ p ^ k by rw [← he]; exact dvd_mul_of_dvd_left (dvd_pow_self q hj) b)))
  · simp [Nat.mem_divisorsAntidiagonal, hp.ne_zero]

/-- Only one factor of the Euler product contributes at powers of its prime. -/
lemma extractFactor {ι : Type} (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (hi : Function.Injective q) (F : ι → PowerSeries ℤ) (hF : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) :
    eulerProduct (fun j => ofPowerSeries (q j) (F j)) (q i ^ k) =
      PowerSeries.coeff k (F i) := by
  classical
  let hNorth : Northcott q := ⟨fun b => (Set.finite_Iic b).preimage hi.injOn⟩
  obtain ⟨s, hs, his⟩ := ((tendsTo_eulerProduct_ofPowerSeries q F hF (q i ^ k)).and
    (eventually_ge_atTop ({i} : Finset ι))).exists
  have hm : i ∈ s := his (Finset.mem_singleton_self i)
  rw [← hs, ← Finset.prod_erase_mul _ _ hm]
  generalize ht : s.erase i = t
  have hn : i ∉ t := by simp [← ht]
  clear ht
  induction t using Finset.induction_on with
  | empty => simp [ofPowerSeries_apply_pow (hq i).one_lt]
  | @insert j t hj ih =>
    simp only [Finset.mem_insert, not_or] at hn
    rw [Finset.prod_insert hj, mul_assoc, away (hq i) (hq j) (fun h => hn.1 (hi h).symm)
      _ (hF j), ih hn.2]

open PowerSeries in
/-- Extract the first coefficient and the order-two recurrence at once. -/
lemma inverseRec (a d : ℤ) (F : PowerSeries ℤ)
    (h : F * (1 - C a * X + C d * X ^ 2) = 1) (h0 : F.constantCoeff = 1) :
    coeff 1 F = a ∧ ∀ k : ℕ, coeff (k + 2) F =
      a * coeff (k + 1) F - d * coeff k F := by
  rw [mul_add, mul_sub, mul_one, ← mul_assoc F (C a), pow_two, ← mul_assoc F (C d),
    ← mul_assoc (F * C d)] at h
  constructor
  · have h1 := congrArg (coeff (0 + 1)) h
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_zero_mul_X,
      coeff_zero_eq_constantCoeff, h0, one_mul, add_zero, coeff_one, if_neg (by decide : 0+1 ≠ (0:ℕ))] at h1
    exact sub_eq_zero.mp h1
  · intro k
    have h2 := congrArg (coeff (k + 1 + 1)) h
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_one,
      if_neg (Nat.succ_ne_zero _)] at h2
    linear_combination h2

open Rat.HeightOneSpectrum
lemma residueSize (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v).val := by
  let p := primesEquiv v
  let hp : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  rw [Nat.card_congr e'.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

lemma localCoeff (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    W.LFunction ((primesEquiv v).val ^ k) =
      PowerSeries.coeff k ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp_rw [residueSize]
  exact extractFactor (fun w : HeightOneSpectrum (𝓞 ℚ) => (primesEquiv w).val)
    (fun w => (primesEquiv w).property) (fun _ _ h => primesEquiv.injective (Subtype.ext h))
    (fun w => (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun _ => localPowerSeries_constantCoeff _) v k

open Polynomial in
lemma localShape {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (d : ℤ) (hd : ((W.minimal R).HasGoodReduction R →
      d = Nat.card (IsLocalRing.ResidueField R)) ∧
      (¬ (W.minimal R).HasGoodReduction R → d = 0)) :
    let F := W.localPowerSeries R
    ((W.minimal R).HasGoodReduction R → PowerSeries.coeff 1 F =
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      Nat.card ((W.minimal R).reduction R).toAffine.Point) ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) F =
      PowerSeries.coeff 1 F * PowerSeries.coeff (k + 1) F - d * PowerSeries.coeff k F := by
  classical
  let t := (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
    Nat.card ((W.minimal R).reduction R).toAffine.Point
  have hs : ∃ a : ℤ, W.localPolynomial R = 1 - C a * X + C d * X ^ 2 ∧
      ((W.minimal R).HasGoodReduction R → a = t) := by
    by_cases h : (W.minimal R).HasGoodReduction R
    · exact ⟨t, by simp [WeierstrassCurve.localPolynomial, h, hd.1 h, t], fun _ => rfl⟩
    · rw [hd.2 h]
      unfold WeierstrassCurve.localPolynomial
      simp only [if_neg h]
      split_ifs
      · exact ⟨1, by simp, fun h' => (h h').elim⟩
      · exact ⟨-1, by simp, fun h' => (h h').elim⟩
      · exact ⟨0, by simp, fun h' => (h h').elim⟩
  obtain ⟨a, ha, ht⟩ := hs
  have hc : (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hi : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hc
  rw [ha] at hi
  obtain ⟨h1, hr⟩ := inverseRec a d (W.localPowerSeries R)
    (by simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hi)
    (localPowerSeries_constantCoeff W)
  exact ⟨fun hg => h1.trans (ht hg), fun k => by rw [h1]; exact hr k⟩

end RationalFactors

open RationalFactors Rat.HeightOneSpectrum IsDedekindDomain NumberField
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1.H3 := by
  intro W hΔ hs
  let E := W.baseChange ℚ
  have atPrime (p : ℕ) [hp : Fact p.Prime] :
      (¬ (p : ℤ) ∣ W.Δ → E.LFunction p =
        (p : ℤ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) -
          (if (p : ℤ) ∣ W.Δ then 0 else (p : ℤ)) * E.LFunction (p ^ k) := by
    let v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp.out⟩
    have hv : (primesEquiv v).val = p :=
      congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.out⟩)
    let R := v.adicCompletionIntegers ℚ
    let A := E.baseChange (v.adicCompletion ℚ)
    obtain ⟨hg, hcard⟩ := RationalEuler.modelFacts W hΔ p (hs p hp.out) v hv
    have hq : Nat.card (IsLocalRing.ResidueField R) = p := (residueSize v).trans hv
    obtain ⟨ha, hr⟩ := localShape (R := R) A (if (p : ℤ) ∣ W.Δ then 0 else (p : ℤ))
      ⟨fun h => by rw [if_neg (hg.mp h), hq],
       fun h => if_pos (not_not.mp (mt hg.mpr h))⟩
    have hc (k : ℕ) : E.LFunction (p ^ k) =
        PowerSeries.coeff k (A.localPowerSeries R) := by
      rw [← hv]
      exact localCoeff E v k
    have h1 := hc 1
    rw [pow_one] at h1
    constructor
    · intro h
      have he := ha (hg.mpr h)
      rw [h1, he, hq, hcard]
    · intro k
      rw [hc, h1, hc, hc]
      exact hr k
  refine ⟨?_, ?_, ?_⟩
  · simp [(isMultiplicative_LFunction (W.baseChange ℚ)).map_one]
  · intro p hp h
    dsimp only
    exact_mod_cast (atPrime p).1 h
  · intro p hp k
    let hfact : Fact p.Prime := ⟨hp⟩
    have hr := (atPrime p).2 k
    dsimp only
    split_ifs at hr ⊢ <;> exact_mod_cast hr
