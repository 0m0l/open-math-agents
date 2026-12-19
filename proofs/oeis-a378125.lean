import OMAStatements.S_oeis_a378125
import Mathlib

namespace OMA.W3043

open WeierstrassCurve

section Points
variable {k : Type*} [Field k]

lemma or_aux {P Q Y1 Y2 P' Q' Y1' Y2' s v w : k} (hv : v ≠ 0) (hw : w ≠ 0)
    (h1 : Y1 - Y2 = v * (Y1' - Y2')) (h2 : (P - Q) + s * (Y1 - Y2) = w * (P' - Q')) :
    (P' ≠ Q' ∨ Y1' ≠ Y2') ↔ (P ≠ Q ∨ Y1 ≠ Y2) := by
  rw [← sub_ne_zero, ← sub_ne_zero (a := Y1'), ← sub_ne_zero (a := P), ← sub_ne_zero (a := Y1)]
  constructor
  · rintro (h | h)
    · by_cases hy : Y1 - Y2 = 0
      · left; rw [hy, mul_zero, add_zero] at h2; rw [h2]; exact mul_ne_zero hw h
      · right; exact hy
    · right; rw [h1]; exact mul_ne_zero hv h
  · rintro (h | h)
    · by_cases hy : Y1' - Y2' = 0
      · left; rw [hy, mul_zero] at h1; rw [h1, mul_zero, add_zero] at h2; intro h'
        rw [h', mul_zero] at h2; exact h h2
      · right; exact hy
    · right; intro h'; rw [h', mul_zero] at h1; exact h h1

lemma nonsingular_vc (E : WeierstrassCurve k) (C : VariableChange k) (x y : k) :
    (C • E).toAffine.Nonsingular x y ↔
      E.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : k) ≠ 0 := C.u.ne_zero
  rw [Affine.nonsingular_iff, Affine.nonsingular_iff, Affine.equation_iff, Affine.equation_iff]
  have e1 : (C • E).a₁ = (C.u : k)⁻¹ * (E.a₁ + 2 * C.s) := by
    rw [variableChange_a₁, Units.val_inv_eq_inv_val]
  have e2 : (C • E).a₂ = (C.u : k)⁻¹ ^ 2 * (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2) := by
    rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  have e3 : (C • E).a₃ = (C.u : k)⁻¹ ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t) := by
    rw [variableChange_a₃, Units.val_inv_eq_inv_val]
  have e4 : (C • E).a₄ = (C.u : k)⁻¹ ^ 4 * (E.a₄ - C.s * E.a₃ + 2 * C.r * E.a₂
      - (C.t + C.r * C.s) * E.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) := by
    rw [variableChange_a₄, Units.val_inv_eq_inv_val]
  have e6 : (C • E).a₆ = (C.u : k)⁻¹ ^ 6 * (E.a₆ + C.r * E.a₄ + C.r ^ 2 * E.a₂ + C.r ^ 3
      - C.t * E.a₃ - C.t ^ 2 - C.r * C.t * E.a₁) := by
    rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  rw [e1, e2, e3, e4, e6]
  set u : k := (C.u : k)
  set X := u ^ 2 * x + C.r
  set Y := u ^ 3 * y + u ^ 2 * C.s * x + C.t
  have hEq : (Y ^ 2 + E.a₁ * X * Y + E.a₃ * Y - (X ^ 3 + E.a₂ * X ^ 2 + E.a₄ * X + E.a₆)) =
      u ^ 6 * (y ^ 2 + u⁻¹ * (E.a₁ + 2 * C.s) * x * y + u⁻¹ ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t) * y
        - (x ^ 3 + u⁻¹ ^ 2 * (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2
          + u⁻¹ ^ 4 * (E.a₄ - C.s * E.a₃ + 2 * C.r * E.a₂ - (C.t + C.r * C.s) * E.a₁
            + 3 * C.r ^ 2 - 2 * C.s * C.t) * x
          + u⁻¹ ^ 6 * (E.a₆ + C.r * E.a₄ + C.r ^ 2 * E.a₂ + C.r ^ 3 - C.t * E.a₃ - C.t ^ 2
            - C.r * C.t * E.a₁))) := by
    simp only [X, Y]; field_simp; ring
  have hFy : (Y - (-Y - E.a₁ * X - E.a₃)) =
      u ^ 3 * (y - (-y - u⁻¹ * (E.a₁ + 2 * C.s) * x - u⁻¹ ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t))) := by
    simp only [X, Y]; field_simp; ring
  have hFx : (E.a₁ * Y - (3 * X ^ 2 + 2 * E.a₂ * X + E.a₄)) + C.s * (Y - (-Y - E.a₁ * X - E.a₃)) =
      u ^ 4 * (u⁻¹ * (E.a₁ + 2 * C.s) * y - (3 * x ^ 2 + 2 * (u⁻¹ ^ 2 *
        (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2)) * x + u⁻¹ ^ 4 * (E.a₄ - C.s * E.a₃
          + 2 * C.r * E.a₂ - (C.t + C.r * C.s) * E.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t))) := by
    simp only [X, Y]; field_simp; ring
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero _ hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero _ hu
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination hEq + u ^ 6 * h1, (or_aux hu3 hu4 hFy hFx).mp h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (or_aux hu3 hu4 hFy hFx).mpr h2⟩
    have h3 : u ^ 6 * ((y ^ 2 + u⁻¹ * (E.a₁ + 2 * C.s) * x * y + u⁻¹ ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t) * y) -
        (x ^ 3 + u⁻¹ ^ 2 * (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2
          + u⁻¹ ^ 4 * (E.a₄ - C.s * E.a₃ + 2 * C.r * E.a₂ - (C.t + C.r * C.s) * E.a₁
            + 3 * C.r ^ 2 - 2 * C.s * C.t) * x
          + u⁻¹ ^ 6 * (E.a₆ + C.r * E.a₄ + C.r ^ 2 * E.a₂ + C.r ^ 3 - C.t * E.a₃ - C.t ^ 2
            - C.r * C.t * E.a₁))) = 0 := by linear_combination h1 - hEq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hu6)

lemma card_points_vc (E : WeierstrassCurve k) (C : VariableChange k) :
    Nat.card (C • E).toAffine.Point = Nat.card E.toAffine.Point := by
  have hu : (C.u : k) ≠ 0 := C.u.ne_zero
  let e : k × k ≃ k × k := {
    toFun := fun p => ((C.u : k) ^ 2 * p.1 + C.r, (C.u : k) ^ 3 * p.2 + (C.u : k) ^ 2 * C.s * p.1 + C.t)
    invFun := fun q => ((q.1 - C.r) / (C.u : k) ^ 2,
      (q.2 - C.s * (q.1 - C.r) - C.t) / (C.u : k) ^ 3)
    left_inv := by
      rintro ⟨a, b⟩
      simp only [Prod.mk.injEq]
      constructor <;> field_simp <;> ring
    right_inv := by
      rintro ⟨a, b⟩
      simp only [Prod.mk.injEq]
      constructor <;> field_simp <;> ring }
  have e2 : {xy : k × k // (C • E).toAffine.Nonsingular xy.1 xy.2} ≃
      {xy : k × k // E.toAffine.Nonsingular xy.1 xy.2} :=
    e.subtypeEquiv (fun p => nonsingular_vc E C p.1 p.2)
  exact Nat.card_congr (((Affine.nonsingularPointEquiv _).trans
    (Equiv.optionCongr e2)).trans (Affine.nonsingularPointEquiv _).symm)

end Points

end OMA.W3043
namespace OMA.W3043

open WeierstrassCurve

section Red
variable {k : Type*} [Field k]

open Polynomial in
/-- the polynomial in the split multiplicative reduction criterion -/
noncomputable def nodePoly (E : WeierstrassCurve k) : k[X] :=
  C E.c₄ * X ^ 2 + C (E.a₁ * E.c₄) * X - C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)

open Polynomial in
lemma nodePoly_vc (E : WeierstrassCurve k) (V : VariableChange k) :
    C ((V.u : k) ^ 6) * nodePoly (V • E) = (nodePoly E).comp (C (V.u : k) * X + C V.s) := by
  have hu : (V.u : k) ≠ 0 := V.u.ne_zero
  have q2 : ∀ a b c : k, C a * X ^ 2 + C b * X - C c = (C a * X ^ 2 + C b * X + C (-c) : k[X]) := by
    intro a b c; rw [C_neg]; ring
  simp only [nodePoly, sub_comp, add_comp, mul_comp, C_comp, X_comp, pow_comp]
  rw [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂, variableChange_b₄,
    variableChange_b₆, Units.val_inv_eq_inv_val]
  have hr : ∀ a b c : k, C a * (C (V.u : k) * X + C V.s) ^ 2 + C b * (C (V.u : k) * X + C V.s)
      - C c = C (a * (V.u : k) ^ 2) * X ^ 2 + C (2 * a * V.u * V.s + b * V.u) * X
        + C (a * V.s ^ 2 + b * V.s - c) := by
    intro a b c; simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]; ring
  rw [hr, q2]
  simp only [mul_add, mul_sub, ← C_mul, ← mul_assoc]
  have e : ∀ a b c a' b' c' : k, a = a' → b = b' → c = c' →
      (C a * X ^ 2 + C b * X + C c : k[X]) = C a' * X ^ 2 + C b' * X + C c' := by
    intros; subst_vars; rfl
  apply e
  · field_simp
  · field_simp; ring
  · rw [show E.c₄ = E.b₂ ^ 2 - 24 * E.b₄ from rfl]; field_simp; ring

open Polynomial in
lemma splits_nodePoly_vc (E : WeierstrassCurve k) (V : VariableChange k) :
    (nodePoly (V • E)).Splits ↔ (nodePoly E).Splits := by
  have hu : (V.u : k) ≠ 0 := V.u.ne_zero
  have h1 : (nodePoly (V • E)).Splits ↔ (C ((V.u : k) ^ 6) * nodePoly (V • E)).Splits := by
    constructor
    · intro h; exact h.C_mul _
    · intro h; have := h.C_mul ((V.u : k) ^ 6)⁻¹
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hu), C_1, one_mul] at this
  rw [h1, nodePoly_vc]
  exact (splits_iff_comp_splits_of_natDegree_eq_one (natDegree_linear hu)).symm

open Classical Polynomial in
/-- the local polynomial read off from a reduced curve -/
noncomputable def localPolyRed (q : ℤ) (E : WeierstrassCurve k) : ℤ[X] :=
  if E.Δ ≠ 0 then 1 - C (q + 1 - (Nat.card E.toAffine.Point : ℤ)) * X + C q * X ^ 2
  else if E.c₄ ≠ 0 ∧ (nodePoly E).Splits then 1 - X
  else if E.c₄ ≠ 0 then 1 + X else 1

lemma localPolyRed_vc (q : ℤ) (E : WeierstrassCurve k) (V : VariableChange k) :
    localPolyRed q (V • E) = localPolyRed q E := by
  have hu : (V.u : k) ≠ 0 := V.u.ne_zero
  have hΔ : (V • E).Δ = 0 ↔ E.Δ = 0 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val]; simp [hu]
  have hc : (V • E).c₄ = 0 ↔ E.c₄ = 0 := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val]; simp [hu]
  have hs := splits_nodePoly_vc E V
  unfold localPolyRed
  rw [card_points_vc]
  split_ifs <;> simp_all

end Red

end OMA.W3043
namespace OMA.W3043

open WeierstrassCurve

section DVR
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing

lemma val_le_one_iff (x : K) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1 ↔ ∃ a : R, algebraMap R K a = x := by
  constructor
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
  · rintro ⟨a, rfl⟩; exact valuation_le_one _ a

lemma val_eq_one_iff (a : R) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K a) = 1 ↔
      a ∉ maximalIdeal R :=
  valuation_eq_one_iff_notMem _

lemma val_lt_one_iff (a : R) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K a) < 1 ↔
      a ∈ maximalIdeal R :=
  valuation_lt_one_iff_mem _ a

variable {R} in
lemma integral_of_monic {x : K} (p : Polynomial R) (hp : p.Monic)
    (hx : Polynomial.aeval x p = 0) : ∃ a : R, algebraMap R K a = x :=
  IsIntegrallyClosed.isIntegral_iff.mp ⟨p, hp, hx⟩

open Polynomial in
lemma integral_vc {W0 W1 : WeierstrassCurve R} (V : VariableChange K)
    (hV : V • W0.baseChange K = W1.baseChange K)
    (hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (V.u : K) = 1) :
    ∃ V0 : VariableChange R, V0.map (algebraMap R K) = V := by
  have hu0 : (V.u : K) ≠ 0 := V.u.ne_zero
  obtain ⟨a, ha⟩ := (val_le_one_iff R (V.u : K)).mp hu.le
  have hu' : (IsDiscreteValuationRing.maximalIdeal R).valuation K ((V.u : K)⁻¹) ≤ 1 := by
    rw [map_inv₀, hu, inv_one]
  obtain ⟨b, hb⟩ := (val_le_one_iff R _).mp hu'
  have hab : a * b = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hu0]
  have e : ∀ f : WeierstrassCurve K → K, f (V • W0.baseChange K) = f (W1.baseChange K) :=
    fun f => congrArg f hV
  have h2 := e (·.a₂)
  have h6 := e (·.a₆)
  have hb6 := e (·.b₆)
  have hb8 := e (·.b₈)
  simp only [variableChange_a₂, variableChange_a₆, variableChange_b₆, variableChange_b₈,
    Units.val_inv_eq_inv_val, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_b₂, map_b₄,
    map_b₆, map_b₈] at h2 h6 hb6 hb8
  rw [← ha] at h2 h6 hb6 hb8
  have ha0 : (algebraMap R K) a ≠ 0 := by rw [ha]; exact hu0
  -- r
  obtain ⟨r0, hr0⟩ : ∃ r0 : R, (algebraMap R K) r0 = V.r := by
    refine integral_of_monic (X ^ 4 + C (-W0.b₄) * X ^ 2 + C (-2 * W0.b₆ - a ^ 6 * W1.b₆) * X
      + C (a ^ 8 * W1.b₈ - W0.b₈)) (by monicity!) ?_
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_sub,
      Algebra.algebraMap_eq_smul_one]
    simp only [← Algebra.algebraMap_eq_smul_one]
    have k6 : (algebraMap R K) a ^ 6 * (algebraMap R K) W1.b₆ = (algebraMap R K) W0.b₆ + 2 * V.r * (algebraMap R K) W0.b₄ + V.r ^ 2 * (algebraMap R K) W0.b₂ + 4 * V.r ^ 3 := by
      rw [← hb6]; field_simp
    have k8 : (algebraMap R K) a ^ 8 * (algebraMap R K) W1.b₈ = (algebraMap R K) W0.b₈ + 3 * V.r * (algebraMap R K) W0.b₆ + 3 * V.r ^ 2 * (algebraMap R K) W0.b₄
        + V.r ^ 3 * (algebraMap R K) W0.b₂ + 3 * V.r ^ 4 := by
      rw [← hb8]; field_simp
    simp only [map_ofNat]
    linear_combination k8 - V.r * k6
  -- s
  obtain ⟨s0, hs0⟩ : ∃ s0 : R, (algebraMap R K) s0 = V.s := by
    refine integral_of_monic (X ^ 2 + C W0.a₁ * X + C (-(W0.a₂ + 3 * r0 - a ^ 2 * W1.a₂)))
      (by monicity!) ?_
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_sub,
      Algebra.algebraMap_eq_smul_one]
    simp only [← Algebra.algebraMap_eq_smul_one]
    have k2 : (algebraMap R K) a ^ 2 * (algebraMap R K) W1.a₂ = (algebraMap R K) W0.a₂ - V.s * (algebraMap R K) W0.a₁ + 3 * V.r - V.s ^ 2 := by
      rw [← h2]; field_simp
    simp only [map_ofNat, hr0]
    linear_combination k2
  -- t
  obtain ⟨t0, ht0⟩ : ∃ t0 : R, (algebraMap R K) t0 = V.t := by
    refine integral_of_monic (X ^ 2 + C (W0.a₃ + r0 * W0.a₁) * X
      + C (-(W0.a₆ + r0 * W0.a₄ + r0 ^ 2 * W0.a₂ + r0 ^ 3 - a ^ 6 * W1.a₆))) (by monicity!) ?_
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_sub,
      Algebra.algebraMap_eq_smul_one]
    simp only [← Algebra.algebraMap_eq_smul_one]
    have k6 : (algebraMap R K) a ^ 6 * (algebraMap R K) W1.a₆ = (algebraMap R K) W0.a₆ + V.r * (algebraMap R K) W0.a₄ + V.r ^ 2 * (algebraMap R K) W0.a₂ + V.r ^ 3
        - V.t * (algebraMap R K) W0.a₃ - V.t ^ 2 - V.r * V.t * (algebraMap R K) W0.a₁ := by
      rw [← h6]; field_simp
    simp only [hr0]
    linear_combination k6
  refine ⟨⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, r0, s0, t0⟩, ?_⟩
  ext
  · simp [VariableChange.map, ha]
  · simp [VariableChange.map, hr0]
  · simp [VariableChange.map, hs0]
  · simp [VariableChange.map, ht0]

open Polynomial in
lemma localPolynomial_eq_red (W : WeierstrassCurve K) :
    W.localPolynomial R =
      localPolyRed (Nat.card (ResidueField R)) ((W.minimal R).reduction R) := by
  have hred : (W.minimal R).reduction R = (integralModel R (W.minimal R)).map (residue R) := rfl
  have hG : (W.minimal R).HasGoodReduction R ↔ ((W.minimal R).reduction R).Δ ≠ 0 := by
    rw [hasGoodReduction_iff_isElliptic_reduction, isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (W.minimal R).Δ < 1 ↔ ((W.minimal R).reduction R).Δ = 0 := by
    rw [← integralModel_Δ_eq R (W.minimal R), val_lt_one_iff, hred, map_Δ, residue_eq_zero_iff]
  have hc : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (W.minimal R).c₄ = 1 ↔ ((W.minimal R).reduction R).c₄ ≠ 0 := by
    rw [← integralModel_c₄_eq R (W.minimal R), val_eq_one_iff, hred, map_c₄, ne_eq,
      residue_eq_zero_iff]
  have hmin : IsMinimal R (W.minimal R) := inferInstance
  have hM : (W.minimal R).HasMultiplicativeReduction R ↔
      ((W.minimal R).reduction R).Δ = 0 ∧ ((W.minimal R).reduction R).c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, hΔ, hc]; simp only [hmin, true_and]
  have hP : (C (integralModel R (W.minimal R)).c₄ * X ^ 2
      + C ((integralModel R (W.minimal R)).a₁ * (integralModel R (W.minimal R)).c₄) * X
      - C (54 * (integralModel R (W.minimal R)).b₆ - 3 * (integralModel R (W.minimal R)).b₂ *
        (integralModel R (W.minimal R)).b₄ + (integralModel R (W.minimal R)).a₂ *
        (integralModel R (W.minimal R)).c₄)).map (algebraMap R (ResidueField R)) =
      nodePoly ((W.minimal R).reduction R) := by
    rw [hred, ResidueField.algebraMap_eq]
    simp only [nodePoly, map_c₄, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, map_mul, map_sub, map_add, map_ofNat, Polynomial.map_ofNat]
  have hS : (W.minimal R).HasSplitMultiplicativeReduction R ↔
      (((W.minimal R).reduction R).Δ = 0 ∧ ((W.minimal R).reduction R).c₄ ≠ 0) ∧
        (nodePoly ((W.minimal R).reduction R)).Splits := by
    rw [hasSplitMultiplicativeReduction_iff, ← hM, ← hP]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
  unfold localPolynomial localPolyRed
  split_ifs <;> simp_all

lemma min_le {X : WeierstrassCurve K} [hX : IsMinimal R X] (E : VariableChange K)
    (h : IsIntegral R (E • X)) :
    IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (E • X).Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) X.Δ := by
  have hm := hX.val_Δ_maximal
  have key : valuation_Δ_aux R (E • X) ≤ valuation_Δ_aux R ((1 : VariableChange K) • X) := by
    rcases le_total (valuation_Δ_aux R (E • X)) (valuation_Δ_aux R ((1 : VariableChange K) • X))
      with h1 | h1
    · exact h1
    · exact hm.2 h h1
  rw [one_smul] at key
  have e1 := valuation_Δ_aux_eq_of_isIntegral R (E • X)
  have e2 := valuation_Δ_aux_eq_of_isIntegral R X
  rw [← e1, ← e2]
  exact key

lemma val_unit_of_min (X Y : WeierstrassCurve K) (hX : IsMinimal R X) (hY : IsMinimal R Y)
    (E : VariableChange K) (hE : Y = E • X) (hΔ : X.Δ ≠ 0) :
    IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (E.u : K) = 1 := by
  have h1 : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      Y.Δ ≤ IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) X.Δ := by
    rw [hE]; exact min_le R E (hE ▸ inferInstance)
  have hX' : X = E⁻¹ • Y := by rw [hE, inv_smul_smul]
  have h2 : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      X.Δ ≤ IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) Y.Δ := by
    rw [hX']; exact min_le R E⁻¹ (hX' ▸ inferInstance)
  have h3 := le_antisymm h1 h2
  rw [hE, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at h3
  set v := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hv0 : v X.Δ ≠ 0 := by simpa [v] using hΔ
  have h4 : (v (E.u : K))⁻¹ ^ 12 = 1 := by
    have := mul_right_cancel₀ hv0 (h3.trans (one_mul _).symm)
    exact this
  have hu0 : v (E.u : K) ≠ 0 := by simp [v]
  rcases lt_trichotomy (v (E.u : K)) 1 with h | h | h
  · exfalso
    have : 1 < (v (E.u : K))⁻¹ := one_lt_inv₀ (zero_lt_iff.mpr hu0) |>.mpr h
    have := one_lt_pow₀ this (n := 12) (by norm_num)
    rw [h4] at this; exact lt_irrefl _ this
  · exact h
  · exfalso
    have : (v (E.u : K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    have := pow_lt_one₀ zero_le this (n := 12) (by norm_num)
    rw [h4] at this; exact lt_irrefl _ this

lemma localPolynomial_eq_of_model (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) (D : VariableChange K)
    (W0 : WeierstrassCurve R) (hD : D • W = W0.baseChange K) (hmin : IsMinimal R (D • W)) :
    W.localPolynomial R = localPolyRed (Nat.card (ResidueField R)) (W0.map (residue R)) := by
  rw [localPolynomial_eq_red]
  set C := (W.exists_isMinimal R).choose
  have hWm : W.minimal R = C • W := rfl
  have hE : W.minimal R = (C * D⁻¹) • (D • W) := by
    rw [hWm, smul_smul, inv_mul_cancel_right]
  have hΔD : (D • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  have hu := val_unit_of_min R (D • W) (W.minimal R) hmin inferInstance (C * D⁻¹) hE hΔD
  have hV : (C * D⁻¹) • W0.baseChange K = (integralModel R (W.minimal R)).baseChange K := by
    rw [baseChange_integralModel_eq, ← hD, ← hE]
  obtain ⟨E0, hE0⟩ := integral_vc R (C * D⁻¹) hV hu
  have hI : E0 • W0 = integralModel R (W.minimal R) := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    simp only
    rw [← map_variableChange, hE0]
    exact hV
  have hred : (W.minimal R).reduction R = (E0.map (residue R)) • (W0.map (residue R)) := by
    rw [map_variableChange, hI]; rfl
  rw [hred, localPolyRed_vc]

lemma isMinimal_of (W0 : WeierstrassCurve R)
    (h : ∀ a : R, a ∈ maximalIdeal R → a ^ 12 ∣ W0.Δ → a ^ 4 ∣ W0.c₄ → False) :
    IsMinimal R (W0.baseChange K) := by
  have hint : IsIntegral R (W0.baseChange K) := ⟨⟨W0, rfl⟩⟩
  refine ⟨⟨by beta_reduce; rw [one_smul]; exact hint, ?_⟩⟩
  intro E hE _
  beta_reduce
  rw [one_smul]
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral]
  set v := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀]
  rcases le_or_gt 1 (v (E.u : K)) with h1 | h1
  · have : (v (E.u : K))⁻¹ ^ 12 ≤ 1 := pow_le_one₀ zero_le (inv_le_one_of_one_le₀ h1)
    calc (v (E.u : K))⁻¹ ^ 12 * v (W0.baseChange K).Δ ≤ 1 * v (W0.baseChange K).Δ :=
          mul_le_mul_left this _
      _ = _ := one_mul _
  · exfalso
    obtain ⟨a, ha⟩ := (val_le_one_iff R (E.u : K)).mp h1.le
    have ham : a ∈ maximalIdeal R := by
      rw [← val_lt_one_iff R (K := K), ha]; exact h1
    obtain ⟨W1, hW1⟩ := hE.integral
    have hu0 : (E.u : K) ≠ 0 := E.u.ne_zero
    have hΔ := congrArg (·.Δ) hW1
    have hc := congrArg (·.c₄) hW1
    simp only [variableChange_Δ, variableChange_c₄, Units.val_inv_eq_inv_val, baseChange,
      map_Δ, map_c₄] at hΔ hc
    apply h a ham
    · refine ⟨W1.Δ, IsFractionRing.injective R K ?_⟩
      rw [map_mul, map_pow, ha, ← hΔ]; field_simp
    · refine ⟨W1.c₄, IsFractionRing.injective R K ?_⟩
      rw [map_mul, map_pow, ha, ← hc]; field_simp

end DVR

end OMA.W3043
namespace OMA.W3043

open WeierstrassCurve

section Concrete

/-- the curve over a ring -/
def Ecurve {R : Type*} [CommRing R] (μ : R) : WeierstrassCurve R :=
  ⟨0, (μ + 1) ^ 2 + 8, 0, 8 * (μ + 3), 16⟩

/-- model at 2 for odd parameter -/
def W1c {R : Type*} [CommRing R] (β : R) : WeierstrassCurve R := ⟨0, β ^ 2 + 2, 1, β + 1, 0⟩

/-- model at 2 for even parameter -/
def W2c {R : Type*} [CommRing R] (β : R) : WeierstrassCurve R := ⟨1, β ^ 2 + β + 2, 1, β + 1, 0⟩

variable {R : Type*} [CommRing R]

lemma Ecurve_Δ (μ : R) :
    (Ecurve μ).Δ = 4096 * μ ^ 2 * (μ ^ 3 + 4 * μ ^ 2 + 23 * μ + 9) := by
  simp only [Ecurve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring

lemma Ecurve_c₄ (μ : R) :
    (Ecurve μ).c₄ = 16 * (μ ^ 4 + 4 * μ ^ 3 + 22 * μ ^ 2 + 12 * μ + 9) := by
  simp only [Ecurve, WeierstrassCurve.c₄, b₂, b₄]; ring

lemma W1c_Δ (β : R) :
    (W1c β).Δ = 2 * (16 * β ^ 5 - 8 * β ^ 4 + 68 * β ^ 3 - 92 * β ^ 2 + 40 * β - 6) + 1 := by
  simp only [W1c, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring

lemma W2c_c₄ (β : R) :
    (W2c β).c₄ = 2 * (8 * β ^ 4 + 16 * β ^ 3 + 44 * β ^ 2 + 12 * β + 4) + 1 := by
  simp only [W2c, WeierstrassCurve.c₄, b₂, b₄]; ring

lemma Ecurve_map {S : Type*} [CommRing S] (f : R →+* S) (μ : R) :
    (Ecurve μ).map f = Ecurve (f μ) := by
  ext <;> simp [Ecurve, map_ofNat]

lemma W1c_map {S : Type*} [CommRing S] (f : R →+* S) (β : R) :
    (W1c β).map f = W1c (f β) := by
  ext <;> simp [W1c, map_ofNat]

lemma W2c_map {S : Type*} [CommRing S] (f : R →+* S) (β : R) :
    (W2c β).map f = W2c (f β) := by
  ext <;> simp [W2c, map_ofNat]

variable {K : Type*} [Field K] [Algebra R K]

lemma vc_W1 (h2 : (2 : K) ≠ 0) (β : R) :
    (⟨Units.mk0 (2 : K) h2, 0, 0, 4⟩ : VariableChange K) •
      (Ecurve (2 * β - 1)).baseChange K = (W1c β).baseChange K := by
  ext <;> simp only [variableChange_def, Ecurve, W1c, baseChange, map_a₁, map_a₂, map_a₃,
    map_a₄, map_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, map_add, map_mul, map_sub,
    map_pow, map_ofNat, map_one, map_zero] <;> field_simp <;> ring

lemma vc_W2 (h2 : (2 : K) ≠ 0) (β : R) :
    (⟨Units.mk0 (2 : K) h2, 0, 1, 4⟩ : VariableChange K) •
      (Ecurve (2 * β)).baseChange K = (W2c β).baseChange K := by
  ext <;> simp only [variableChange_def, Ecurve, W2c, baseChange, map_a₁, map_a₂, map_a₃,
    map_a₄, map_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, map_add, map_mul,
    map_pow, map_ofNat, map_one, map_zero] <;> field_simp <;> ring

end Concrete

section Red2
variable {k : Type*} [Field k]

lemma iso_W1 (h2 : (2 : k) = 0) (b b' : k) (hb : b ^ 2 = b) (hb' : b' ^ 2 = b') :
    (⟨1, b' - b, 0, 0⟩ : VariableChange k) • W1c b = W1c b' := by
  ext <;> simp only [variableChange_def, W1c, inv_one, Units.val_one, one_pow, one_mul]
  · ring
  · linear_combination hb - hb' + (b' - b) * h2
  · ring
  · linear_combination (-2 * b + 2 * b' + 1) * hb + 3 * hb' + (-2 * b * b' - b + 3 * b') * h2
  · linear_combination (b ^ 2 - 2 * b * b' + b' ^ 2 + b' + 1) * hb + (-2 * b + b' + 3) * hb'
      + (-2 * b * b' + 2 * b') * h2

lemma iso_W2 (h2 : (2 : k) = 0) (b b' : k) (_hb : b ^ 2 = b) (_hb' : b' ^ 2 = b') :
    (⟨1, 0, b' - b, 0⟩ : VariableChange k) • W2c b = W2c b' := by
  ext <;> simp only [variableChange_def, W2c, inv_one, Units.val_one, one_pow, one_mul]
  · linear_combination (b' - b) * h2
  · linear_combination (b + b * b' - b' - b' ^ 2) * h2
  · ring
  · linear_combination (b - b') * h2
  · ring

end Red2

section LocalCurve
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

open IsLocalRing

lemma E_min_odd (p : ℕ) (hp : p.Prime) (hQ0 : ∀ z : ℕ, (z : R) = 0 → z = 0)
    (hQ2 : ∀ z : ℕ, (z : R) ∈ maximalIdeal R ↔ p ∣ z)
    (hQ3 : ∀ x ∈ maximalIdeal R, ∃ y, x = p * y)
    (h2 : (2 : R) ∉ maximalIdeal R) (μ a : R) (ha : a ∈ maximalIdeal R)
    (hΔ : a ^ 12 ∣ (Ecurve μ).Δ) (hc : a ^ 4 ∣ (Ecurve μ).c₄) : False := by
  have hpm : (p : R) ∈ maximalIdeal R := (hQ2 p).mpr dvd_rfl
  have hne : ∀ z : ℕ, z ≠ 0 → (z : R) ≠ 0 := fun z hz h => hz (hQ0 z h)
  have hmem : ∀ z : ℕ, (z : R) ∈ maximalIdeal R → p ∣ z := fun z h => (hQ2 z).mp h
  have hprime : (maximalIdeal R).IsPrime := (maximalIdeal.isMaximal R).isPrime
  have h1 : (1 : R) ∉ maximalIdeal R := (maximalIdeal.isMaximal R).ne_top ∘
    (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
  have u2 : IsUnit (2 : R) := notMem_maximalIdeal.mp h2
  obtain ⟨b, rfl⟩ := hQ3 a ha
  rw [Ecurve_Δ] at hΔ
  rw [Ecurve_c₄] at hc
  have hG : (p : R) ^ 4 ∣ (μ ^ 4 + 4 * μ ^ 3 + 22 * μ ^ 2 + 12 * μ + 9) := by
    have h1 : (p : R) ^ 4 ∣ 16 * (μ ^ 4 + 4 * μ ^ 3 + 22 * μ ^ 2 + 12 * μ + 9) :=
      (dvd_mul_right _ (b ^ 4)).trans (by rw [← mul_pow]; exact hc)
    have u16 : IsUnit (16 : R) := by
      have := u2.pow 4; norm_num at this; exact this
    exact u16.dvd_mul_left.mp h1
  have hF : (p : R) ^ 12 ∣ μ ^ 2 * (μ ^ 3 + 4 * μ ^ 2 + 23 * μ + 9) := by
    have h1 : (p : R) ^ 12 ∣ 4096 * (μ ^ 2 * (μ ^ 3 + 4 * μ ^ 2 + 23 * μ + 9)) :=
      (dvd_mul_right _ (b ^ 12)).trans (by rw [← mul_pow, ← mul_assoc]; exact hΔ)
    have u : IsUnit (4096 : R) := by
      have := u2.pow 12; norm_num at this; exact this
    exact u.dvd_mul_left.mp h1
  by_cases hμ : μ ∈ maximalIdeal R
  · have hGm : (μ ^ 4 + 4 * μ ^ 3 + 22 * μ ^ 2 + 12 * μ + 9) ∈ maximalIdeal R := by
      obtain ⟨c, hc⟩ := hG
      rw [hc]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hpm _ (by norm_num))
    have h9 : ((9 : ℕ) : R) ∈ maximalIdeal R := by
      have : ((9 : ℕ) : R) = (μ ^ 4 + 4 * μ ^ 3 + 22 * μ ^ 2 + 12 * μ + 9)
          - μ * (μ ^ 3 + 4 * μ ^ 2 + 22 * μ + 12) := by push_cast; ring
      rw [this]; exact Ideal.sub_mem _ hGm (Ideal.mul_mem_right _ _ hμ)
    have hp3 : p = 3 := by
      have h := hmem 9 h9
      have : p ∣ 3 ^ 2 := by norm_num; exact h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow this)
    subst hp3
    obtain ⟨ν, rfl⟩ := hQ3 μ hμ
    push_cast at hG hF hpm
    have h9ne : (9 : R) ≠ 0 := by have := hne 9 (by norm_num); push_cast at this; exact this
    have h27ne : (27 : R) ≠ 0 := by have := hne 27 (by norm_num); push_cast at this; exact this
    have h9m : (9 : R) ∈ maximalIdeal R := by push_cast at h9; exact h9
    have hG1 : (1 + 4 * ν + 22 * ν ^ 2 + 12 * ν ^ 3 + 9 * ν ^ 4) ∈ maximalIdeal R := by
      obtain ⟨c, hc⟩ := hG
      have : (9 : R) * (1 + 4 * ν + 22 * ν ^ 2 + 12 * ν ^ 3 + 9 * ν ^ 4) = 9 * (9 * c) := by
        rw [← mul_assoc, show (9 : R) * 9 = 3 ^ 4 by norm_num, ← hc]; ring
      rw [mul_left_cancel₀ h9ne this]
      exact Ideal.mul_mem_right _ _ h9m
    have hνF : ν ^ 2 * (9 * ν ^ 3 + 12 * ν ^ 2 + 23 * ν + 3) ∈ maximalIdeal R := by
      obtain ⟨c, hc⟩ := hF
      have : (27 : R) * (ν ^ 2 * (9 * ν ^ 3 + 12 * ν ^ 2 + 23 * ν + 3)) = 27 * (3 ^ 9 * c) := by
        rw [show (27 : R) * (3 ^ 9 * c) = 3 ^ 12 * c by ring, ← hc]; ring
      rw [mul_left_cancel₀ h27ne this]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hpm _ (by norm_num))
    have hν : ν ∉ maximalIdeal R := by
      intro hν
      apply h1
      have : (1 : R) = (1 + 4 * ν + 22 * ν ^ 2 + 12 * ν ^ 3 + 9 * ν ^ 4)
          - ν * (4 + 22 * ν + 12 * ν ^ 2 + 9 * ν ^ 3) := by ring
      rw [this]; exact Ideal.sub_mem _ hG1 (Ideal.mul_mem_right _ _ hν)
    rcases hprime.mem_or_mem hνF with h | h
    · exact hν (hprime.mem_of_pow_mem 2 h)
    · have h23 : (23 : R) * ν ∈ maximalIdeal R := by
        have : (23 : R) * ν = (9 * ν ^ 3 + 12 * ν ^ 2 + 23 * ν + 3)
            - 3 * (3 * ν ^ 3 + 4 * ν ^ 2 + 1) := by ring
        rw [this]; exact Ideal.sub_mem _ h (Ideal.mul_mem_right _ _ hpm)
      rcases hprime.mem_or_mem h23 with h | h
      · have := hmem 23 (by push_cast; exact h); norm_num at this
      · exact hν h
  · have uμ : IsUnit (μ ^ 2) := (notMem_maximalIdeal.mp hμ).pow 2
    have hF' : (p : R) ^ 12 ∣ (μ ^ 3 + 4 * μ ^ 2 + 23 * μ + 9) := uμ.dvd_mul_left.mp hF
    have h8649 : (p : R) ^ 4 ∣ 8649 := by
      have e1 : (p : R) ^ 4 ∣ (μ ^ 3 + 4 * μ ^ 2 + 23 * μ + 9) :=
        (pow_dvd_pow _ (by norm_num : 4 ≤ 12)).trans hF'
      have := dvd_add (dvd_mul_of_dvd_right e1 (-53 * μ ^ 3 - 140 * μ ^ 2 - 1139 * μ - 231))
        (dvd_mul_of_dvd_right hG (53 * μ ^ 2 + 140 * μ + 1192))
      have e : (-53 * μ ^ 3 - 140 * μ ^ 2 - 1139 * μ - 231) * (μ ^ 3 + 4 * μ ^ 2 + 23 * μ + 9)
          + (53 * μ ^ 2 + 140 * μ + 1192) * (μ ^ 4 + 4 * μ ^ 3 + 22 * μ ^ 2 + 12 * μ + 9)
          = 8649 := by ring
      rwa [e] at this
    obtain ⟨c, hc⟩ := h8649
    have hm : ((8649 : ℕ) : R) ∈ maximalIdeal R := by
      push_cast; rw [hc]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hpm _ (by norm_num))
    have hpd := hmem 8649 hm
    have hp' : p = 3 ∨ p = 31 := by
      have : p ∣ 3 ^ 2 * 31 ^ 2 := by norm_num; exact hpd
      rcases (Nat.Prime.dvd_mul hp).mp this with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
      · right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
    rcases hp' with rfl | rfl
    · have h9ne : (9 : R) ≠ 0 := by have := hne 9 (by norm_num); push_cast at this; exact this
      have : (9 : R) * 961 = 9 * (9 * c) := by
        rw [← mul_assoc]; push_cast at hc; rw [show (9 : R) * 9 = 3 ^ 4 by norm_num, ← hc]; norm_num
      have h961 := mul_left_cancel₀ h9ne this
      have : ((961 : ℕ) : R) ∈ maximalIdeal R := by
        push_cast; rw [h961]; exact Ideal.mul_mem_right _ _
          (by have := Ideal.pow_mem_of_mem _ hpm 2 (by norm_num); push_cast at this ⊢; norm_num at this; exact this)
      have := hmem 961 this; norm_num at this
    · have h961ne : (961 : R) ≠ 0 := by have := hne 961 (by norm_num); push_cast at this; exact this
      have : (961 : R) * 9 = 961 * (961 * c) := by
        rw [← mul_assoc]; push_cast at hc; rw [show (961 : R) * 961 = 31 ^ 4 by norm_num, ← hc]; norm_num
      have h9 := mul_left_cancel₀ h961ne this
      have : ((9 : ℕ) : R) ∈ maximalIdeal R := by
        push_cast; rw [h9]; exact Ideal.mul_mem_right _ _
          (by have := Ideal.pow_mem_of_mem _ hpm 2 (by norm_num); push_cast at this ⊢; norm_num at this; exact this)
      have := hmem 9 this; norm_num at this

end LocalCurve
end OMA.W3043
namespace OMA.W3043

open WeierstrassCurve

section LL
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsLocalRing

lemma LL (p : ℕ) (hp : p.Prime) (hQ0 : ∀ z : ℕ, (z : R) = 0 → z = 0)
    (hQ1 : Nat.card (ResidueField R) = p)
    (hQ2 : ∀ z : ℕ, (z : R) ∈ maximalIdeal R ↔ p ∣ z)
    (hQ3 : ∀ x ∈ maximalIdeal R, ∃ y, x = p * y)
    (μ μ' : R) (hμ : μ - μ' ∈ maximalIdeal R)
    (hΔ : ((Ecurve μ).baseChange K).Δ ≠ 0) (hΔ' : ((Ecurve μ').baseChange K).Δ ≠ 0) :
    ((Ecurve μ).baseChange K).localPolynomial R =
      ((Ecurve μ').baseChange K).localPolynomial R := by
  have hres : residue R μ = residue R μ' := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hμ
  have h1 : (1 : R) ∉ maximalIdeal R := (maximalIdeal.isMaximal R).ne_top ∘
    (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
  by_cases h2 : (2 : R) ∈ maximalIdeal R
  · have hp2 : p = 2 := by
      have := (hQ2 2).mp (by exact_mod_cast h2)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    subst hp2
    have hk2 : (2 : ResidueField R) = 0 := by
      rw [← map_ofNat (residue R) 2, residue_eq_zero_iff]; exact h2
    have hfin : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hQ1]; norm_num)
    have hsq : ∀ x : ResidueField R, x ^ 2 = x := by
      intro x
      let _ := Fintype.ofFinite (ResidueField R)
      have := FiniteField.pow_card x
      rwa [Fintype.card_eq_nat_card, hQ1] at this
    have hK2 : (2 : K) ≠ 0 := by
      intro h
      have h' : algebraMap R K 2 = algebraMap R K 0 := by rw [map_ofNat, h, map_zero]
      have := hQ0 2 (by exact_mod_cast IsFractionRing.injective R K h')
      norm_num at this
    have hmin_of : ∀ x : R, ∀ y : R, x = 2 * y + 1 → ∀ a ∈ maximalIdeal R, ∀ n : ℕ, n ≠ 0 →
        a ^ n ∣ x → False := by
      intro x y hxy a ha n hn hdvd
      apply h1
      obtain ⟨c, hc⟩ := hdvd
      have : (1 : R) = a ^ n * c - 2 * y := by rw [← hc, hxy]; ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ha _ (Nat.pos_of_ne_zero hn)))
        (Ideal.mul_mem_right _ _ h2)
    by_cases hm : μ ∈ maximalIdeal R
    · have hm' : μ' ∈ maximalIdeal R := by
        have := Ideal.sub_mem _ hm hμ; simpa using this
      obtain ⟨β, hβ⟩ := hQ3 μ hm
      obtain ⟨β', hβ'⟩ := hQ3 μ' hm'
      push_cast at hβ hβ'
      subst hβ hβ'
      have hmin : ∀ γ : R, IsMinimal R ((W2c γ).baseChange K) := fun γ =>
        isMinimal_of R (W2c γ) (fun a ha _ h4 => hmin_of _ _ (W2c_c₄ γ) a ha 4 (by norm_num) h4)
      rw [localPolynomial_eq_of_model R _ hΔ _ (W2c β) (vc_W2 hK2 β) (by rw [vc_W2]; exact hmin β),
        localPolynomial_eq_of_model R _ hΔ' _ (W2c β') (vc_W2 hK2 β') (by rw [vc_W2]; exact hmin β'),
        W2c_map, W2c_map, ← iso_W2 hk2 _ _ (hsq _) (hsq _), localPolyRed_vc]
    · have hm' : μ' ∉ maximalIdeal R := by
        intro h; apply hm; have := Ideal.add_mem _ hμ h; simpa using this
      have hodd : ∀ ν : R, ν ∉ maximalIdeal R → ∃ β, ν = 2 * β - 1 := by
        intro ν hν
        have hr : residue R ν ≠ 0 := by rwa [ne_eq, residue_eq_zero_iff]
        have hr1 : residue R ν = 1 := by
          have := hsq (residue R ν)
          have h3 : residue R ν * (residue R ν - 1) = 0 := by linear_combination this
          exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hr)
        have : ν + 1 ∈ maximalIdeal R := by
          have e : ν + 1 = (ν - 1) + 2 := by ring
          rw [e]; refine Ideal.add_mem _ ?_ h2
          rw [← residue_eq_zero_iff, map_sub, hr1, map_one, sub_self]
        obtain ⟨β, hβ⟩ := hQ3 _ this
        exact ⟨β, by push_cast at hβ; linear_combination hβ⟩
      obtain ⟨β, rfl⟩ := hodd μ hm
      obtain ⟨β', rfl⟩ := hodd μ' hm'
      have hmin : ∀ γ : R, IsMinimal R ((W1c γ).baseChange K) := fun γ =>
        isMinimal_of R (W1c γ) (fun a ha h12 _ => hmin_of _ _ (W1c_Δ γ) a ha 12 (by norm_num) h12)
      rw [localPolynomial_eq_of_model R _ hΔ _ (W1c β) (vc_W1 hK2 β) (by rw [vc_W1]; exact hmin β),
        localPolynomial_eq_of_model R _ hΔ' _ (W1c β') (vc_W1 hK2 β') (by rw [vc_W1]; exact hmin β'),
        W1c_map, W1c_map, ← iso_W1 hk2 _ _ (hsq _) (hsq _), localPolyRed_vc]
  · have hmin : ∀ γ : R, IsMinimal R ((1 : VariableChange K) • (Ecurve γ).baseChange K) := by
      intro γ
      rw [one_smul]
      exact isMinimal_of R (Ecurve γ) (fun a ha h12 h4 =>
        E_min_odd p hp hQ0 hQ2 hQ3 h2 γ a ha h12 h4)
    rw [localPolynomial_eq_of_model R _ hΔ 1 (Ecurve μ) (one_smul _ _) (hmin μ),
      localPolynomial_eq_of_model R _ hΔ' 1 (Ecurve μ') (one_smul _ _) (hmin μ'),
      Ecurve_map, Ecurve_map, hres]

end LL

end OMA.W3043
namespace OMA.W3043

section Euler
open ArithmeticFunction

lemma prod_apply_congr {ι S : Type*} [CommSemiring S] [DecidableEq ι]
    (f g : ι → ArithmeticFunction S) (N : ℕ) (h : ∀ i, ∀ d, d ∣ N → f i d = g i d) (s : Finset ι) :
    ∀ d, d ∣ N → (∏ i ∈ s, f i) d = (∏ i ∈ s, g i) d := by
  induction s using Finset.induction_on with
  | empty => intro d _; simp
  | insert a s ha ih =>
    intro d hd
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ∣ N := (Dvd.intro _ hx'.1).trans hd
    have h2 : x.2 ∣ N := (Dvd.intro_left _ hx'.1).trans hd
    rw [h a x.1 h1, ih x.2 h2]

lemma eulerProduct_congr {ι S : Type*} [CommSemiring S] (f g : ι → ArithmeticFunction S)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction S) n)
    (hg : ∀ n, ∀ᶠ i in Filter.cofinite, g i n = (1 : ArithmeticFunction S) n)
    (N : ℕ) (h : ∀ i, ∀ d, d ∣ N → f i d = g i d) : eulerProduct f N = eulerProduct g N := by
  classical
  obtain ⟨s, hs1, hs2⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf N).and
    (tendsTo_eulerProduct_of_tendsTo g hg N)).exists
  rw [← hs1, ← hs2]
  exact prod_apply_congr f g N h s N dvd_rfl

lemma ofPS_apply_not_pow {S : Type*} [CommSemiring S] (q : ℕ) (hq : 1 < q) (f : PowerSeries S)
    (d : ℕ) (hd : ∀ k, q ^ k ≠ d) : ofPowerSeries q f d = 0 := by
  rw [ofPowerSeries_apply hq, Function.extend_apply']
  · rfl
  · rintro ⟨k, hk⟩; exact hd k hk

end Euler

section Parity

lemma Fne (m : ℚ) : m ^ 3 + 4 * m ^ 2 + 23 * m + 9 ≠ 0 := by
  intro h
  have hden : (m.den : ℚ) ≠ 0 := by positivity
  have key : (m.num : ℚ) ^ 3 + 4 * m.num ^ 2 * m.den + 23 * m.num * m.den ^ 2
      + 9 * (m.den : ℚ) ^ 3 = 0 := by
    have e : m = m.num / m.den := (Rat.num_div_den m).symm
    rw [e] at h; field_simp at h; linear_combination h
  have keyZ : m.num ^ 3 + 4 * m.num ^ 2 * m.den + 23 * m.num * m.den ^ 2
      + 9 * (m.den : ℤ) ^ 3 = 0 := by exact_mod_cast key
  have key2 := congrArg (Int.cast : ℤ → ZMod 2) keyZ
  push_cast at key2
  have aux : ∀ x y : ZMod 2, x ^ 3 + 4 * x ^ 2 * y + 23 * x * y ^ 2 + 9 * y ^ 3 = 0 →
      x = 0 ∧ y = 0 := by decide
  obtain ⟨hx, hy⟩ := aux _ _ key2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [ZMod.natCast_eq_zero_iff] at hy
  have hc := m.reduced
  have h2 : (2 : ℕ) ∣ m.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hx; simpa using this
  have := Nat.dvd_gcd h2 hy
  rw [Nat.Coprime.gcd_eq_one hc] at this
  norm_num at this

end Parity

end OMA.W3043
namespace OMA.W3043

section RatFacts
open IsDedekindDomain NumberField IsLocalRing

/-- the rational prime below `P` -/
noncomputable def pP (P : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv P : ℕ)

lemma pP_prime (P : HeightOneSpectrum (𝓞 ℚ)) : (pP P).Prime :=
  (Rat.HeightOneSpectrum.primesEquiv P).2

instance factPP (P : HeightOneSpectrum (𝓞 ℚ)) : Fact (pP P).Prime := ⟨pP_prime P⟩

/-- the ring isomorphism with the p-adic integers -/
noncomputable def eP (P : HeightOneSpectrum (𝓞 ℚ)) :
    P.adicCompletionIntegers ℚ ≃+* ℤ_[pP P] :=
  (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv P).toAlgEquiv.toRingEquiv

variable (P : HeightOneSpectrum (𝓞 ℚ))

lemma Q0 : ∀ z : ℕ, (z : P.adicCompletionIntegers ℚ) = 0 → z = 0 := by
  intro z h
  have := congrArg (eP P) h
  rw [map_natCast, map_zero] at this
  exact_mod_cast this

lemma Q1 : Nat.card (ResidueField (P.adicCompletionIntegers ℚ)) = pP P := by
  rw [Nat.card_congr ((ResidueField.mapEquiv (eP P)).toEquiv.trans PadicInt.residueField.toEquiv),
    Nat.card_zmod]

lemma Q2Z : ∀ z : ℤ, (z : P.adicCompletionIntegers ℚ) ∈ maximalIdeal (P.adicCompletionIntegers ℚ) ↔
    (pP P : ℤ) ∣ z := by
  intro z
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (eP P), map_intCast,
    ← mem_nonunits_iff, PadicInt.mem_nonunits, PadicInt.norm_int_lt_one_iff_dvd]

lemma Q2 : ∀ z : ℕ, (z : P.adicCompletionIntegers ℚ) ∈ maximalIdeal (P.adicCompletionIntegers ℚ) ↔
    pP P ∣ z := by
  intro z
  have := Q2Z P z
  push_cast at this
  rw [this]; exact Int.natCast_dvd_natCast

lemma Q3 : ∀ x ∈ maximalIdeal (P.adicCompletionIntegers ℚ), ∃ y, x = (pP P) * y := by
  intro x hx
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (eP P),
    ← mem_nonunits_iff, PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd] at hx
  obtain ⟨w, hw⟩ := hx
  refine ⟨(eP P).symm w, ?_⟩
  apply (eP P).injective
  rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hw]

lemma finite_pP_le (n : ℕ) : {P : HeightOneSpectrum (𝓞 ℚ) | pP P ≤ n}.Finite := by
  have h1 : {q : Nat.Primes | (q : ℕ) ≤ n}.Finite :=
    (Set.finite_Iic n).preimage (Subtype.coe_injective.injOn)
  exact h1.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)

end RatFacts

end OMA.W3043
namespace OMA.W3043

section Assembly
open IsDedekindDomain NumberField IsLocalRing WeierstrassCurve ArithmeticFunction

lemma curve_eq_E (m : ℚ) : OMA.S_oeis_a378125.curve m = Ecurve m := rfl

lemma localEulerFactor_one {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    W.localEulerFactor R 1 = 1 := by
  simp [localEulerFactor, localPowerSeries, ofPowerSeries_apply_one,
    PowerSeries.constantCoeff_invOfUnit]

lemma cof (W : WeierstrassCurve ℚ) (n : ℕ) :
    ∀ᶠ P : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite, (W.baseChange (P.adicCompletion ℚ)).localEulerFactor
      (P.adicCompletionIntegers ℚ) n = (1 : ArithmeticFunction ℤ) n := by
  rw [Filter.eventually_cofinite]
  refine (finite_pP_le n).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP ⊢
  by_contra hle
  have hlt : n < pP P := not_le.mp hle
  apply hP
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · rw [localEulerFactor_one, one_one]
  · rw [one_apply_ne (by omega)]
    unfold localEulerFactor
    rw [Q1]
    apply ofPS_apply_not_pow _ (pP_prime P).one_lt
    intro k hk
    rcases k with _ | k
    · simp at hk; omega
    · have : pP P ≤ pP P ^ (k + 1) := Nat.le_self_pow (by omega) _
      omega

lemma local_eq (n : ℕ) (m : ℚ) (hm : m ≠ 0) (hcop : Nat.Coprime m.den (n + 1))
    (P : HeightOneSpectrum (𝓞 ℚ)) (hpd : pP P ∣ n + 1) :
    ((OMA.S_oeis_a378125.curve m).baseChange (P.adicCompletion ℚ)).localPolynomial
        (P.adicCompletionIntegers ℚ) =
      ((OMA.S_oeis_a378125.curve ((OMA.S_oeis_a378125.ratMod m (n + 1) + n + 1 : ℕ) : ℚ)).baseChange
        (P.adicCompletion ℚ)).localPolynomial (P.adicCompletionIntegers ℚ) := by
  have hp := pP_prime P
  set j : ℕ := OMA.S_oeis_a378125.ratMod m (n + 1) + n + 1 with hjdef
  have hden : ¬ pP P ∣ m.den := by
    intro h
    have := Nat.dvd_gcd h hpd
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hdenu : IsUnit (m.den : P.adicCompletionIntegers ℚ) :=
    notMem_maximalIdeal.mp (fun h => hden ((Q2 P _).mp h))
  set μ : P.adicCompletionIntegers ℚ := (m.num : P.adicCompletionIntegers ℚ) * ↑hdenu.unit⁻¹
    with hμdef
  have hμden : μ * (m.den : P.adicCompletionIntegers ℚ) = (m.num : P.adicCompletionIntegers ℚ) := by
    rw [hμdef, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hdenK : (m.den : P.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (P.adicCompletion ℚ))]
    exact (map_ne_zero _).mpr (by positivity)
  have hμK : algebraMap (P.adicCompletionIntegers ℚ) (P.adicCompletion ℚ) μ =
      algebraMap ℚ (P.adicCompletion ℚ) m := by
    have h1 := congrArg (algebraMap (P.adicCompletionIntegers ℚ) (P.adicCompletion ℚ)) hμden
    rw [map_mul, map_natCast, map_intCast] at h1
    have h2 := congrArg (algebraMap ℚ (P.adicCompletion ℚ)) (Rat.mul_den_eq_num m)
    rw [map_mul, map_natCast, map_intCast] at h2
    exact mul_right_cancel₀ hdenK (h1.trans h2.symm)
  have hNj : ((n + 1 : ℕ) : ℤ) ∣ m.num - j * m.den := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hk : ((OMA.S_oeis_a378125.ratMod m (n + 1) : ℕ) : ZMod (n + 1)) =
        (m.num : ZMod (n + 1)) * (m.den : ZMod (n + 1))⁻¹ := by
      unfold OMA.S_oeis_a378125.ratMod
      rw [ZMod.natCast_zmod_val]
    have hinv := ZMod.coe_mul_inv_eq_one m.den hcop
    push_cast
    rw [hjdef]; push_cast
    have hN : (n : ZMod (n + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (n + 1)
    rw [hk]
    linear_combination (-(m.num : ZMod (n + 1))) * hinv - (m.den : ZMod (n + 1)) * hN
  have hμμ' : μ - (j : P.adicCompletionIntegers ℚ) ∈ maximalIdeal (P.adicCompletionIntegers ℚ) := by
    have e : μ - (j : P.adicCompletionIntegers ℚ) =
        ((m.num - j * m.den : ℤ) : P.adicCompletionIntegers ℚ) * ↑hdenu.unit⁻¹ := by
      have hu : (m.den : P.adicCompletionIntegers ℚ) * ↑hdenu.unit⁻¹ = 1 := IsUnit.mul_val_inv _
      push_cast
      rw [hμdef]
      linear_combination (j : P.adicCompletionIntegers ℚ) * hu
    rw [e]
    refine Ideal.mul_mem_right _ _ ((Q2Z P _).mpr ?_)
    exact (Int.natCast_dvd_natCast.mpr hpd).trans hNj
  rw [curve_eq_E, curve_eq_E]
  have e1 : (Ecurve m).baseChange (P.adicCompletion ℚ) =
      (Ecurve μ).baseChange (P.adicCompletion ℚ) := by
    simp only [baseChange, Ecurve_map, hμK]
  have e2 : (Ecurve (j : ℚ)).baseChange (P.adicCompletion ℚ) =
      (Ecurve (j : P.adicCompletionIntegers ℚ)).baseChange (P.adicCompletion ℚ) := by
    simp only [baseChange, Ecurve_map, map_natCast]
  rw [e1, e2]
  apply LL (P.adicCompletionIntegers ℚ) (pP P) hp (Q0 P) (Q1 P) (Q2 P) (Q3 P) μ _ hμμ'
  · rw [← e1, baseChange, map_Δ, Ecurve_Δ]
    exact (map_ne_zero _).mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hm)) (Fne m))
  · rw [← e2, baseChange, map_Δ, Ecurve_Δ]
    exact (map_ne_zero _).mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (by positivity))) (Fne _))

theorem mainproof : ∀ n : ℕ, ∀ m : ℚ, m ≠ 0 → Nat.Coprime m.den (n + 1) →
    (OMA.S_oeis_a378125.curve m).LFunction (n + 1) =
      OMA.S_oeis_a378125.T n (OMA.S_oeis_a378125.ratMod m (n + 1)) := by
  intro n m hm hcop
  unfold OMA.S_oeis_a378125.T
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_congr _ _ (cof _) (cof _) (n + 1)
  intro P d hd
  by_cases hpd : pP P ∣ n + 1
  · unfold localEulerFactor localPowerSeries
    rw [local_eq n m hm hcop P hpd]
  · by_cases hd1 : d = 1
    · subst hd1; rw [localEulerFactor_one, localEulerFactor_one]
    · have hnp : ∀ e, pP P ^ e ≠ d := by
        intro e he
        rcases e with _ | e
        · simp at he; exact hd1 he.symm
        · apply hpd
          exact (dvd_pow_self _ (Nat.succ_ne_zero e)).trans (he ▸ hd)
      unfold localEulerFactor
      rw [Q1, ofPS_apply_not_pow _ (pP_prime P).one_lt _ _ hnp,
        ofPS_apply_not_pow _ (pP_prime P).one_lt _ _ hnp]

end Assembly

end OMA.W3043

theorem OMA.solution : type_of% @OMA.S_oeis_a378125.main := OMA.W3043.mainproof
