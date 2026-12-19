import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4

/-!
Hasse's bound for elliptic curves over finite fields of odd characteristic.
-/

namespace HasseH1

open Polynomial WeierstrassCurve

section VariableChangeEquiv

private lemma equation_variableChange_iff {F : Type*} [Field F]
    (C : VariableChange F) (W : Affine F) (x y : F) :
    (C • W).Equation x y ↔
      W.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  simp only [Affine.equation_iff, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  constructor
  · intro h
    rw [← sub_eq_zero] at h ⊢
    have h' := congrArg ((C.u : F) ^ 6 * ·) h
    rw [mul_zero] at h'
    rw [← h']
    field_simp
    ring
  · intro h
    apply mul_left_cancel₀ hu6
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    field_simp
    ring

private def pointVariableChangeEquiv {F : Type*} [Field F]
    (C : VariableChange F) (W : Affine F) [W.IsElliptic] :
    (C • W).Point ≃ W.Point := by
  refine (C • W).nonsingularPointEquiv.trans ?_
  refine Equiv.trans ?_ W.nonsingularPointEquiv.symm
  refine Equiv.optionCongr ?_
  refine
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨⟨C.u ^ 2 * x + C.r, C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t⟩, by
          rw [← W.equation_iff_nonsingular]
          rw [← (C • W).equation_iff_nonsingular] at h
          exact (equation_variableChange_iff C W x y).mp h⟩
      invFun := fun ⟨⟨x', y'⟩, h'⟩ =>
        ⟨⟨C.u⁻¹ ^ 2 * (x' - C.r),
          C.u⁻¹ ^ 3 * (y' - C.t - C.s * (x' - C.r))⟩, by
          rw [← (C • W).equation_iff_nonsingular]
          rw [← W.equation_iff_nonsingular] at h'
          rw [equation_variableChange_iff]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          simp only [Units.val_inv_eq_inv_val]
          have hx : (C.u : F) ^ 2 * ((↑C.u)⁻¹ ^ 2 * (x' - C.r)) + C.r = x' := by
            field_simp; ring
          have hy : (C.u : F) ^ 3 * ((↑C.u)⁻¹ ^ 3 * (y' - C.t - C.s * (x' - C.r))) +
              (C.u : F) ^ 2 * C.s * ((↑C.u)⁻¹ ^ 2 * (x' - C.r)) + C.t = y' := by
            field_simp; ring
          rwa [hx, hy]⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => by
        ext <;> dsimp <;> simp only [Units.val_inv_eq_inv_val]
        · have hu : (C.u : F) ≠ 0 := C.u.ne_zero; field_simp; ring
        · have hu : (C.u : F) ≠ 0 := C.u.ne_zero; field_simp; ring
      right_inv := fun ⟨⟨x', y'⟩, h'⟩ => by
        ext <;> dsimp <;> simp only [Units.val_inv_eq_inv_val]
        · have hu : (C.u : F) ≠ 0 := C.u.ne_zero; field_simp; ring
        · have hu : (C.u : F) ≠ 0 := C.u.ne_zero; field_simp; ring }

private lemma card_point_variableChange {F : Type*} [Field F]
    (C : VariableChange F) (W : Affine F) [W.IsElliptic] :
    Nat.card (C • W).Point = Nat.card W.Point :=
  Nat.card_congr (pointVariableChangeEquiv C W)

end VariableChangeEquiv

section FunctionField

variable {F : Type*} [Field F]

private noncomputable def curvePoly (W : Affine F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

private lemma curvePoly_ne_zero (W : Affine F) : curvePoly W ≠ 0 := by
  intro h
  have h3 : (curvePoly W).coeff 3 = 0 := by rw [h]; simp
  simp [curvePoly] at h3

private lemma natDegree_curvePoly (W : Affine F) : (curvePoly W).natDegree = 3 := by
  unfold curvePoly
  compute_degree!

private lemma irreducible_X_sq_sub_C_of_not_isSquare {K : Type*} [Field K] {a : K}
    (ha : ¬ IsSquare a) : Irreducible (X ^ 2 - C a) := by
  have hdeg : (X ^ 2 - C a : K[X]).natDegree = 2 := by compute_degree!
  refine ⟨?_, ?_⟩
  · intro hunit
    rw [Polynomial.isUnit_iff_degree_eq_zero] at hunit
    have h0 := Polynomial.natDegree_eq_of_degree_eq_some hunit
    simp [hdeg] at h0
  · intro p q hpq
    have hpq_deg : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul]
      · rw [← hpq, hdeg]
      · intro hp0; rw [hp0, zero_mul] at hpq; exact absurd (congrArg natDegree hpq) (by simp [hdeg])
      · intro hq0; rw [hq0, mul_zero] at hpq; exact absurd (congrArg natDegree hpq) (by simp [hdeg])
    rcases Nat.lt_trichotomy p.natDegree 1 with hp0 | hp1 | hp2
    · left
      have hp0' : p.natDegree = 0 := by omega
      rw [Polynomial.isUnit_iff, Polynomial.eq_C_of_natDegree_eq_zero hp0']
      refine ⟨p.coeff 0, ?_, rfl⟩
      rw [isUnit_iff_ne_zero]
      intro hc
      have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hp0', hc, map_zero]
      rw [this, zero_mul] at hpq
      exact absurd (congrArg natDegree hpq) (by simp [hdeg])
    · exfalso
      have hp_ne : p ≠ 0 := by intro h0; rw [h0] at hp1; simp at hp1
      have hc1 : p.coeff 1 ≠ 0 := by
        have := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
        rwa [Polynomial.leadingCoeff, hp1] at this
      have hp_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hp1)
      have hroot : p.IsRoot (-p.coeff 0 / p.coeff 1) := by
        rw [Polynomial.IsRoot]
        calc p.eval (-p.coeff 0 / p.coeff 1)
            = (C (p.coeff 1) * X + C (p.coeff 0)).eval (-p.coeff 0 / p.coeff 1) := by rw [← hp_eq]
          _ = 0 := by simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp; ring
      have hroot' : (X ^ 2 - C a).IsRoot (-p.coeff 0 / p.coeff 1) := by
        rw [Polynomial.IsRoot, hpq, eval_mul, hroot.eq_zero, zero_mul]
      simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot'
      exact ha ⟨-p.coeff 0 / p.coeff 1, by linear_combination -hroot'⟩
    · right
      have hq0 : q.natDegree = 0 := by omega
      rw [Polynomial.isUnit_iff, Polynomial.eq_C_of_natDegree_eq_zero hq0]
      refine ⟨q.coeff 0, ?_, rfl⟩
      rw [isUnit_iff_ne_zero]
      intro hc
      have : q = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, hc, map_zero]
      rw [this, mul_zero] at hpq
      exact absurd (congrArg natDegree hpq) (by simp [hdeg])

private lemma irreducible_Y_sq_sub_curvePoly (W : Affine F) :
    Irreducible (X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W))) := by
  refine irreducible_X_sq_sub_C_of_not_isSquare ?_
  rintro ⟨r, hr⟩
  have hr' := congrArg (· * algebraMap F[X] (RatFunc F) r.denom ^ 2) hr
  have hdn : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have h_mul : r * algebraMap F[X] (RatFunc F) r.denom = algebraMap F[X] (RatFunc F) r.num := by
    conv_lhs => lhs; rw [← RatFunc.num_div_denom r]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hdn)
  have h1 : r * r * algebraMap F[X] (RatFunc F) r.denom ^ 2 =
      algebraMap F[X] (RatFunc F) (r.num ^ 2) := by
    calc r * r * algebraMap F[X] (RatFunc F) r.denom ^ 2
        = (r * algebraMap F[X] (RatFunc F) r.denom) ^ 2 := by ring
      _ = (algebraMap F[X] (RatFunc F) r.num) ^ 2 := by rw [h_mul]
      _ = algebraMap F[X] (RatFunc F) (r.num ^ 2) := by rw [map_pow]
  have h2 : algebraMap F[X] (RatFunc F) (curvePoly W) *
      algebraMap F[X] (RatFunc F) r.denom ^ 2 =
      algebraMap F[X] (RatFunc F) (curvePoly W * r.denom ^ 2) := by
    rw [map_mul, map_pow]
  rw [h1, h2] at hr'
  have hpoly : r.num ^ 2 = curvePoly W * r.denom ^ 2 :=
    (RatFunc.algebraMap_injective F) hr'.symm
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [natDegree_pow, natDegree_mul (curvePoly_ne_zero W) (pow_ne_zero 2 hdn),
    natDegree_curvePoly, natDegree_pow] at hdeg
  omega

private abbrev QuadExt (W : Affine F) :=
  AdjoinRoot (X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W)))

private lemma two_ne_zero_of_ringChar_ne_two (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hchar : ringChar F ∣ 2 := by
    rw [← ringChar.spec F 2]
    norm_cast
  rcases (Nat.dvd_prime Nat.prime_two).mp hchar with h1 | h2'
  · exact absurd h1 (CharP.char_ne_one F (ringChar F))
  · exact hF h2'

end FunctionField

section AddSubMapLaw

open scoped Classical in
private lemma addSubMap_sym2x {K : Type*} [Field K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]
    (h2 : (2 : K) ≠ 0) (R₁ R₂ : W.Point) :
    ∃ c : K, c ≠ 0 ∧
      (fun i => (addSubMap W i).eval (R₁.sym2x R₂)) = c • (R₁ + R₂).sym2x (R₁ - R₂) := by
  have ha₁ : W.a₁ = 0 := W.a₁_of_isCharNeTwoNF
  have ha₃ : W.a₃ = 0 := W.a₃_of_isCharNeTwoNF
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rcases R₁ with _ | ⟨x₁, y₁, h₁⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [← Affine.Point.zero_def, one_smul, zero_add, zero_sub, Affine.Point.sym2x_neg_right]
    rcases R₂ with _ | ⟨x₂, y₂, h₂⟩
    · ext i; fin_cases i <;> simp [← Affine.Point.zero_def, Affine.Point.sym2x_zero_zero, addSubMap]
    · ext i; fin_cases i <;>
        simp [Affine.Point.sym2x_zero_some, Affine.Point.sym2x_some_some, addSubMap] <;> ring
  · rcases R₂ with _ | ⟨x₂, y₂, h₂⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [← Affine.Point.zero_def, one_smul, add_zero, sub_zero]
      ext i; fin_cases i <;>
        simp [Affine.Point.sym2x_some_zero, Affine.Point.sym2x_some_some, addSubMap] <;> ring
    · have heq₁ : y₁ ^ 2 = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆ := by
        have := (W.equation_iff_nonsingular).mpr h₁
        rw [Affine.equation_iff, ha₁, ha₃] at this
        simpa using this
      have heq₂ : y₂ ^ 2 = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ := by
        have := (W.equation_iff_nonsingular).mpr h₂
        rw [Affine.equation_iff, ha₁, ha₃] at this
        simpa using this
      by_cases hx : x₁ = x₂
      · subst x₂
        have hy_eq : y₁ = y₂ ∨ y₁ = -y₂ := by
          have : y₁ ^ 2 = y₂ ^ 2 := by rw [heq₁, heq₂]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp this
        rcases hy_eq with rfl | rfl
        · have hsub : Affine.Point.some _ _ h₁ - Affine.Point.some _ _ h₁ = 0 := sub_self _
          rw [hsub]
          by_cases hy0 : y₁ = 0
          · have hny : y₁ = W.negY x₁ y₁ := by simp [Affine.negY, hy0]
            have hadd : Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₁ = 0 :=
              Affine.Point.add_self_of_Y_eq hny
            rw [hadd, Affine.Point.sym2x_zero_zero]
            have hne := addSubMap_ne_zero W (Affine.Point.sym2x_ne_zero
              (Affine.Point.some _ _ h₁) (Affine.Point.some _ _ h₁))
            have h1z : (addSubMap W 1).eval ((Affine.Point.some _ _ h₁).sym2x
                (Affine.Point.some _ _ h₁)) = 0 := by
              simp [Affine.Point.sym2x_some_some, addSubMap]
              rw [hy0] at heq₁
              norm_num at heq₁
              linear_combination -4 * heq₁
            have h2z : (addSubMap W 2).eval ((Affine.Point.some _ _ h₁).sym2x
                (Affine.Point.some _ _ h₁)) = 0 := by
              simp [Affine.Point.sym2x_some_some, addSubMap]; ring
            have h0nz : (addSubMap W 0).eval ((Affine.Point.some _ _ h₁).sym2x
                (Affine.Point.some _ _ h₁)) ≠ 0 := by
              intro h0z
              apply hne; ext i; fin_cases i
              · exact h0z
              · exact h1z
              · exact h2z
            refine ⟨_, h0nz, ?_⟩
            ext i; fin_cases i
            · simp [Affine.Point.sym2x_some_some]
            · simpa [Affine.Point.sym2x_some_some] using h1z
            · simpa [Affine.Point.sym2x_some_some] using h2z
          · have hny : y₁ ≠ W.negY x₁ y₁ := by
              simp [Affine.negY]; intro h; apply hy0
              exact mul_left_cancel₀ h2 (by linear_combination h)
            rw [Affine.Point.add_self_of_Y_ne hny, Affine.Point.sym2x_some_zero]
            refine ⟨4 * y₁ ^ 2, mul_ne_zero h4 (pow_ne_zero 2 hy0), ?_⟩
            have hsl : W.slope x₁ x₁ y₁ y₁ = (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄) / (2 * y₁) := by
              rw [Affine.slope_of_Y_ne rfl hny]; simp [Affine.negY]; ring
            ext i; fin_cases i
            · simp [Affine.Point.sym2x_some_some, addSubMap, Affine.addX, hsl]
              have hy2 : (2 * y₁) ≠ 0 := mul_ne_zero h2 hy0
              field_simp
              ring_nf
              rw [heq₁]
              ring
            · simp [Affine.Point.sym2x_some_some, addSubMap]
              linear_combination -4 * heq₁
            · simp [Affine.Point.sym2x_some_some, addSubMap]; ring
        · have hsym : (Affine.Point.some _ _ h₁).sym2x (Affine.Point.some _ _ h₂) =
              (Affine.Point.some _ _ h₁).sym2x (Affine.Point.some _ _ h₁) := by
            simp [Affine.Point.sym2x_some_some]
          rw [hsym]
          have hneg : Affine.Point.some _ _ h₂ = -Affine.Point.some _ _ h₁ := by
            rw [Affine.Point.neg_some]
            congr 1; simp [Affine.negY]
          rw [hneg, add_neg_cancel, sub_neg_eq_add, Affine.Point.sym2x_comm]
          by_cases hy0 : y₂ = 0
          · have hny : -y₂ = W.negY x₁ (-y₂) := by simp [Affine.negY, hy0]
            rw [Affine.Point.add_self_of_Y_eq hny, Affine.Point.sym2x_zero_zero]
            have hne := addSubMap_ne_zero W (Affine.Point.sym2x_ne_zero
              (Affine.Point.some _ _ h₁) (Affine.Point.some _ _ h₁))
            have h1z : (addSubMap W 1).eval ((Affine.Point.some _ _ h₁).sym2x
                (Affine.Point.some _ _ h₁)) = 0 := by
              simp [Affine.Point.sym2x_some_some, addSubMap]
              rw [hy0] at heq₂
              norm_num at heq₂
              linear_combination -4 * heq₂
            have h2z : (addSubMap W 2).eval ((Affine.Point.some _ _ h₁).sym2x
                (Affine.Point.some _ _ h₁)) = 0 := by
              simp [Affine.Point.sym2x_some_some, addSubMap]; ring
            have h0nz : (addSubMap W 0).eval ((Affine.Point.some _ _ h₁).sym2x
                (Affine.Point.some _ _ h₁)) ≠ 0 := by
              intro h0z; apply hne; ext i; fin_cases i
              · exact h0z
              · exact h1z
              · exact h2z
            refine ⟨_, h0nz, ?_⟩
            ext i; fin_cases i
            · simp [Affine.Point.sym2x_some_some]
            · simpa [Affine.Point.sym2x_some_some] using h1z
            · simpa [Affine.Point.sym2x_some_some] using h2z
          · have hy10 : -y₂ ≠ 0 := neg_ne_zero.mpr hy0
            have hny : -y₂ ≠ W.negY x₁ (-y₂) := by
              simp [Affine.negY]; intro h; apply hy0
              exact mul_left_cancel₀ h2 (by linear_combination -h)
            rw [Affine.Point.add_self_of_Y_ne hny, Affine.Point.sym2x_zero_some]
            refine ⟨4 * (-y₂) ^ 2, mul_ne_zero h4 (pow_ne_zero 2 hy10), ?_⟩
            have hsl : W.slope x₁ x₁ (-y₂) (-y₂) = (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄) / (2 * -y₂) := by
              rw [Affine.slope_of_Y_ne rfl hny]; simp [Affine.negY]; ring
            ext i; fin_cases i
            · simp [Affine.Point.sym2x_some_some, addSubMap, Affine.addX, hsl]
              have hy2 : (2 * -y₂) ≠ 0 := mul_ne_zero h2 hy10
              field_simp
              ring_nf
              rw [heq₂]
              ring
            · simp [Affine.Point.sym2x_some_some, addSubMap]
              linear_combination -4 * heq₁
            · simp [Affine.Point.sym2x_some_some, addSubMap]; ring
      · have hsub_ne : Affine.Point.some _ _ h₁ - Affine.Point.some _ _ h₂ =
            Affine.Point.some _ _ h₁ + (-Affine.Point.some _ _ h₂) := sub_eq_add_neg _ _
        rw [Affine.Point.add_of_X_ne hx, hsub_ne, Affine.Point.neg_some,
          Affine.Point.add_of_X_ne hx, Affine.Point.sym2x_some_some]
        refine ⟨(x₁ - x₂) ^ 2, pow_ne_zero 2 (sub_ne_zero.mpr hx), ?_⟩
        have hsl1 : W.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
          Affine.slope_of_X_ne hx
        have hsl2 : W.slope x₁ x₂ y₁ (-y₂) = (y₁ + y₂) / (x₁ - x₂) := by
          rw [Affine.slope_of_X_ne hx]; ring
        have hx12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        ext i; fin_cases i
        · simp [Affine.Point.sym2x_some_some, addSubMap, Affine.addX, hsl1, hsl2]
          field_simp
          ring_nf
          simp only [show y₁ ^ 4 = (y₁ ^ 2) ^ 2 from by ring,
            show y₂ ^ 4 = (y₂ ^ 2) ^ 2 from by ring, heq₁, heq₂]
          ring
        · simp [Affine.Point.sym2x_some_some, addSubMap, Affine.addX, hsl1, hsl2]
          field_simp
          ring_nf
          rw [heq₁, heq₂]
          ring
        · simp [Affine.Point.sym2x_some_some, addSubMap]; ring

end AddSubMapLaw

section PrimitivityAndDeg

open scoped Classical

variable {F : Type*} [Field F]

private noncomputable def rfDeg (r : RatFunc F) : ℕ :=
  max r.num.natDegree r.denom.natDegree

private noncomputable def maxDeg3 (v : Fin 3 → F[X]) : ℕ :=
  max (v 0).natDegree (max (v 1).natDegree (v 2).natDegree)

private def IsPrimitive3 (v : Fin 3 → F[X]) : Prop :=
  ∀ p : F[X], (∀ i, p ∣ v i) → IsUnit p

private lemma isPrimitive3_pair {u₁ v₁ u₂ v₂ : F[X]}
    (h₁ : IsCoprime u₁ v₁) (h₂ : IsCoprime u₂ v₂) :
    IsPrimitive3 ![u₁ * u₂, u₁ * v₂ + u₂ * v₁, v₁ * v₂] := by
  intro p hp
  have hp0 : p ∣ u₁ * u₂ := hp 0
  have hp1 : p ∣ u₁ * v₂ + u₂ * v₁ := hp 1
  have hp2 : p ∣ v₁ * v₂ := hp 2
  have hu₁₂ : p ∣ u₁ ^ 2 * v₂ := by
    have : u₁ ^ 2 * v₂ = u₁ * (u₁ * v₂ + u₂ * v₁) - v₁ * (u₁ * u₂) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hp1 u₁) (dvd_mul_of_dvd_right hp0 v₁)
  have hv₁₂ : p ∣ v₁ ^ 2 * u₂ := by
    have : v₁ ^ 2 * u₂ = v₁ * (u₁ * v₂ + u₂ * v₁) - u₁ * (v₁ * v₂) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hp1 v₁) (dvd_mul_of_dvd_right hp2 u₁)
  have hu₁ : p ∣ u₁ ^ 2 := by
    rcases h₂ with ⟨a₂, b₂, hab₂⟩
    have : u₁ ^ 2 = a₂ * u₁ * (u₁ * u₂) + b₂ * (u₁ ^ 2 * v₂) := by
      calc u₁ ^ 2 = u₁ ^ 2 * 1 := (mul_one _).symm
        _ = u₁ ^ 2 * (a₂ * u₂ + b₂ * v₂) := by rw [hab₂]
        _ = a₂ * u₁ * (u₁ * u₂) + b₂ * (u₁ ^ 2 * v₂) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hp0 _) (dvd_mul_of_dvd_right hu₁₂ _)
  have hv₁ : p ∣ v₁ ^ 2 := by
    rcases h₂ with ⟨a₂, b₂, hab₂⟩
    have : v₁ ^ 2 = a₂ * (v₁ ^ 2 * u₂) + b₂ * v₁ * (v₁ * v₂) := by
      calc v₁ ^ 2 = v₁ ^ 2 * 1 := (mul_one _).symm
        _ = v₁ ^ 2 * (a₂ * u₂ + b₂ * v₂) := by rw [hab₂]
        _ = a₂ * (v₁ ^ 2 * u₂) + b₂ * v₁ * (v₁ * v₂) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hv₁₂ _) (dvd_mul_of_dvd_right hp2 _)
  exact (h₁.pow (m := 2) (n := 2)).isUnit_of_dvd' hu₁ hv₁

private lemma isPrimitive3_single {u v : F[X]} (h : IsCoprime u v) :
    IsPrimitive3 ![u, v, 0] := by
  intro p hp
  exact h.isUnit_of_dvd' (hp 0) (hp 1)

private lemma isPrimitive3_unit : IsPrimitive3 (![1, 0, 0] : Fin 3 → F[X]) := by
  intro p hp
  exact isUnit_of_dvd_one (hp 0)

private lemma baseChange_isElliptic (W : Affine F) [W.IsElliptic] :
    (W⁄F[X]).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  exact W.isUnit_Δ.map (algebraMap F F[X])

private lemma isPrimitive3_addSubMap (W : Affine F) [W.IsElliptic]
    {v : Fin 3 → F[X]} (hv : IsPrimitive3 v) :
    IsPrimitive3 (fun i => (addSubMap (W⁄F[X]) i).eval v) := by
  have : (W⁄F[X]).IsElliptic := baseChange_isElliptic W
  intro p hp
  by_contra hnu
  obtain ⟨q, hqi, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hnu (by
    intro hp0
    have h0 : ∀ i, v i = 0 := fun i => by
      have hcond := addSubMapCoeff_condition (W⁄F[X]) v i
      have hzi : ∀ j, (addSubMap (W⁄F[X]) j).eval v = 0 := fun j =>
        zero_dvd_iff.mp (hp0 ▸ hp j)
      simp only [hzi, mul_zero, Finset.sum_const_zero] at hcond
      exact eq_zero_of_pow_eq_zero hcond.symm
    have : IsUnit (0 : F[X]) := hv 0 (fun i => by rw [h0 i])
    simp at this)
  apply hqi.not_isUnit
  apply hv q
  intro i
  have hcond := addSubMapCoeff_condition (W⁄F[X]) v i
  have hqdvd : q ∣ v i ^ 4 := by
    rw [← hcond]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hqp.trans (hp j)) _
  exact hqi.prime.dvd_of_dvd_pow hqdvd

private lemma maxDeg3_pair (r₁ r₂ : RatFunc F) :
    maxDeg3 ![r₁.num * r₂.num, r₁.num * r₂.denom + r₂.num * r₁.denom, r₁.denom * r₂.denom] =
      rfDeg r₁ + rfDeg r₂ := by
  unfold maxDeg3 rfDeg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hd₁ : r₁.denom ≠ 0 := RatFunc.denom_ne_zero r₁
  have hd₂ : r₂.denom ≠ 0 := RatFunc.denom_ne_zero r₂
  apply le_antisymm
  · refine max_le ?_ (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (add_le_add (le_max_left _ _) (le_max_right _ _)))
        (natDegree_mul_le.trans (add_le_add (le_max_left _ _) (le_max_right _ _)) |>.trans_eq
          (add_comm _ _)))
    · exact natDegree_mul_le.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · rcases le_total r₁.num.natDegree r₁.denom.natDegree with h₁ | h₁ <;>
      rcases le_total r₂.num.natDegree r₂.denom.natDegree with h₂ | h₂
    · rw [max_eq_right h₁, max_eq_right h₂, ← natDegree_mul hd₁ hd₂]
      exact le_max_right _ _ |>.trans (le_max_right _ _)
    · by_cases hn₂ : r₂.num = 0
      · have hr₂0 : r₂ = 0 := RatFunc.num_eq_zero_iff.mp hn₂
        simp [hr₂0]
      · rw [max_eq_right h₁, max_eq_left h₂]
        by_cases hlt₁ : r₁.num.natDegree < r₁.denom.natDegree
        · by_cases hn₁ : r₁.num = 0
          · have hr₁0 : r₁ = 0 := RatFunc.num_eq_zero_iff.mp hn₁
            simp [hr₁0]
          · have hlt : (r₁.num * r₂.denom).natDegree < (r₂.num * r₁.denom).natDegree := by
              rw [natDegree_mul hn₁ hd₂, natDegree_mul hn₂ hd₁]; omega
            rw [add_comm r₁.denom.natDegree r₂.num.natDegree, ← natDegree_mul hn₂ hd₁,
              ← natDegree_add_eq_right_of_natDegree_lt hlt]
            exact le_max_left _ _ |>.trans (le_max_right _ _)
        · have heq : r₁.num.natDegree = r₁.denom.natDegree := by omega
          by_cases hn₁ : r₁.num = 0
          · have hr₁0 : r₁ = 0 := RatFunc.num_eq_zero_iff.mp hn₁
            simp [hr₁0]
          · rw [← heq, ← natDegree_mul hn₁ hn₂]
            exact le_max_left _ _
    · by_cases hn₁ : r₁.num = 0
      · have hr₁0 : r₁ = 0 := RatFunc.num_eq_zero_iff.mp hn₁
        simp [hr₁0]
      · rw [max_eq_left h₁, max_eq_right h₂]
        by_cases hlt₂ : r₂.num.natDegree < r₂.denom.natDegree
        · by_cases hn₂ : r₂.num = 0
          · have hr₂0 : r₂ = 0 := RatFunc.num_eq_zero_iff.mp hn₂
            simp [hr₂0]
          · have hlt : (r₂.num * r₁.denom).natDegree < (r₁.num * r₂.denom).natDegree := by
              rw [natDegree_mul hn₂ hd₁, natDegree_mul hn₁ hd₂]; omega
            rw [← natDegree_mul hn₁ hd₂, ← natDegree_add_eq_left_of_natDegree_lt hlt]
            exact le_max_left _ _ |>.trans (le_max_right _ _)
        · have heq : r₂.num.natDegree = r₂.denom.natDegree := by omega
          by_cases hn₂ : r₂.num = 0
          · have hr₂0 : r₂ = 0 := RatFunc.num_eq_zero_iff.mp hn₂
            simp [hr₂0]
          · rw [← heq, ← natDegree_mul hn₁ hn₂]
            exact le_max_left _ _
    · by_cases hn₁ : r₁.num = 0
      · have hr₁0 : r₁ = 0 := RatFunc.num_eq_zero_iff.mp hn₁
        simp [hr₁0, max_eq_left h₂]
      · by_cases hn₂ : r₂.num = 0
        · have hr₂0 : r₂ = 0 := RatFunc.num_eq_zero_iff.mp hn₂
          simp [hr₂0, max_eq_left h₁]
        · rw [max_eq_left h₁, max_eq_left h₂, ← natDegree_mul hn₁ hn₂]
          exact le_max_left _ _

private lemma maxDeg3_single (r : RatFunc F) :
    maxDeg3 ![r.num, r.denom, 0] = rfDeg r := by
  simp [maxDeg3, rfDeg]

private lemma maxDeg3_unit : maxDeg3 (![1, 0, 0] : Fin 3 → F[X]) = 0 := by
  simp [maxDeg3]

private lemma le_maxDeg3 {v : Fin 3 → F[X]} (i : Fin 3) : (v i).natDegree ≤ maxDeg3 v := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma exists_natDegree_eq_maxDeg3 {v : Fin 3 → F[X]} (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ (v i).natDegree = maxDeg3 v := by
  by_cases h0 : (v 0).natDegree = maxDeg3 v
  · by_cases hz0 : v 0 = 0
    · have hm0 : maxDeg3 v = 0 := by rw [← h0, hz0, natDegree_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact ⟨i, by simpa only [Pi.zero_apply] using hi,
        (Nat.eq_zero_of_le_zero (hm0 ▸ le_maxDeg3 (v := v) i)).trans hm0.symm⟩
    · exact ⟨0, hz0, h0⟩
  · by_cases h1 : (v 1).natDegree = maxDeg3 v
    · by_cases hz1 : v 1 = 0
      · have hm0 : maxDeg3 v = 0 := by rw [← h1, hz1, natDegree_zero]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        exact ⟨i, by simpa only [Pi.zero_apply] using hi,
          (Nat.eq_zero_of_le_zero (hm0 ▸ le_maxDeg3 (v := v) i)).trans hm0.symm⟩
      · exact ⟨1, hz1, h1⟩
    · have h2 : (v 2).natDegree = maxDeg3 v := by unfold maxDeg3 at h0 h1 ⊢; omega
      by_cases hz2 : v 2 = 0
      · have hm0 : maxDeg3 v = 0 := by rw [← h2, hz2, natDegree_zero]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        exact ⟨i, by simpa only [Pi.zero_apply] using hi,
          (Nat.eq_zero_of_le_zero (hm0 ▸ le_maxDeg3 (v := v) i)).trans hm0.symm⟩
      · exact ⟨2, hz2, h2⟩

private lemma maxDeg3_smul_eq {a : F[X]} (ha : a ≠ 0) {v : Fin 3 → F[X]} (hv : v ≠ 0) :
    maxDeg3 (a • v) = a.natDegree + maxDeg3 v := by
  have h_each : ∀ i, (a * v i).natDegree ≤ a.natDegree + maxDeg3 v := fun i => by
    have hi := le_maxDeg3 (v := v) i
    exact natDegree_mul_le.trans (by omega)
  apply le_antisymm
  · exact max_le (h_each 0) (max_le (h_each 1) (h_each 2))
  · obtain ⟨i, hvi, hdeg⟩ := exists_natDegree_eq_maxDeg3 hv
    have hmul : (a * v i).natDegree = a.natDegree + maxDeg3 v := by
      rw [natDegree_mul ha hvi, hdeg]
    rw [← hmul]
    exact le_maxDeg3 (v := a • v) i

private lemma maxDeg3_eq_of_isPrimitive3 {v w : Fin 3 → F[X]}
    (hv : IsPrimitive3 v) (hw : IsPrimitive3 w) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a • v = b • w) :
    maxDeg3 v = maxDeg3 w := by
  let g := gcd a b
  have hga : g ∣ a := gcd_dvd_left a b
  have hgb : g ∣ b := gcd_dvd_right a b
  have hg : g ≠ 0 := fun h => ha (zero_dvd_iff.mp (h ▸ hga))
  let a' := a / g
  let b' := b / g
  have hga' : g * a' = a := by
    dsimp [a']; rw [← EuclideanDomain.mul_div_assoc _ hga, mul_div_cancel_left₀ _ hg]
  have hgb' : g * b' = b := by
    dsimp [b']; rw [← EuclideanDomain.mul_div_assoc _ hgb, mul_div_cancel_left₀ _ hg]
  have ha' : a' ≠ 0 := fun h => ha (by rw [← hga', h, mul_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [← hgb', h, mul_zero])
  have hcop : IsCoprime a' b' := isCoprime_div_gcd_div_gcd hb
  have hab' : a' • v = b' • w := by
    funext i
    apply mul_left_cancel₀ hg
    have hi := congrFun hab i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc g * (a' * v i) = (g * a') * v i := by ring
      _ = a * v i := by rw [hga']
      _ = b * w i := hi
      _ = (g * b') * w i := by rw [hgb']
      _ = g * (b' * w i) := by ring
  have hua : IsUnit a' := hw a' fun i => by
    have : a' ∣ b' * w i := ⟨v i, by
      have hi := congrFun hab' i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [← hi, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hub : IsUnit b' := hv b' fun i => by
    have : b' ∣ a' * v i := ⟨w i, by
      have hi := congrFun hab' i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [hi, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hda : a'.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
  have hdb : b'.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
  have h1 := maxDeg3_smul_eq ha' hv0
  have h2 := maxDeg3_smul_eq hb' hw0
  rw [hab', hda, zero_add] at h1
  rw [hdb, zero_add] at h2
  exact h1.symm.trans h2

private lemma eval_addSubMap_baseChange_0 (W : Affine F) (v : Fin 3 → F[X]) :
    (addSubMap (W⁄F[X]) 0).eval v =
      v 0 ^ 2 - C W.b₄ * v 0 * v 2 - C W.b₆ * v 1 * v 2 - C W.b₈ * v 2 ^ 2 := by
  simp only [addSubMap, Fin.isValue, Matrix.cons_val_zero, MvPolynomial.eval_sub,
    MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_b₈, Polynomial.algebraMap_eq]

private lemma eval_addSubMap_baseChange_1 (W : Affine F) (v : Fin 3 → F[X]) :
    (addSubMap (W⁄F[X]) 1).eval v =
      C 2 * v 1 * v 0 + C W.b₂ * v 0 * v 2 + C W.b₄ * v 1 * v 2 + C W.b₆ * v 2 ^ 2 := by
  simp only [addSubMap, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_C, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, Polynomial.algebraMap_eq]
  rw [show (2 : F[X]) = C 2 from (map_ofNat C 2).symm]

private lemma eval_addSubMap_baseChange_2 (W : Affine F) (v : Fin 3 → F[X]) :
    (addSubMap (W⁄F[X]) 2).eval v = v 1 ^ 2 - C 4 * v 0 * v 2 := by
  change (MvPolynomial.X 1 ^ 2 - MvPolynomial.C (4 : F[X]) * MvPolynomial.X 0 * MvPolynomial.X 2 :
    MvPolynomial (Fin 3) F[X]).eval v = v 1 ^ 2 - C 4 * v 0 * v 2
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, show (4 : F[X]) = C 4 from (map_ofNat C 4).symm]

private lemma maxDeg3_addSubMap (W : Affine F) [W.IsElliptic] {v : Fin 3 → F[X]} (hv : v ≠ 0) :
    maxDeg3 (fun i => (addSubMap (W⁄F[X]) i).eval v) = 2 * maxDeg3 v := by
  set M := maxDeg3 v
  have hle_M : ∀ j, (v j).natDegree ≤ M := le_maxDeg3
  have hmul_le : ∀ (c : F) (j k : Fin 3), (C c * v j * v k).natDegree ≤ 2 * M := fun c j k => by
    have h1 : (C c * v j).natDegree ≤ M :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hle_M j)
    have h2 : (v k).natDegree ≤ M := hle_M k
    exact natDegree_mul_le.trans (by omega)
  have hsq_le : ∀ (c : F) (j : Fin 3), (C c * v j ^ 2).natDegree ≤ 2 * M := fun c j => by
    rw [pow_two, ← mul_assoc]; exact hmul_le c j j
  have h_eval_le : ∀ i, ((addSubMap (W⁄F[X]) i).eval v).natDegree ≤ 2 * M := fun i => by
    fin_cases i <;> dsimp
    · rw [eval_addSubMap_baseChange_0]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hsq_le W.b₈ 2))
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hmul_le W.b₆ 1 2))
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hmul_le W.b₄ 0 2))
      rw [pow_two]; exact natDegree_mul_le.trans (by have := hle_M 0; omega)
    · rw [eval_addSubMap_baseChange_1]
      refine (natDegree_add_le _ _).trans (max_le ?_ (hsq_le W.b₆ 2))
      refine (natDegree_add_le _ _).trans (max_le ?_ (hmul_le W.b₄ 1 2))
      refine (natDegree_add_le _ _).trans (max_le (hmul_le 2 1 0) (hmul_le W.b₂ 0 2))
    · rw [eval_addSubMap_baseChange_2]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hmul_le 4 0 2))
      rw [pow_two]; exact natDegree_mul_le.trans (by have := hle_M 1; omega)
  apply le_antisymm
  · exact max_le (h_eval_le 0) (max_le (h_eval_le 1) (h_eval_le 2))
  · let c : Fin 3 → F := fun j => (v j).coeff M
    have hc : c ≠ 0 := by
      intro hc0
      have hcoeff0 : ∀ j, (v j).coeff M = 0 := congrFun hc0
      obtain ⟨j, hj, hjd⟩ := exists_natDegree_eq_maxDeg3 hv
      exact leadingCoeff_ne_zero.mpr hj (by rw [leadingCoeff, hjd]; exact hcoeff0 j)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (addSubMap_ne_zero W hc)
    dsimp at hi
    have hcoeff_mul : ∀ (a : F) (j k : Fin 3),
        (C a * v j * v k).coeff (2 * M) = a * c j * c k := fun a j k => by
      rw [mul_assoc, coeff_C_mul, mul_assoc]
      congr 1
      rw [coeff_mul, Finset.sum_eq_single_of_mem (M, M) (by simp [two_mul])]
      rintro ⟨a₁, a₂⟩ hmem hne
      have hsum : a₁ + a₂ = 2 * M := by simpa using hmem
      have hne' : a₁ ≠ M ∨ a₂ ≠ M := not_and_or.mp (fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2))
      by_cases ha₁ : M < a₁
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hle_M j) ha₁), zero_mul]
      · have ha₂ : M < a₂ := by omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hle_M k) ha₂), mul_zero]
    have hcoeff_eq : ((addSubMap (W⁄F[X]) i).eval v).coeff (2 * M) = (addSubMap W i).eval c := by
      fin_cases i <;> dsimp
      · rw [eval_addSubMap_baseChange_0]
        simp only [coeff_sub, pow_two]
        have h00 : (v 0 * v 0).coeff (2 * M) = c 0 * c 0 := by
          have := hcoeff_mul 1 0 0; simpa using this
        have h02 := hcoeff_mul W.b₄ 0 2
        have h12 := hcoeff_mul W.b₆ 1 2
        have h22 := hcoeff_mul W.b₈ 2 2
        rw [← mul_assoc]
        rw [h00, h02, h12, h22]
        simp [addSubMap]; ring
      · rw [eval_addSubMap_baseChange_1]
        simp only [coeff_add, pow_two]
        have h10 := hcoeff_mul 2 1 0
        have h02 := hcoeff_mul W.b₂ 0 2
        have h12 := hcoeff_mul W.b₄ 1 2
        have h22 := hcoeff_mul W.b₆ 2 2
        rw [← mul_assoc]
        rw [h10, h02, h12, h22]
        simp [addSubMap]; ring
      · rw [eval_addSubMap_baseChange_2]
        simp only [coeff_sub, pow_two]
        have h11 : (v 1 * v 1).coeff (2 * M) = c 1 * c 1 := by
          have := hcoeff_mul 1 1 1; simpa using this
        have h02 := hcoeff_mul 4 0 2
        rw [h11, h02]
        simp [addSubMap]; ring
    have hdeg_ge : 2 * M ≤ ((addSubMap (W⁄F[X]) i).eval v).natDegree :=
      le_natDegree_of_ne_zero (hcoeff_eq ▸ hi)
    exact hdeg_ge.trans (le_maxDeg3 (v := fun i => (addSubMap (W⁄F[X]) i).eval v) i)

end PrimitivityAndDeg

section ParallelogramAndQuadratic

open scoped Classical

private lemma quadratic_of_parallelogram {G : Type*} [AddCommGroup G] (d : G → ℤ)
    (hd0 : d 0 = 0)
    (hpar : ∀ x y : G, d (x + y) + d (x - y) = 2 * d x + 2 * d y)
    (Q P : G) (m n : ℤ) :
    d (m • Q + n • P) = m ^ 2 * d Q + m * n * (d (Q + P) - d Q - d P) + n ^ 2 * d P := by
  have hneg : ∀ x : G, d (-x) = d x := fun x => by
    have := hpar 0 x
    rw [zero_add, zero_sub, hd0] at this
    linarith
  have h_nat : ∀ x y : G, ∀ k : ℕ,
      d ((k : ℤ) • x + y) = (k : ℤ) ^ 2 * d x + (k : ℤ) * (d (x + y) - d x - d y) + d y := by
    intro x y k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simp
      · simp; ring
      · have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have h1 : ((k + 2 : ℕ) : ℤ) • x + y = ((k + 1 : ℕ) : ℤ) • x + y + x := by
          rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
            add_zsmul, one_zsmul]; abel
        have h2 : (k : ℤ) • x + y = ((k + 1 : ℕ) : ℤ) • x + y - x := by
          rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
            add_zsmul, one_zsmul]; abel
        have hp := hpar (((k + 1 : ℕ) : ℤ) • x + y) x
        rw [← h1, ← h2] at hp
        have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        have hcast2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
        rw [hcast1] at hk1
        rw [hcast1, hcast2] at hp
        rw [hcast2]
        linarith [hk0, hk1, hp]
  have h_int : ∀ x y : G, ∀ k : ℤ,
      d (k • x + y) = k ^ 2 * d x + k * (d (x + y) - d x - d y) + d y := by
    intro x y k
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      exact h_nat x y k
    · have hk' : 0 ≤ -k := by omega
      lift -k to ℕ using hk' with m hm
      have hkm : k = -(m : ℤ) := by omega
      rw [hkm, neg_zsmul]
      have heq : -((m : ℤ) • x) + y = -((m : ℤ) • x + (-y)) := by abel
      rw [heq, hneg, h_nat x (-y) m, hneg]
      have hxy := hpar x y
      rw [sub_eq_add_neg] at hxy
      have hsub : d (x + -y) - d x - d y = -(d (x + y) - d x - d y) := by linarith [hxy]
      rw [hsub]
      ring
  have h1 := h_int Q (n • P) m
  have h2 : d (Q + n • P) = n ^ 2 * d P + n * (d (P + Q) - d P - d Q) + d Q := by
    rw [add_comm Q (n • P)]
    exact h_int P Q n
  have h3 : d (n • P) = n ^ 2 * d P := by
    have := h_int P 0 n
    rw [add_zero, add_zero, hd0] at this
    linarith
  rw [add_comm P Q] at h2
  rw [h1, h2, h3]
  ring

end ParallelogramAndQuadratic

section FunctionFieldPoints

open scoped Classical

private noncomputable def quadExtAlgMap {F : Type*} [Field F] (W : Affine F) :
    F[X] →+* QuadExt W :=
  (algebraMap (RatFunc F) (QuadExt W)).comp (algebraMap F[X] (RatFunc F))

local instance quadExtFact {F : Type*} [Field F] (W : Affine F) :
    Fact (Irreducible (X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W)))) :=
  ⟨irreducible_Y_sq_sub_curvePoly W⟩

private lemma quadExtAlgMap_injective {F : Type*} [Field F] (W : Affine F) :
    Function.Injective (quadExtAlgMap W) :=
  (RingHom.injective (algebraMap (RatFunc F) (QuadExt W))).comp
    (RatFunc.algebraMap_injective F)

private noncomputable def sigmaHom {F : Type*} [Field F] (W : Affine F) :
    QuadExt W →+* QuadExt W :=
  AdjoinRoot.lift (algebraMap (RatFunc F) (QuadExt W))
    (-AdjoinRoot.root _) (by
      have hroot := AdjoinRoot.eval₂_root (X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W)))
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at hroot
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq]
      exact hroot)

private lemma sigmaHom_root {F : Type*} [Field F] (W : Affine F) :
    sigmaHom W (AdjoinRoot.root _) = -AdjoinRoot.root _ := by
  simp [sigmaHom]

private lemma sigmaHom_algebraMap {F : Type*} [Field F] (W : Affine F) (r : RatFunc F) :
    sigmaHom W (algebraMap (RatFunc F) (QuadExt W) r) = algebraMap (RatFunc F) (QuadExt W) r := by
  simp [sigmaHom]

private lemma sigmaHom_fixed {F : Type*} [Field F] (W : Affine F) (hF : ringChar F ≠ 2)
    {x : QuadExt W} (hx : sigmaHom W x = x) :
    ∃ r : RatFunc F, x = algebraMap (RatFunc F) (QuadExt W) r := by
  let p : (RatFunc F)[X] := X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W))
  have hp_monic : p.Monic := by
    unfold p; exact monic_X_pow_sub_C _ (by norm_num)
  have hdeg_p : p.natDegree = 2 := by
    unfold p; compute_degree!
  have hp_ne_one : p ≠ 1 := by
    intro h1
    have := congrArg natDegree h1
    rw [hdeg_p, natDegree_one] at this
    omega
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    have hq_eq : AdjoinRoot.mk p q = AdjoinRoot.mk p (q %ₘ p) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div q p]
      simp [map_add, map_mul, AdjoinRoot.mk_self]
    have hdeg_mod : (q %ₘ p).natDegree ≤ 1 := by
      have hlt : (q %ₘ p).natDegree < p.natDegree :=
        Polynomial.natDegree_modByMonic_lt q hp_monic hp_ne_one
      omega
    have hmod_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_mod
    let a : RatFunc F := (q %ₘ p).coeff 0
    let b : RatFunc F := (q %ₘ p).coeff 1
    have hx_repr : AdjoinRoot.mk p q =
        algebraMap (RatFunc F) (QuadExt W) a +
          algebraMap (RatFunc F) (QuadExt W) b * AdjoinRoot.root p := by
      rw [hq_eq]
      conv_lhs => rw [hmod_eq]
      simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change algebraMap (RatFunc F) (QuadExt W) b * AdjoinRoot.root p +
          algebraMap (RatFunc F) (QuadExt W) a = _
      ring
    rw [hx_repr] at hx ⊢
    rw [map_add, map_mul, sigmaHom_algebraMap, sigmaHom_algebraMap, sigmaHom_root] at hx
    have h2b : (2 : QuadExt W) * algebraMap (RatFunc F) (QuadExt W) b * AdjoinRoot.root p = 0 := by
      linear_combination -hx
    have h2 : (2 : QuadExt W) ≠ 0 := by
      have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
      intro h0
      apply h2F
      have h2_eq : quadExtAlgMap W (C (2 : F)) = (2 : QuadExt W) := by
        rw [map_ofNat C 2, map_ofNat (quadExtAlgMap W) 2]
      rw [← h2_eq, ← map_zero (quadExtAlgMap W)] at h0
      exact C_eq_zero.mp (quadExtAlgMap_injective W h0)
    have hroot_nz : AdjoinRoot.root p ≠ 0 := by
      intro hr0
      have hsq : (AdjoinRoot.root p) ^ 2 = algebraMap (RatFunc F) (QuadExt W)
          (algebraMap F[X] (RatFunc F) (curvePoly W)) := by
        have h := AdjoinRoot.eval₂_root p
        simp only [p, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
        exact h
      rw [hr0, zero_pow two_ne_zero] at hsq
      have : quadExtAlgMap W (curvePoly W) = 0 := hsq.symm
      exact curvePoly_ne_zero W ((quadExtAlgMap_injective W) (by simpa using this))
    have hb0 : algebraMap (RatFunc F) (QuadExt W) b = 0 := by
      rcases mul_eq_zero.mp h2b with h2b' | hr
      · rcases mul_eq_zero.mp h2b' with h2' | hb'
        · exact absurd h2' h2
        · exact hb'
      · exact absurd hr hroot_nz
    rw [hb0, zero_mul, add_zero]
    exact ⟨a, rfl⟩

private noncomputable def WExt {F : Type*} [Field F] (W : Affine F) :
    Affine (QuadExt W) :=
  W⁄(QuadExt W)

private lemma WExt_isElliptic {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] :
    (WExt W).IsElliptic := by
  change (W⁄(QuadExt W)).IsElliptic
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  exact W.isUnit_Δ.map _

private lemma WExt_isCharNeTwoNF {F : Type*} [Field F] (W : Affine F) [W.IsCharNeTwoNF] :
    (WExt W).IsCharNeTwoNF :=
  ⟨by simp [WExt], by simp [WExt]⟩

private noncomputable def sigmaAlgHom {F : Type*} [Field F] (W : Affine F) :
    QuadExt W →ₐ[F] QuadExt W where
  toRingHom := sigmaHom W
  commutes' c := by
    change sigmaHom W (quadExtAlgMap W (C c)) = quadExtAlgMap W (C c)
    exact sigmaHom_algebraMap W (RatFunc.C c)

private noncomputable def ptP {F : Type*} [Field F] (W : Affine F) [W.IsElliptic]
    [W.IsCharNeTwoNF] : (WExt W).Point :=
  letI := WExt_isElliptic W
  let x : QuadExt W := algebraMap (RatFunc F) (QuadExt W) RatFunc.X
  let y : QuadExt W := AdjoinRoot.root _
  have heq : (WExt W).Equation x y := by
    rw [Affine.equation_iff]
    have ha₁ : (WExt W).a₁ = 0 := (WExt_isCharNeTwoNF W).a₁
    have ha₃ : (WExt W).a₃ = 0 := (WExt_isCharNeTwoNF W).a₃
    rw [ha₁, ha₃]
    have hroot := AdjoinRoot.eval₂_root (X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W)))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hroot
    have hpoly : algebraMap (RatFunc F) (QuadExt W) (algebraMap F[X] (RatFunc F) (curvePoly W)) =
        x ^ 3 + (WExt W).a₂ * x ^ 2 + (WExt W).a₄ * x + (WExt W).a₆ := by
      simp only [curvePoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X]
      rfl
    change y ^ 2 + 0 * x * y + 0 * y =
      x ^ 3 + (WExt W).a₂ * x ^ 2 + (WExt W).a₄ * x + (WExt W).a₆
    simp only [zero_mul, add_zero]
    rw [← hpoly]
    exact hroot
  Affine.Point.some _ _ ((WExt W).equation_iff_nonsingular.mp heq)

private noncomputable def ptQ {F : Type*} [Field F] [Fintype F] (W : Affine F) [W.IsElliptic]
    [W.IsCharNeTwoNF] : (WExt W).Point :=
  Affine.Point.map (FiniteField.frobeniusAlgHom F (QuadExt W)) (ptP W)

private lemma ptP_eq {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    ∃ h, ptP W = Affine.Point.some (algebraMap (RatFunc F) (QuadExt W) RatFunc.X)
      (AdjoinRoot.root _) h :=
  ⟨_, rfl⟩

private lemma ptQ_eq {F : Type*} [Field F] [Fintype F] (W : Affine F) [W.IsElliptic]
    [W.IsCharNeTwoNF] :
    ∃ h, ptQ W = Affine.Point.some
      ((algebraMap (RatFunc F) (QuadExt W) RatFunc.X) ^ Fintype.card F)
      ((AdjoinRoot.root (X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W)))) ^ Fintype.card F)
      h := by
  obtain ⟨hP, hP_eq⟩ := ptP_eq W
  have hmap : ptQ W = Affine.Point.map (FiniteField.frobeniusAlgHom F (QuadExt W))
      (Affine.Point.some (algebraMap (RatFunc F) (QuadExt W) RatFunc.X) (AdjoinRoot.root _) hP) := by
    rw [ptQ, hP_eq]
    rfl
  erw [Affine.Point.map_some] at hmap
  simp only [FiniteField.coe_frobeniusAlgHom] at hmap
  exact ⟨_, hmap⟩

private noncomputable def xRat {F : Type*} [Field F] (W : Affine F)
    (R : (WExt W).Point) : RatFunc F :=
  match R with
  | 0 => 0
  | Affine.Point.some x _ _ =>
    if h : ∃ r : RatFunc F, x = algebraMap (RatFunc F) (QuadExt W) r then h.choose else 0

private noncomputable def dPt {F : Type*} [Field F] (W : Affine F)
    (R : (WExt W).Point) : ℕ :=
  match R with
  | 0 => 0
  | Affine.Point.some _ _ _ => rfDeg (xRat W R)

private lemma dPt_zero {F : Type*} [Field F] (W : Affine F) : dPt W 0 = 0 := rfl

private lemma dPt_neg {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF]
    (R : (WExt W).Point) : dPt W (-R) = dPt W R := by
  rcases R with _ | ⟨x, y, h⟩
  · exact congrArg (dPt W) (by simp : -(0 : (WExt W).Point) = 0)
  · rw [Affine.Point.neg_some]
    rfl

private lemma card_odd_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : Fintype.card F % 2 = 1 :=
  FiniteField.odd_card_of_char_ne_two hF

private lemma map_sigma_mem_closure {F : Type*} [Field F] [Fintype F] (W : Affine F)
    [W.IsElliptic] [W.IsCharNeTwoNF] (hF : ringChar F ≠ 2)
    {R : (WExt W).Point} (hR : R ∈ AddSubgroup.closure ({ptQ W, ptP W} : Set (WExt W).Point)) :
    Affine.Point.map (sigmaAlgHom W) R = -R := by
  induction hR using AddSubgroup.closure_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · obtain ⟨hQ, hQ_eq⟩ := ptQ_eq W
      rw [hQ_eq]
      erw [Affine.Point.map_some, Affine.Point.neg_some]
      congr 1
      · change sigmaHom W ((algebraMap (RatFunc F) (QuadExt W) RatFunc.X) ^ Fintype.card F) =
          (algebraMap (RatFunc F) (QuadExt W) RatFunc.X) ^ Fintype.card F
        rw [map_pow, sigmaHom_algebraMap]
      · change sigmaHom W ((AdjoinRoot.root _) ^ Fintype.card F) =
          (WExt W).negY _ ((AdjoinRoot.root _) ^ Fintype.card F)
        rw [Affine.negY, (WExt_isCharNeTwoNF W).a₁, (WExt_isCharNeTwoNF W).a₃]
        rw [map_pow, sigmaHom_root, Odd.neg_pow (Nat.odd_iff.mpr (card_odd_of_ringChar_ne_two hF))]
        ring
    · obtain ⟨hP, hP_eq⟩ := ptP_eq W
      rw [hP_eq]
      erw [Affine.Point.map_some, Affine.Point.neg_some]
      congr 1
      · exact sigmaHom_algebraMap W RatFunc.X
      · change sigmaHom W (AdjoinRoot.root _) = (WExt W).negY _ (AdjoinRoot.root _)
        rw [Affine.negY, (WExt_isCharNeTwoNF W).a₁, (WExt_isCharNeTwoNF W).a₃, sigmaHom_root]
        ring
  | zero =>
    erw [Affine.Point.map_zero, neg_zero]
    rfl
  | add x y _ _ ihx ihy =>
    have h1 : Affine.Point.map (sigmaAlgHom W) (x + y) =
        Affine.Point.map (sigmaAlgHom W) x + Affine.Point.map (sigmaAlgHom W) y :=
      map_add _ x y
    rw [h1, ihx, ihy]
    exact (neg_add x y).symm
  | neg x _ ihx =>
    have h1 : Affine.Point.map (sigmaAlgHom W) (-x) =
        -(Affine.Point.map (sigmaAlgHom W) x) :=
      map_neg _ x
    rw [h1, ihx]
    erw [neg_neg]

private lemma xRat_some_algebraMap {F : Type*} [Field F] (W : Affine F)
    {x y : QuadExt W} {h : (WExt W).Nonsingular x y} (r : RatFunc F)
    (hr : x = algebraMap (RatFunc F) (QuadExt W) r) :
    xRat W (Affine.Point.some x y h) = r := by
  dsimp [xRat]
  have h' : ∃ r' : RatFunc F, x = algebraMap (RatFunc F) (QuadExt W) r' := ⟨r, hr⟩
  erw [dif_pos h']
  have h1 : algebraMap (RatFunc F) (QuadExt W) h'.choose = x := h'.choose_spec.symm
  exact (RingHom.injective (algebraMap (RatFunc F) (QuadExt W))) (h1.trans hr)

private lemma xRat_spec {F : Type*} [Field F] [Fintype F] (W : Affine F)
    [W.IsElliptic] [W.IsCharNeTwoNF] (hF : ringChar F ≠ 2)
    {R : (WExt W).Point} (hR : R ∈ AddSubgroup.closure ({ptQ W, ptP W} : Set (WExt W).Point))
    {x y : QuadExt W} {h : (WExt W).Nonsingular x y} (hReq : R = Affine.Point.some x y h) :
    x = algebraMap (RatFunc F) (QuadExt W) (xRat W (Affine.Point.some x y h)) := by
  have hmap := map_sigma_mem_closure W hF hR
  rw [hReq] at hmap
  erw [Affine.Point.map_some, Affine.Point.neg_some] at hmap
  have hxeq : sigmaHom W x = x := by
    have := congrArg (fun P => P.xRep 0) hmap
    erw [Affine.Point.xRep_some, Affine.Point.xRep_some] at this
    exact this
  obtain ⟨r, hr⟩ := sigmaHom_fixed W hF hxeq
  rw [xRat_some_algebraMap W r hr]
  exact hr

private lemma eval_addSubMap_smul {K : Type*} [Field K] (W : Affine K) (i : Fin 3)
    (c : K) (v : Fin 3 → K) :
    (addSubMap W i).eval (c • v) = c ^ 2 * (addSubMap W i).eval v := by
  fin_cases i <;> simp [addSubMap] <;> ring

private lemma zero_add_point {K : Type*} [Field K] (W : Affine K) (P : W.Point) :
    Affine.Point.zero + P = P := by
  rw [← Affine.Point.zero_def, zero_add]

private lemma zero_sub_point {K : Type*} [Field K] (W : Affine K) (P : W.Point) :
    Affine.Point.zero - P = -P := by
  rw [← Affine.Point.zero_def, zero_sub]

private lemma add_zero_point {K : Type*} [Field K] (W : Affine K) (P : W.Point) :
    P + Affine.Point.zero = P := by
  rw [← Affine.Point.zero_def, add_zero]

private lemma sub_zero_point {K : Type*} [Field K] (W : Affine K) (P : W.Point) :
    P - Affine.Point.zero = P := by
  rw [← Affine.Point.zero_def, sub_zero]

private lemma dPt_parallelogram {F : Type*} [Field F] [Fintype F] (W : Affine F)
    [W.IsElliptic] [W.IsCharNeTwoNF] (hF : ringChar F ≠ 2)
    {R₁ R₂ : (WExt W).Point}
    (hR₁ : R₁ ∈ AddSubgroup.closure ({ptQ W, ptP W} : Set (WExt W).Point))
    (hR₂ : R₂ ∈ AddSubgroup.closure ({ptQ W, ptP W} : Set (WExt W).Point)) :
    dPt W (R₁ + R₂) + dPt W (R₁ - R₂) = 2 * dPt W R₁ + 2 * dPt W R₂ := by
  have hExtEll := WExt_isElliptic W
  have hExtNF := WExt_isCharNeTwoNF W
  rcases R₁ with _ | ⟨x₁, y₁, h₁⟩
  · erw [zero_add_point, zero_sub_point, dPt_neg, dPt_zero]
    ring
  · rcases R₂ with _ | ⟨x₂, y₂, h₂⟩
    · erw [add_zero_point, sub_zero_point, dPt_zero]
      ring
    · have hx₁ : x₁ = algebraMap (RatFunc F) (QuadExt W) (xRat W (Affine.Point.some x₁ y₁ h₁)) :=
        xRat_spec W hF hR₁ rfl
      have hx₂ : x₂ = algebraMap (RatFunc F) (QuadExt W) (xRat W (Affine.Point.some x₂ y₂ h₂)) :=
        xRat_spec W hF hR₂ rfl
      set r₁ := xRat W (Affine.Point.some x₁ y₁ h₁)
      set r₂ := xRat W (Affine.Point.some x₂ y₂ h₂)
      let v : Fin 3 → F[X] :=
        ![r₁.num * r₂.num, r₁.num * r₂.denom + r₂.num * r₁.denom, r₁.denom * r₂.denom]
      have hv_prim : IsPrimitive3 v :=
        isPrimitive3_pair (RatFunc.isCoprime_num_denom r₁) (RatFunc.isCoprime_num_denom r₂)
      have hv_nz : v ≠ 0 := by
        intro h0
        have := congrFun h0 2
        simp only [v, Matrix.cons_val_two] at this
        exact absurd this (mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂))
      have hv_deg : maxDeg3 v = dPt W (Affine.Point.some x₁ y₁ h₁) +
          dPt W (Affine.Point.some x₂ y₂ h₂) := by
        change maxDeg3 v = rfDeg r₁ + rfDeg r₂
        exact maxDeg3_pair r₁ r₂
      let w : Fin 3 → F[X] := fun i => (addSubMap (W⁄F[X]) i).eval v
      have hw_prim : IsPrimitive3 w := isPrimitive3_addSubMap W hv_prim
      have hw_nz : w ≠ 0 := by
        intro h0
        have : IsUnit (0 : F[X]) := hw_prim 0 (fun i => by rw [congrFun h0 i]; exact dvd_refl 0)
        simp at this
      have hw_deg : maxDeg3 w = 2 * maxDeg3 v := maxDeg3_addSubMap W hv_nz
      have h2K : (2 : QuadExt W) ≠ 0 := by
        have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
        intro h0
        apply h2F
        have h2_eq : quadExtAlgMap W (C (2 : F)) = (2 : QuadExt W) := by
          rw [map_ofNat C 2, map_ofNat (quadExtAlgMap W) 2]
        rw [← h2_eq, ← map_zero (quadExtAlgMap W)] at h0
        exact C_eq_zero.mp (quadExtAlgMap_injective W h0)
      obtain ⟨c, hc, haddSub⟩ := addSubMap_sym2x (WExt W) h2K
        (Affine.Point.some x₁ y₁ h₁) (Affine.Point.some x₂ y₂ h₂)
      set R₃ := Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
      set R₄ := Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂
      have hR₃ : R₃ ∈ AddSubgroup.closure ({ptQ W, ptP W} : Set (WExt W).Point) :=
        AddSubgroup.add_mem _ hR₁ hR₂
      have hR₄ : R₄ ∈ AddSubgroup.closure ({ptQ W, ptP W} : Set (WExt W).Point) :=
        AddSubgroup.sub_mem _ hR₁ hR₂
      have h_sym_v : (Affine.Point.some x₁ y₁ h₁).sym2x (Affine.Point.some x₂ y₂ h₂) =
          (quadExtAlgMap W (r₁.denom * r₂.denom))⁻¹ • (fun i => quadExtAlgMap W (v i)) := by
        have hd₁ : quadExtAlgMap W r₁.denom ≠ 0 :=
          fun h0 => RatFunc.denom_ne_zero r₁ (quadExtAlgMap_injective W (by simpa using h0))
        have hd₂ : quadExtAlgMap W r₂.denom ≠ 0 :=
          fun h0 => RatFunc.denom_ne_zero r₂ (quadExtAlgMap_injective W (by simpa using h0))
        have hx₁' : x₁ = quadExtAlgMap W r₁.num / quadExtAlgMap W r₁.denom := by
          conv_lhs => rw [hx₁, ← RatFunc.num_div_denom r₁]
          rw [map_div₀]; rfl
        have hx₂' : x₂ = quadExtAlgMap W r₂.num / quadExtAlgMap W r₂.denom := by
          conv_lhs => rw [hx₂, ← RatFunc.num_div_denom r₂]
          rw [map_div₀]; rfl
        ext i; fin_cases i <;>
          simp [Affine.Point.sym2x_some_some, v, hx₁', hx₂', map_mul, map_add] <;>
          field_simp
      have hw_map : (fun i => (addSubMap (WExt W) i).eval
          ((Affine.Point.some x₁ y₁ h₁).sym2x (Affine.Point.some x₂ y₂ h₂))) =
          ((quadExtAlgMap W (r₁.denom * r₂.denom))⁻¹ ^ 2) • (fun i => quadExtAlgMap W (w i)) := by
        rw [h_sym_v]
        ext i
        rw [eval_addSubMap_smul]
        congr 1
        fin_cases i <;> dsimp
        · conv_rhs => rw [show w 0 = (addSubMap (W⁄F[X]) 0).eval v from rfl,
            eval_addSubMap_baseChange_0]
          simp only [addSubMap, Fin.isValue, Matrix.cons_val_zero,
            MvPolynomial.eval_C, MvPolynomial.eval_X, map_sub, map_pow, map_mul]
          have hb4 : (WExt W).b₄ = quadExtAlgMap W (C W.b₄) := by
            simp [WExt, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄, quadExtAlgMap]; rfl
          have hb6 : (WExt W).b₆ = quadExtAlgMap W (C W.b₆) := by
            simp [WExt, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆, quadExtAlgMap]; rfl
          have hb8 : (WExt W).b₈ = quadExtAlgMap W (C W.b₈) := by
            simp [WExt, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₈, quadExtAlgMap]; rfl
          rw [hb4, hb6, hb8]
        · conv_rhs => rw [show w 1 = (addSubMap (W⁄F[X]) 1).eval v from rfl,
            eval_addSubMap_baseChange_1]
          simp only [addSubMap, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            MvPolynomial.eval_C, MvPolynomial.eval_X, map_add, map_mul, map_pow]
          have hb2 : (WExt W).b₂ = quadExtAlgMap W (C W.b₂) := by
            simp [WExt, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, quadExtAlgMap]; rfl
          have hb4 : (WExt W).b₄ = quadExtAlgMap W (C W.b₄) := by
            simp [WExt, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄, quadExtAlgMap]; rfl
          have hb6 : (WExt W).b₆ = quadExtAlgMap W (C W.b₆) := by
            simp [WExt, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆, quadExtAlgMap]; rfl
          rw [hb2, hb4, hb6,
            show (2 : QuadExt W) = quadExtAlgMap W (C 2) from by
              rw [map_ofNat C 2, map_ofNat (quadExtAlgMap W) 2]]
        · conv_rhs => rw [show w 2 = (addSubMap (W⁄F[X]) 2).eval v from rfl,
            eval_addSubMap_baseChange_2]
          change (MvPolynomial.X 1 ^ 2 - MvPolynomial.C (4 : QuadExt W) * MvPolynomial.X 0 * MvPolynomial.X 2 :
            MvPolynomial (Fin 3) (QuadExt W)).eval (fun i => quadExtAlgMap W (v i)) =
            quadExtAlgMap W (v 1 ^ 2 - C 4 * v 0 * v 2)
          simp only [MvPolynomial.eval_X, MvPolynomial.eval_C, map_sub, map_pow, map_mul]
          rw [show (4 : QuadExt W) = quadExtAlgMap W (C 4) from by
            rw [map_ofNat C 4, map_ofNat (quadExtAlgMap W) 4]]
      have h_finish : ∀ (v' : Fin 3 → F[X]) (d' : QuadExt W),
          IsPrimitive3 v' → v' ≠ 0 → d' ≠ 0 →
          maxDeg3 v' = dPt W R₃ + dPt W R₄ →
          R₃.sym2x R₄ = d'⁻¹ • (fun i => quadExtAlgMap W (v' i)) →
          dPt W R₃ + dPt W R₄ = 2 * dPt W (Affine.Point.some x₁ y₁ h₁) +
            2 * dPt W (Affine.Point.some x₂ y₂ h₂) := by
        intro v' d' hv'_prim hv'_nz hd'_nz hv'_deg hsym'
        have hd12 : quadExtAlgMap W (r₁.denom * r₂.denom) ≠ 0 :=
          fun h0 => mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)
            (quadExtAlgMap_injective W (by simpa using h0))
        have hrel : (fun i => quadExtAlgMap W (w i)) =
            (quadExtAlgMap W (r₁.denom * r₂.denom) ^ 2 * c * d'⁻¹) •
              (fun i => quadExtAlgMap W (v' i)) := by
          have h1 := hw_map.symm.trans haddSub
          rw [hsym', smul_smul] at h1
          ext i
          have hi := congrFun h1 i
          simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
          calc quadExtAlgMap W (w i)
              = quadExtAlgMap W (r₁.denom * r₂.denom) ^ 2 *
                  ((quadExtAlgMap W (r₁.denom * r₂.denom))⁻¹ ^ 2 * quadExtAlgMap W (w i)) := by
                field_simp
            _ = quadExtAlgMap W (r₁.denom * r₂.denom) ^ 2 * (c * d'⁻¹ * quadExtAlgMap W (v' i)) := by
                rw [hi]
            _ = quadExtAlgMap W (r₁.denom * r₂.denom) ^ 2 * c * d'⁻¹ * quadExtAlgMap W (v' i) := by
                ring
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv'_nz
        have hwi₀ : w i₀ ≠ 0 := by
          intro hw0
          have hi := congrFun hrel i₀
          simp only [Pi.smul_apply, smul_eq_mul, hw0, map_zero] at hi
          have hc' : quadExtAlgMap W (r₁.denom * r₂.denom) ^ 2 * c * d'⁻¹ ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd12) hc) (inv_ne_zero hd'_nz)
          rcases mul_eq_zero.mp hi.symm with h0 | h0
          · exact hc' h0
          · exact hi₀ (quadExtAlgMap_injective W (by simpa using h0))
        have hscale : v' i₀ • w = w i₀ • v' := by
          funext i
          apply quadExtAlgMap_injective W
          have hi := congrFun hrel i
          have hi0 := congrFun hrel i₀
          simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hi hi0 ⊢
          rw [hi, hi0]
          ring
        have hdeg_eq := maxDeg3_eq_of_isPrimitive3 hw_prim hv'_prim hw_nz hv'_nz hi₀ hwi₀ hscale
        rw [hv'_deg, hw_deg, hv_deg] at hdeg_eq
        rw [hdeg_eq.symm]
        ring
      cases hR₃_eq : R₃ with
      | zero =>
        cases hR₄_eq : R₄ with
        | zero =>
          have hres := h_finish ![1, 0, 0] 1 isPrimitive3_unit (by simp) one_ne_zero
            (by rw [hR₃_eq, hR₄_eq]; dsimp [dPt]; rw [maxDeg3_unit])
            (by rw [hR₃_eq, hR₄_eq]; erw [Affine.Point.sym2x_zero_zero]; ext i; fin_cases i <;> simp)
          rw [hR₃_eq, hR₄_eq] at hres
          exact hres
        | some x₄ y₄ h₄ =>
          have hx₄ := xRat_spec W hF hR₄ hR₄_eq
          set r₄ := xRat W (Affine.Point.some x₄ y₄ h₄)
          have hr₄_eq : x₄ = quadExtAlgMap W r₄.num / quadExtAlgMap W r₄.denom := by
            conv_lhs => rw [hx₄, ← RatFunc.num_div_denom r₄]
            rw [map_div₀]; rfl
          have hd₄ : quadExtAlgMap W r₄.denom ≠ 0 :=
            fun h0 => RatFunc.denom_ne_zero r₄ (quadExtAlgMap_injective W (by simpa using h0))
          have hres := h_finish ![r₄.num, r₄.denom, 0] (quadExtAlgMap W r₄.denom)
            (isPrimitive3_single (RatFunc.isCoprime_num_denom r₄))
            (fun h0 => RatFunc.denom_ne_zero r₄ (by simpa using congrFun h0 1))
            hd₄ (by rw [hR₃_eq, hR₄_eq]; dsimp [dPt]; rw [maxDeg3_single, zero_add]) (by
              rw [hR₃_eq, hR₄_eq]
              erw [Affine.Point.sym2x_comm, Affine.Point.sym2x_some_zero]
              ext i; fin_cases i <;> simp [hr₄_eq] <;> field_simp)
          rw [hR₃_eq, hR₄_eq] at hres
          exact hres
      | some x₃ y₃ h₃ =>
        cases hR₄_eq : R₄ with
        | zero =>
          have hx₃ := xRat_spec W hF hR₃ hR₃_eq
          set r₃ := xRat W (Affine.Point.some x₃ y₃ h₃)
          have hr₃_eq : x₃ = quadExtAlgMap W r₃.num / quadExtAlgMap W r₃.denom := by
            conv_lhs => rw [hx₃, ← RatFunc.num_div_denom r₃]
            rw [map_div₀]; rfl
          have hd₃ : quadExtAlgMap W r₃.denom ≠ 0 :=
            fun h0 => RatFunc.denom_ne_zero r₃ (quadExtAlgMap_injective W (by simpa using h0))
          have hres := h_finish ![r₃.num, r₃.denom, 0] (quadExtAlgMap W r₃.denom)
            (isPrimitive3_single (RatFunc.isCoprime_num_denom r₃))
            (fun h0 => RatFunc.denom_ne_zero r₃ (by simpa using congrFun h0 1))
            hd₃ (by rw [hR₃_eq, hR₄_eq]; dsimp [dPt]; rw [maxDeg3_single]) (by
              rw [hR₃_eq, hR₄_eq]
              erw [Affine.Point.sym2x_some_zero]
              ext i; fin_cases i <;> simp [hr₃_eq] <;> field_simp)
          rw [hR₃_eq, hR₄_eq] at hres
          exact hres
        | some x₄ y₄ h₄ =>
          have hx₃ := xRat_spec W hF hR₃ hR₃_eq
          have hx₄ := xRat_spec W hF hR₄ hR₄_eq
          set r₃ := xRat W (Affine.Point.some x₃ y₃ h₃)
          set r₄ := xRat W (Affine.Point.some x₄ y₄ h₄)
          have hr₃_eq : x₃ = quadExtAlgMap W r₃.num / quadExtAlgMap W r₃.denom := by
            conv_lhs => rw [hx₃, ← RatFunc.num_div_denom r₃]
            rw [map_div₀]; rfl
          have hr₄_eq : x₄ = quadExtAlgMap W r₄.num / quadExtAlgMap W r₄.denom := by
            conv_lhs => rw [hx₄, ← RatFunc.num_div_denom r₄]
            rw [map_div₀]; rfl
          have hd₃ : quadExtAlgMap W r₃.denom ≠ 0 :=
            fun h0 => RatFunc.denom_ne_zero r₃ (quadExtAlgMap_injective W (by simpa using h0))
          have hd₄ : quadExtAlgMap W r₄.denom ≠ 0 :=
            fun h0 => RatFunc.denom_ne_zero r₄ (quadExtAlgMap_injective W (by simpa using h0))
          have hd₃₄ : quadExtAlgMap W (r₃.denom * r₄.denom) ≠ 0 :=
            fun h0 => mul_ne_zero (RatFunc.denom_ne_zero r₃) (RatFunc.denom_ne_zero r₄)
              (quadExtAlgMap_injective W (by simpa using h0))
          have hres := h_finish ![r₃.num * r₄.num, r₃.num * r₄.denom + r₄.num * r₃.denom, r₃.denom * r₄.denom]
            (quadExtAlgMap W (r₃.denom * r₄.denom))
            (isPrimitive3_pair (RatFunc.isCoprime_num_denom r₃) (RatFunc.isCoprime_num_denom r₄))
            (fun h0 => mul_ne_zero (RatFunc.denom_ne_zero r₃) (RatFunc.denom_ne_zero r₄)
              (by simpa using congrFun h0 2))
            hd₃₄ (by rw [hR₃_eq, hR₄_eq]; dsimp [dPt]; rw [maxDeg3_pair]) (by
              rw [hR₃_eq, hR₄_eq, Affine.Point.sym2x_some_some]
              ext i; fin_cases i <;> simp [hr₃_eq, hr₄_eq, map_mul, map_add] <;> field_simp)
          rw [hR₃_eq, hR₄_eq] at hres
          exact hres

private lemma dPt_P {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    dPt W (ptP W) = 1 := by
  obtain ⟨hP, hP_eq⟩ := ptP_eq W
  rw [hP_eq]
  change rfDeg (xRat W (Affine.Point.some _ _ hP)) = 1
  erw [xRat_some_algebraMap W RatFunc.X rfl]
  simp [rfDeg]

private lemma dPt_Q {F : Type*} [Field F] [Fintype F] (W : Affine F) [W.IsElliptic]
    [W.IsCharNeTwoNF] : dPt W (ptQ W) = Fintype.card F := by
  obtain ⟨hQ, hQ_eq⟩ := ptQ_eq W
  rw [hQ_eq]
  change rfDeg (xRat W (Affine.Point.some _ _ hQ)) = Fintype.card F
  erw [xRat_some_algebraMap W (RatFunc.X ^ Fintype.card F) (by rw [map_pow])]
  have hX : (RatFunc.X : RatFunc F) ^ Fintype.card F =
      algebraMap F[X] (RatFunc F) (X ^ Fintype.card F) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [hX, rfDeg, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

end FunctionFieldPoints

section PointCountAndHasse

open scoped Classical

local instance quadExtFact' {F : Type*} [Field F] (W : Affine F) :
    Fact (Irreducible (X ^ 2 - C (algebraMap F[X] (RatFunc F) (curvePoly W)))) :=
  ⟨irreducible_Y_sq_sub_curvePoly W⟩

private lemma card_sq_eq_eval {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) (a : F) :
    (Fintype.card {y : F // y ^ 2 = a} = 1 ∧ a = 0) ∨
    (Fintype.card {y : F // y ^ 2 = a} = 2 ∧ a ≠ 0 ∧ IsSquare a) ∨
    (Fintype.card {y : F // y ^ 2 = a} = 0 ∧ a ≠ 0 ∧ ¬ IsSquare a) := by
  by_cases ha : a = 0
  · left; refine ⟨?_, ha⟩
    subst ha
    have e : {y : F // y ^ 2 = 0} ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨0, by simp⟩,
        fun ⟨y, hy⟩ => by ext; exact (eq_zero_of_pow_eq_zero hy).symm, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_unit]
  · by_cases hsq : IsSquare a
    · right; left; refine ⟨?_, ha, hsq⟩
      rcases hsq with ⟨y₀, rfl⟩
      have hy₀ : y₀ ≠ 0 := by rintro rfl; simp at ha
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
      have hne : y₀ ≠ -y₀ := by
        intro h; apply hy₀; exact mul_left_cancel₀ h2 (by linear_combination h)
      have e : {y : F // y ^ 2 = y₀ * y₀} ≃ Bool :=
        { toFun := fun ⟨y, _⟩ => decide (y = y₀)
          invFun := fun b => if b then ⟨y₀, by ring⟩ else ⟨-y₀, by ring⟩
          left_inv := fun ⟨y, hy⟩ => by
            have hy' : y = y₀ ∨ y = -y₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hy)
            rcases hy' with rfl | rfl <;> simp [hne.symm]
          right_inv := fun b => by cases b <;> simp [hne.symm] }
      rw [Fintype.card_congr e, Fintype.card_bool]
    · right; right; refine ⟨?_, ha, hsq⟩
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨y, hy⟩ => hsq ⟨y, by linear_combination -hy⟩⟩

private lemma card_point_eq_sum {F : Type*} [Field F] [Fintype F]
    (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    Nat.card W.Point = 1 + ∑ c : F, Fintype.card {y : F // y ^ 2 = (curvePoly W).eval c} := by
  have e₀ : W.Point ≃ Option {xy : F × F // W.Nonsingular xy.1 xy.2} :=
    W.nonsingularPointEquiv.trans (Equiv.refl _)
  rw [Nat.card_congr e₀, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [add_comm]
  congr 1
  have e₁ : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ Σ x : F, {y : F // y ^ 2 = (curvePoly W).eval x} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, by
        have := (W.equation_iff_nonsingular).mpr h
        rw [Affine.equation_iff, W.a₁_of_isCharNeTwoNF, W.a₃_of_isCharNeTwoNF] at this
        simp only [curvePoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
        linear_combination this⟩⟩
      invFun := fun ⟨x, ⟨y, hy⟩⟩ => ⟨⟨x, y⟩, by
        rw [← W.equation_iff_nonsingular, Affine.equation_iff, W.a₁_of_isCharNeTwoNF,
          W.a₃_of_isCharNeTwoNF]
        simp only [curvePoly, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
        linear_combination hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e₁, Fintype.card_sigma]

private lemma natDegree_eq_of_dvd_of_dvd {F : Type*} [Field F] {a b : F[X]}
    (hab : a ∣ b) (hba : b ∣ a) (ha : a ≠ 0) (hb : b ≠ 0) : a.natDegree = b.natDegree :=
  le_antisymm (Polynomial.natDegree_le_of_dvd hab hb) (Polynomial.natDegree_le_of_dvd hba ha)

private lemma dPt_Q_sub_P {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    dPt W (ptQ W - ptP W) = Nat.card W.Point := by
  let hExtEll := WExt_isElliptic W
  let hExtNF := WExt_isCharNeTwoNF W
  set q := Fintype.card F
  set k := q / 2
  have hq_odd : q % 2 = 1 := card_odd_of_ringChar_ne_two hF
  have h2k1 : 2 * k + 1 = q := Nat.div_add_mod q 2 ▸ by omega
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have hq_ge3 : 3 ≤ q := by omega
  have hk_ge1 : 1 ≤ k := by omega
  let f := curvePoly W
  let num : F[X] := (f ^ k + 1) ^ 2 * f - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2
  let den : F[X] := (X ^ q - X) ^ 2
  have hden_nz : den ≠ 0 := pow_ne_zero 2 (FiniteField.X_pow_card_sub_X_ne_zero F hq_gt1)
  have hden_deg : den.natDegree = 2 * q := by
    dsimp [den]
    rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq F hq_gt1]
  have hfq : f ^ q = X ^ (3 * q) + C W.a₂ * X ^ (2 * q) + C W.a₄ * X ^ q + C W.a₆ := by
    have h1 : f ^ q = (FiniteField.frobeniusAlgHom F F[X]) f := rfl
    rw [h1]
    dsimp [f, curvePoly]
    simp only [map_add, map_mul, map_pow, FiniteField.coe_frobeniusAlgHom]
    simp only [← pow_mul]
    have hca2 : (C W.a₂) ^ q = C W.a₂ := by rw [← map_pow, FiniteField.pow_card]
    have hca4 : (C W.a₄) ^ q = C W.a₄ := by rw [← map_pow, FiniteField.pow_card]
    have hca6 : (C W.a₆) ^ q = C W.a₆ := by rw [← map_pow, FiniteField.pow_card]
    rw [hca2, hca4, hca6]
    ring
  have hnum_eq : num = X ^ (2 * q + 1) +
      (2 * f ^ (k + 1) + f + X ^ (q + 2) + 2 * C W.a₂ * X ^ (q + 1) -
        C W.a₂ * X ^ 2 - X ^ 3 + C W.a₄ * X ^ q + C W.a₆) := by
    dsimp [num]
    have hfq' : f ^ (2 * k + 1) = f ^ q := by rw [h2k1]
    have hpow : (f ^ k + 1) ^ 2 * f = f ^ q + 2 * f ^ (k + 1) + f := by
      calc (f ^ k + 1) ^ 2 * f = f ^ (2 * k + 1) + 2 * f ^ (k + 1) + f := by ring
        _ = f ^ q + 2 * f ^ (k + 1) + f := by rw [hfq']
    rw [hpow, hfq]
    ring
  have hrem_deg : (2 * f ^ (k + 1) + f + X ^ (q + 2) + 2 * C W.a₂ * X ^ (q + 1) -
      C W.a₂ * X ^ 2 - X ^ 3 + C W.a₄ * X ^ q + C W.a₆).natDegree < 2 * q + 1 := by
    have hf_deg : f.natDegree = 3 := natDegree_curvePoly W
    have hfk : (2 * f ^ (k + 1)).natDegree ≤ 3 * (k + 1) :=
      natDegree_mul_le.trans (by
        have h2d : (2 : F[X]).natDegree = 0 := natDegree_ofNat 2
        rw [h2d, zero_add, natDegree_pow, hf_deg]; ring_nf; rfl)
    have hx3 : (X ^ 3 : F[X]).natDegree ≤ 3 := by compute_degree!
    have hxq : (C W.a₄ * X ^ q).natDegree ≤ q :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_pow])
    have hxq1 : (2 * C W.a₂ * X ^ (q + 1)).natDegree ≤ q + 1 :=
      natDegree_mul_le.trans (by
        have : (2 * C W.a₂).natDegree ≤ 0 := natDegree_mul_le.trans (by
          have h2d : (2 : F[X]).natDegree = 0 := natDegree_ofNat 2
          rw [h2d, natDegree_C])
        rw [natDegree_X_pow]; omega)
    have hxq2 : (X ^ (q + 2) : F[X]).natDegree ≤ q + 2 := by rw [natDegree_X_pow]
    have hcx2 : (C W.a₂ * X ^ 2).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_pow])
    have hca6 : (C W.a₆).natDegree ≤ 0 := by simp
    have hlt_add : ∀ {a b : F[X]}, a.natDegree < 2 * q + 1 → b.natDegree < 2 * q + 1 →
        (a + b).natDegree < 2 * q + 1 := fun ha hb => (natDegree_add_le _ _).trans_lt (max_lt ha hb)
    have hlt_sub : ∀ {a b : F[X]}, a.natDegree < 2 * q + 1 → b.natDegree < 2 * q + 1 →
        (a - b).natDegree < 2 * q + 1 := fun ha hb => (natDegree_sub_le _ _).trans_lt (max_lt ha hb)
    refine hlt_add ?_ (by omega)
    refine hlt_add ?_ (by omega)
    refine hlt_sub ?_ (by omega)
    refine hlt_sub ?_ (by omega)
    refine hlt_add ?_ (by omega)
    refine hlt_add ?_ (by omega)
    refine hlt_add ?_ (by omega)
    omega
  have hnum_deg : num.natDegree = 2 * q + 1 := by
    rw [hnum_eq, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hrem_deg
  have hnum_nz : num ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hnum_deg; omega
  have hXq_ne_X : (algebraMap (RatFunc F) (QuadExt W) RatFunc.X) ^ q ≠
      algebraMap (RatFunc F) (QuadExt W) RatFunc.X := by
    intro h0
    have : quadExtAlgMap W (X ^ q - X) = 0 := by
      simp only [quadExtAlgMap, RingHom.comp_apply, map_sub, map_pow, RatFunc.algebraMap_X]
      exact sub_eq_zero.mpr h0
    exact FiniteField.X_pow_card_sub_X_ne_zero F hq_gt1 (quadExtAlgMap_injective W (by simpa using this))
  have hsub_pt : dPt W (ptQ W - ptP W) =
      rfDeg (algebraMap F[X] (RatFunc F) num / algebraMap F[X] (RatFunc F) den) := by
    let xQ := (algebraMap (RatFunc F) (QuadExt W) RatFunc.X) ^ q
    let yQ := (AdjoinRoot.root (X ^ 2 - C (algebraMap F[X] (RatFunc F) f))) ^ q
    let xP := algebraMap (RatFunc F) (QuadExt W) RatFunc.X
    let yP := AdjoinRoot.root (X ^ 2 - C (algebraMap F[X] (RatFunc F) f))
    obtain ⟨hQ, hQ_eq⟩ := ptQ_eq W
    obtain ⟨hP, hP_eq⟩ := ptP_eq W
    rw [sub_eq_add_neg, hQ_eq, hP_eq, Affine.Point.neg_some, Affine.Point.add_of_X_ne hXq_ne_X]
    dsimp [dPt]
    have h_x_eq : (WExt W).addX xQ xP ((WExt W).slope xQ xP yQ ((WExt W).negY xP yP)) =
        algebraMap (RatFunc F) (QuadExt W)
          (algebraMap F[X] (RatFunc F) num / algebraMap F[X] (RatFunc F) den) := by
      have ha₁ : (WExt W).a₁ = 0 := (WExt_isCharNeTwoNF W).a₁
      have ha₃ : (WExt W).a₃ = 0 := (WExt_isCharNeTwoNF W).a₃
      have hnegY : (WExt W).negY xP yP = -yP := by rw [Affine.negY, ha₁, ha₃]; ring
      rw [hnegY, Affine.addX, Affine.slope_of_X_ne hXq_ne_X, ha₁]
      have hyP2 : yP ^ 2 = quadExtAlgMap W f := by
        have h := AdjoinRoot.eval₂_root (X ^ 2 - C (algebraMap F[X] (RatFunc F) f))
        simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
        exact h
      have hyQ : yQ = quadExtAlgMap W (f ^ k) * yP := by
        dsimp [yQ]
        rw [← h2k1, pow_add, pow_one, pow_mul, hyP2, map_pow]
      have hden_K : quadExtAlgMap W den = (xQ - xP) ^ 2 := by
        dsimp [den, quadExtAlgMap, xQ, xP]
        simp [map_pow, map_sub, RatFunc.algebraMap_X]
      have hnum_K : quadExtAlgMap W num =
          (quadExtAlgMap W (f ^ k) + 1) ^ 2 * quadExtAlgMap W f -
            ((WExt W).a₂ + xQ + xP) * (xQ - xP) ^ 2 := by
        dsimp [num, quadExtAlgMap, xQ, xP]
        have ha2 : quadExtAlgMap W (C W.a₂) = (WExt W).a₂ := rfl
        simp only [map_sub, map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_X]
        erw [ha2]
      have h_denom_nz : xQ - xP ≠ 0 := sub_ne_zero.mpr hXq_ne_X
      rw [map_div₀]
      change _ = quadExtAlgMap W num / quadExtAlgMap W den
      rw [hnum_K, hden_K, hyQ]
      simp only [zero_mul, add_zero]
      rw [sub_neg_eq_add, div_pow, sub_sub, sub_sub]
      rw [div_sub' (pow_ne_zero 2 h_denom_nz), div_eq_div_iff (pow_ne_zero 2 h_denom_nz) (pow_ne_zero 2 h_denom_nz)]
      generalize quadExtAlgMap W (f ^ k) = A
      generalize (WExt W).a₂ = a2
      calc ((A * yP + yP) ^ 2 - (xQ - xP) ^ 2 * (a2 + (xQ + xP))) * (xQ - xP) ^ 2
          = ((A + 1) ^ 2 * yP ^ 2 - (a2 + xQ + xP) * (xQ - xP) ^ 2) * (xQ - xP) ^ 2 := by ring
        _ = ((A + 1) ^ 2 * quadExtAlgMap W f - (a2 + xQ + xP) * (xQ - xP) ^ 2) * (xQ - xP) ^ 2 := by
            rw [hyP2]
    dsimp [dPt, xRat]
    have hex : ∃ r : RatFunc F,
        (WExt W).addX xQ xP ((WExt W).slope xQ xP yQ ((WExt W).negY xP yP)) =
          algebraMap (RatFunc F) (QuadExt W) r := ⟨_, h_x_eq⟩
    erw [dif_pos hex]
    have h1 : algebraMap (RatFunc F) (QuadExt W) hex.choose =
        (WExt W).addX xQ xP ((WExt W).slope xQ xP yQ ((WExt W).negY xP yP)) :=
      hex.choose_spec.symm
    exact congrArg rfDeg ((RingHom.injective (algebraMap (RatFunc F) (QuadExt W))) (h1.trans h_x_eq))
  rw [hsub_pt]
  let m : F → ℕ := fun c => Fintype.card {y : F // y ^ 2 = f.eval c}
  let g : F[X] := ∏ c : F, (X - C c) ^ (2 - m c)
  let v : F[X] := ∏ c : F, (X - C c) ^ m c
  have hm_le : ∀ c : F, m c ≤ 2 := fun c => by
    rcases card_sq_eq_eval hF (f.eval c) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp [m] <;> omega
  have hprod_X_sub_C : ∏ c : F, (X - C c) = X ^ q - X := by
    have hmonic : (X ^ q - X : F[X]).Monic :=
      (monic_X_pow q).sub_of_left (degree_lt_degree (by simpa [natDegree_X_pow] using hq_gt1))
    have hsplits : Splits (X ^ q - X : F[X]) := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X]
      simp [FiniteField.X_pow_card_sub_X_natDegree_eq F hq_gt1, q]
    have hprod := hsplits.eq_prod_roots_of_monic hmonic
    rw [FiniteField.roots_X_pow_card_sub_X] at hprod
    rw [Finset.prod_eq_multiset_prod]
    exact hprod.symm
  have hgv_eq : g * v = den := by
    dsimp [g, v, den]
    rw [← Finset.prod_mul_distrib]
    have h2 : ∀ c : F, (X - C c) ^ (2 - m c) * (X - C c) ^ m c = (X - C c) ^ 2 := fun c => by
      rw [← pow_add, Nat.sub_add_cancel (hm_le c)]
    simp_rw [h2, Finset.prod_pow, hprod_X_sub_C]
  have hcop_lin : ∀ c₁ c₂ : F, c₁ ≠ c₂ → IsCoprime (X - C c₁) (X - C c₂) := fun c₁ c₂ hne => by
    refine ⟨-C (c₁ - c₂)⁻¹, C (c₁ - c₂)⁻¹, ?_⟩
    have hne' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    calc -C (c₁ - c₂)⁻¹ * (X - C c₁) + C (c₁ - c₂)⁻¹ * (X - C c₂)
        = C ((c₁ - c₂)⁻¹ * (c₁ - c₂)) := by simp only [map_sub, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
  have hdiv_lin : ∀ c : F, (X - C c) ^ (2 - m c) ∣ num := fun c => by
    have hXc_den : (X - C c) ∣ (X ^ q - X) := by
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]
    rcases card_sq_eq_eval hF (f.eval c) with ⟨hm1, hfc0⟩ | ⟨hm2, hfc0, hsq⟩ | ⟨hm0, hfc0, hnsq⟩
    · rw [show 2 - m c = 1 from by dsimp [m]; rw [hm1], pow_one]
      have h1 : (X - C c) ∣ f := dvd_iff_isRoot.mpr hfc0
      have hXc2 : (X - C c) ∣ (X ^ q - X) ^ 2 := dvd_trans hXc_den (dvd_pow_self _ two_ne_zero)
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hXc2 _)
    · rw [show 2 - m c = 0 from by dsimp [m]; rw [hm2], pow_zero]
      exact one_dvd _
    · rw [show 2 - m c = 2 from by dsimp [m]; rw [hm0]]
      have hfk : (f.eval c) ^ k = -1 := by
        rcases FiniteField.pow_dichotomy hF hfc0 with h1 | h1
        · exact absurd ((FiniteField.isSquare_iff hF hfc0).mpr h1) hnsq
        · exact h1
      have h1 : (X - C c) ∣ (f ^ k + 1) := by
        rw [dvd_iff_isRoot, IsRoot, eval_add, eval_pow, eval_one, hfk, neg_add_cancel]
      exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXc_den 2) _)
  have hg_dvd : g ∣ num := by
    dsimp [g]
    refine Finset.prod_dvd_of_coprime ?_ (fun c _ => hdiv_lin c)
    intro c₁ _ c₂ _ hne
    exact (hcop_lin c₁ c₂ hne).pow
  obtain ⟨u, hu_eq⟩ := hg_dvd
  have hcop_uv : IsCoprime u v := by
    dsimp [v]
    refine IsCoprime.prod_right fun c _ => ?_
    by_cases hmc : m c = 0
    · rw [hmc, pow_zero]; exact isCoprime_one_right
    · refine IsCoprime.pow_right ?_
      by_contra hnc
      have hcu : (X - C c) ∣ u := by
        by_contra hndvd
        exact hnc ((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hndvd).symm
      have hXc_den : (X - C c) ∣ (X ^ q - X) := by
        rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]
      have hprod_dvd : (X - C c) ^ (2 - m c + 1) ∣ num := by
        have hg_c : (X - C c) ^ (2 - m c) ∣ g :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
        rw [hu_eq, pow_succ]
        exact mul_dvd_mul hg_c hcu
      rcases card_sq_eq_eval hF (f.eval c) with ⟨hm1, hfc0⟩ | ⟨hm2, hfc0, hsq⟩ | ⟨hm0, _, _⟩
      · have h2dvd : (X - C c) ^ 2 ∣ num := by
          simpa [m, hm1] using hprod_dvd
        have h2dvd' : (X - C c) ^ 2 ∣ (f ^ k + 1) ^ 2 * f := by
          have hden2 : (X - C c) ^ 2 ∣ (X ^ q - X) ^ 2 := pow_dvd_pow_of_dvd hXc_den 2
          have := dvd_add h2dvd (dvd_mul_of_dvd_right hden2 (C W.a₂ + X ^ q + X))
          simpa [num] using this
        have hcop_fk : IsCoprime ((X - C c) ^ 2) ((f ^ k + 1) ^ 2) := by
          refine IsCoprime.pow ?_
          refine (Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr ?_
          intro hdvd
          have hroot := dvd_iff_isRoot.mp hdvd
          simp only [IsRoot, eval_add, eval_pow, eval_one, hfc0, zero_pow (by omega : k ≠ 0),
            zero_add, one_ne_zero] at hroot
        have hf2 : (X - C c) ^ 2 ∣ f := hcop_fk.dvd_of_dvd_mul_left h2dvd'
        have hf_deriv : f.derivative.eval c = 0 := by
          rcases hf2 with ⟨p, hp⟩
          simp [hp, pow_two, mul_assoc, derivative_mul]
        have hns : W.Nonsingular c 0 := by
          rw [← W.equation_iff_nonsingular, Affine.equation_iff, W.a₁_of_isCharNeTwoNF,
            W.a₃_of_isCharNeTwoNF]
          simp only [f, curvePoly, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hfc0
          linear_combination -hfc0
        rw [Affine.nonsingular_iff] at hns
        rcases hns.2 with hX | hY
        · apply hX
          rw [W.a₁_of_isCharNeTwoNF]
          simp [f, curvePoly, derivative_add, derivative_mul, derivative_pow] at hf_deriv
          linear_combination -hf_deriv
        · apply hY
          rw [W.a₁_of_isCharNeTwoNF, W.a₃_of_isCharNeTwoNF]
          ring
      · have h1dvd : (X - C c) ∣ num := by
          simpa [m, hm2] using hprod_dvd
        have hfk : (f.eval c) ^ k = 1 := (FiniteField.isSquare_iff hF hfc0).mp hsq
        have hev : num.eval c = 0 := dvd_iff_isRoot.mp h1dvd
        have hcq : c ^ q = c := FiniteField.pow_card c
        simp only [num, eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_X,
          hcq, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, hfk] at hev
        have h4 : (4 : F) ≠ 0 := by
          have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
          rw [show (4 : F) = 2 * 2 from by norm_num]; exact mul_ne_zero h2 h2
        have : (4 : F) * f.eval c = 0 := by linear_combination hev
        exact hfc0 (mul_left_cancel₀ h4 (by rw [this, mul_zero]))
      · exact absurd (by dsimp [m]; exact hm0) hmc
  have hg_nz : g ≠ 0 := fun h0 => hden_nz (by rw [← hgv_eq, h0, zero_mul])
  have hv_nz : v ≠ 0 := fun h0 => hden_nz (by rw [← hgv_eq, h0, mul_zero])
  have hu_nz : u ≠ 0 := fun h0 => hnum_nz (by rw [hu_eq, h0, mul_zero])
  have hr_eq : algebraMap F[X] (RatFunc F) num / algebraMap F[X] (RatFunc F) den =
      algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v := by
    rw [hu_eq, ← hgv_eq, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hg_nz)]
  rw [hr_eq]
  set r := algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v
  have hr_nz : r ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hu_nz) (RatFunc.algebraMap_ne_zero hv_nz)
  have hmul : r.num * v = u * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hv_nz).mpr rfl
  have hr_num_deg : r.num.natDegree = u.natDegree := by
    have h1 : r.num ∣ u :=
      (RatFunc.isCoprime_num_denom r).dvd_of_dvd_mul_right ⟨v, by rw [hmul]⟩
    have h2 : u ∣ r.num :=
      hcop_uv.dvd_of_dvd_mul_right ⟨r.denom, by rw [hmul]⟩
    exact natDegree_eq_of_dvd_of_dvd h1 h2 (RatFunc.num_ne_zero hr_nz) hu_nz
  have hr_denom_deg : r.denom.natDegree = v.natDegree := by
    have h1 : r.denom ∣ v :=
      (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left ⟨u, by rw [hmul, mul_comm]⟩
    have h2 : v ∣ r.denom :=
      hcop_uv.symm.dvd_of_dvd_mul_left ⟨r.num, by rw [← hmul, mul_comm]⟩
    exact natDegree_eq_of_dvd_of_dvd h1 h2 (RatFunc.denom_ne_zero r) hv_nz
  have hv_deg : v.natDegree = ∑ c : F, m c := by
    dsimp [v]
    rw [natDegree_prod _ _ (fun c _ => pow_ne_zero _ (X_sub_C_ne_zero c))]
    simp [natDegree_pow]
  have hu_deg : u.natDegree = v.natDegree + 1 := by
    have h1 : g.natDegree + u.natDegree = num.natDegree := by
      rw [← natDegree_mul hg_nz hu_nz, ← hu_eq]
    have h2 : g.natDegree + v.natDegree = den.natDegree := by
      rw [← natDegree_mul hg_nz hv_nz, hgv_eq]
    omega
  rw [rfDeg, hr_num_deg, hr_denom_deg, hu_deg, max_eq_left (by omega), hv_deg, card_point_eq_sum]
  ring

private lemma hasse_isCharNeTwoNF {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    ((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ)) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  let hExtEll := WExt_isElliptic W
  let hExtNF := WExt_isCharNeTwoNF W
  set q : ℤ := (Fintype.card F : ℤ)
  set N : ℤ := (Nat.card W.Point : ℤ)
  set a : ℤ := q + 1 - N
  let G := AddSubgroup.closure ({ptQ W, ptP W} : Set (WExt W).Point)
  have hQ_mem : ptQ W ∈ G := AddSubgroup.subset_closure (by simp)
  have hP_mem : ptP W ∈ G := AddSubgroup.subset_closure (by simp)
  let Q' : G := ⟨ptQ W, hQ_mem⟩
  let P' : G := ⟨ptP W, hP_mem⟩
  let d' : G → ℤ := fun R => (dPt W R.1 : ℤ)
  have hd'0 : d' 0 = 0 := by simp [d', dPt_zero]
  have hpar' : ∀ x y : G, d' (x + y) + d' (x - y) = 2 * d' x + 2 * d' y := fun x y => by
    simp only [d', AddSubgroup.coe_add, AddSubgroup.coe_sub]
    exact_mod_cast dPt_parallelogram W hF x.2 y.2
  have hquad := quadratic_of_parallelogram d' hd'0 hpar' Q' P' 2 (-a)
  have hd_Q : d' Q' = q := by simp [d', Q', dPt_Q, q]
  have hd_P : d' P' = 1 := by simp [d', P', dPt_P]
  have hd_Q_sub_P : d' (Q' - P') = N := by
    simp only [d', Q', P', AddSubgroup.coe_sub, N]
    exact_mod_cast dPt_Q_sub_P hF W
  have hd_Q_add_P : d' (Q' + P') = 2 * q + 2 - N := by
    have hp := hpar' Q' P'
    rw [hd_Q, hd_P, hd_Q_sub_P] at hp
    linarith
  have hnonneg : 0 ≤ d' ((2 : ℤ) • Q' + (-a) • P') := Int.natCast_nonneg _
  have hquad' := hquad
  rw [hd_Q, hd_P, hd_Q_add_P] at hquad'
  have hcalc : (2 : ℤ) ^ 2 * q + 2 * (-a) * (2 * q + 2 - N - q - 1) + (-a) ^ 2 * 1 =
      4 * q - a ^ 2 := by
    dsimp [a]
    ring
  rw [hquad', hcalc] at hnonneg
  linarith

end PointCountAndHasse

end HasseH1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4.H1 := by
  intro F _ _ hF W hW
  let _ : Invertible (2 : F) := invertibleOfNonzero (HasseH1.two_ne_zero_of_ringChar_ne_two hF)
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharNeTwoNF
  rw [← HasseH1.card_point_variableChange C W]
  exact HasseH1.hasse_isCharNeTwoNF hF (C • W)
