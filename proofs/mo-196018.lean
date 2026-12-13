import OMAStatements.S_mo_196018

open OMA.S_mo_196018
open WeierstrassCurve Polynomial
open scoped Classical

namespace OMA.P_mo_196018

section FixedFieldCard

lemma card_fixedField_iterateFrobenius (K : Type*) [Field K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hm : 0 < m) :
    Nat.card (fixedField (iterateFrobenius K p m)) = p ^ m := by
  set q : ℕ := p ^ m
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  set f : K[X] := X ^ q - X
  have hf_deg : f.natDegree = q := by
    have hlt : (X : K[X]).natDegree < (X ^ q : K[X]).natDegree := by
      simp only [natDegree_X, natDegree_X_pow]
      omega
    simpa [f, natDegree_X_pow] using natDegree_sub_eq_left_of_natDegree_lt hlt
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hf_deg
    omega
  have hq_zero : (q : K) = 0 := by
    have hq_cast : (q : K) = (p : K) ^ m := by
      simp only [q, Nat.cast_pow]
    rw [hq_cast, CharP.cast_eq_zero K p, zero_pow (Nat.pos_iff_ne_zero.mp hm)]
  have hf_deriv : derivative f = -1 := by
    simp only [f, derivative_sub, derivative_X_pow, derivative_X, hq_zero, C_0, zero_mul, zero_sub]
  have hf_sep : f.Separable := by
    rw [Polynomial.Separable, hf_deriv]
    exact ⟨0, -1, by ring⟩
  have hcard_finset : f.roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hf_sep),
      IsAlgClosed.card_roots_eq_natDegree, hf_deg]
  have heq : (fixedField (iterateFrobenius K p m) : Set K) = (f.roots.toFinset : Set K) := by
    ext x
    simp only [SetLike.mem_coe, RingHom.mem_eqLocusField, RingHom.id_apply,
      iterateFrobenius_def, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf_ne,
      IsRoot.def, f, q, eval_sub, eval_pow, eval_X, sub_eq_zero]
  have e : fixedField (iterateFrobenius K p m) ≃ f.roots.toFinset :=
    Equiv.setCongr heq
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_finset]

end FixedFieldCard

section SolveLang

lemma exists_lang_linear {K : Type*} [Field K] [IsAlgClosed K] {q : ℕ} (hq : 2 ≤ q)
    {a : K} (ha : a ≠ 0) (c : K) :
    ∃ x : K, x ^ q * a + c = x := by
  set P : K[X] := C a * X ^ q - X + C c
  have hdeg1 : (C a * X ^ q : K[X]).natDegree = q := by
    rw [natDegree_C_mul ha, natDegree_X_pow]
  have hdeg2 : (C a * X ^ q - X : K[X]).natDegree = q := by
    have hlt : (X : K[X]).natDegree < (C a * X ^ q : K[X]).natDegree := by
      rw [hdeg1, natDegree_X]
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg1]
  have hdegP : P.natDegree = q := by
    have hlt : (C c : K[X]).natDegree < (C a * X ^ q - X : K[X]).natDegree := by
      rw [hdeg2, natDegree_C]
      omega
    rw [show P = (C a * X ^ q - X) + C c from rfl,
      natDegree_add_eq_left_of_natDegree_lt hlt, hdeg2]
  have hP_deg_ne : P.degree ≠ 0 := by
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hP_deg_ne
  refine ⟨x, ?_⟩
  rw [IsRoot.def] at hx
  simp only [P, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hx
  linear_combination hx

lemma exists_variableChange_frobenius {K : Type*} [Field K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hm : 0 < m) (A : VariableChange K) :
    ∃ B : VariableChange K, B.map (iterateFrobenius K p m) * A = B := by
  set σ := iterateFrobenius K p m
  set q : ℕ := p ^ m
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq ((A.u : K)⁻¹) (n := q - 1) (by omega)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hu₀
    exact inv_ne_zero A.u.ne_zero hu₀.symm
  let u : Kˣ := Units.mk0 u₀ hu₀_ne
  have hu_eq : u₀ ^ q * (A.u : K) = u₀ := by
    have hq_split : q = (q - 1) + 1 := by omega
    rw [hq_split, pow_succ, hu₀, mul_comm ((A.u : K)⁻¹) u₀, mul_assoc,
      inv_mul_cancel₀ A.u.ne_zero, mul_one]
  obtain ⟨r, hr⟩ := exists_lang_linear hq2 (pow_ne_zero 2 A.u.ne_zero) A.r
  obtain ⟨s, hs⟩ := exists_lang_linear hq2 A.u.ne_zero A.s
  obtain ⟨t, ht⟩ := exists_lang_linear hq2 (pow_ne_zero 3 A.u.ne_zero)
    (r ^ q * A.s * (A.u : K) ^ 2 + A.t)
  refine ⟨⟨u, r, s, t⟩, ?_⟩
  ext
  · change (σ u₀) * (A.u : K) = u₀
    simpa [σ, iterateFrobenius_def, q] using hu_eq
  · change (σ r) * (A.u : K) ^ 2 + A.r = r
    simpa [σ, iterateFrobenius_def, q] using hr
  · change (A.u : K) * (σ s) + A.s = s
    have hs' : (A.u : K) * s ^ q + A.s = s := by linear_combination hs
    simpa [σ, iterateFrobenius_def, q] using hs'
  · change (σ t) * (A.u : K) ^ 3 + (σ r) * A.s * (A.u : K) ^ 2 + A.t = t
    have ht' : t ^ q * (A.u : K) ^ 3 + r ^ q * A.s * (A.u : K) ^ 2 + A.t = t := by
      linear_combination ht
    simpa [σ, iterateFrobenius_def, q] using ht'

end SolveLang

section CoordLemmas

lemma convertCoords_comp {K : Type*} [Field K] (C C' : VariableChange K) (p : Option (K × K)) :
    convertCoords C' (convertCoords C p) = convertCoords (C * C') p := by
  cases p with
  | none => rfl
  | some xy =>
    simp only [convertCoords, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      CX, CY, VariableChange.mul_def, Units.val_mul]
    constructor <;> ring

lemma convertCoords_one {K : Type*} [Field K] (p : Option (K × K)) :
    convertCoords (1 : VariableChange K) p = p := by
  cases p with
  | none => rfl
  | some xy =>
    simp only [convertCoords, Option.map_some, Option.some.injEq,
      CX, CY, VariableChange.one_def, Units.val_one]
    ext <;> dsimp only <;> ring

lemma convertCoords_injective {K : Type*} [Field K] (C : VariableChange K) :
    Function.Injective (convertCoords C) := by
  intro p q h
  have := congrArg (convertCoords C⁻¹) h
  rwa [convertCoords_comp, convertCoords_comp, mul_inv_cancel,
    convertCoords_one, convertCoords_one] at this

lemma mapCoords_convertCoords {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (C : VariableChange K) (p : Option (K × K)) :
    mapCoords f (convertCoords C p) = convertCoords (C.map f) (mapCoords f p) := by
  cases p with
  | none => rfl
  | some xy =>
    simp only [mapCoords, convertCoords, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      CX, CY, VariableChange.map, Units.coe_map, MonoidHom.coe_coe,
      map_add, map_mul, map_pow]

end CoordLemmas

section PointMaps

lemma variableChange_equation_iff {K : Type*} [Field K] (C : VariableChange K)
    (W : WeierstrassCurve K) (x y : K) :
    W.toAffine.Equation (CX C x) (CY C x y) ↔ (C • W).toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  have hpoly :
      (CY C x y) ^ 2 + W.a₁ * (CX C x) * (CY C x y) + W.a₃ * (CY C x y) -
        ((CX C x) ^ 3 + W.a₂ * (CX C x) ^ 2 + W.a₄ * (CX C x) + W.a₆) =
      (C.u : K) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [CX, CY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    have hu : (C.u : K) * (↑(C.u⁻¹) : K) = 1 := C.u.mul_inv
    linear_combination
      -(C.u : K) ^ 5 * (W.a₁ + 2 * C.s) * x * y * hu
      + (C.u : K) ^ 4 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 *
          pow_mul_pow_eq_one 2 hu
      - (C.u : K) ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y *
          pow_mul_pow_eq_one 3 hu
      + (C.u : K) ^ 2 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t) * x * pow_mul_pow_eq_one 4 hu
      + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) * pow_mul_pow_eq_one 6 hu
  rw [hpoly, mul_eq_zero]
  simp [pow_ne_zero 6 C.u.ne_zero]

lemma variableChange_nonsingular_iff {K : Type*} [Field K] (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] (x y : K) :
    W.toAffine.Nonsingular (CX C x) (CY C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular]
  exact variableChange_equation_iff C W x y

lemma variableChange_negY {K : Type*} [Field K] (C : VariableChange K)
    (W : WeierstrassCurve K) (x y : K) :
    W.toAffine.negY (CX C x) (CY C x y) = CY C x ((C • W).toAffine.negY x y) := by
  simp only [Affine.negY, CX, CY, variableChange_a₁, variableChange_a₃]
  have hu : (C.u : K) * (↑(C.u⁻¹) : K) = 1 := C.u.mul_inv
  linear_combination
    (C.u : K) ^ 2 * (W.a₁ + 2 * C.s) * x * hu +
    (W.a₃ + C.r * W.a₁ + 2 * C.t) * pow_mul_pow_eq_one 3 hu

lemma CX_injective {K : Type*} [Field K] (C : VariableChange K) :
    Function.Injective (CX C) := by
  intro x₁ x₂ h
  exact mul_left_cancel₀ (pow_ne_zero 2 C.u.ne_zero) (add_right_cancel h)

lemma CY_injective {K : Type*} [Field K] (C : VariableChange K) (x : K) :
    Function.Injective (CY C x) := by
  intro y₁ y₂ h
  exact mul_left_cancel₀ (pow_ne_zero 3 C.u.ne_zero) (add_right_cancel (add_right_cancel h))

lemma variableChange_slope {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K)
    (W : WeierstrassCurve K) {x₁ x₂ y₁ y₂ : K}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (CX C x₁) (CX C x₂) (CY C x₁ y₁) (CY C x₂ y₂) =
      (C.u : K) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) * (↑(C.u⁻¹) : K) = 1 := C.u.mul_inv
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    subst hy12
    have hYne : CY C x₁ y₁ ≠ W.toAffine.negY (CX C x₁) (CY C x₁ y₁) := by
      rw [variableChange_negY]
      exact fun h => hy (CY_injective C x₁ h)
    rw [Affine.slope_of_Y_ne rfl hYne, Affine.slope_of_Y_ne rfl hy]
    have hd_ne : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hD_eq : CY C x₁ y₁ - W.toAffine.negY (CX C x₁) (CY C x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      rw [variableChange_negY]
      simp only [CY]
      ring
    have hD_ne : CY C x₁ y₁ - W.toAffine.negY (CX C x₁) (CY C x₁ y₁) ≠ 0 := by
      rw [hD_eq]
      exact mul_ne_zero (pow_ne_zero 3 C.u.ne_zero) hd_ne
    rw [div_eq_iff hD_ne, hD_eq]
    have hmul : ((C.u : K) * ((3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) /
          (y₁ - (C • W).toAffine.negY x₁ y₁)) + C.s) *
        ((C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁)) =
        (C.u : K) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
        C.s * (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      field_simp [hd_ne]
    rw [hmul]
    simp only [CX, CY, Affine.negY, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
    ring
  · have hXne : CX C x₁ ≠ CX C x₂ := fun h => hx (CX_injective C h)
    rw [Affine.slope_of_X_ne hXne, Affine.slope_of_X_ne hx]
    have hx_sub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hX_sub : CX C x₁ - CX C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [CX]
      ring
    have hY_sub : CY C x₁ y₁ - CY C x₂ y₂ =
        (C.u : K) ^ 3 * (y₁ - y₂) + (C.u : K) ^ 2 * C.s * (x₁ - x₂) := by
      simp only [CY]
      ring
    rw [hX_sub, hY_sub]
    field_simp [C.u.ne_zero, hx_sub]

lemma variableChange_addX {K : Type*} [Field K] (C : VariableChange K)
    (W : WeierstrassCurve K) (x₁ x₂ ℓ : K) :
    W.toAffine.addX (CX C x₁) (CX C x₂) ((C.u : K) * ℓ + C.s) =
      CX C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) * (↑(C.u⁻¹) : K) = 1 := C.u.mul_inv
  simp only [Affine.addX, CX, variableChange_a₁, variableChange_a₂]
  linear_combination
    -(C.u : K) * (W.a₁ + 2 * C.s) * ℓ * hu
    + (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * pow_mul_pow_eq_one 2 hu

lemma variableChange_addY {K : Type*} [Field K] (C : VariableChange K)
    (W : WeierstrassCurve K) (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (CX C x₁) (CX C x₂) (CY C x₁ y₁) ((C.u : K) * ℓ + C.s) =
      CY C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, variableChange_addX]
  have hny : ((C.u : K) * ℓ + C.s) * (CX C ((C • W).toAffine.addX x₁ x₂ ℓ) - CX C x₁) + CY C x₁ y₁ =
      CY C ((C • W).toAffine.addX x₁ x₂ ℓ) (ℓ * ((C • W).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) := by
    simp only [CX, CY]
    ring
  rw [hny, variableChange_negY]

noncomputable def variableChangeAddHom {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (CX C x) (CY C x y) ((variableChange_nonsingular_iff C W x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hX : CX C x₁ = CX C x₂ := congrArg (CX C) hxy.1
        have hY : CY C x₁ y₁ = W.toAffine.negY (CX C x₂) (CY C x₂ y₂) := by
          rw [hxy.1, hxy.2, variableChange_negY]
        rw [Affine.Point.add_of_Y_eq hX hY]
        rfl
      · have hXY : ¬(CX C x₁ = CX C x₂ ∧ CY C x₁ y₁ = W.toAffine.negY (CX C x₂) (CY C x₂ y₂)) := by
          rintro ⟨hX, hY⟩
          have hx : x₁ = x₂ := CX_injective C hX
          rw [hx, variableChange_negY] at hY
          exact hxy ⟨hx, CY_injective C x₂ hY⟩
        rw [Affine.Point.add_some hxy, Affine.Point.add_some hXY]
        dsimp only
        congr 1
        · rw [variableChange_slope C W h₁.1 h₂.1 hxy, variableChange_addX]
        · rw [variableChange_slope C W h₁.1 h₂.1 hxy, variableChange_addY]

lemma pointCoords_variableChangeAddHom {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : (C • W).toAffine.Point) :
    pointCoords (variableChangeAddHom C W P) = convertCoords C (pointCoords P) := by
  cases P <;> rfl

lemma variableChangeAddHom_injective {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.Injective (variableChangeAddHom C W) := by
  intro P Q h
  have hcoords : pointCoords P = pointCoords Q := by
    apply convertCoords_injective C
    rw [← pointCoords_variableChangeAddHom, ← pointCoords_variableChangeAddHom, h]
  cases P <;> cases Q <;> simp_all [pointCoords]

lemma variableChangeAddHom_surjective {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.Surjective (variableChangeAddHom C W) := by
  intro P
  cases P with
  | zero => exact ⟨.zero, rfl⟩
  | some X Y h =>
    set x := CX C⁻¹ X
    set y := CY C⁻¹ X Y
    have hXY : CX C x = X ∧ CY C x y = Y := by
      have h1 : convertCoords C (convertCoords C⁻¹ (some (X, Y))) = some (X, Y) := by
        rw [convertCoords_comp, inv_mul_cancel, convertCoords_one]
      simpa [convertCoords, x, y] using h1
    have hns : (C • W).toAffine.Nonsingular x y := by
      rw [← variableChange_nonsingular_iff C W x y, hXY.1, hXY.2]
      exact h
    refine ⟨.some x y hns, ?_⟩
    simp [variableChangeAddHom, hXY.1, hXY.2]

noncomputable def variableChangeAddEquiv {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  AddEquiv.ofBijective (variableChangeAddHom C W)
    ⟨variableChangeAddHom_injective C W, variableChangeAddHom_surjective C W⟩

lemma pointCoords_variableChangeAddEquiv {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : (C • W).toAffine.Point) :
    pointCoords (variableChangeAddEquiv C W P) = convertCoords C (pointCoords P) :=
  pointCoords_variableChangeAddHom C W P

noncomputable def mapPointHom {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (f : F →+* K) (W : WeierstrassCurve F) :
    W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          Affine.Point.add_of_Y_eq (congrArg f hxy.1)
            (by rw [hxy.2, Affine.map_negY])]
        rfl
      · have hfxy : ¬(f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := by
          rintro ⟨hx, hy⟩
          rw [Affine.map_negY] at hy
          exact hxy ⟨f.injective hx, f.injective hy⟩
        rw [Affine.Point.add_some hxy, Affine.Point.add_some hfxy]
        dsimp only
        congr 1
        · rw [Affine.map_slope, Affine.map_addX]
        · rw [Affine.map_slope, Affine.map_addY]

lemma pointCoords_mapPointHom {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (f : F →+* K) (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    pointCoords (mapPointHom f W P) = mapCoords f (pointCoords P) := by
  cases P <;> rfl

lemma mapPointHom_injective {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (f : F →+* K) (W : WeierstrassCurve F) :
    Function.Injective (mapPointHom f W) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [mapPointHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Affine.Point.some.injEq] at h
    simp [f.injective h.1, f.injective h.2]

end PointMaps

end OMA.P_mo_196018

theorem OMA.solution : type_of% @OMA.S_mo_196018.main := by
  intro K _ _ p n N _ _ hn hN hcop W _ φ hφ_full σ A hA hφ_eq
  have h2n : 0 < 2 * n := by omega
  refine ⟨OMA.P_mo_196018.card_fixedField_iterateFrobenius K p (2 * n) h2n, ?_⟩
  obtain ⟨B, hBA⟩ := OMA.P_mo_196018.exists_variableChange_frobenius p (2 * n) h2n A
  set W₁ : WeierstrassCurve K := B • W
  have hW₁_σ : W₁.map σ = W₁ := by
    calc W₁.map σ = (B • W).map σ := rfl
      _ = (B.map σ) • (W.map σ) := (WeierstrassCurve.map_variableChange W B σ).symm
      _ = (B.map σ) • (A • W) := by rw [hA]
      _ = (B.map σ * A) • W := (mul_smul _ _ _).symm
      _ = B • W := by rw [hBA]
      _ = W₁ := rfl
  have ha₁ : σ W₁.a₁ = W₁.a₁ := congrArg WeierstrassCurve.a₁ hW₁_σ
  have ha₂ : σ W₁.a₂ = W₁.a₂ := congrArg WeierstrassCurve.a₂ hW₁_σ
  have ha₃ : σ W₁.a₃ = W₁.a₃ := congrArg WeierstrassCurve.a₃ hW₁_σ
  have ha₄ : σ W₁.a₄ = W₁.a₄ := congrArg WeierstrassCurve.a₄ hW₁_σ
  have ha₆ : σ W₁.a₆ = W₁.a₆ := congrArg WeierstrassCurve.a₆ hW₁_σ
  let W₀ : WeierstrassCurve (fixedField σ) := {
    a₁ := ⟨W₁.a₁, ha₁⟩
    a₂ := ⟨W₁.a₂, ha₂⟩
    a₃ := ⟨W₁.a₃, ha₃⟩
    a₄ := ⟨W₁.a₄, ha₄⟩
    a₆ := ⟨W₁.a₆, ha₆⟩
  }
  have hW₀_map : B • W = W₀.map (fixedField σ).subtype := rfl
  have hW₀_ell : W₀.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ1 : W₁.Δ ≠ 0 := by
      haveI : W₁.IsElliptic := inferInstance
      exact WeierstrassCurve.coe_Δ' W₁ ▸ W₁.Δ'.ne_zero
    have hΔ0 : W₀.Δ ≠ 0 := by
      intro h0
      apply hΔ1
      have hmap : (W₀.map (fixedField σ).subtype).Δ = (fixedField σ).subtype W₀.Δ :=
        WeierstrassCurve.map_Δ W₀ (fixedField σ).subtype
      change (W₀.map (fixedField σ).subtype).Δ = 0
      rw [hmap, h0, map_zero]
    exact isUnit_iff_ne_zero.mpr hΔ0
  let eB : (W₀.map (fixedField σ).subtype).toAffine.Point ≃+ W.toAffine.Point :=
    OMA.P_mo_196018.variableChangeAddEquiv B W
  let ιP : W₀.toAffine.Point →+ (W₀.map (fixedField σ).subtype).toAffine.Point :=
    OMA.P_mo_196018.mapPointHom (fixedField σ).subtype W₀
  have hQ_fix : ∀ i, mapCoords σ (pointCoords (eB.symm (φ i))) = pointCoords (eB.symm (φ i)) := by
    intro i
    apply OMA.P_mo_196018.convertCoords_injective B
    have h1 : pointCoords (φ i) = convertCoords B (pointCoords (eB.symm (φ i))) := by
      have htmp : pointCoords (eB (eB.symm (φ i))) =
          convertCoords B (pointCoords (eB.symm (φ i))) :=
        OMA.P_mo_196018.pointCoords_variableChangeAddEquiv B W (eB.symm (φ i))
      rwa [eB.apply_symm_apply] at htmp
    have h2 : convertCoords B (mapCoords σ (pointCoords (eB.symm (φ i)))) = pointCoords (φ i) := by
      rw [← hBA, ← OMA.P_mo_196018.convertCoords_comp, ← OMA.P_mo_196018.mapCoords_convertCoords,
        ← h1, ← hφ_eq i]
    rw [h2, h1]
  have hQ_mem : ∀ i, ∃ P₀ : W₀.toAffine.Point, ιP P₀ = eB.symm (φ i) := by
    intro i
    have hfix := hQ_fix i
    cases hQ : eB.symm (φ i) with
    | zero =>
      exact ⟨.zero, rfl⟩
    | some x y hns =>
      rw [hQ] at hfix
      simp only [pointCoords, mapCoords, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfix
      have hx : x ∈ fixedField σ := hfix.1
      have hy : y ∈ fixedField σ := hfix.2
      have hns₀ : W₀.toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
        (W₀.toAffine.map_nonsingular (fixedField σ).subtype.injective ⟨x, hx⟩ ⟨y, hy⟩).mp hns
      exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ hns₀, rfl⟩
  let ψFun : (ZMod N × ZMod N) → W₀.toAffine.Point := fun i => Classical.choose (hQ_mem i)
  have hψ_spec : ∀ i, ιP (ψFun i) = eB.symm (φ i) := fun i => Classical.choose_spec (hQ_mem i)
  have hιP_inj : Function.Injective ιP :=
    OMA.P_mo_196018.mapPointHom_injective (fixedField σ).subtype W₀
  let ψ : (ZMod N × ZMod N) →+ W₀.toAffine.Point := {
    toFun := ψFun
    map_zero' := by
      apply hιP_inj
      rw [hψ_spec 0, map_zero, map_zero, map_zero]
    map_add' := fun i j => by
      apply hιP_inj
      rw [map_add, hψ_spec (i + j), hψ_spec i, hψ_spec j, map_add, map_add]
  }
  have hψ_eq : ∀ i, ιP (ψ i) = eB.symm (φ i) := hψ_spec
  have hψ_full : FullLevel (W := W₀) (N := N) ψ := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply hφ_full.1
      have h1 : eB.symm (φ i) = eB.symm (φ j) := by
        rw [← hψ_eq i, ← hψ_eq j]
        exact congrArg ιP hij
      exact eB.symm.injective h1
    · intro P
      constructor
      · intro hNP
        have hNP' : N • eB (ιP P) = 0 := by
          rw [← map_nsmul, ← map_nsmul, hNP, map_zero, map_zero]
        obtain ⟨i, hi⟩ := (hφ_full.2 (eB (ιP P))).mp hNP'
        refine ⟨i, ?_⟩
        apply hιP_inj
        rw [hψ_eq i, hi, eB.symm_apply_apply]
      · rintro ⟨i, rfl⟩
        apply hιP_inj
        rw [map_nsmul, map_zero, hψ_eq i, ← map_nsmul,
          (hφ_full.2 (φ i)).mpr ⟨i, rfl⟩, map_zero]
  refine ⟨W₀, hW₀_ell, ψ, hψ_full, B, hW₀_map, hBA, ?_⟩
  intro i
  have h1 : pointCoords (φ i) = convertCoords B (pointCoords (eB.symm (φ i))) := by
    have htmp : pointCoords (eB (eB.symm (φ i))) =
        convertCoords B (pointCoords (eB.symm (φ i))) :=
      OMA.P_mo_196018.pointCoords_variableChangeAddEquiv B W (eB.symm (φ i))
    rwa [eB.apply_symm_apply] at htmp
  have hιP_coords : ∀ P, pointCoords (ιP P) = mapCoords (fixedField σ).subtype (pointCoords P) :=
    OMA.P_mo_196018.pointCoords_mapPointHom (fixedField σ).subtype W₀
  rw [h1, ← hψ_eq i, hιP_coords]
