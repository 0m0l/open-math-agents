import OMAStatements.S_mo_347614

/-!
A one-point elliptic curve in odd characteristic can be sought among cubics
whose values avoid all squares. In characteristic two the two Weierstrass
normal forms yield explicit Artin–Schreier tests, including the exceptional
fiber x = 0 in the (⟨1, case., 0, 0, Credit⟩ : WeierstrassCurve _): @RGerhardt-Pressmind.
-/
namespace OMA.R_mo_347614_R1

open WeierstrassCurve OMA.S_mo_347614

variable {F : Type} [Field F]

private theorem all_zero_iff (W : WeierstrassCurve F) [W.IsElliptic] :
    (∀ P : W.toAffine.Point, P = 0) ↔ ∀ x y, ¬ W.toAffine.Equation x y := by
  constructor
  · intro hp x y he
    have hn := W.toAffine.equation_iff_nonsingular.mp he
    exact Affine.Point.some_ne_zero hn (hp (.some x y hn))
  · intro h P
    cases P with
    | zero => rfl
    | some x y hs => exact (h x y (W.toAffine.equation_iff_nonsingular.mpr hs)).elim

private theorem odd_iff (a b c : F) (x y : F) :
    ((⟨0, a, 0, b, c⟩ : WeierstrassCurve _)).toAffine.Equation x y ↔ y^2 = x^3 + a*x^2 + b*x + c := by
  simp [Affine.equation_iff, WeierstrassCurve.toAffine]

private theorem ordinary_iff (d e : F) (x y : F) :
    ((⟨1, d, 0, 0, e⟩ : WeierstrassCurve _)).toAffine.Equation x y ↔ y^2 + x*y = x^3 + d*x^2 + e := by
  simp [Affine.equation_iff, WeierstrassCurve.toAffine]

private theorem supersingular_iff (a b c : F) (x y : F) :
    ((⟨0, 0, a, b, c⟩ : WeierstrassCurve _)).toAffine.Equation x y ↔ y^2 + a*y = x^3 + b*x + c := by
  simp [Affine.equation_iff, WeierstrassCurve.toAffine]

private theorem odd_suffices (h : (∃ a b c : F, ((⟨0, a, 0, b, c⟩ : WeierstrassCurve _)).Δ ≠ 0 ∧
    ∀ x y : F, y^2 ≠ x^3 + a*x^2 + b*x + c)) : HasOnePointCurve F := by
  obtain ⟨a,b,c,hΔ,h⟩ := h
  let : ((⟨0, a, 0, b, c⟩ : WeierstrassCurve _)).IsElliptic := ((⟨0, a, 0, b, c⟩ : WeierstrassCurve _)).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
  exact ⟨_, inferInstance, (all_zero_iff _).mpr fun x y he => h x y ((odd_iff ..).mp he)⟩

private theorem two_suffices [CharP F 2] (h : ((∃ d e : F, e ≠ 0 ∧ (∀ y : F, y^2 ≠ e) ∧
    ∀ x : F, x ≠ 0 → ∀ z : F, z^2 + z ≠ x + d + e/x^2) ∨
  (∃ a b c : F, a ≠ 0 ∧
    ∀ x z : F, z^2 + z ≠ (x^3 + b*x + c)/a^2))) : HasOnePointCurve F := by
  rcases h with ⟨d,e,he,hzero,h⟩ | ⟨a,b,c,ha,h⟩
  · let : ((⟨1, d, 0, 0, e⟩ : WeierstrassCurve _)).IsCharTwoJNeZeroNF := ⟨rfl,rfl,rfl⟩
    let : ((⟨1, d, 0, 0, e⟩ : WeierstrassCurve _)).IsElliptic := ((⟨1, d, 0, 0, e⟩ : WeierstrassCurve _)).isElliptic_iff.mpr (by
      rw [Δ_of_isCharTwoJNeZeroNF_of_char_two]
      exact isUnit_iff_ne_zero.mpr he)
    refine ⟨(⟨1, d, 0, 0, e⟩ : WeierstrassCurve _), inferInstance, (all_zero_iff _).mpr ?_⟩
    intro x y heq
    have hy := (ordinary_iff ..).mp heq
    by_cases hx : x = 0
    · subst x
      exact hzero y (by simpa using hy)
    · apply h x hx (y/x)
      field_simp [hx]
      linear_combination hy
  · let : ((⟨0, 0, a, b, c⟩ : WeierstrassCurve _)).IsCharTwoJEqZeroNF := ⟨rfl,rfl⟩
    let : ((⟨0, 0, a, b, c⟩ : WeierstrassCurve _)).IsElliptic := ((⟨0, 0, a, b, c⟩ : WeierstrassCurve _)).isElliptic_iff.mpr (by
      rw [Δ_of_isCharTwoJEqZeroNF_of_char_two]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha))
    refine ⟨(⟨0, 0, a, b, c⟩ : WeierstrassCurve _), inferInstance, (all_zero_iff _).mpr ?_⟩
    intro x y heq
    have hy := (supersingular_iff ..).mp heq
    apply h x (y/a)
    field_simp [ha]
    linear_combination hy

private theorem absent_after_change (W : WeierstrassCurve F) (C : VariableChange F)
    (h : ∀ x y, ¬ W.toAffine.Equation x y) :
    ∀ x y, ¬ (C • W).toAffine.Equation x y := by
  intro x y he
  apply h ((C.u:F)^2*x + C.r) ((C.u:F)^3*y + (C.u:F)^2*C.s*x + C.t)
  rw [Affine.equation_iff]
  rw [Affine.equation_iff] at he
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val] at he
  field_simp [C.u.ne_zero] at he
  linear_combination he

theorem odd_characterization (hc : (2 : F) ≠ 0) : HasOnePointCurve F ↔ (∃ a b c : F, ((⟨0, a, 0, b, c⟩ : WeierstrassCurve _)).Δ ≠ 0 ∧
    ∀ x y : F, y^2 ≠ x^3 + a*x^2 + b*x + c) := by
  refine ⟨?_, odd_suffices⟩
  rintro ⟨W, hW, hp⟩
  let : Invertible (2 : F) := invertibleOfNonzero hc
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharNeTwoNF
  let V := C • W
  have heq : (⟨0, V.a₂, 0, V.a₄, V.a₆⟩ : WeierstrassCurve _) = V := by
    ext <;> simp [V]
  refine ⟨V.a₂,V.a₄,V.a₆, ?_, ?_⟩
  · rw [heq]
    exact isUnit_iff_ne_zero.mp V.isUnit_Δ
  · intro x y h
    have H := (odd_iff ..).mpr h
    rw [heq] at H
    exact absent_after_change W C ((all_zero_iff W).mp hp) x y H

theorem two_characterization [CharP F 2] : HasOnePointCurve F ↔ ((∃ d e : F, e ≠ 0 ∧ (∀ y : F, y^2 ≠ e) ∧
    ∀ x : F, x ≠ 0 → ∀ z : F, z^2 + z ≠ x + d + e/x^2) ∨
  (∃ a b c : F, a ≠ 0 ∧
    ∀ x z : F, z^2 + z ≠ (x^3 + b*x + c)/a^2)) := by
  refine ⟨?_, two_suffices⟩
  rintro ⟨W,hW,hp⟩
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharTwoNF
  let V := C • W
  have hfree := absent_after_change W C ((all_zero_iff W).mp hp)
  have hn : V.Δ ≠ 0 := isUnit_iff_ne_zero.mp V.isUnit_Δ
  cases hC with
  | of_j_ne_zero =>
    left
    have hΔ : V.Δ = V.a₆ := Δ_of_isCharTwoJNeZeroNF_of_char_two _
    have heq : (⟨1, V.a₂, 0, 0, V.a₆⟩ : WeierstrassCurve _) = V := by ext <;> simp [V]
    rw [hΔ] at hn
    refine ⟨V.a₂, V.a₆, hn, ?_, ?_⟩
    · intro y hy
      apply hfree 0 y
      change V.toAffine.Equation 0 y
      rw [← heq, ordinary_iff]
      simpa using hy
    · intro x hx z hz
      apply hfree x (x*z)
      change V.toAffine.Equation x (x*z)
      rw [← heq, ordinary_iff]
      field_simp [hx] at hz
      linear_combination hz
  | of_j_eq_zero =>
    right
    have hΔ : V.Δ = V.a₃^4 := Δ_of_isCharTwoJEqZeroNF_of_char_two _
    have heq : (⟨0, 0, V.a₃, V.a₄, V.a₆⟩ : WeierstrassCurve _) = V := by ext <;> simp [V]
    have ha : V.a₃ ≠ 0 := fun h => hn (by rw [hΔ, h]; norm_num)
    refine ⟨V.a₃, V.a₄, V.a₆, ha, ?_⟩
    intro x z hz
    apply hfree x (V.a₃*z)
    change V.toAffine.Equation x (V.a₃*z)
    have hh : ((⟨0, 0, V.a₃, V.a₄, V.a₆⟩ : WeierstrassCurve _)).toAffine.Equation x (V.a₃*z) := by
      rw [supersingular_iff]
      field_simp [ha] at hz
      linear_combination hz
    exact heq ▸ hh

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K], HasOnePointCurve K
def H2 : Prop := ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra (RatFunc k) K],
  FunctionField k K → (2 : K) ≠ 0 → (∃ a b c : K, ((⟨0, a, 0, b, c⟩ : WeierstrassCurve _)).Δ ≠ 0 ∧
    ∀ x y : K, y^2 ≠ x^3 + a*x^2 + b*x + c)
def H3 : Prop := ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra (RatFunc k) K]
  [CharP K 2], FunctionField k K → ((∃ d e : K, e ≠ 0 ∧ (∀ y : K, y^2 ≠ e) ∧
    ∀ x : K, x ≠ 0 → ∀ z : K, z^2 + z ≠ x + d + e/x^2) ∨
  (∃ a b c : K, a ≠ 0 ∧
    ∀ x z : K, z^2 + z ≠ (x^3 + b*x + c)/a^2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_347614.main := by
  intro hn ho ht
  refine ⟨hn, ?_⟩
  intro k K _ _ _ _ hK
  by_cases hc : (2 : K) = 0
  · have hh := CharP.ringChar_of_prime_eq_zero (R := K) Nat.prime_two (by simpa using hc)
    let : CharP K 2 := hh ▸ ringChar.charP K
    exact two_suffices (ht k K hK)
  · exact odd_suffices (ho k K hK hc)

end OMA.R_mo_347614_R1
