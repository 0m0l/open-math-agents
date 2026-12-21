import OMAStatements.S_mo_67512

open OMA.S_mo_67512
open WeierstrassCurve WeierstrassCurve.Affine

namespace OMA.P_mo_67512

def curve (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, 0, 0, 1, 0⟩

lemma elliptic (K : Type*) [Field K] [CharZero K] : (curve K).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

def pointAt (x : K) (hx : x ^ 3 + x = 0) : (curve K).toAffine.Point :=
  Point.some x 0 <| (equation_iff_nonsingular_of_Δ_ne_zero
    (elliptic K).isUnit.ne_zero).mp <| by
      rw [equation_iff]
      simpa [curve] using hx.symm

lemma twice_pointAt (x : K) (hx : x ^ 3 + x = 0) :
    (2 : ℕ) • pointAt x hx = 0 := by
  rw [two_nsmul, pointAt]
  apply Point.add_self_of_Y_eq
  simp [Affine.negY, curve]

noncomputable def torsionAt (x : K) (hx : x ^ 3 + x = 0) : twoTorsion (curve K) :=
  ⟨pointAt x hx, twice_pointAt x hx⟩

omit [DecidableEq K] in
lemma pointAt_ne_zero (x : K) (hx : x ^ 3 + x = 0) : pointAt x hx ≠ 0 :=
  Point.some_ne_zero _

lemma torsionAt_ne_zero (x : K) (hx : x ^ 3 + x = 0) : torsionAt x hx ≠ 0 := by
  intro h
  exact pointAt_ne_zero x hx (congrArg Subtype.val h)

lemma torsionAt_ne {x y : K} {hx : x ^ 3 + x = 0} {hy : y ^ 3 + y = 0}
    (hxy : x ≠ y) : torsionAt x hx ≠ torsionAt y hy := by
  intro h
  have hp : pointAt x hx = pointAt y hy := congrArg Subtype.val h
  unfold pointAt at hp
  injection hp with heq
  exact hxy heq

lemma torsion_cases (P : twoTorsion (curve K)) :
    P = 0 ∨ ∃ (x : K) (hx : x ^ 3 + x = 0), P = torsionAt x hx := by
  obtain ⟨P, hP⟩ := P
  change (2 : ℕ) • P = 0 at hP
  cases P with
  | zero => exact Or.inl rfl
  | some x y hy =>
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some] at hP
    have hyneg : y = -y := by
      injection hP with _ heq
      simpa [Affine.negY, curve] using heq
    have hyzero := CharZero.eq_neg_self_iff.mp hyneg
    subst y
    have hx : x ^ 3 + x = 0 := by
      have he := (equation_iff x 0).mp hy.1
      simpa [curve] using he.symm
    exact Or.inr ⟨x, hx, rfl⟩

lemma root_real {x : ℝ} (hx : x ^ 3 + x = 0) : x = 0 := by
  have h : x * (x ^ 2 + 1) = 0 := by linear_combination hx
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

lemma root_complex {x : ℂ} (hx : x ^ 3 + x = 0) :
    x = 0 ∨ x = Complex.I ∨ x = -Complex.I := by
  have h : x * ((x - Complex.I) * (x + Complex.I)) = 0 := by
    calc
      _ = x ^ 3 - x * Complex.I ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; linear_combination hx
  rcases mul_eq_zero.mp h with hx | h
  · exact Or.inl hx
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp h))

noncomputable def realPoint : twoTorsion (curve ℝ) := torsionAt 0 (by simp)

lemma no_real_basis : ¬ Nonempty ((ZMod 2 × ZMod 2) ≃+ twoTorsion (curve ℝ)) := by
  rintro ⟨e⟩
  have h (v : ZMod 2 × ZMod 2) (hv : v ≠ 0) : e v = realPoint := by
    rcases torsion_cases (e v) with h | ⟨x, hx, h⟩
    · exact (hv (e.injective (h.trans e.map_zero.symm))).elim
    · obtain rfl := root_real hx
      exact h
  have he := (h (1, 0) (by decide)).trans (h (0, 1) (by decide)).symm
  exact (by decide : (1, 0) ≠ ((0, 1) : ZMod 2 × ZMod 2)) (e.injective he)

noncomputable def complexP : twoTorsion (curve ℂ) := torsionAt 0 (by simp)

noncomputable def complexQ : twoTorsion (curve ℂ) := torsionAt Complex.I (by
  rw [pow_succ, Complex.I_sq]
  ring)

noncomputable def complexR : twoTorsion (curve ℂ) := torsionAt (-Complex.I) (by
  rw [pow_succ, neg_sq, Complex.I_sq]
  ring)

lemma complex_cases (P : twoTorsion (curve ℂ)) :
    P = 0 ∨ P = complexP ∨ P = complexQ ∨ P = complexR := by
  rcases torsion_cases P with h | ⟨x, hx, h⟩
  · exact Or.inl h
  rcases root_complex hx with rfl | rfl | rfl
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

lemma twice_torsion {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve K} (P : twoTorsion W) :
    (2 : ℕ) • P = 0 := Subtype.ext P.property

noncomputable def fromZMod {W : WeierstrassCurve K} (P : twoTorsion W) :
    ZMod 2 →+ twoTorsion W :=
  ZMod.lift 2 ⟨zmultiplesHom _ P, by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact twice_torsion P⟩

lemma fromZMod_one {W : WeierstrassCurve K} (P : twoTorsion W) :
    fromZMod P 1 = P := by
  change ZMod.lift 2 _ ((1 : ℤ) : ZMod 2) = P
  rw [ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]

lemma complex_basis : Nonempty ((ZMod 2 × ZMod 2) ≃+ twoTorsion (curve ℂ)) := by
  have hp : complexP ≠ 0 := torsionAt_ne_zero _ _
  have hq : complexQ ≠ 0 := torsionAt_ne_zero _ _
  have hpq : complexP ≠ complexQ := torsionAt_ne Complex.I_ne_zero.symm
  have hsum : complexP + complexQ ≠ 0 := by
    intro h
    have hqq : complexQ = -complexQ := by
      rw [← add_eq_zero_iff_eq_neg, ← two_nsmul]
      exact twice_torsion _
    exact hpq ((add_eq_zero_iff_eq_neg.mp h).trans hqq.symm)
  have hr : complexP + complexQ = complexR := by
    rcases complex_cases (complexP + complexQ) with h | h | h | h
    · exact (hsum h).elim
    · exact (hq (add_eq_left.mp h)).elim
    · exact (hp (add_eq_right.mp h)).elim
    · exact h
  let f := (fromZMod complexP).coprod (fromZMod complexQ)
  have f10 : f (1, 0) = complexP := by simp [f, fromZMod_one]
  have f01 : f (0, 1) = complexQ := by simp [f, fromZMod_one]
  have f11 : f (1, 1) = complexP + complexQ := by simp [f, fromZMod_one]
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩
    have bit (c : ZMod 2) : c = 0 ∨ c = 1 := by
      revert c
      decide
    rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl
    · intro _
      rfl
    · rw [f01]
      exact fun h => (hq h).elim
    · rw [f10]
      exact fun h => (hp h).elim
    · rw [f11]
      exact fun h => (hsum h).elim
  · intro P
    rcases complex_cases P with rfl | rfl | rfl | rfl
    · exact ⟨0, map_zero f⟩
    · exact ⟨(1, 0), f10⟩
    · exact ⟨(0, 1), f01⟩
    · exact ⟨(1, 1), f11.trans hr⟩

end OMA.P_mo_67512

open OMA.P_mo_67512 in
theorem OMA.solution : type_of% @OMA.S_mo_67512.main := by
  refine ⟨curve ℝ, elliptic ℝ, ?_, no_real_basis, inferInstance, ?_, ?_⟩
  · exact ⟨pointAt 0 (by simp), addOrderOf_eq_prime (twice_pointAt _ _) (pointAt_ne_zero _ _)⟩
  · exact ⟨Algebra.FormallyEtale.of_isSeparable ℝ ℂ,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  · have h : (curve ℝ).baseChange ℂ = curve ℂ := by
      simp [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [h]
    exact complex_basis
