import OMAStatements.S_mo_477358
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Algebraic.Basic

universe u

/-!
# Disproof of MathOverflow 477358

We show that `E(L) / E(L)_tors` need not be finitely generated. Take `p = 3`, `k = F_3`,
`K = F_3(t)`, and the non-constant Legendre elliptic curve `E : y^2 = x (x - 1) (x - t)` over `K`.
Inside an algebraic closure `Kbar` of `K`, the splitting field `L` of all prime-to-`3` torsion
contains all `2^r`-torsion of `E` and hence carries an infinite `2`-isogeny tower
`E_m : y^2 = x (x - 1) (x - lam_m)` with `u_m^2 = lam_m`, `a_m^2 = u_m`,
`lam_{m+1} = u_m / (1 + u_m)^2`, and `i^2 = -1`, all defined over `L`.

1. An inductive discrete valuation extending the `(a_0 - i)`-adic valuation shows that the
   quadratic tower `K_m = F_9(a_0, ..., a_m)` has `[K_m : K_0] = 2^m`, with `v_m(u_{m+1}) = 1`
   for every `m ≥ 1`.
2. In characteristic `3`, each `E_m(L)` admits the explicit Ulmer point
   `U(a_m) = (a_m, i a_m (a_m - 1)^2)`, pulled back along the dual `2^m`-isogeny to `R_m ∈ E(L)`.
3. Using the `a`-adic formal group filtration on `E_{a^4}`, the difference `D(a) = U(i a) - U(a)`
   has infinite order whenever `a` is transcendental over `F_3` (`4 • D(a)` lies in the formal
   group with uniformizer valuation `1`).
4. If `E(L) / E(L)_tors` were finitely generated, its finitely many generators would lie over a
   finite extension `F_0 / K`. Choosing `m` with `a_m ∉ F_0 · K_{m-1}`, an automorphism fixing
   `F_0 · K_{m-1}` and sending `a_m ↦ -a_m` sends `u_{m+1} ↦ -u_{m+1}` and
   `a_{m+1} ↦ ± i a_{m+1}` while fixing the `2^{m+1}`-isogeny `E → E_{m+1}`, forcing
   `U(± i a_{m+1}) - U(a_{m+1})` to be torsion, contradiction.
-/

namespace MO477358Proof

open scoped Classical
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

/-! ### Section 1: Characteristic-3 arithmetic helpers -/

section Char3Helpers

variable {F : Type*} [Field F] [CharP F 3]

private lemma three_eq_zero : (3 : F) = 0 := CharP.cast_eq_zero F 3

private lemma two_eq_neg_one : (2 : F) = -1 := by
  have h : (3 : F) = 0 := three_eq_zero
  have h1 : (2 : F) + 1 = 0 := by simpa [show (3 : F) = 2 + 1 by norm_num] using h
  exact eq_neg_of_add_eq_zero_left h1

private lemma two_ne_zero : (2 : F) ≠ 0 := by
  rw [two_eq_neg_one]; exact neg_ne_zero.mpr one_ne_zero

private lemma four_eq_one : (4 : F) = 1 := by
  have h : (2 : F) = -1 := two_eq_neg_one
  calc (4 : F) = 2 * 2 := by norm_num
    _ = (-1) * (-1) := by rw [h]
    _ = 1 := by ring

private lemma sub_cube_char3 (x y : F) : (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
  have h3 : (3 : F) = 0 := three_eq_zero
  calc (x - y) ^ 3 = x ^ 3 - y ^ 3 - 3 * x * y * (x - y) := by ring
    _ = x ^ 3 - y ^ 3 := by simp [h3]

private lemma add_cube_char3 (x y : F) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h3 : (3 : F) = 0 := three_eq_zero
  calc (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * x * y * (x + y) := by ring
    _ = x ^ 3 + y ^ 3 := by simp [h3]

private lemma char3_ring_elim (x : F) : 3 * x = 0 := by simp [three_eq_zero]

private lemma char3_two_mul (x : F) : 2 * x = -x := by rw [two_eq_neg_one]; ring

/-! ### Section 2: Legendre curves in characteristic 3 -/

/-- The Legendre Weierstrass curve `y^2 = x^3 - (lam + 1) x^2 + lam x = x (x - 1) (x - lam)`. -/
private def leg (lam : F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := -(lam + 1)
  a₃ := 0
  a₄ := lam
  a₆ := 0

omit [CharP F 3] in
private lemma leg_map {E : Type*} [Field E] [CharP E 3] (f : F →+* E) (lam : F) :
    (leg lam).map f = leg (f lam) := by
  simp [leg, WeierstrassCurve.map]

omit [CharP F 3] in
private lemma leg_equation (lam x y : F) :
    (leg lam).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - lam) := by
  rw [Affine.equation_iff]
  simp only [leg]
  constructor <;> intro h <;> linear_combination h

private lemma leg_nonsingular (lam : F) (h0 : lam ≠ 0) (h1 : lam ≠ 1) {x y : F}
    (heq : y ^ 2 = x * (x - 1) * (x - lam)) :
    (leg lam).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff, leg_equation]
  refine ⟨heq, ?_⟩
  simp only [leg]
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  have hy0 : y = 0 := by
    have : (2 : F) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [hy0, zero_pow (by positivity)] at heq
  have h3 : (3 : F) * x ^ 2 = 0 := by simp [three_eq_zero]
  have hx' : (lam + 1) * x + lam = 0 := by
    have : 3 * x ^ 2 + 2 * (-(lam + 1)) * x + lam = 0 := by linear_combination -hx
    rw [h3, zero_add, two_eq_neg_one] at this
    linear_combination this
  rcases mul_eq_zero.mp heq.symm with hxy | hxl
  · rcases mul_eq_zero.mp hxy with rfl | hx1
    · simp [h0] at hx'
    · have hx1' : x = 1 := sub_eq_zero.mp hx1
      rw [hx1'] at hx'
      have : lam = 1 := by
        have h2 : (2 : F) * lam + 1 = 0 := by linear_combination hx'
        rw [two_eq_neg_one] at h2
        linear_combination -h2
      exact h1 this
  · have hxl' : x = lam := sub_eq_zero.mp hxl
    rw [hxl'] at hx'
    have : lam ^ 2 - lam = 0 := by
      have h2 : lam ^ 2 + 2 * lam = 0 := by linear_combination hx'
      rw [two_eq_neg_one] at h2
      linear_combination h2
    have hfac : lam * (lam - 1) = 0 := by linear_combination this
    exact (mul_eq_zero.mp hfac).elim h0 (fun h => h1 (sub_eq_zero.mp h))

private lemma leg_delta (lam : F) : (leg lam).Δ = lam ^ 2 * (lam - 1) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, leg]
  have h16 : (16 : F) = 1 := by
    calc (16 : F) = 4 * 4 := by norm_num
      _ = 1 := by rw [four_eq_one]; ring
  calc -(0 ^ 2 + 4 * -(lam + 1)) ^ 2 *
          (0 ^ 2 * 0 + 4 * -(lam + 1) * 0 - 0 * 0 * lam + -(lam + 1) * 0 ^ 2 - lam ^ 2) -
        8 * (2 * lam + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 +
        9 * (0 ^ 2 + 4 * -(lam + 1)) * (2 * lam + 0 * 0) * (0 ^ 2 + 4 * 0)
      = (16 : F) * (lam ^ 2 * (lam - 1) ^ 2) := by ring
    _ = lam ^ 2 * (lam - 1) ^ 2 := by rw [h16, one_mul]

private lemma leg_isElliptic (lam : F) (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (leg lam).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, leg_delta]
  exact IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1)))

private lemma leg_j (lam : F) [(leg lam).IsElliptic] :
    (leg lam).j = (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2) := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', leg_delta,
    inv_mul_eq_div]
  congr 1
  have hc : (leg lam).c₄ = lam ^ 2 - lam + 1 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, leg]
    calc (0 ^ 2 + 4 * -(lam + 1)) ^ 2 - 24 * (2 * lam + 0 * 0)
        = (4 : F) * 4 * (lam ^ 2 - lam + 1) := by ring
      _ = lam ^ 2 - lam + 1 := by rw [four_eq_one]; ring
  rw [hc]

/-- Helper constructor for an affine point on `leg lam`. -/
private noncomputable def mkPt {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) (x y : F)
    (heq : y ^ 2 = x * (x - 1) * (x - lam)) : (leg lam).toAffine.Point :=
  Point.some _ _ (leg_nonsingular lam h0 h1 heq)

private lemma mkPt_neg {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) (x y : F)
    (heq : y ^ 2 = x * (x - 1) * (x - lam)) :
    -mkPt h0 h1 x y heq = mkPt h0 h1 x (-y) (by rw [neg_sq]; exact heq) := by
  rw [mkPt, Point.neg_some, mkPt]; congr 1; simp [Affine.negY, leg]

omit [CharP F 3] in
private lemma leg_negY (lam x y : F) : (leg lam).toAffine.negY x y = -y := by
  simp [Affine.negY, leg]

omit [CharP F 3] in
private lemma leg_addX (lam x₁ x₂ s : F) :
    (leg lam).toAffine.addX x₁ x₂ s = s ^ 2 + (lam + 1) - x₁ - x₂ := by
  simp only [Affine.addX, leg]; ring

omit [CharP F 3] in
private lemma leg_addY (lam x₁ x₂ y₁ s : F) :
    (leg lam).toAffine.addY x₁ x₂ y₁ s = s * (x₁ - (leg lam).toAffine.addX x₁ x₂ s) - y₁ := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, leg]; ring

omit [CharP F 3] in
private lemma leg_slope_ne (lam : F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    (leg lam).toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  simp [Affine.slope, hx]

private lemma leg_slope_eq (lam x y : F) (hy : y ≠ 0) :
    (leg lam).toAffine.slope x x y y = ((lam + 1) * x + lam) / (-y) := by
  have hny : y ≠ (leg lam).toAffine.negY x y := by
    rw [leg_negY]; intro h
    have : (2 : F) * y = 0 := by linear_combination h
    exact hy ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  rw [Affine.slope, if_pos rfl, if_neg hny, leg_negY]
  simp only [leg]
  congr 1
  · calc 3 * x ^ 2 + 2 * -(lam + 1) * x + lam - 0 * y
        = 3 * (x ^ 2 - (lam + 1) * x) + ((lam + 1) * x + lam) := by ring
      _ = (lam + 1) * x + lam := by simp [three_eq_zero]
  · calc y - -y = 2 * y := by ring
      _ = -y := char3_two_mul y

private lemma mkPt_add_ne {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    {x₁ y₁ x₂ y₂ : F} (he₁ : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - lam))
    (he₂ : y₂ ^ 2 = x₂ * (x₂ - 1) * (x₂ - lam)) (hx : x₁ ≠ x₂) :
    let s := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := s ^ 2 + (lam + 1) - x₁ - x₂
    let y₃ := s * (x₁ - x₃) - y₁
    ∃ he₃ : y₃ ^ 2 = x₃ * (x₃ - 1) * (x₃ - lam),
      mkPt h0 h1 x₁ y₁ he₁ + mkPt h0 h1 x₂ y₂ he₂ = mkPt h0 h1 x₃ y₃ he₃ := by
  dsimp only
  have hadd := Point.add_of_X_ne (h₁ := leg_nonsingular lam h0 h1 he₁)
    (h₂ := leg_nonsingular lam h0 h1 he₂) hx
  have hs := leg_slope_ne lam (y₁ := y₁) (y₂ := y₂) hx
  have hx₃ : (leg lam).toAffine.addX x₁ x₂ ((leg lam).toAffine.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (lam + 1) - x₁ - x₂ := by
    rw [leg_addX, hs]
  have hy₃ : (leg lam).toAffine.addY x₁ x₂ y₁ ((leg lam).toAffine.slope x₁ x₂ y₁ y₂) =
      (y₁ - y₂) / (x₁ - x₂) * (x₁ - (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (lam + 1) - x₁ - x₂)) - y₁ := by
    rw [leg_addY, hx₃, hs]
  have hns := Affine.nonsingular_add (leg_nonsingular lam h0 h1 he₁)
    (leg_nonsingular lam h0 h1 he₂) (fun h => hx h.1)
  have he₃ : ((y₁ - y₂) / (x₁ - x₂) *
      (x₁ - (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (lam + 1) - x₁ - x₂)) - y₁) ^ 2 =
      (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (lam + 1) - x₁ - x₂) *
      (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (lam + 1) - x₁ - x₂ - 1) *
      (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (lam + 1) - x₁ - x₂ - lam) := by
    have := (leg_equation lam _ _).mp hns.1
    rwa [hx₃, hy₃] at this
  refine ⟨he₃, ?_⟩
  simp only [mkPt]
  rw [hadd]
  congr 1

private lemma mkPt_double {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    {x y : F} (he : y ^ 2 = x * (x - 1) * (x - lam)) (hy : y ≠ 0) :
    let s := ((lam + 1) * x + lam) / (-y)
    let x₃ := s ^ 2 + (lam + 1) + x
    let y₃ := s * (x - x₃) - y
    ∃ he₃ : y₃ ^ 2 = x₃ * (x₃ - 1) * (x₃ - lam),
      mkPt h0 h1 x y he + mkPt h0 h1 x y he = mkPt h0 h1 x₃ y₃ he₃ := by
  dsimp only
  have hny : y ≠ (leg lam).toAffine.negY x y := by
    rw [leg_negY]; intro h
    exact hy ((mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination h)).resolve_left
      two_ne_zero)
  have hadd := Point.add_self_of_Y_ne (h₁ := leg_nonsingular lam h0 h1 he) hny
  have hs := leg_slope_eq lam x y hy
  have hx₃ : (leg lam).toAffine.addX x x ((leg lam).toAffine.slope x x y y) =
      (((lam + 1) * x + lam) / (-y)) ^ 2 + (lam + 1) + x := by
    rw [leg_addX, hs]
    calc (((lam + 1) * x + lam) / -y) ^ 2 + (lam + 1) - x - x
        = (((lam + 1) * x + lam) / -y) ^ 2 + (lam + 1) + x - 3 * x := by ring
      _ = (((lam + 1) * x + lam) / -y) ^ 2 + (lam + 1) + x := by simp [three_eq_zero]
  have hy₃ : (leg lam).toAffine.addY x x y ((leg lam).toAffine.slope x x y y) =
      ((lam + 1) * x + lam) / (-y) *
        (x - ((((lam + 1) * x + lam) / (-y)) ^ 2 + (lam + 1) + x)) - y := by
    rw [leg_addY, hx₃, hs]
  have hns := Affine.nonsingular_add (leg_nonsingular lam h0 h1 he)
    (leg_nonsingular lam h0 h1 he) (fun h => hny h.2)
  have he₃ := (leg_equation lam _ _).mp hns.1
  rw [hx₃, hy₃] at he₃
  refine ⟨he₃, ?_⟩
  simp only [mkPt]; rw [hadd]; congr 1

private lemma mkPt_double_zero {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    {x : F} (he : (0 : F) ^ 2 = x * (x - 1) * (x - lam)) :
    mkPt h0 h1 x 0 he + mkPt h0 h1 x 0 he = 0 := by
  exact Point.add_of_Y_eq (hx := rfl) (by rw [leg_negY, neg_zero])

private lemma mkPt_double_x {lam : F} (_h0 : lam ≠ 0) (_h1 : lam ≠ 1)
    {x y : F} (he : y ^ 2 = x * (x - 1) * (x - lam)) (hy : y ≠ 0) :
    (((lam + 1) * x + lam) / (-y)) ^ 2 + (lam + 1) + x = (x ^ 2 - lam) ^ 2 / y ^ 2 := by
  rw [div_pow, neg_sq, div_add', div_add', div_eq_div_iff]
  · calc (((lam + 1) * x + lam) ^ 2 + (lam + 1) * y ^ 2 + x * y ^ 2) * y ^ 2
        = (((lam + 1) * x + lam) ^ 2 + ((lam + 1) + x) * (x * (x - 1) * (x - lam))) * y ^ 2 := by
          rw [he]; ring
      _ = ((x ^ 2 - lam) ^ 2 + 3 * (lam * x ^ 2 + lam * x + lam ^ 2 * x)) * y ^ 2 := by ring
      _ = (x ^ 2 - lam) ^ 2 * y ^ 2 := by simp [three_eq_zero]
  all_goals exact pow_ne_zero 2 hy

/-! ### Section 3: Explicit 2-isogeny and dual 2-isogeny on Legendre curves in char 3 -/

private noncomputable def nextLam (u : F) : F := u / (1 + u) ^ 2

omit [CharP F 3] in
private lemma nextLam_ne_zero {u : F} (hu0 : u ≠ 0) (hum1 : 1 + u ≠ 0) :
    nextLam u ≠ 0 :=
  div_ne_zero hu0 (pow_ne_zero 2 hum1)

private lemma nextLam_sub_one {u : F} (hum1 : 1 + u ≠ 0) :
    1 - nextLam u = (1 - u) ^ 2 / (1 + u) ^ 2 := by
  unfold nextLam
  have h2 : (1 + u) ^ 2 ≠ 0 := pow_ne_zero 2 hum1
  field_simp [h2]
  calc (1 + u) ^ 2 - u = (1 - u) ^ 2 + 3 * u := by ring
    _ = (1 - u) ^ 2 := by simp [three_eq_zero]

private lemma nextLam_ne_one {u : F} (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) :
    nextLam u ≠ 1 := by
  intro h
  have h0 : 1 - nextLam u = 0 := sub_eq_zero.mpr h.symm
  rw [nextLam_sub_one hum1, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact hu1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)).symm
  · exact pow_ne_zero 2 hum1 h0

private lemma phi_eq' {u x y : F} (hum1 : 1 + u ≠ 0) (hx : x ≠ 0)
    (he : y ^ 2 = x * (x - 1) * (x - u ^ 2)) :
    ((x ^ 2 - u ^ 2) * y / ((1 + u) ^ 3 * x ^ 2)) ^ 2 =
      ((x + u) ^ 2 / ((1 + u) ^ 2 * x)) *
      ((x + u) ^ 2 / ((1 + u) ^ 2 * x) - 1) *
      ((x + u) ^ 2 / ((1 + u) ^ 2 * x) - nextLam u) := by
  have h1 : (x + u) ^ 2 / ((1 + u) ^ 2 * x) - 1 =
      (x - 1) * (x - u ^ 2) / ((1 + u) ^ 2 * x) := by
    field_simp [hum1, hx]; ring
  have h2 : (x + u) ^ 2 / ((1 + u) ^ 2 * x) - nextLam u =
      (x - u) ^ 2 / ((1 + u) ^ 2 * x) := by
    unfold nextLam
    field_simp [hum1, hx]
    linear_combination (u * x) * (three_eq_zero (F := F))
  rw [h1, h2]
  field_simp [hum1, hx]
  rw [he]; ring

/-- The 2-isogeny `leg (u^2) → leg (nextLam u)` with kernel `{0, (0, 0)}`. -/
private noncomputable def phiFun {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) :
    (leg (u ^ 2)).toAffine.Point → (leg (nextLam u)).toAffine.Point
  | 0 => 0
  | Point.some x y h =>
    if hx : x = 0 then 0
    else mkPt (nextLam_ne_zero hu0 hum1) (nextLam_ne_one hu1 hum1)
      ((x + u) ^ 2 / ((1 + u) ^ 2 * x))
      ((x ^ 2 - u ^ 2) * y / ((1 + u) ^ 3 * x ^ 2))
      (phi_eq' hum1 hx ((leg_equation (u ^ 2) x y).mp h.1))

private lemma psi_eq' {u xp yp : F} (hum1 : 1 + u ≠ 0) (hxp : xp ≠ 1)
    (he : yp ^ 2 = xp * (xp - 1) * (xp - nextLam u)) :
    (-((1 + u) * ((1 + u) * xp + 1) * ((1 + u) * xp + u) * yp / (xp - 1) ^ 2)) ^ 2 =
      ((1 + u) ^ 2 * xp * (xp - nextLam u) / (xp - 1)) *
      ((1 + u) ^ 2 * xp * (xp - nextLam u) / (xp - 1) - 1) *
      ((1 + u) ^ 2 * xp * (xp - nextLam u) / (xp - 1) - u ^ 2) := by
  have hsub : xp - 1 ≠ 0 := sub_ne_zero.mpr hxp
  have hmul : (1 + u) ^ 2 * xp * (xp - nextLam u) = (1 + u) ^ 2 * xp ^ 2 - u * xp := by
    unfold nextLam; field_simp [hum1]
  have h1 : (1 + u) ^ 2 * xp * (xp - nextLam u) / (xp - 1) - 1 =
      ((1 + u) * xp + 1) ^ 2 / (xp - 1) := by
    rw [hmul]; field_simp [hsub]
    linear_combination -((1 + u) * xp) * (three_eq_zero (F := F))
  have h2 : (1 + u) ^ 2 * xp * (xp - nextLam u) / (xp - 1) - u ^ 2 =
      ((1 + u) * xp + u) ^ 2 / (xp - 1) := by
    rw [hmul]; field_simp [hsub]
    linear_combination -(u * (1 + u) * xp) * (three_eq_zero (F := F))
  rw [h1, h2]
  field_simp [hsub]
  rw [he]; ring

/-- The dual 2-isogeny `leg (nextLam u) → leg (u^2)` with kernel `{0, (1, 0)}`. -/
private noncomputable def psiFun {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) :
    (leg (nextLam u)).toAffine.Point → (leg (u ^ 2)).toAffine.Point
  | 0 => 0
  | Point.some xp yp h =>
    have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
    have hu21 : u ^ 2 ≠ 1 := by
      intro h1
      have : (u - 1) * (1 + u) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).elim (fun h => hu1 (sub_eq_zero.mp h)) hum1
    if hxp : xp = 1 then 0
    else mkPt hu20 hu21
      ((1 + u) ^ 2 * xp * (xp - nextLam u) / (xp - 1))
      (-((1 + u) * ((1 + u) * xp + 1) * ((1 + u) * xp + u) * yp / (xp - 1) ^ 2))
      (psi_eq' hum1 hxp ((leg_equation (nextLam u) xp yp).mp h.1))

omit [CharP F 3] in
private lemma u_sq_ne_one {u : F} (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) : u ^ 2 ≠ 1 := by
  intro h1
  have : (u - 1) * (1 + u) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).elim (fun h => hu1 (sub_eq_zero.mp h)) hum1

private lemma phiFun_neg {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0)
    (P : (leg (u ^ 2)).toAffine.Point) :
    phiFun hu0 hu1 hum1 (-P) = -phiFun hu0 hu1 hum1 P := by
  cases P with
  | zero => simp [← Point.zero_def, phiFun]
  | some x y h =>
    rw [Point.neg_some]
    simp only [phiFun, leg_negY]
    split_ifs with hx
    · simp
    · rw [mkPt_neg]; simp only [mkPt]; congr 2; ring

private lemma phiFun_translate {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0)
    (P : (leg (u ^ 2)).toAffine.Point) :
    phiFun hu0 hu1 hum1
      (P + mkPt (pow_ne_zero 2 hu0) (u_sq_ne_one hu1 hum1) 0 0 (by ring)) =
      phiFun hu0 hu1 hum1 P := by
  have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hu21 : u ^ 2 ≠ 1 := u_sq_ne_one hu1 hum1
  cases P with
  | zero => rw [← Point.zero_def, zero_add]; simp [phiFun, mkPt]
  | some x y h =>
    have he := (leg_equation (u ^ 2) x y).mp h.1
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using he)
      subst hy
      have : Point.some _ _ h = mkPt hu20 hu21 0 0 (by ring) := rfl
      rw [this, mkPt_double_zero]; simp [phiFun, mkPt]
    · have : Point.some _ _ h = mkPt hu20 hu21 x y he := rfl
      rw [this]
      obtain ⟨he₃, hadd⟩ := mkPt_add_ne hu20 hu21 he (x₂ := 0) (y₂ := 0) (by ring) hx
      rw [hadd]
      have hx₃ : ((y - 0) / (x - 0)) ^ 2 + (u ^ 2 + 1) - x - 0 = u ^ 2 / x := by
        simp only [sub_zero]; field_simp [hx]; rw [he]; ring
      have hy₃ : (y - 0) / (x - 0) *
          (x - (((y - 0) / (x - 0)) ^ 2 + (u ^ 2 + 1) - x - 0)) - y = -(u ^ 2 * y / x ^ 2) := by
        rw [hx₃]; field_simp [hx]; ring
      have hx₃0 : ((y - 0) / (x - 0)) ^ 2 + (u ^ 2 + 1) - x - 0 ≠ 0 := by
        rw [hx₃]; exact div_ne_zero hu20 hx
      simp only [phiFun, mkPt]; rw [dif_neg hx, dif_neg hx₃0]
      congr 1
      · rw [hx₃]; field_simp [hx, hu0, hum1]; ring
      · rw [hy₃, hx₃]; field_simp [hx, hu0, hum1]; ring

private lemma phiFun_double {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0)
    (P : (leg (u ^ 2)).toAffine.Point) :
    phiFun hu0 hu1 hum1 (P + P) = phiFun hu0 hu1 hum1 P + phiFun hu0 hu1 hum1 P := by
  have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hu21 : u ^ 2 ≠ 1 := u_sq_ne_one hu1 hum1
  have hl0 := nextLam_ne_zero hu0 hum1
  have hl1 := nextLam_ne_one hu1 hum1
  cases P with
  | zero => simp [← Point.zero_def, phiFun]
  | some x y h =>
    have he := (leg_equation (u ^ 2) x y).mp h.1
    have hP : Point.some _ _ h = mkPt hu20 hu21 x y he := rfl
    rw [hP]
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using he)
      subst hy
      rw [mkPt_double_zero]; simp [phiFun, mkPt]
    · by_cases hy : y = 0
      · subst hy
        rw [mkPt_double_zero]
        simp only [phiFun, mkPt, dif_neg hx, mul_zero, zero_div]
        exact (mkPt_double_zero hl0 hl1 (by simpa using phi_eq' hum1 hx he)).symm
      · obtain ⟨he₃, hadd⟩ := mkPt_double hu20 hu21 he hy
        rw [hadd]
        set s := ((u ^ 2 + 1) * x + u ^ 2) / (-y)
        set x₃ := s ^ 2 + (u ^ 2 + 1) + x
        set y₃ := s * (x - x₃) - y
        have hx₃_eq : x₃ = (x ^ 2 - u ^ 2) ^ 2 / y ^ 2 := mkPt_double_x hu20 hu21 he hy
        by_cases hxu : x ^ 2 - u ^ 2 = 0
        · have hx₃0 : x₃ = 0 := by rw [hx₃_eq, hxu]; simp
          change phiFun hu0 hu1 hum1 (mkPt hu20 hu21 x₃ y₃ he₃) = _
          have he0' : (0 : F) ^ 2 = ((x + u) ^ 2 / ((1 + u) ^ 2 * x)) *
              ((x + u) ^ 2 / ((1 + u) ^ 2 * x) - 1) *
              ((x + u) ^ 2 / ((1 + u) ^ 2 * x) - nextLam u) := by
            simpa [hxu] using phi_eq' hum1 hx he
          simp only [phiFun, mkPt, dif_neg hx, dif_pos hx₃0, hxu, zero_mul, zero_div]
          exact (mkPt_double_zero hl0 hl1 he0').symm
        · have hx₃0 : x₃ ≠ 0 := by
            rw [hx₃_eq]; exact div_ne_zero (pow_ne_zero 2 hxu) (pow_ne_zero 2 hy)
          set xp := (x + u) ^ 2 / ((1 + u) ^ 2 * x)
          set yp := (x ^ 2 - u ^ 2) * y / ((1 + u) ^ 3 * x ^ 2)
          have hyp : yp ≠ 0 := div_ne_zero (mul_ne_zero hxu hy)
            (mul_ne_zero (pow_ne_zero 3 hum1) (pow_ne_zero 2 hx))
          change phiFun hu0 hu1 hum1 (mkPt hu20 hu21 x₃ y₃ he₃) = _
          simp only [phiFun, mkPt, dif_neg hx, dif_neg hx₃0]
          obtain ⟨he', hadd'⟩ := mkPt_double hl0 hl1 (phi_eq' hum1 hx he) hyp
          change mkPt hl0 hl1 _ _ (phi_eq' hum1 hx₃0 he₃) =
              mkPt hl0 hl1 xp yp (phi_eq' hum1 hx he) + mkPt hl0 hl1 xp yp (phi_eq' hum1 hx he)
          rw [hadd']; simp only [mkPt]
          have hxp_eq : ((x₃ + u) ^ 2 / ((1 + u) ^ 2 * x₃)) =
              (((nextLam u + 1) * xp + nextLam u) / (-yp)) ^ 2 + (nextLam u + 1) + xp := by
            rw [mkPt_double_x hl0 hl1 (phi_eq' hum1 hx he) hyp]
            simp only [nextLam]
            rw [hx₃_eq]
            field_simp [hx, hy, hum1, hxu]
            rw [he]
            have h3 : (3 : F) = 0 := three_eq_zero
            linear_combination
              (((x ^ 2 - u ^ 2) ^ 2 + u * (x * (x - 1) * (x - u ^ 2)) +
                ((x + u) ^ 4 - x ^ 2 * u * (1 + u) ^ 2)) * (-u * x * (x + u) ^ 2)) * h3
          rw [Point.some.injEq]
          refine ⟨hxp_eq, ?_⟩
          · have hnl4 : nextLam u = 4 * u / (1 + u) ^ 2 := by
              rw [four_eq_one, one_mul]; rfl
            have hsZ : s = (3 * x ^ 2 - 2 * (u ^ 2 + 1) * x + u ^ 2) / (2 * y) := by
              simp only [s]; rw [three_eq_zero, two_eq_neg_one]; ring
            have hx3Z : x₃ = (x ^ 2 - u ^ 2) ^ 2 / (4 * y ^ 2) := by
              rw [four_eq_one, one_mul]; exact hx₃_eq
            have hspZ : ((nextLam u + 1) * xp + nextLam u) / (-yp) =
                (3 * xp ^ 2 - 2 * (4 * u / (1 + u) ^ 2 + 1) * xp + 4 * u / (1 + u) ^ 2) /
                  (2 * yp) := by
              rw [← hnl4, three_eq_zero, two_eq_neg_one]; ring
            rw [← hxp_eq, hspZ]
            change (x₃ ^ 2 - u ^ 2) * (s * (x - x₃) - y) / ((1 + u) ^ 3 * x₃ ^ 2) = _
            set P : F := x * (x - 1) * (x - u ^ 2)
            have hP_eq : y ^ 2 = P := he
            have hP0 : P ≠ 0 := by rw [← hP_eq]; exact pow_ne_zero 2 hy
            have hx3P : x₃ = (x ^ 2 - u ^ 2) ^ 2 / (4 * P) := by rw [← hP_eq]; exact hx3Z
            have h40 : (4 : F) ≠ 0 := by rw [four_eq_one]; exact one_ne_zero
            have h20 : (2 : F) ≠ 0 := two_ne_zero
            have hrhs_x' : (x₃ + u) ^ 2 / ((1 + u) ^ 2 * x₃) =
                ((x ^ 2 - u ^ 2) ^ 2 + 4 * u * P) ^ 2 /
                  (4 * (1 + u) ^ 2 * P * (x ^ 2 - u ^ 2) ^ 2) := by
              rw [hx3P]; field_simp [hum1, hxu, hP0, h40]
            rw [hrhs_x', hsZ, hx3P]
            simp only [xp, yp]
            field_simp [hx, hy, hum1, hxu, hP0, h40, h20]
            rw [hP_eq]; simp only [P]; ring

omit [CharP F 3] in
/-- Generic y-coordinate addition identity for `phiFun`. -/
private lemma phiFun_add_generic_y {u x₁ y₁ x₂ y₂ : F}
    (hum1 : 1 + u ≠ 0) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (he₁ : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - u ^ 2))
    (he₂ : y₂ ^ 2 = x₂ * (x₂ - 1) * (x₂ - u ^ 2))
    (hdx : x₁ - x₂ ≠ 0) (hxp_diff : x₁ * x₂ - u ^ 2 ≠ 0)
    {x₃ : F} (hx₃0 : x₃ ≠ 0)
    (hx₃_mul : x₃ * (x₁ - x₂) ^ 2 =
      u ^ 2 * (x₁ + x₂) - 2 * y₁ * y₂ + x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1)))
    (hx₃_conj : x₃ *
      (u ^ 2 * (x₁ + x₂) + 2 * y₁ * y₂ + x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) =
      (x₁ * x₂ - u ^ 2) ^ 2) :
    let xp₁ := (x₁ + u) ^ 2 / ((1 + u) ^ 2 * x₁)
    let yp₁ := (x₁ ^ 2 - u ^ 2) * y₁ / ((1 + u) ^ 3 * x₁ ^ 2)
    let yp₂ := (x₂ ^ 2 - u ^ 2) * y₂ / ((1 + u) ^ 3 * x₂ ^ 2)
    let dxp := (x₁ - x₂) * (x₁ * x₂ - u ^ 2) / ((1 + u) ^ 2 * x₁ * x₂)
    let xp₃ := (x₃ + u) ^ 2 / ((1 + u) ^ 2 * x₃)
    (x₃ ^ 2 - u ^ 2) * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₃) - y₁) / ((1 + u) ^ 3 * x₃ ^ 2) =
      (yp₁ - yp₂) / dxp * (xp₁ - xp₃) - yp₁ := by
  intro xp₁ yp₁ yp₂ dxp xp₃
  let P₁ : F := x₁ * (x₁ - 1) * (x₁ - u ^ 2)
  let P₂ : F := x₂ * (x₂ - 1) * (x₂ - u ^ 2)
  have hP₁ : y₁ ^ 2 = P₁ := he₁
  have hP₂ : y₂ ^ 2 = P₂ := he₂
  let A₀ : F := u ^ 2 * (x₁ + x₂) + x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))
  let A : F := A₀ - 2 * y₁ * y₂
  let B : F := A₀ + 2 * y₁ * y₂
  have hdir : x₃ = A / (x₁ - x₂) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hdx)]
    calc x₃ * (x₁ - x₂) ^ 2 = _ := hx₃_mul
      _ = A := by simp only [A, A₀]; ring
  have hinv : 1 / x₃ = B / (x₁ * x₂ - u ^ 2) ^ 2 := by
    rw [div_eq_div_iff hx₃0 (pow_ne_zero 2 hxp_diff)]
    have hc : x₃ * B = (x₁ * x₂ - u ^ 2) ^ 2 := by
      calc x₃ * B = x₃ * (u ^ 2 * (x₁ + x₂) + 2 * y₁ * y₂ +
            x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) := by simp only [B, A₀]; ring
        _ = (x₁ * x₂ - u ^ 2) ^ 2 := hx₃_conj
    linear_combination hc.symm
  have hxp₃_eq : xp₃ = (x₃ + 2 * u + u ^ 2 * (1 / x₃)) / (1 + u) ^ 2 := by
    simp only [xp₃]; field_simp [hum1, hx₃0]; ring
  have hlhs0 : (x₃ ^ 2 - u ^ 2) * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₃) - y₁) /
      ((1 + u) ^ 3 * x₃ ^ 2) =
      (1 - u ^ 2 * (1 / x₃) ^ 2) * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₃) - y₁) / (1 + u) ^ 3 := by
    field_simp [hum1, hx₃0]
  rw [hlhs0, hxp₃_eq, hinv, hdir]
  have hB_sq : B ^ 2 = A₀ ^ 2 + 4 * P₁ * P₂ + 4 * A₀ * y₁ * y₂ := by
    calc B ^ 2 = A₀ ^ 2 + 4 * y₁ ^ 2 * y₂ ^ 2 + 4 * A₀ * y₁ * y₂ := by simp only [B]; ring
      _ = A₀ ^ 2 + 4 * P₁ * P₂ + 4 * A₀ * y₁ * y₂ := by rw [hP₁, hP₂]
  let E₀ : F := (x₁ * x₂ - u ^ 2) ^ 4 - u ^ 2 * (A₀ ^ 2 + 4 * P₁ * P₂)
  let E₁ : F := -4 * u ^ 2 * A₀
  have hE : 1 - u ^ 2 * (B / (x₁ * x₂ - u ^ 2) ^ 2) ^ 2 =
      (E₀ + E₁ * y₁ * y₂) / (x₁ * x₂ - u ^ 2) ^ 4 := by
    field_simp [hxp_diff]; rw [hB_sq]; simp only [E₀, E₁]; ring
  let F₁ : F := x₁ * (x₁ - x₂) ^ 2 - A₀ - (x₁ - x₂) ^ 3 - 2 * P₂
  let F₂ : F := -(x₁ * (x₁ - x₂) ^ 2 - A₀) + 2 * P₁
  have hF : (y₁ - y₂) / (x₁ - x₂) * (x₁ - A / (x₁ - x₂) ^ 2) - y₁ =
      (F₁ * y₁ + F₂ * y₂) / (x₁ - x₂) ^ 3 := by
    field_simp [hdx]
    calc ((y₁ - y₂) * (x₁ * (x₁ - x₂) ^ 2 - A) - y₁ * (x₁ - x₂) ^ 3)
        = (x₁ * (x₁ - x₂) ^ 2 - A₀ - (x₁ - x₂) ^ 3 - 2 * y₂ ^ 2) * y₁ +
            (-(x₁ * (x₁ - x₂) ^ 2 - A₀) + 2 * y₁ ^ 2) * y₂ := by simp only [A]; ring
      _ = y₁ * F₁ + y₂ * F₂ := by rw [hP₁, hP₂]; ring
  have hbilin : ∀ a b c d : F, (a + b * y₁ * y₂) * (c * y₁ + d * y₂) =
      (a * c + b * d * P₂) * y₁ + (a * d + b * c * P₁) * y₂ := fun a b c d => by
    rw [← hP₁, ← hP₂]; ring
  rw [hE, hF]
  have hlhs1 : (E₀ + E₁ * y₁ * y₂) / (x₁ * x₂ - u ^ 2) ^ 4 *
      ((F₁ * y₁ + F₂ * y₂) / (x₁ - x₂) ^ 3) / (1 + u) ^ 3 =
      ((E₀ * F₁ + E₁ * F₂ * P₂) * y₁ + (E₀ * F₂ + E₁ * F₁ * P₁) * y₂) /
        ((1 + u) ^ 3 * (x₁ * x₂ - u ^ 2) ^ 4 * (x₁ - x₂) ^ 3) := by
    rw [← hbilin]; field_simp [hum1, hdx, hxp_diff]
  rw [hlhs1]
  let G₁ : F := (x₁ ^ 2 - u ^ 2) * x₂ ^ 2
  let G₂ : F := -(x₂ ^ 2 - u ^ 2) * x₁ ^ 2
  let H₀ : F := (x₁ + u) ^ 2 * x₂ * (x₁ - x₂) ^ 2 * (x₁ * x₂ - u ^ 2) ^ 2 -
    x₁ * x₂ * (A₀ * (x₁ * x₂ - u ^ 2) ^ 2 +
      2 * u * (x₁ - x₂) ^ 2 * (x₁ * x₂ - u ^ 2) ^ 2 +
      u ^ 2 * A₀ * (x₁ - x₂) ^ 2)
  let H₁ : F := 2 * x₁ * x₂ * ((x₁ * x₂ - u ^ 2) ^ 2 - u ^ 2 * (x₁ - x₂) ^ 2)
  have hrhs1 : (yp₁ - yp₂) / dxp *
      (xp₁ - (A / (x₁ - x₂) ^ 2 + 2 * u + u ^ 2 * (B / (x₁ * x₂ - u ^ 2) ^ 2)) / (1 + u) ^ 2) -
      yp₁ =
      ((H₀ + H₁ * y₁ * y₂) * (G₁ * y₁ + G₂ * y₂) -
        (x₁ ^ 2 - u ^ 2) * x₂ ^ 2 * (x₁ - x₂) ^ 3 * (x₁ * x₂ - u ^ 2) ^ 3 * y₁) /
        ((1 + u) ^ 3 * x₁ ^ 2 * x₂ ^ 2 * (x₁ - x₂) ^ 3 * (x₁ * x₂ - u ^ 2) ^ 3) := by
    simp only [yp₁, yp₂, xp₁, dxp, A, B, G₁, G₂, H₀, H₁]
    field_simp [hum1, hx₁, hx₂, hdx, hxp_diff]; ring
  rw [hrhs1, hbilin, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hum1) (pow_ne_zero 4 hxp_diff)) (pow_ne_zero 3 hdx))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hum1) (pow_ne_zero 2 hx₁))
      (pow_ne_zero 2 hx₂)) (pow_ne_zero 3 hdx)) (pow_ne_zero 3 hxp_diff))]
  have hc1 : (E₀ * F₁ + E₁ * F₂ * P₂) * (x₁ ^ 2 * x₂ ^ 2) =
      (H₀ * G₁ + H₁ * G₂ * P₂ -
        (x₁ ^ 2 - u ^ 2) * x₂ ^ 2 * (x₁ - x₂) ^ 3 * (x₁ * x₂ - u ^ 2) ^ 3) *
        (x₁ * x₂ - u ^ 2) := by
    dsimp only [E₀, E₁, F₁, F₂, G₁, G₂, H₀, H₁, A₀, P₁, P₂]; ring
  have hc2 : (E₀ * F₂ + E₁ * F₁ * P₁) * (x₁ ^ 2 * x₂ ^ 2) =
      (H₀ * G₂ + H₁ * G₁ * P₁) * (x₁ * x₂ - u ^ 2) := by
    dsimp only [E₀, E₁, F₁, F₂, G₁, G₂, H₀, H₁, A₀, P₁, P₂]; ring
  linear_combination
    ((1 + u) ^ 3 * (x₁ * x₂ - u ^ 2) ^ 3 * (x₁ - x₂) ^ 3 * y₁) * hc1 +
    ((1 + u) ^ 3 * (x₁ * x₂ - u ^ 2) ^ 3 * (x₁ - x₂) ^ 3 * y₂) * hc2

private noncomputable def phiHom {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) :
    (leg (u ^ 2)).toAffine.Point →+ (leg (nextLam u)).toAffine.Point where
  toFun := phiFun hu0 hu1 hum1
  map_zero' := rfl
  map_add' P Q := by
    have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
    have hu21 : u ^ 2 ≠ 1 := u_sq_ne_one hu1 hum1
    have hl0 := nextLam_ne_zero hu0 hum1
    have hl1 := nextLam_ne_one hu1 hum1
    set T0 : (leg (u ^ 2)).toAffine.Point := mkPt hu20 hu21 0 0 (by ring)
    have hT0_two : T0 + T0 = 0 := mkPt_double_zero hu20 hu21 _
    cases P with
    | zero => simp [← Point.zero_def, phiFun]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [← Point.zero_def, phiFun]
      | some x₂ y₂ h₂ =>
        have he₁ := (leg_equation (u ^ 2) x₁ y₁).mp h₁.1
        have he₂ := (leg_equation (u ^ 2) x₂ y₂).mp h₂.1
        have hP : Point.some _ _ h₁ = mkPt hu20 hu21 x₁ y₁ he₁ := rfl
        have hQ : Point.some _ _ h₂ = mkPt hu20 hu21 x₂ y₂ he₂ := rfl
        by_cases hx₁ : x₁ = 0
        · subst hx₁
          have hy₁ : y₁ = 0 := sq_eq_zero_iff.mp (by simpa using he₁)
          subst hy₁
          have : Point.some _ _ h₁ = T0 := rfl
          rw [this, add_comm, phiFun_translate]
          have h0T : phiFun hu0 hu1 hum1 T0 = 0 := by simp [T0, phiFun, mkPt]
          rw [h0T, zero_add]
        · by_cases hx₂ : x₂ = 0
          · subst hx₂
            have hy₂ : y₂ = 0 := sq_eq_zero_iff.mp (by simpa using he₂)
            subst hy₂
            have : Point.some _ _ h₂ = T0 := rfl
            rw [this, phiFun_translate]
            have h0T : phiFun hu0 hu1 hum1 T0 = 0 := by simp [T0, phiFun, mkPt]
            rw [h0T, add_zero]
          · by_cases hxeq : x₁ = x₂
            · subst hxeq
              have hyeq : y₁ = y₂ ∨ y₁ = -y₂ := sq_eq_sq_iff_eq_or_eq_neg.mp (he₁.trans he₂.symm)
              rcases hyeq with rfl | rfl
              · have : Point.some _ _ h₁ = Point.some _ _ h₂ := rfl
                rw [this]; exact phiFun_double hu0 hu1 hum1 _
              · have : Point.some _ _ h₁ = -Point.some _ _ h₂ := by
                  rw [hP, hQ, mkPt_neg]
                rw [this, neg_add_cancel, phiFun_neg, neg_add_cancel]; rfl
            · by_cases hprod : x₁ * x₂ = u ^ 2
              · -- Q = ±(P + T0), reducing immediately to phiFun_translate and phiFun_double!
                have hx₂_eq : x₂ = u ^ 2 / x₁ := by
                  rw [eq_div_iff hx₁, mul_comm]; exact hprod
                obtain ⟨heT, haddT⟩ := mkPt_add_ne hu20 hu21 he₁ (x₂ := 0) (y₂ := 0) (by ring) hx₁
                have hxT : ((y₁ - 0) / (x₁ - 0)) ^ 2 + (u ^ 2 + 1) - x₁ - 0 = x₂ := by
                  rw [hx₂_eq]; simp only [sub_zero]; field_simp [hx₁]; rw [he₁]; ring
                have hyeq : ((y₁ - 0) / (x₁ - 0) *
                    (x₁ - (((y₁ - 0) / (x₁ - 0)) ^ 2 + (u ^ 2 + 1) - x₁ - 0)) - y₁) = y₂ ∨
                    ((y₁ - 0) / (x₁ - 0) *
                    (x₁ - (((y₁ - 0) / (x₁ - 0)) ^ 2 + (u ^ 2 + 1) - x₁ - 0)) - y₁) = -y₂ :=
                  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [heT, hxT, he₂])
                rcases hyeq with hyT | hyT
                · have hQT : Point.some _ _ h₂ = Point.some _ _ h₁ + T0 := by
                    rw [hP, hQ, haddT]; simp only [mkPt]; congr 1
                    · exact hxT.symm
                    · exact hyT.symm
                  rw [hQT, ← add_assoc, phiFun_translate, phiFun_translate, phiFun_double]
                · have hQT : Point.some _ _ h₂ = -(Point.some _ _ h₁ + T0) := by
                    rw [hP, hQ, haddT, mkPt_neg]; simp only [mkPt]; congr 1
                    · exact hxT.symm
                    · exact (neg_eq_iff_eq_neg.mpr hyT).symm
                  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = T0 := by
                    have hnegT : -T0 = T0 := (neg_eq_iff_add_eq_zero.mpr hT0_two)
                    rw [hQT, neg_add_rev, hnegT]; abel
                  rw [hsum, hQT, phiFun_neg, phiFun_translate, add_neg_cancel]
                  simp [T0, phiFun, mkPt]
              · -- Generic case: x₁ ≠ x₂ and x₁ * x₂ ≠ u^2, so xp₁ ≠ xp₂ and x₃ ≠ 0.
                set xp₁ := (x₁ + u) ^ 2 / ((1 + u) ^ 2 * x₁)
                set yp₁ := (x₁ ^ 2 - u ^ 2) * y₁ / ((1 + u) ^ 3 * x₁ ^ 2)
                set xp₂ := (x₂ + u) ^ 2 / ((1 + u) ^ 2 * x₂)
                set yp₂ := (x₂ ^ 2 - u ^ 2) * y₂ / ((1 + u) ^ 3 * x₂ ^ 2)
                have hxp_ne : xp₁ ≠ xp₂ := by
                  intro h
                  simp only [xp₁, xp₂] at h
                  have h' : (x₁ + u) ^ 2 * ((1 + u) ^ 2 * x₂) =
                      (x₂ + u) ^ 2 * ((1 + u) ^ 2 * x₁) := by
                    have h1 := mul_ne_zero (pow_ne_zero 2 hum1) hx₁
                    have h2 := mul_ne_zero (pow_ne_zero 2 hum1) hx₂
                    exact (div_eq_div_iff h1 h2).mp h
                  have hfac : (1 + u) ^ 2 * (x₁ - x₂) * (x₁ * x₂ - u ^ 2) = 0 := by
                    linear_combination h'
                  rcases mul_eq_zero.mp hfac with hfac | hfac
                  · rcases mul_eq_zero.mp hfac with hfac | hfac
                    · exact pow_ne_zero 2 hum1 hfac
                    · exact hxeq (sub_eq_zero.mp hfac)
                  · exact hprod (sub_eq_zero.mp hfac)
                obtain ⟨he₃, hadd⟩ := mkPt_add_ne hu20 hu21 he₁ he₂ hxeq
                rw [hP, hQ, hadd]
                set s := (y₁ - y₂) / (x₁ - x₂)
                set x₃ := s ^ 2 + (u ^ 2 + 1) - x₁ - x₂
                set y₃ := s * (x₁ - x₃) - y₁
                have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxeq
                have hxp_diff : x₁ * x₂ - u ^ 2 ≠ 0 := sub_ne_zero.mpr hprod
                have hx₃_mul : x₃ * (x₁ - x₂) ^ 2 =
                    u ^ 2 * (x₁ + x₂) - 2 * y₁ * y₂ +
                      x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1)) := by
                  have : x₃ * (x₁ - x₂) ^ 2 =
                      (y₁ - y₂) ^ 2 + ((u ^ 2 + 1) - x₁ - x₂) * (x₁ - x₂) ^ 2 := by
                    simp only [x₃, s]; field_simp [hdx]; ring
                  rw [this]
                  calc (y₁ - y₂) ^ 2 + (u ^ 2 + 1 - x₁ - x₂) * (x₁ - x₂) ^ 2
                      = y₁ ^ 2 + y₂ ^ 2 - 2 * y₁ * y₂ +
                        (u ^ 2 + 1 - x₁ - x₂) * (x₁ - x₂) ^ 2 := by ring
                    _ = x₁ * (x₁ - 1) * (x₁ - u ^ 2) + x₂ * (x₂ - 1) * (x₂ - u ^ 2) -
                        2 * y₁ * y₂ + (u ^ 2 + 1 - x₁ - x₂) * (x₁ - x₂) ^ 2 := by rw [he₁, he₂]
                    _ = u ^ 2 * (x₁ + x₂) - 2 * y₁ * y₂ +
                        x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1)) := by ring
                have hx₃_conj : x₃ *
                    (u ^ 2 * (x₁ + x₂) + 2 * y₁ * y₂ +
                      x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) =
                    (x₁ * x₂ - u ^ 2) ^ 2 := by
                  have hprod_eq : (x₃ * (x₁ - x₂) ^ 2) *
                      (u ^ 2 * (x₁ + x₂) + 2 * y₁ * y₂ +
                        x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) =
                      (x₁ * x₂ - u ^ 2) ^ 2 * (x₁ - x₂) ^ 2 := by
                    rw [hx₃_mul]
                    have hy12 : (2 * y₁ * y₂) ^ 2 =
                        4 * (x₁ * (x₁ - 1) * (x₁ - u ^ 2)) * (x₂ * (x₂ - 1) * (x₂ - u ^ 2)) := by
                      rw [← he₁, ← he₂]; ring
                    calc (u ^ 2 * (x₁ + x₂) - 2 * y₁ * y₂ +
                            x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) *
                          (u ^ 2 * (x₁ + x₂) + 2 * y₁ * y₂ +
                            x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1)))
                        = (u ^ 2 * (x₁ + x₂) + x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) ^ 2 -
                          (2 * y₁ * y₂) ^ 2 := by ring
                      _ = (u ^ 2 * (x₁ + x₂) + x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) ^ 2 -
                          4 * (x₁ * (x₁ - 1) * (x₁ - u ^ 2)) *
                            (x₂ * (x₂ - 1) * (x₂ - u ^ 2)) := by rw [hy12]
                      _ = (x₁ * x₂ - u ^ 2) ^ 2 * (x₁ - x₂) ^ 2 := by ring
                  exact mul_right_cancel₀ (pow_ne_zero 2 hdx) (by linear_combination hprod_eq)
                have hx₃0 : x₃ ≠ 0 := fun h0' => by
                  rw [h0', zero_mul] at hx₃_conj
                  exact pow_ne_zero 2 hxp_diff hx₃_conj.symm
                change phiFun hu0 hu1 hum1 (mkPt hu20 hu21 x₃ y₃ he₃) = _
                simp only [phiFun, mkPt, dif_neg hx₁, dif_neg hx₂, dif_neg hx₃0]
                obtain ⟨he', hadd'⟩ := mkPt_add_ne hl0 hl1
                  (phi_eq' hum1 hx₁ he₁) (phi_eq' hum1 hx₂ he₂) hxp_ne
                change mkPt hl0 hl1 _ _ (phi_eq' hum1 hx₃0 he₃) =
                    mkPt hl0 hl1 xp₁ yp₁ (phi_eq' hum1 hx₁ he₁) +
                    mkPt hl0 hl1 xp₂ yp₂ (phi_eq' hum1 hx₂ he₂)
                rw [hadd']; simp only [mkPt]
                -- Clear (xp₁ - xp₂)^2 = (x₁ - x₂)^2 * (x₁*x₂ - u^2)^2 / ((1+u)^4 * x₁^2 * x₂^2)
                have hxp_sub : xp₁ - xp₂ =
                    (x₁ - x₂) * (x₁ * x₂ - u ^ 2) / ((1 + u) ^ 2 * x₁ * x₂) := by
                  simp only [xp₁, xp₂]; field_simp [hum1, hx₁, hx₂]; ring
                have hxp3 : (x₃ + u) ^ 2 / ((1 + u) ^ 2 * x₃) =
                    ((yp₁ - yp₂) / (xp₁ - xp₂)) ^ 2 + (nextLam u + 1) - xp₁ - xp₂ := by
                  have hnl4 : nextLam u = 4 * u / (1 + u) ^ 2 := by
                    rw [four_eq_one, one_mul]; rfl
                  set B := u ^ 2 * (x₁ + x₂) + 2 * y₁ * y₂ +
                    x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))
                  have hinv : u ^ 2 / x₃ = u ^ 2 * B / (x₁ * x₂ - u ^ 2) ^ 2 := by
                    rw [div_eq_div_iff hx₃0 (pow_ne_zero 2 hxp_diff)]
                    linear_combination u ^ 2 * hx₃_conj.symm
                  have hdir : x₃ = (u ^ 2 * (x₁ + x₂) - 2 * y₁ * y₂ +
                      x₁ * x₂ * (x₁ + x₂ - 2 * (u ^ 2 + 1))) / (x₁ - x₂) ^ 2 := by
                    rw [eq_div_iff (pow_ne_zero 2 hdx)]; exact hx₃_mul
                  have hsplit_x3 : (x₃ + u) ^ 2 / ((1 + u) ^ 2 * x₃) =
                      (x₃ + 2 * u + u ^ 2 / x₃) / (1 + u) ^ 2 := by
                    field_simp [hum1, hx₃0]; ring
                  rw [hsplit_x3, hinv, hdir, hxp_sub, hnl4]
                  simp only [B, xp₁, xp₂, yp₁, yp₂]
                  field_simp [hum1, hx₁, hx₂, hdx, hxp_diff]
                  have hsp_sq : ∀ a b : F, (a * y₁ - b * y₂) ^ 2 =
                      a ^ 2 * (x₁ * (x₁ - 1) * (x₁ - u ^ 2)) +
                        b ^ 2 * (x₂ * (x₂ - 1) * (x₂ - u ^ 2)) - 2 * a * b * y₁ * y₂ :=
                    fun a b => by rw [← he₁, ← he₂]; ring
                  have hsp_sq' : ((x₁ ^ 2 - u ^ 2) * y₁ * x₂ ^ 2 -
                      (x₂ ^ 2 - u ^ 2) * y₂ * x₁ ^ 2) ^ 2 =
                      ((x₁ ^ 2 - u ^ 2) * x₂ ^ 2) ^ 2 * (x₁ * (x₁ - 1) * (x₁ - u ^ 2)) +
                      ((x₂ ^ 2 - u ^ 2) * x₁ ^ 2) ^ 2 * (x₂ * (x₂ - 1) * (x₂ - u ^ 2)) -
                      2 * ((x₁ ^ 2 - u ^ 2) * x₂ ^ 2) * ((x₂ ^ 2 - u ^ 2) * x₁ ^ 2) * y₁ * y₂ := by
                    rw [← hsp_sq]; ring
                  linear_combination -hsp_sq'
                rw [Point.some.injEq]
                refine ⟨hxp3, ?_⟩
                · rw [← hxp3, hxp_sub]
                  exact phiFun_add_generic_y hum1 hx₁ hx₂ he₁ he₂ hdx hxp_diff hx₃0
                    hx₃_mul hx₃_conj

private lemma psiFun_phiFun {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0)
    (P : (leg (u ^ 2)).toAffine.Point) :
    psiFun hu0 hu1 hum1 (phiFun hu0 hu1 hum1 P) = (2 : ℕ) • P := by
  rw [two_nsmul]
  have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hu21 : u ^ 2 ≠ 1 := u_sq_ne_one hu1 hum1
  cases P with
  | zero => simp [← Point.zero_def, phiFun, psiFun]
  | some x y h =>
    have he := (leg_equation (u ^ 2) x y).mp h.1
    have hP : Point.some _ _ h = mkPt hu20 hu21 x y he := rfl
    rw [hP]
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using he)
      subst hy
      rw [mkPt_double_zero]; simp [phiFun, psiFun, mkPt]
    · set xp := (x + u) ^ 2 / ((1 + u) ^ 2 * x)
      set yp := (x ^ 2 - u ^ 2) * y / ((1 + u) ^ 3 * x ^ 2)
      have hxp1 : xp - 1 = (x - 1) * (x - u ^ 2) / ((1 + u) ^ 2 * x) := by
        simp only [xp]; field_simp [hum1, hx]; ring
      by_cases hy : y = 0
      · subst hy
        rw [mkPt_double_zero]
        have h12 : (x - 1) * (x - u ^ 2) = 0 := by
          have : x * ((x - 1) * (x - u ^ 2)) = 0 := by linear_combination he.symm
          exact (mul_eq_zero.mp this).resolve_left hx
        have hxpeq1 : xp = 1 := sub_eq_zero.mp (by rw [hxp1, h12, zero_div])
        simp only [phiFun, psiFun, mkPt, dif_neg hx]; rw [dif_pos hxpeq1]
      · have hx12 : (x - 1) * (x - u ^ 2) ≠ 0 := by
          intro h0
          apply hy; apply sq_eq_zero_iff.mp
          rw [he]; linear_combination x * h0
        have hxp_ne1 : xp ≠ 1 := fun h1 => by
          have : xp - 1 = 0 := sub_eq_zero.mpr h1
          rw [hxp1, div_eq_zero_iff] at this
          exact this.elim hx12 (mul_ne_zero (pow_ne_zero 2 hum1) hx)
        obtain ⟨he₃, hadd⟩ := mkPt_double hu20 hu21 he hy
        rw [hadd]
        have hxp2 : xp - nextLam u = (x - u) ^ 2 / ((1 + u) ^ 2 * x) := by
          simp only [xp, nextLam]; field_simp [hum1, hx]
          linear_combination (u * x) * (three_eq_zero (F := F))
        have hxd : (1 + u) ^ 2 * xp * (xp - nextLam u) / (xp - 1) =
            (((u ^ 2 + 1) * x + u ^ 2) / (-y)) ^ 2 + (u ^ 2 + 1) + x := by
          rw [mkPt_double_x hu20 hu21 he hy, hxp1, hxp2]; simp only [xp]
          have hx1 : x - 1 ≠ 0 := left_ne_zero_of_mul hx12
          have hx2 : x - u ^ 2 ≠ 0 := right_ne_zero_of_mul hx12
          field_simp [hum1, hx, hy, hx1, hx2]
          rw [he]; ring
        have hphi_eq : phiFun hu0 hu1 hum1 (mkPt hu20 hu21 x y he) =
            mkPt (nextLam_ne_zero hu0 hum1) (nextLam_ne_one hu1 hum1) xp yp (phi_eq' hum1 hx he) :=
            dif_neg hx
        rw [hphi_eq]
        simp only [psiFun, mkPt, dif_neg hxp_ne1, Point.some.injEq]
        refine ⟨hxd, ?_⟩
        rw [← hxd, hxp1, hxp2]; simp only [xp, yp]
        have hx1 : x - 1 ≠ 0 := left_ne_zero_of_mul hx12
        have hx2 : x - u ^ 2 ≠ 0 := right_ne_zero_of_mul hx12
        field_simp [hum1, hx, hy, hx1, hx2]
        rw [he]
        linear_combination
          (2 * x ^ 2 * u ^ 7 - x ^ 3 * u ^ 5 + 5 * x ^ 3 * u ^ 6 - x ^ 3 * u ^ 7 -
            x ^ 4 * u ^ 3 - 5 * x ^ 4 * u ^ 4 - 5 * x ^ 4 * u ^ 6 - x ^ 4 * u ^ 7 +
            2 * x ^ 5 * u ^ 4 + x ^ 6 * u + 2 * x ^ 6 * u ^ 2 + 2 * x ^ 6 * u ^ 4 +
            x ^ 6 * u ^ 5 + x ^ 7 + x ^ 7 * u - x ^ 7 * u ^ 2 + x ^ 7 * u ^ 3 +
            x ^ 7 * u ^ 4 - 2 * x ^ 8 * u - x ^ 8 - x ^ 8 * u ^ 2) *
            (three_eq_zero (F := F))

private lemma phiFun_surjective [IsAlgClosed F] {u : F}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) :
    Function.Surjective (phiFun hu0 hu1 hum1) := by
  intro Q
  have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hu21 : u ^ 2 ≠ 1 := u_sq_ne_one hu1 hum1
  cases Q with
  | zero => exact ⟨0, rfl⟩
  | some xp yp h =>
    have he := (leg_equation (nextLam u) xp yp).mp h.1
    -- Solve (x + u)^2 = (1 + u)^2 * xp * x, a monic degree-2 polynomial in x
    set p : F[X] := X ^ 2 + C (2 * u - (1 + u) ^ 2 * xp) * X + C (u ^ 2)
    have hdeg : p.degree ≠ 0 := by
      have : p.natDegree = 2 := by simp only [p]; compute_degree!
      rw [degree_eq_natDegree (fun h0 => by simp [h0] at this), this]; norm_num
    obtain ⟨x, hxr⟩ := IsAlgClosed.exists_root p hdeg
    have hxeq : (x + u) ^ 2 = (1 + u) ^ 2 * xp * x := by
      have : x ^ 2 + (2 * u - (1 + u) ^ 2 * xp) * x + u ^ 2 = 0 := by
        simpa [p] using hxr
      linear_combination this
    have hx0 : x ≠ 0 := fun h0 => by
      subst h0; simp [hu0] at hxeq
    have hxp_eq : (x + u) ^ 2 / ((1 + u) ^ 2 * x) = xp := by
      rw [hxeq]; field_simp [hum1, hx0]
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x * (x - 1) * (x - u ^ 2)) (n := 2) (by omega)
    have hPeq := phi_eq' hum1 hx0 hy
    rw [hxp_eq, ← he] at hPeq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hPeq with hyp | hyp
    · refine ⟨mkPt hu20 hu21 x y hy, ?_⟩
      simp only [phiFun, mkPt, dif_neg hx0]; congr 1
    · refine ⟨mkPt hu20 hu21 x (-y) (by rw [neg_sq]; exact hy), ?_⟩
      simp only [phiFun, mkPt, dif_neg hx0]; congr 1
      calc (x ^ 2 - u ^ 2) * -y / ((1 + u) ^ 3 * x ^ 2)
          = -((x ^ 2 - u ^ 2) * y / ((1 + u) ^ 3 * x ^ 2)) := by ring
        _ = yp := by rw [hyp, neg_neg]

private lemma phiFun_psiFun [IsAlgClosed F] {u : F}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0)
    (Q : (leg (nextLam u)).toAffine.Point) :
    phiFun hu0 hu1 hum1 (psiFun hu0 hu1 hum1 Q) = (2 : ℕ) • Q := by
  obtain ⟨P, rfl⟩ := phiFun_surjective hu0 hu1 hum1 Q
  change phiHom hu0 hu1 hum1 (psiFun hu0 hu1 hum1 (phiHom hu0 hu1 hum1 P)) =
    (2 : ℕ) • phiHom hu0 hu1 hum1 P
  rw [show psiFun hu0 hu1 hum1 (phiHom hu0 hu1 hum1 P) = (2 : ℕ) • P from
    psiFun_phiFun hu0 hu1 hum1 P, map_nsmul]

private noncomputable def leg_point_map {E : Type*} [Field E] [CharP E 3] (f : F →+* E) {lam : F} :
    (leg lam).toAffine.Point →+ (leg (f lam)).toAffine.Point where
  toFun
    | 0 => 0
    | Point.some x y h =>
      Point.some _ _ (by
        have hns : ((leg lam).map f).toAffine.Nonsingular (f x) (f y) := by
          rw [Affine.nonsingular_iff] at h ⊢
          rw [Affine.equation_iff] at h ⊢
          refine ⟨?_, ?_⟩
          · have := congrArg f (sub_eq_zero.mpr h.1)
            simp [leg, WeierstrassCurve.map] at this ⊢
            exact sub_eq_zero.mp this
          · rcases h.2 with hx | hy
            · left; intro hx'
              apply hx
              apply f.injective
              simpa [leg, WeierstrassCurve.map, map_ofNat] using hx'
            · right; intro hy'
              apply hy
              apply f.injective
              simpa [leg, WeierstrassCurve.map, map_ofNat] using hy'
        rwa [leg_map] at hns)
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero => simp [← Point.zero_def]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [← Point.zero_def]
      | some x₂ y₂ h₂ =>
        by_cases hx : x₁ = x₂
        · subst hx
          by_cases hy : y₁ = (leg lam).toAffine.negY x₁ y₂
          · have hy' : f y₁ = (leg (f lam)).toAffine.negY (f x₁) (f y₂) := by
              rw [leg_negY] at hy ⊢; rw [hy, map_neg]
            rw [Point.add_of_Y_eq (hx := rfl) hy, Point.add_of_Y_eq (hx := rfl) hy']
          · have hy' : f y₁ ≠ (leg (f lam)).toAffine.negY (f x₁) (f y₂) := by
              rw [leg_negY] at hy ⊢; intro h; apply hy
              apply f.injective; rw [map_neg]; exact h
            have hyeq : y₁ = y₂ := by
              have e1 := (leg_equation lam x₁ y₁).mp h₁.1
              have e2 := (leg_equation lam x₁ y₂).mp h₂.1
              exact (sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans e2.symm)).resolve_right
                (by rwa [leg_negY] at hy)
            subst hyeq
            have hy0 : y₁ ≠ 0 := fun h0 => hy (by rw [leg_negY, h0, neg_zero])
            rw [Point.add_of_Y_ne hy, Point.add_of_Y_ne hy']
            have hfy0 : f y₁ ≠ 0 := fun h => hy0 (f.injective (by simpa using h))
            rw [Point.some.injEq]
            refine ⟨?_, ?_⟩
            · rw [leg_addX, leg_addX, leg_slope_eq _ _ _ hy0, leg_slope_eq _ _ _ hfy0]; simp
            · rw [leg_addY, leg_addY, leg_addX, leg_addX,
                leg_slope_eq _ _ _ hy0, leg_slope_eq _ _ _ hfy0]; simp
        · have hx' : f x₁ ≠ f x₂ := fun h => hx (f.injective h)
          rw [Point.add_of_X_ne hx, Point.add_of_X_ne hx', Point.some.injEq]
          refine ⟨?_, ?_⟩
          · rw [leg_addX, leg_addX, leg_slope_ne _ hx, leg_slope_ne _ hx']; simp
          · rw [leg_addY, leg_addY, leg_addX, leg_addX,
              leg_slope_ne _ hx, leg_slope_ne _ hx']; simp

omit [CharP F 3] in
/-- Rewriting `leg lam₁` to `leg lam₂` when `lam₁ = lam₂`. -/
private noncomputable def legCast {lam₁ lam₂ : F} (h : lam₁ = lam₂) :
    (leg lam₁).toAffine.Point →+ (leg lam₂).toAffine.Point :=
  h ▸ AddMonoidHom.id _

private lemma phiFun_comm_aut (σ : F ≃+* F) {u : F}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) (hσu : σ u = u)
    (P : (leg (u ^ 2)).toAffine.Point) :
    legCast (by simp [nextLam, hσu]) (leg_point_map σ.toRingHom (phiFun hu0 hu1 hum1 P)) =
      phiFun hu0 hu1 hum1 (legCast (by simp [hσu]) (leg_point_map σ.toRingHom P)) := by
  have hcast : ∀ {l₁ l₂ : F} (hl : l₁ = l₂) {x y : F} (hns : (leg l₁).toAffine.Nonsingular x y),
      legCast hl (Point.some _ _ hns) = Point.some _ _ (hl ▸ hns) := by
    intro l₁ l₂ hl x y hns; subst hl; rfl

  cases P with
  | zero =>
    rw [← Point.zero_def]
    have hz : phiFun hu0 hu1 hum1 0 = 0 := rfl
    rw [hz, map_zero, map_zero, map_zero, map_zero, hz]
  | some x y h =>
    have hmap_some : ∀ {l : F} {a b : F} (hab : (leg l).toAffine.Nonsingular a b),
        ∃ hab' : (leg (σ l)).toAffine.Nonsingular (σ a) (σ b),
          leg_point_map σ.toRingHom (Point.some a b hab) = Point.some (σ a) (σ b) hab' :=
      fun hab => ⟨_, rfl⟩
    obtain ⟨hσ, hhσ⟩ := hmap_some h
    have hσu2 : σ (u ^ 2) = u ^ 2 := by rw [map_pow, hσu]
    have hσnl : σ (nextLam u) = nextLam u := by simp [nextLam, hσu]
    change legCast hσnl (leg_point_map σ.toRingHom (phiFun hu0 hu1 hum1 (Point.some x y h))) =
      phiFun hu0 hu1 hum1 (legCast hσu2 (leg_point_map σ.toRingHom (Point.some x y h)))
    rw [hhσ, hcast hσu2]
    by_cases hx : x = 0
    · have hσx : σ x = 0 := by simp [hx]
      have hz1 : phiFun hu0 hu1 hum1 (Point.some x y h) = 0 := dif_pos hx
      have hz2 : phiFun hu0 hu1 hum1 (Point.some (σ x) (σ y) (hσu2 ▸ hσ)) = 0 := dif_pos hσx
      have hcz : ∀ {l₁ l₂ : F} (hl : l₁ = l₂), legCast hl 0 = 0 := by
        intro l₁ l₂ hl; subst hl; rfl
      have hmz : leg_point_map σ.toRingHom (0 : (leg (nextLam u)).toAffine.Point) =
          (0 : (leg (σ (nextLam u))).toAffine.Point) := rfl
      rw [hz1, hmz, hcz hσnl, hz2]
    · have hσx : σ x ≠ 0 := fun h0 => hx (σ.injective (by simpa using h0))
      simp only [phiFun, dif_neg hx, dif_neg hσx, mkPt]
      obtain ⟨hσ', hhσ'⟩ := hmap_some (leg_nonsingular (nextLam u)
        (nextLam_ne_zero hu0 hum1) (nextLam_ne_one hu1 hum1) (phi_eq' hum1 hx ((leg_equation (u ^
            2) x y).mp h.1)))
      rw [hhσ', hcast hσnl, Point.some.injEq]
      refine ⟨by simp [hσu], by simp [hσu]⟩

/-! ### Section 4: 4-torsion and 8-torsion descent into subfields -/

/-- A predicate saying all `2^k`-torsion affine coordinates of `leg lam` lie in a subfield `S`. -/
private def HasTwoPowerTorsion (S : Subfield F) (lam : F) : Prop :=
  ∀ (k : ℕ) (x y : F) (h : (leg lam).toAffine.Nonsingular x y),
    (2 ^ k : ℕ) • (Point.some _ _ h : (leg lam).toAffine.Point) = 0 → x ∈ S ∧ y ∈ S

private lemma four_torsion_mem (S : Subfield F) {u i : F}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) (hi : i ^ 2 = -1)
    (hS : HasTwoPowerTorsion S (u ^ 2)) : u ∈ S ∧ i ∈ S := by
  have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hu21 : u ^ 2 ≠ 1 := u_sq_ne_one hu1 hum1
  have he : (i * u * (u - 1)) ^ 2 = u * (u - 1) * (u - u ^ 2) := by
    calc (i * u * (u - 1)) ^ 2 = i ^ 2 * (u ^ 2 * (u - 1) ^ 2) := by ring
      _ = -1 * (u ^ 2 * (u - 1) ^ 2) := by rw [hi]
      _ = u * (u - 1) * (u - u ^ 2) := by ring
  have hy0 : i * u * (u - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h0 => by simp [h0] at hi) hu0) (sub_ne_zero.mpr hu1)
  have h4 : (2 ^ 2 : ℕ) • mkPt hu20 hu21 u (i * u * (u - 1)) he = 0 := by
    obtain ⟨he₂, hd⟩ := mkPt_double hu20 hu21 he hy0
    have hx₂ : (((u ^ 2 + 1) * u + u ^ 2) / -(i * u * (u - 1))) ^ 2 + (u ^ 2 + 1) + u = 0 := by
      rw [mkPt_double_x hu20 hu21 he hy0]; simp
    have hy₂ : ((u ^ 2 + 1) * u + u ^ 2) / -(i * u * (u - 1)) *
        (u - ((((u ^ 2 + 1) * u + u ^ 2) / -(i * u * (u - 1))) ^ 2 + (u ^ 2 + 1) + u)) -
        i * u * (u - 1) = 0 := by
      apply sq_eq_zero_iff.mp; rw [he₂, hx₂]; ring
    have h2 : mkPt hu20 hu21 u (i * u * (u - 1)) he + mkPt hu20 hu21 u (i * u * (u - 1)) he =
        mkPt hu20 hu21 0 0 (by ring) := by
      rw [hd]; simp only [mkPt]; congr 1
    rw [show (2 ^ 2 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul, h2]
    exact mkPt_double_zero hu20 hu21 _
  obtain ⟨huS, hyS⟩ := hS 2 u (i * u * (u - 1)) (leg_nonsingular (u ^ 2) hu20 hu21 he) h4
  refine ⟨huS, ?_⟩
  have hden : u * (u - 1) ≠ 0 := mul_ne_zero hu0 (sub_ne_zero.mpr hu1)
  have : i = i * u * (u - 1) / (u * (u - 1)) := by field_simp [hden]
  rw [this]
  exact S.div_mem hyS (S.mul_mem huS (S.sub_mem huS S.one_mem))

private lemma eight_torsion_mem [IsAlgClosed F] (S : Subfield F) {a i : F}
    (ha0 : a ≠ 0) (hu1 : a ^ 2 ≠ 1) (hum1 : 1 + a ^ 2 ≠ 0) (hi : i ^ 2 = -1)
    (hS : HasTwoPowerTorsion S ((a ^ 2) ^ 2)) : a ∈ S := by
  set u := a ^ 2
  have hu0 : u ≠ 0 := pow_ne_zero 2 ha0
  have hu20 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hu21 : u ^ 2 ≠ 1 := u_sq_ne_one hu1 hum1
  obtain ⟨huS, hiS⟩ := four_torsion_mem S hu0 hu1 hum1 hi hS
  set W : F := -u + i * a * (u - 1)
  have hW : W ^ 2 - u ^ 2 = u * (W - (1 + u ^ 2)) := by
    have hhi : i ^ 2 = -1 := hi
    calc W ^ 2 - u ^ 2
        = (-u) ^ 2 + 2 * (-u) * (i * a * (u - 1)) + i ^ 2 * a ^ 2 * (u - 1) ^ 2 - u ^ 2 := by ring
      _ = u * (-2 * (i * a * (u - 1)) - (u - 1) ^ 2) := by rw [hhi]; simp only [u]; ring
      _ = u * (W - (1 + u ^ 2)) := by
          rw [two_eq_neg_one]; simp only [W]
          linear_combination (u ^ 2) * (three_eq_zero (F := F))
  set p : F[X] := X ^ 2 - C W * X + C (u ^ 2)
  have hdeg : p.degree ≠ 0 := by
    have : p.natDegree = 2 := by simp only [p]; compute_degree!
    rw [degree_eq_natDegree (fun h0 => by simp [h0] at this), this]; norm_num
  obtain ⟨x₈, hx₈r⟩ := IsAlgClosed.exists_root p hdeg
  have hx₈eq : x₈ ^ 2 - W * x₈ + u ^ 2 = 0 := by simpa [p] using hx₈r
  have hx₈0 : x₈ ≠ 0 := fun h0 => by subst h0; simp [hu20] at hx₈eq
  have hW_eq : x₈ + u ^ 2 / x₈ = W := by
    field_simp [hx₈0]; linear_combination hx₈eq
  obtain ⟨y₈, hy₈⟩ := IsAlgClosed.exists_pow_nat_eq (x₈ * (x₈ - 1) * (x₈ - u ^ 2)) (n :=
      2) (by omega)
  have h2x : (x₈ ^ 2 - u ^ 2) ^ 2 = u * y₈ ^ 2 := by
    rw [hy₈]
    have h1 : (x₈ - u ^ 2 / x₈) ^ 2 = W ^ 2 - u ^ 2 := by
      rw [← hW_eq]
      calc (x₈ - u ^ 2 / x₈) ^ 2
          = (x₈ + u ^ 2 / x₈) ^ 2 - 4 * u ^ 2 := by field_simp [hx₈0]; ring
        _ = (x₈ + u ^ 2 / x₈) ^ 2 - u ^ 2 := by rw [four_eq_one]; ring
    have h2 : (x₈ - 1) * (x₈ - u ^ 2) = x₈ * (W - (1 + u ^ 2)) := by
      rw [← hW_eq]; field_simp [hx₈0]; ring
    rw [mul_assoc x₈, h2]
    have : (x₈ ^ 2 - u ^ 2) ^ 2 = x₈ ^ 2 * (x₈ - u ^ 2 / x₈) ^ 2 := by field_simp [hx₈0]
    rw [this, h1, hW]; ring
  have hy₈0 : y₈ ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by positivity), mul_zero] at h2x
    have hx2 : x₈ ^ 2 = u ^ 2 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2x)
    have hW2 : W ^ 2 = u ^ 2 := by
      have : W * x₈ = 2 * u ^ 2 := by linear_combination hx2 - hx₈eq
      have : (W * x₈) ^ 2 = (2 * u ^ 2) ^ 2 := by rw [this]
      rw [mul_pow, hx2, show (2 * u ^ 2) ^ 2 = 4 * u ^ 2 * u ^ 2 by ring, four_eq_one, one_mul]
        at this
      exact mul_right_cancel₀ hu20 this
    rw [hW2, sub_self] at hW
    have hW1 : W = 1 + u ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hW.symm).resolve_left hu0)
    rw [hW1] at hW2
    have : (u ^ 2 - 1) ^ 2 = 0 := by
      calc (u ^ 2 - 1) ^ 2 = (1 + u ^ 2) ^ 2 - u ^ 2 - 3 * u ^ 2 := by ring
        _ = 0 := by rw [hW2]; simp [three_eq_zero]
    exact hu21 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero this))
  have h8 : (2 ^ 3 : ℕ) • mkPt hu20 hu21 x₈ y₈ hy₈ = 0 := by
    obtain ⟨he₂, hd⟩ := mkPt_double hu20 hu21 hy₈ hy₈0
    have hx₂ : (((u ^ 2 + 1) * x₈ + u ^ 2) / (-y₈)) ^ 2 + (u ^ 2 + 1) + x₈ = u := by
      rw [mkPt_double_x hu20 hu21 hy₈ hy₈0, h2x]; field_simp [hy₈0]
    set y₂ := ((u ^ 2 + 1) * x₈ + u ^ 2) / (-y₈) *
      (x₈ - ((((u ^ 2 + 1) * x₈ + u ^ 2) / (-y₈)) ^ 2 + (u ^ 2 + 1) + x₈)) - y₈
    have hy₂_sq : y₂ ^ 2 = u * (u - 1) * (u - u ^ 2) := by simpa [hx₂] using he₂
    have hy₂0 : y₂ ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by positivity)] at hy₂_sq
      rcases mul_eq_zero.mp hy₂_sq.symm with h | h
      · exact (mul_eq_zero.mp h).elim hu0 (fun h => hu1 (sub_eq_zero.mp h))
      · have : u * (1 - u) = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).elim hu0 (fun h => hu1 (sub_eq_zero.mp h).symm)
    have h4 : (2 : ℕ) • mkPt hu20 hu21 x₈ y₈ hy₈ = mkPt hu20 hu21 u y₂ hy₂_sq := by
      rw [two_nsmul, hd]; simp only [mkPt]; congr 1
    obtain ⟨he₄, hd₄⟩ := mkPt_double hu20 hu21 hy₂_sq hy₂0
    have hx₄ : (((u ^ 2 + 1) * u + u ^ 2) / (-y₂)) ^ 2 + (u ^ 2 + 1) + u = 0 := by
      rw [mkPt_double_x hu20 hu21 hy₂_sq hy₂0]; simp
    have hy₄ : ((u ^ 2 + 1) * u + u ^ 2) / (-y₂) *
        (u - ((((u ^ 2 + 1) * u + u ^ 2) / (-y₂)) ^ 2 + (u ^ 2 + 1) + u)) - y₂ = 0 :=
      sq_eq_zero_iff.mp (by rw [he₄, hx₄]; ring)
    have h4' : (2 : ℕ) • mkPt hu20 hu21 u y₂ hy₂_sq = mkPt hu20 hu21 0 0 (by ring) := by
      rw [two_nsmul, hd₄]; simp only [mkPt]; congr 1
    calc (2 ^ 3 : ℕ) • mkPt hu20 hu21 x₈ y₈ hy₈
        = (2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • mkPt hu20 hu21 x₈ y₈ hy₈)) := by
          rw [← mul_nsmul, ← mul_nsmul]; rfl
      _ = (2 : ℕ) • mkPt hu20 hu21 0 0 (by ring) := by rw [h4, h4']
      _ = 0 := by rw [two_nsmul]; exact mkPt_double_zero hu20 hu21 _
  have hx₈S : x₈ ∈ S := (hS 3 x₈ y₈ (leg_nonsingular (u ^ 2) hu20 hu21 hy₈) h8).1
  have hWS : W ∈ S := by
    rw [← hW_eq]; exact S.add_mem hx₈S (S.div_mem (S.pow_mem huS 2) hx₈S)
  have hi0 : i ≠ 0 := fun h0 => by simp [h0] at hi
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have ha_eq : a = (W + u) / (i * (u - 1)) := by
    rw [eq_div_iff (mul_ne_zero hi0 hu1')]; simp only [W]; ring
  rw [ha_eq]
  exact S.div_mem (S.add_mem hWS huS) (S.mul_mem hiS (S.sub_mem huS S.one_mem))

private lemma hasTwoPowerTorsion_next [IsAlgClosed F] (S : Subfield F) {u i : F}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : 1 + u ≠ 0) (hi : i ^ 2 = -1)
    (hS : HasTwoPowerTorsion S (u ^ 2)) :
    HasTwoPowerTorsion S (nextLam u) := by
  obtain ⟨huS, _⟩ := four_torsion_mem S hu0 hu1 hum1 hi hS
  intro k xp yp hns hk
  obtain ⟨P, hP⟩ := phiFun_surjective hu0 hu1 hum1 (Point.some _ _ hns)
  cases P with
  | zero => rw [← Point.zero_def] at hP; simp [phiFun] at hP
  | some x y h =>
    have hpsi_hom : ∀ A B, psiFun hu0 hu1 hum1 (A + B) =
        psiFun hu0 hu1 hum1 A + psiFun hu0 hu1 hum1 B := by
      intro A B
      obtain ⟨A', rfl⟩ := phiFun_surjective hu0 hu1 hum1 A
      obtain ⟨B', rfl⟩ := phiFun_surjective hu0 hu1 hum1 B
      have hpa : phiFun hu0 hu1 hum1 (A' + B') =
          phiFun hu0 hu1 hum1 A' + phiFun hu0 hu1 hum1 B' :=
        (phiHom hu0 hu1 hum1).map_add A' B'
      rw [← hpa, psiFun_phiFun, psiFun_phiFun, psiFun_phiFun, nsmul_add]
    have hpsi_nsmul : ∀ (n : ℕ) A, n • psiFun hu0 hu1 hum1 A =
        psiFun hu0 hu1 hum1 (n • A) := by
      intro n A; induction n with
      | zero => simp [psiFun]
      | succ n ih => rw [succ_nsmul, succ_nsmul, ih, hpsi_hom]
    have hP2 : (2 ^ (k + 1) : ℕ) • (Point.some _ _ h : (leg (u ^ 2)).toAffine.Point) = 0 := by
      have htwo := psiFun_phiFun hu0 hu1 hum1 (Point.some _ _ h)
      have hpow : (2 ^ (k + 1) : ℕ) = 2 ^ k * 2 := rfl
      rw [hpow, mul_nsmul', ← htwo, hpsi_nsmul, hP, hk]; rfl
    obtain ⟨hxS, hyS⟩ := hS (k + 1) x y h hP2
    by_cases hx0 : x = 0
    · simp [phiFun, hx0] at hP
    · simp only [phiFun, dif_neg hx0, mkPt, Point.some.injEq] at hP
      rw [← hP.1, ← hP.2]
      have h1u : 1 + u ∈ S := S.add_mem S.one_mem huS
      exact ⟨S.div_mem (S.pow_mem (S.add_mem hxS huS) 2) (S.mul_mem (S.pow_mem h1u 2) hxS),
        S.div_mem (S.mul_mem (S.sub_mem (S.pow_mem hxS 2) (S.pow_mem huS 2)) hyS)
          (S.mul_mem (S.pow_mem h1u 3) (S.pow_mem hxS 2))⟩

/-! ### Section 5: Simple discrete valuations and infinite order of `U(i a) - U(a)` -/

/-- A lightweight discrete valuation `F → WithTop ℤ`. -/
private structure DVal (K : Type*) [Field K] where
  v : K → WithTop ℤ
  v_zero : v 0 = ⊤
  v_ne_top : ∀ {x : K}, x ≠ 0 → v x ≠ ⊤
  v_one : v 1 = ((0 : ℤ) : WithTop ℤ)
  v_neg : ∀ x : K, v (-x) = v x
  v_mul : ∀ x y : K, v (x * y) = v x + v y
  v_add : ∀ x y : K, min (v x) (v y) ≤ v (x + y)

private lemma DVal.v_sub {K : Type*} [Field K] (w : DVal K) (x y : K) :
    min (w.v x) (w.v y) ≤ w.v (x - y) := by
  simpa [sub_eq_add_neg, w.v_neg] using w.v_add x (-y)

private lemma DVal.v_add_eq_left {K : Type*} [Field K] (w : DVal K) {x y : K}
    (h : w.v x < w.v y) : w.v (x + y) = w.v x := by
  apply le_antisymm _ (le_trans (by simp [le_of_lt h]) (w.v_add x y))
  by_contra hlt; push Not at hlt
  have : min (w.v (x + y)) (w.v y) ≤ w.v x := by
    have := w.v_sub (x + y) y; rwa [add_sub_cancel_right] at this
  exact not_lt_of_ge this (lt_min hlt h)

private lemma DVal.v_add_eq_right {K : Type*} [Field K] (w : DVal K) {x y : K}
    (h : w.v y < w.v x) : w.v (x + y) = w.v y := by
  rw [add_comm]; exact w.v_add_eq_left h

private lemma DVal.v_sub_eq_left {K : Type*} [Field K] (w : DVal K) {x y : K}
    (h : w.v x < w.v y) : w.v (x - y) = w.v x := by
  rw [sub_eq_add_neg]; exact w.v_add_eq_left (by rwa [w.v_neg])

private lemma DVal.v_sub_eq_right {K : Type*} [Field K] (w : DVal K) {x y : K}
    (h : w.v y < w.v x) : w.v (x - y) = w.v y := by
  rw [sub_eq_add_neg, ← w.v_neg y]; exact w.v_add_eq_right (by rwa [w.v_neg])

private lemma DVal.v_inv {K : Type*} [Field K] (w : DVal K) {x : K} (hx : x ≠ 0) :
    w.v x⁻¹ = -match w.v x with | ⊤ => 0 | (n : ℤ) => (n : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hx)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top (inv_ne_zero hx))
  have h1 : w.v (x * x⁻¹) = w.v 1 := by rw [mul_inv_cancel₀ hx]
  rw [w.v_mul, w.v_one, ← hn, ← hm, ← WithTop.coe_add] at h1
  have hnm : n + m = 0 := WithTop.coe_inj.mp h1
  have hm' : m = -n := by omega
  simp [← hn, ← hm, hm']

private lemma DVal.v_div_coe {K : Type*} [Field K] (w : DVal K) {x y : K}
    {a b : ℤ} (hx : w.v x = a) (hy : w.v y = b) : w.v (x / y) = ((a - b : ℤ) : WithTop ℤ) := by
  have hy0 : y ≠ 0 := fun h => by rw [h, w.v_zero] at hy; exact absurd hy WithTop.top_ne_coe
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top (inv_ne_zero hy0))
  have h1 : w.v (y * y⁻¹) = w.v 1 := by rw [mul_inv_cancel₀ hy0]
  rw [w.v_mul, w.v_one, hy, ← hc, ← WithTop.coe_add] at h1
  have hbc : c = -b := by have := WithTop.coe_inj.mp h1; omega
  rw [div_eq_mul_inv, w.v_mul, hx, ← hc, hbc, ← WithTop.coe_add]; rfl

private lemma DVal.v_div_ge {K : Type*} [Field K] (w : DVal K) {x y : K}
    {a b : ℤ} (hx : (a : WithTop ℤ) ≤ w.v x) (hy : w.v y = b) :
    ((a - b : ℤ) : WithTop ℤ) ≤ w.v (x / y) := by
  by_cases hx0 : x = 0
  · simp [hx0, w.v_zero]
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hx0)
    rw [w.v_div_coe hc.symm hy]
    rw [← hc, WithTop.coe_le_coe] at hx
    exact WithTop.coe_le_coe.mpr (by omega)

private lemma DVal.v_pow_coe {K : Type*} [Field K] (w : DVal K) {x : K} {a : ℤ}
    (hx : w.v x = a) (n : ℕ) : w.v (x ^ n) = ((n * a : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp; exact w.v_one
  | succ n ih =>
    rw [pow_succ, w.v_mul, ih, hx, ← WithTop.coe_add]; congr 1; push_cast; ring

private lemma DVal.v_pow_ge {K : Type*} [Field K] (w : DVal K) {x : K} {a : ℤ}
    (hx : (a : WithTop ℤ) ≤ w.v x) (n : ℕ) : ((n * a : ℤ) : WithTop ℤ) ≤ w.v (x ^ n) := by
  by_cases hx0 : x = 0
  · cases n with
    | zero => simp [w.v_one]
    | succ n => simp [hx0, w.v_zero]
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hx0)
    rw [w.v_pow_coe hc.symm n]
    rw [← hc, WithTop.coe_le_coe] at hx
    exact WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n))

private lemma DVal.v_natCast_char3 (w : DVal F) {m : ℕ} (hm : ¬ 3 ∣ m) : w.v (m : F) = 0 := by
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hcast : (m : F) = ((m % 3 : ℕ) : F) := by
    conv_lhs => rw [← Nat.div_add_mod m 3]
    push_cast; simp [three_eq_zero]
  rw [hcast]
  rcases hmod with h | h <;> rw [h]
  · simpa using w.v_one
  · simp [two_eq_neg_one, w.v_neg, w.v_one]

/-- The `(X - C c)`-adic discrete valuation on `RatFunc k` via `Polynomial.rootMultiplicity`. -/
private noncomputable def ratFuncRootDVal {k : Type*} [Field k] (c : k) :
    DVal (RatFunc k) := by
  have hvp_mul : ∀ {p q : k[X]}, p ≠ 0 → q ≠ 0 →
      (p * q).rootMultiplicity c = p.rootMultiplicity c + q.rootMultiplicity c :=
    fun hp hq => Polynomial.rootMultiplicity_mul (mul_ne_zero hp hq)
  have hvp_add : ∀ {p q : k[X]}, p + q ≠ 0 →
      min (p.rootMultiplicity c) (q.rootMultiplicity c) ≤ (p + q).rootMultiplicity c :=
    fun {p q} hpq => (Polynomial.le_rootMultiplicity_iff hpq).mpr
      (dvd_add (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) (Polynomial.pow_rootMultiplicity_dvd p
          c))
        (dvd_trans (pow_dvd_pow _ (min_le_right _ _)) (Polynomial.pow_rootMultiplicity_dvd q c)))
  have hvp_one : (1 : k[X]).rootMultiplicity c = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp)
  have hvp_neg : ∀ {p : k[X]}, p ≠ 0 → (-p).rootMultiplicity c = p.rootMultiplicity c :=
    fun {p} hp => le_antisymm
      ((Polynomial.le_rootMultiplicity_iff hp).mpr
        (dvd_neg.mp (Polynomial.pow_rootMultiplicity_dvd (-p) c)))
      ((Polynomial.le_rootMultiplicity_iff (neg_ne_zero.mpr hp)).mpr
        (dvd_neg.mpr (Polynomial.pow_rootMultiplicity_dvd p c)))
  have hwell : ∀ {a b d e : k[X]}, a ≠ 0 → b ≠ 0 → d ≠ 0 → e ≠ 0 → a * e = d * b →
      (a.rootMultiplicity c : ℤ) - b.rootMultiplicity c =
        (d.rootMultiplicity c : ℤ) - e.rootMultiplicity c := by
    intro a b d e ha hb hd he heq
    have hnat : (a * e).rootMultiplicity c = (d * b).rootMultiplicity c := by rw [heq]
    rw [hvp_mul ha he, hvp_mul hd hb] at hnat
    omega
  refine
    { v := fun r =>
        if r = 0 then ⊤ else (((r.num.rootMultiplicity c : ℤ) - r.denom.rootMultiplicity c : ℤ) :
            WithTop ℤ)
      v_zero := by simp
      v_ne_top := fun hr => by simp [hr]
      v_one := by simp [hvp_one]
      v_neg := fun r => by
        by_cases hr : r = 0
        · simp [hr]
        · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
          simp only [hr, hnr, ↓reduceIte, WithTop.coe_inj]
          have hkey := hwell (RatFunc.num_ne_zero hnr) (RatFunc.denom_ne_zero (-r))
            (neg_ne_zero.mpr (RatFunc.num_ne_zero hr)) (RatFunc.denom_ne_zero r)
            (by
              apply RatFunc.algebraMap_injective k
              rw [map_mul, map_mul,
                ← div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (-r)))
                  (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)),
                RatFunc.num_div_denom, map_neg, neg_div, RatFunc.num_div_denom])
          rw [hvp_neg (RatFunc.num_ne_zero hr)] at hkey; exact hkey
      v_mul := fun r s => ?_
      v_add := fun r s => ?_ }
  · by_cases hr : r = 0; · simp [hr]
    by_cases hs : s = 0; · simp [hs]
    have hrs : r * s ≠ 0 := mul_ne_zero hr hs
    simp only [hr, hs, hrs, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_inj]
    have key := hwell (RatFunc.num_ne_zero hrs) (RatFunc.denom_ne_zero (r * s))
      (mul_ne_zero (RatFunc.num_ne_zero hr) (RatFunc.num_ne_zero hs))
      (mul_ne_zero (RatFunc.denom_ne_zero r) (RatFunc.denom_ne_zero s))
      (by
        apply RatFunc.algebraMap_injective k
        simp only [map_mul]
        rw [← div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (r * s)))
          (mul_ne_zero (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))
            (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s))),
          RatFunc.num_div_denom, mul_div_mul_comm, RatFunc.num_div_denom, RatFunc.num_div_denom])
    have h1m := hvp_mul (RatFunc.num_ne_zero hr) (RatFunc.num_ne_zero hs)
    have h2m := hvp_mul (RatFunc.denom_ne_zero r) (RatFunc.denom_ne_zero s)
    omega
  · by_cases hr : r = 0; · simp [hr]
    by_cases hs : s = 0; · simp [hs]
    by_cases hrs : r + s = 0; · simp [hrs]
    simp only [hr, hs, hrs, ↓reduceIte]
    have hdd := mul_ne_zero (RatFunc.denom_ne_zero r) (RatFunc.denom_ne_zero s)
    have hsum_eq : algebraMap k[X] (RatFunc k) (r.num * s.denom + s.num * r.denom) /
        algebraMap k[X] (RatFunc k) (r.denom * s.denom) = r + s := by
      have hdr := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
      have hds := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s)
      conv_rhs => rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s]
      rw [div_add_div _ _ hdr hds, map_add, map_mul, map_mul, map_mul]; ring
    have hns : r.num * s.denom + s.num * r.denom ≠ 0 := fun h0 => by
      simp [h0] at hsum_eq; exact hrs hsum_eq.symm
    have key := hwell (RatFunc.num_ne_zero hrs) (RatFunc.denom_ne_zero (r + s)) hns hdd
      (by
        apply RatFunc.algebraMap_injective k
        have h1 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (r + s))
        have h2 := RatFunc.algebraMap_ne_zero hdd
        rw [map_mul _ (r + s).num, map_mul _ _ (r + s).denom,
          ← div_eq_div_iff h1 h2, RatFunc.num_div_denom, hsum_eq])
    rw [← WithTop.coe_min, WithTop.coe_le_coe]
    have hle := hvp_add (p := r.num * s.denom) (q := s.num * r.denom) hns
    have h1m := hvp_mul (RatFunc.num_ne_zero hr) (RatFunc.denom_ne_zero s)
    have h2m := hvp_mul (RatFunc.num_ne_zero hs) (RatFunc.denom_ne_zero r)
    have h3m := hvp_mul (RatFunc.denom_ne_zero r) (RatFunc.denom_ne_zero s)
    omega

private lemma ratFuncDVal_X_sub_C {k : Type*} [Field k] (c : k) :
    (ratFuncRootDVal c).v (algebraMap k[X] (RatFunc k) (X - C c)) = 1 := by
  have hne : algebraMap k[X] (RatFunc k) (X - C c) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)
  have h1 : (1 : k[X]).rootMultiplicity c = 0 := Polynomial.rootMultiplicity_eq_zero (by simp)
  have hs : (X - C c).rootMultiplicity c = 1 := Polynomial.rootMultiplicity_X_sub_C_self
  simp only [ratFuncRootDVal, if_neg hne, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, h1, hs]
  rfl

private lemma ratFuncDVal_const_zero {k : Type*} [Field k] (c : k) {p : k[X]}
    (hp : p.eval c ≠ 0) :
    (ratFuncRootDVal c).v (algebraMap k[X] (RatFunc k) p) = 0 := by
  have hp0 : p ≠ 0 := fun h => hp (by simp [h])
  have hne : algebraMap k[X] (RatFunc k) p ≠ 0 := RatFunc.algebraMap_ne_zero hp0
  have h1 : (1 : k[X]).rootMultiplicity c = 0 := Polynomial.rootMultiplicity_eq_zero (by simp)
  have h0 : p.rootMultiplicity c = 0 := Polynomial.rootMultiplicity_eq_zero hp
  simp only [ratFuncRootDVal, if_neg hne, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, h0, h1]
  rfl

/-- Formal-group filtration on `leg lam`: `inFil w r P` holds if `P = 0` or `P = (x, y)` with
`v(x) = -2s, v(y) = -3s` for some `s ≥ r ≥ 1`. -/
private def inFil (w : DVal F) {lam : F} (r : ℤ) : (leg lam).toAffine.Point → Prop
  | 0 => True
  | Point.some x y _ => ∃ s : ℤ, r ≤ s ∧ w.v x = ((-2 * s : ℤ) : WithTop ℤ) ∧ w.v y =
      ((-3 * s : ℤ) : WithTop ℤ)

omit [CharP F 3] in
private noncomputable def zParam {lam : F} : (leg lam).toAffine.Point → F
  | 0 => 0
  | Point.some x y _ => -x / y

omit [CharP F 3] in
private lemma v_zParam_ge (w : DVal F) {lam : F} {r : ℤ} {P : (leg lam).toAffine.Point}
    (hP : inFil (lam := lam) w r P) : (r : WithTop ℤ) ≤ w.v (zParam P) := by
  cases P with
  | zero => rw [← Point.zero_def]; simp [zParam, w.v_zero]
  | some x y _ =>
    obtain ⟨s, hrs, hx, hy⟩ := hP
    simp only [zParam]
    rw [w.v_div_coe (by rwa [w.v_neg]) hy, WithTop.coe_le_coe]; omega

private lemma inFil_add (w : DVal F) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hlam : (0 : WithTop ℤ) ≤ w.v lam) {r : ℤ} (hr : 1 ≤ r)
    {P Q : (leg lam).toAffine.Point}
    (hP : inFil (lam := lam) w r P) (hQ : inFil (lam := lam) w r Q) :
    inFil (lam := lam) w r (P + Q) ∧
      ((r + 1 : ℤ) : WithTop ℤ) ≤ w.v (zParam (P + Q) - (zParam P + zParam Q)) := by
  have hl1 : (0 : WithTop ℤ) ≤ w.v (lam + 1) :=
    le_trans (by simp [hlam, w.v_one]) (w.v_add lam 1)
  cases P with
  | zero => rw [← Point.zero_def]; simp [hQ, zParam, w.v_zero]
  | some x₁ y₁ hns₁ =>
    obtain ⟨s₁, hs₁, hx₁, hy₁⟩ := hP
    have he₁ := (leg_equation lam x₁ y₁).mp hns₁.1
    have hy₁0 : y₁ ≠ 0 := fun h => by rw [h, w.v_zero] at hy₁; exact absurd hy₁ WithTop.top_ne_coe
    have hx₁0 : x₁ ≠ 0 := fun h => by rw [h, w.v_zero] at hx₁; exact absurd hx₁ WithTop.top_ne_coe
    cases Q with
    | zero =>
      rw [← Point.zero_def, add_zero]
      exact ⟨⟨s₁, hs₁, hx₁, hy₁⟩, by simp [zParam, w.v_zero]⟩
    | some x₂ y₂ hns₂ =>
      obtain ⟨s₂, hs₂, hx₂, hy₂⟩ := hQ
      have he₂ := (leg_equation lam x₂ y₂).mp hns₂.1
      have hy₂0 : y₂ ≠ 0 := fun h => by rw [h, w.v_zero] at hy₂; exact absurd hy₂ WithTop.top_ne_coe
      have hx₂0 : x₂ ≠ 0 := fun h => by rw [h, w.v_zero] at hx₂; exact absurd hx₂ WithTop.top_ne_coe
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hy : y₁ = (leg lam).toAffine.negY x₁ y₂
        · have hzero : Point.some x₁ y₁ hns₁ + Point.some x₁ y₂ hns₂ = 0 := Point.add_of_Y_eq rfl hy
          have hy_eq : y₁ = -y₂ := by rwa [leg_negY] at hy
          refine ⟨by rw [hzero]; trivial, ?_⟩
          have hzs : zParam (Point.some x₁ y₁ hns₁) + zParam (Point.some x₁ y₂ hns₂) = 0 := by
            simp only [zParam, hy_eq]; field_simp [hy₂0]; ring
          have hz0 : zParam (0 : (leg lam).toAffine.Point) = 0 := rfl
          rw [hzero, hzs, hz0, sub_self, w.v_zero]; exact le_top
        · have hyeq : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp (he₁.trans he₂.symm)).resolve_right
            (by rwa [leg_negY] at hy)
          subst hyeq
          obtain ⟨he₃, hd⟩ := mkPt_double h0 h1 he₁ hy₁0
          have hsum_d : Point.some x₁ y₁ hns₁ + Point.some x₁ y₁ hns₂ = mkPt h0 h1 _ _ he₃ := hd
          rw [hsum_d]
          set sl := ((lam + 1) * x₁ + lam) / (-y₁)
          set x₃ := sl ^ 2 + (lam + 1) + x₁
          set y₃ := sl * (x₁ - x₃) - y₁
          have hvsl : (s₁ : WithTop ℤ) ≤ w.v sl := by
            have hvy' : w.v (-y₁) = ((-3 * s₁ : ℤ) : WithTop ℤ) := by rwa [w.v_neg]
            refine le_trans (WithTop.coe_le_coe.mpr (show s₁ ≤ -2 * s₁ - -3 * s₁ from by omega))
              (w.v_div_ge ?_ hvy')
            have h1' : ((-2 * s₁ : ℤ) : WithTop ℤ) ≤ w.v ((lam + 1) * x₁) := by
              rw [w.v_mul, hx₁]
              calc ((-2 * s₁ : ℤ) : WithTop ℤ) = (0 : WithTop ℤ) + (-2 * s₁ : ℤ) := by
                    rw [← WithTop.coe_zero, ← WithTop.coe_add, zero_add]
                _ ≤ w.v (lam + 1) + (-2 * s₁ : ℤ) := add_le_add hl1 le_rfl
            have h2' : ((-2 * s₁ : ℤ) : WithTop ℤ) ≤ w.v lam :=
              le_trans (WithTop.coe_le_coe.mpr (by omega)) hlam
            exact le_trans (le_min h1' h2') (w.v_add _ _)
          have hvd : (0 : WithTop ℤ) ≤ w.v (x₃ - x₁) := by
            have : x₃ - x₁ = sl ^ 2 + (lam + 1) := by simp only [x₃]; ring
            rw [this]
            have hs2 : (0 : WithTop ℤ) ≤ w.v (sl ^ 2) :=
              le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_pow_ge hvsl 2)
            exact le_trans (le_min hs2 hl1) (w.v_add _ _)
          have hvx₃ : w.v x₃ = (-2 * s₁ : ℤ) := by
            have : x₃ = x₁ + (x₃ - x₁) := by ring
            rw [this, w.v_add_eq_left]
            · exact hx₁
            · rw [hx₁]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hvd
          have hvy_sum : (s₁ : WithTop ℤ) ≤ w.v (y₃ + y₁) := by
            have : y₃ + y₁ = sl * -(x₃ - x₁) := by simp only [y₃]; ring
            rw [this, w.v_mul, w.v_neg]
            calc (s₁ : WithTop ℤ) = (s₁ : WithTop ℤ) + (0 : ℤ) := by
                  rw [← WithTop.coe_add, add_zero]
              _ ≤ w.v sl + w.v (x₃ - x₁) := add_le_add hvsl hvd
          have hvy₃ : w.v y₃ = (-3 * s₁ : ℤ) := by
            have : y₃ = -y₁ + (y₃ + y₁) := by ring
            rw [this, w.v_add_eq_left]
            · rwa [w.v_neg]
            · rw [w.v_neg, hy₁]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hvy_sum
          have hy₃0 : y₃ ≠ 0 := fun h => by
            rw [h, w.v_zero] at hvy₃
            exact absurd hvy₃ WithTop.top_ne_coe
          refine ⟨⟨s₁, hs₁, hvx₃, hvy₃⟩, ?_⟩
          simp only [zParam, mkPt]
          have hzeq : -x₃ / y₃ - (-x₁ / y₁ + -x₁ / y₁) =
              -((x₃ - x₁) * y₁ + x₁ * (y₃ + y₁)) / (y₁ * y₃) := by
            field_simp [hy₁0, hy₃0]
            linear_combination (x₁ * y₃) * (three_eq_zero (F := F))
          rw [hzeq]
          have hnum : ((-3 * s₁ : ℤ) : WithTop ℤ) ≤
              w.v (-((x₃ - x₁) * y₁ + x₁ * (y₃ + y₁))) := by
            rw [w.v_neg]
            have ht1 : ((-3 * s₁ : ℤ) : WithTop ℤ) ≤ w.v ((x₃ - x₁) * y₁) := by
              rw [w.v_mul, hy₁]
              calc ((-3 * s₁ : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + (-3 * s₁ : ℤ) := by
                    rw [← WithTop.coe_add, zero_add]
                _ ≤ w.v (x₃ - x₁) + (-3 * s₁ : ℤ) := add_le_add hvd le_rfl
            have ht2 : ((-3 * s₁ : ℤ) : WithTop ℤ) ≤ w.v (x₁ * (y₃ + y₁)) := by
              rw [w.v_mul, hx₁]
              calc ((-3 * s₁ : ℤ) : WithTop ℤ) ≤ ((-2 * s₁ + s₁ : ℤ) : WithTop ℤ) :=
                    WithTop.coe_le_coe.mpr (by omega)
                _ = ((-2 * s₁ : ℤ) : WithTop ℤ) + (s₁ : ℤ) := by rw [← WithTop.coe_add]
                _ ≤ ((-2 * s₁ : ℤ) : WithTop ℤ) + w.v (y₃ + y₁) := add_le_add le_rfl hvy_sum
            exact le_trans (le_min ht1 ht2) (w.v_add _ _)
          have hden : w.v (y₁ * y₃) = ((-6 * s₁ : ℤ) : WithTop ℤ) := by
            rw [w.v_mul, hy₁, hvy₃, ← WithTop.coe_add]; congr 1; omega
          exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge hnum hden)
      · -- Distinct x₁ ≠ x₂: use formal-group coordinates z_k = -x_k / y_k, u_k = -1 / y_k
        obtain ⟨he₃, hadd⟩ := mkPt_add_ne h0 h1 he₁ he₂ hx
        have hP' : Point.some _ _ hns₁ = mkPt h0 h1 x₁ y₁ he₁ := rfl
        have hQ' : Point.some _ _ hns₂ = mkPt h0 h1 x₂ y₂ he₂ := rfl
        rw [hP', hQ', hadd]
        set sl := (y₁ - y₂) / (x₁ - x₂)
        set x₃ := sl ^ 2 + (lam + 1) - x₁ - x₂
        set y₃ := sl * (x₁ - x₃) - y₁
        have hv_sl_and_step :
            ∀ {a₁ b₁ a₂ b₂ : F} {t₁ t₂ : ℤ},
              1 ≤ t₁ → t₁ ≤ t₂ →
              a₁ ≠ a₂ →
              w.v a₁ = ((-2 * t₁ : ℤ) : WithTop ℤ) → w.v b₁ = ((-3 * t₁ : ℤ) : WithTop ℤ) →
              w.v a₂ = ((-2 * t₂ : ℤ) : WithTop ℤ) → w.v b₂ = ((-3 * t₂ : ℤ) : WithTop ℤ) →
              b₁ ^ 2 = a₁ * (a₁ - 1) * (a₁ - lam) →
              b₂ ^ 2 = a₂ * (a₂ - 1) * (a₂ - lam) →
              let m := (b₁ - b₂) / (a₁ - a₂)
              let a₃ := m ^ 2 + (lam + 1) - a₁ - a₂
              let b₃ := m * (a₁ - a₃) - b₁
              (∃ s₃ : ℤ, t₁ ≤ s₃ ∧ w.v a₃ = ((-2 * s₃ : ℤ) : WithTop ℤ) ∧ w.v b₃ =
                  ((-3 * s₃ : ℤ) : WithTop ℤ)) ∧
                ((t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (-a₃ / b₃ - (-a₁ / b₁ + -a₂ / b₂)) := by
          intro a₁ b₁ a₂ b₂ t₁ t₂ ht₁ hle hne ha₁ hb₁ ha₂ hb₂ hea₁ hea₂ m a₃ b₃
          have hda : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
          have hb₁0 : b₁ ≠ 0 := fun h => by
            rw [h, w.v_zero] at hb₁
            exact absurd hb₁ WithTop.top_ne_coe
          have hb₂0 : b₂ ≠ 0 := fun h => by
            rw [h, w.v_zero] at hb₂
            exact absurd hb₂ WithTop.top_ne_coe
          have ha₃_eq : a₃ * (a₁ - a₂) ^ 2 =
              a₁ * a₂ * (a₁ + a₂) + b₁ * b₂ +
                ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) := by
            have : a₃ * (a₁ - a₂) ^ 2 =
                (b₁ - b₂) ^ 2 + ((lam + 1) - a₁ - a₂) * (a₁ - a₂) ^ 2 := by
              simp only [a₃, m]; field_simp [hda]; ring
            rw [this]
            calc (b₁ - b₂) ^ 2 + (lam + 1 - a₁ - a₂) * (a₁ - a₂) ^ 2
                = b₁ ^ 2 + b₂ ^ 2 - 2 * b₁ * b₂ + (lam + 1 - a₁ - a₂) * (a₁ - a₂) ^ 2 := by ring
              _ = a₁ * (a₁ - 1) * (a₁ - lam) + a₂ * (a₂ - 1) * (a₂ - lam) - 2 * b₁ * b₂ +
                  (lam + 1 - a₁ - a₂) * (a₁ - a₂) ^ 2 := by rw [hea₁, hea₂]
              _ = a₁ * a₂ * (a₁ + a₂) + b₁ * b₂ + ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) -
                  3 * (b₁ * b₂ + (lam + 1) * a₁ * a₂) := by ring
              _ = a₁ * a₂ * (a₁ + a₂) + b₁ * b₂ +
                  ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) := by simp [three_eq_zero]
          have hrem : ((-2 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ) ≤
              w.v ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) := by
            have hr1 : ((-2 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ) ≤ w.v ((lam + 1) * a₁ * a₂) := by
              rw [w.v_mul, w.v_mul, ha₁, ha₂, add_assoc, ← WithTop.coe_add]
              calc ((-2 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ)
                  = ((0 : ℤ) : WithTop ℤ) + ((-2 * t₁ + -2 * t₂ : ℤ) : WithTop ℤ) := by
                    rw [← WithTop.coe_add]; congr 1; omega
                _ ≤ _ := add_le_add hl1 le_rfl
            have hr2 : ((-2 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (lam * (a₁ + a₂)) := by
              rw [w.v_mul]
              have hsum : ((-2 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (a₁ + a₂) :=
                le_trans (by rw [ha₁, ha₂, ← WithTop.coe_min, WithTop.coe_le_coe]; omega)
                  (w.v_add _ _)
              calc ((-2 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ)
                  ≤ ((0 + -2 * t₂ : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
                _ = ((0 : ℤ) : WithTop ℤ) + (-2 * t₂ : ℤ) := by rw [← WithTop.coe_add]
                _ ≤ w.v lam + w.v (a₁ + a₂) := add_le_add hlam hsum
            exact le_trans (le_min hr1 hr2) (w.v_add _ _)
          have hea₃ : b₃ ^ 2 = a₃ * (a₃ - 1) * (a₃ - lam) := by
            obtain ⟨he', _⟩ := mkPt_add_ne h0 h1 hea₁ hea₂ hne; exact he'
          have hv_b3_from_a3 : ∀ {s : ℤ}, 1 ≤ s → w.v a₃ = ((-2 * s : ℤ) : WithTop ℤ) →
              w.v b₃ = (-3 * s : ℤ) := by
            intro s hs hva
            have hv1 : w.v (a₃ - 1) = (-2 * s : ℤ) :=
              (w.v_sub_eq_left (x := a₃) (y := 1) (by
                rw [hva, w.v_one]
                exact WithTop.coe_lt_coe.mpr (by omega))).trans hva
            have hv2 : w.v (a₃ - lam) = (-2 * s : ℤ) :=
              (w.v_sub_eq_left (x := a₃) (y := lam) (by
                rw [hva]
                exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hlam)).trans hva
            have hvb2 : w.v (b₃ ^ 2) = (-6 * s : ℤ) := by
              rw [hea₃, w.v_mul, w.v_mul, hva, hv1, hv2, ← WithTop.coe_add, ← WithTop.coe_add]
              congr 1; omega
            have hb₃0 : b₃ ≠ 0 := fun h => by
              rw [h, zero_pow (by omega), w.v_zero] at hvb2
              exact absurd hvb2 WithTop.top_ne_coe
            obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hb₃0)
            rw [w.v_pow_coe hk.symm 2] at hvb2
            have : (2 : ℕ) * k = -6 * s := WithTop.coe_inj.mp hvb2; push_cast at this
            rw [← hk]; congr 1; omega
          have hv_s3_from_le : ∀ {B : ℤ}, 1 ≤ B → w.v a₃ ≤ ((-2 * B : ℤ) : WithTop ℤ) →
              ∃ s₃ : ℤ, B ≤ s₃ ∧ w.v a₃ = ((-2 * s₃ : ℤ) : WithTop ℤ) ∧ w.v b₃ = (-3 * s₃ : ℤ) := by
            intro B hB hleB
            have ha₃0 : a₃ ≠ 0 := fun h => by
              rw [h, w.v_zero] at hleB
              exact WithTop.not_top_le_coe (-2 * B) hleB
            obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top ha₃0)
            have hcB : c ≤ -2 * B := WithTop.coe_le_coe.mp (hc ▸ hleB)
            have hv1 : w.v (a₃ - 1) = (c : WithTop ℤ) :=
              (w.v_sub_eq_left (x := a₃) (y := 1) (by
                rw [← hc, w.v_one]
                exact WithTop.coe_lt_coe.mpr (by omega))).trans hc.symm
            have hv2 : w.v (a₃ - lam) = (c : WithTop ℤ) :=
              (w.v_sub_eq_left (x := a₃) (y := lam) (by
                rw [← hc]
                exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hlam)).trans hc.symm
            have hvb2 : w.v (b₃ ^ 2) = ((3 * c : ℤ) : WithTop ℤ) := by
              rw [hea₃, w.v_mul, w.v_mul, ← hc, hv1, hv2, ← WithTop.coe_add, ← WithTop.coe_add]
              congr 1; omega
            have hb₃0 : b₃ ≠ 0 := fun h => by
              rw [h, zero_pow (by omega), w.v_zero] at hvb2
              exact absurd hvb2 WithTop.top_ne_coe
            obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hb₃0)
            rw [w.v_pow_coe hk.symm 2] at hvb2
            have h2k : (2 : ℕ) * k = 3 * c := WithTop.coe_inj.mp hvb2; push_cast at h2k
            refine ⟨-(c / 2), by omega, ?_, ?_⟩
            · rw [← hc]; congr 1; omega
            · rw [← hk]; congr 1; omega
          rcases lt_or_eq_of_le hle with hlt | rfl
          · -- Strictly smaller s₁ < s₂: v(a₃) = -2*t₁, v(m) = -t₂, and z₃ ≈ z₁ mod t₁+1!
            have hvda : w.v (a₁ - a₂) = (-2 * t₂ : ℤ) :=
              (w.v_sub_eq_right (x := a₁) (y := a₂) (by
                rw [ha₁, ha₂]
                exact WithTop.coe_lt_coe.mpr (by omega))).trans ha₂
            have hvdb : w.v (b₁ - b₂) = (-3 * t₂ : ℤ) :=
              (w.v_sub_eq_right (x := b₁) (y := b₂) (by
                rw [hb₁, hb₂]
                exact WithTop.coe_lt_coe.mpr (by omega))).trans hb₂
            have hvm : w.v m = (-t₂ : ℤ) := by
              have := w.v_div_coe hvdb hvda; convert this using 2; omega
            have hvlead : w.v (a₁ * a₂ * (a₁ + a₂)) = ((-2 * t₁ - 4 * t₂ : ℤ) : WithTop ℤ) := by
              have hsum : w.v (a₁ + a₂) = (-2 * t₂ : ℤ) :=
                (w.v_add_eq_right (x := a₁) (y := a₂) (by
                  rw [ha₁, ha₂]
                  exact WithTop.coe_lt_coe.mpr (by omega))).trans ha₂
              rw [w.v_mul, w.v_mul, ha₁, ha₂, hsum, ← WithTop.coe_add, ← WithTop.coe_add]
              congr 1; omega
            have hvbb : w.v (b₁ * b₂) = ((-3 * t₁ - 3 * t₂ : ℤ) : WithTop ℤ) := by
              rw [w.v_mul, hb₁, hb₂, ← WithTop.coe_add]; congr 1; omega
            have hva₃ : w.v a₃ = (-2 * t₁ : ℤ) := by
              have hrhs : w.v (a₃ * (a₁ - a₂) ^ 2) = ((-2 * t₁ - 4 * t₂ : ℤ) : WithTop ℤ) := by
                rw [ha₃_eq, add_assoc, w.v_add_eq_left]
                · exact hvlead
                · rw [hvlead]
                  refine lt_of_lt_of_le (b := ((-3 * t₁ - 3 * t₂ : ℤ) : WithTop ℤ))
                    (WithTop.coe_lt_coe.mpr (by omega)) ?_
                  refine le_trans (le_min (by rw [hvbb]) ?_) (w.v_add _ _)
                  exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hrem
              have hda2 := w.v_pow_coe hvda 2
              have : a₃ = a₃ * (a₁ - a₂) ^ 2 / (a₁ - a₂) ^ 2 := by field_simp [hda]
              rw [this, w.v_div_coe hrhs hda2]; congr 1; omega
            have hvb₃ : w.v b₃ = (-3 * t₁ : ℤ) := hv_b3_from_a3 ht₁ hva₃
            have hb₃0 : b₃ ≠ 0 := fun h => by
              rw [h, w.v_zero] at hvb₃
              exact absurd hvb₃ WithTop.top_ne_coe
            refine ⟨⟨t₁, le_refl _, hva₃, hvb₃⟩, ?_⟩
            -- Estimate a₃ - a₁ and b₃ + b₁, using b₂/a₂ ~ m!
            have hdiff_a : ((t₂ - 3 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₃ - a₁) := by
              have hid : (a₃ - a₁) * (a₁ - a₂) ^ 2 =
                  0 + b₁ * b₂ + ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) - a₁ ^ 3 := by
                linear_combination ha₃_eq + (a₁ ^ 2 * a₂) * (three_eq_zero (F := F))
              have : a₃ - a₁ = ((a₃ - a₁) * (a₁ - a₂) ^ 2) / (a₁ - a₂) ^ 2 := by field_simp [hda]
              rw [this]
              refine le_trans (WithTop.coe_le_coe.mpr
                (by show (t₂ - 3 * t₁ : ℤ) ≤ (-3 * t₁ - 3 * t₂) - (2 : ℕ) * (-2 * t₂)
                    push_cast; omega))
                (w.v_div_ge (a := -3 * t₁ - 3 * t₂) ?_ (w.v_pow_coe hvda 2))
              rw [hid]
              have hA : ((-3 * t₁ - 3 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (0 : F) := by simp [w.v_zero]
              have hB : ((-3 * t₁ - 3 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (b₁ * b₂) := by rw [hvbb]
              have hC : ((-3 * t₁ - 3 * t₂ : ℤ) : WithTop ℤ) ≤
                  w.v ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) :=
                le_trans (WithTop.coe_le_coe.mpr (by omega)) hrem
              have hD : ((-3 * t₁ - 3 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (a₁ ^ 3) := by
                rw [w.v_pow_coe ha₁ 3, WithTop.coe_le_coe]; push_cast; omega
              exact le_trans (le_min (le_trans (le_min (le_trans (le_min hA hB) (w.v_add _ _)) hC)
                (w.v_add _ _)) hD) (w.v_sub _ _)
            -- Notice b₃ + b₁ = m * (a₁ - a₃), and -a₃/b₃ - (-a₁/b₁) = (a₁*b₃ - a₃*b₁)/(b₁*b₃),
            -- wait: on E, -P₁ has +b₁, whereas b₃ ≈ -b₁ ONLY if m*(a₁ - a₃) small:
            -- v(m*(a₁ - a₃)) ≥ -t₂ + (t₂ - 3*t₁) = -3*t₁! Need exact cancellation with -a₂/b₂:
            -- Since v(-a₂/b₂) = t₂ ≥ t₁ + 1, refine hdiff_a: leading term of (a₃-a₁)*(a₁-a₂)^2 is
            -- b₁*b₂,
            -- so m*(a₁-a₃) ≈ (-b₂/(-a₂))*(-b₁*b₂/a₂^2) = -b₁*b₂^2/a₂^3 = -b₁ (since b₂^2 ≈ a₂^3),
            -- hence b₃ = m*(a₁-a₃) - b₁ ≈ -2*b₁ = +b₁ (in char 3!!), so z₃ ≈ z₁!
            have hdiff_b : ((-3 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (b₃ - b₁) := by
              have hid : b₃ - b₁ = m * (a₁ - a₃) + b₁ := by
                simp only [b₃]
                calc m * (a₁ - a₃) - b₁ - b₁ = m * (a₁ - a₃) + b₁ - 3 * b₁ := by ring
                  _ = m * (a₁ - a₃) + b₁ := by simp [three_eq_zero]
              have hid2 : (m * (a₁ - a₃) + b₁) * (a₁ - a₂) ^ 3 =
                  b₁ * ((b₂ ^ 2 - a₂ ^ 3) - b₁ * b₂ + a₁ ^ 3) +
                  (b₁ - b₂) * (a₁ ^ 3 - ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂))) := by
                simp only [m]; field_simp [hda]
                have hsub : (a₁ - a₃) * (a₁ - a₂) ^ 2 =
                    -(b₁ * b₂ + ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) - a₁ ^ 3) := by
                  linear_combination -ha₃_eq - (a₁ ^ 2 * a₂) * (three_eq_zero (F := F))
                calc (a₁ - a₂) ^ 2 * ((b₁ - b₂) * (a₁ - a₃) + b₁ * (a₁ - a₂))
                    = (b₁ - b₂) * ((a₁ - a₃) * (a₁ - a₂) ^ 2) + b₁ * (a₁ - a₂) ^ 3 := by ring
                  _ = _ := by
                    rw [hsub]
                    linear_combination
                      (b₁ * (a₁ * a₂ ^ 2 - a₁ ^ 2 * a₂)) * (three_eq_zero (F := F))
              have hmb_div : m * (a₁ - a₃) + b₁ =
                  ((m * (a₁ - a₃) + b₁) * (a₁ - a₂) ^ 3) / (a₁ - a₂) ^ 3 := by
                field_simp [hda]
              rw [hid, hmb_div]
              let B : ℤ := -3 * t₁ - 6 * t₂ + 1
              refine le_trans (WithTop.coe_le_coe.mpr
                (by show (-3 * t₁ + 1 : ℤ) ≤ B - (3 : ℕ) * (-2 * t₂)
                    simp only [B]; push_cast; omega))
                (w.v_div_ge (a := B) ?_ (w.v_pow_coe hvda 3))
              rw [hid2]
              have hb2a2 : ((-4 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (b₂ ^ 2 - a₂ ^ 3) := by
                have heq2 : b₂ ^ 2 - a₂ ^ 3 = -(lam + 1) * a₂ ^ 2 + lam * a₂ := by
                  linear_combination hea₂
                rw [heq2]
                have p1 : ((-4 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (-(lam + 1) * a₂ ^ 2) := by
                  rw [w.v_mul, w.v_neg, w.v_pow_coe ha₂ 2]
                  calc ((-4 * t₂ : ℤ) : WithTop ℤ)
                      = ((0 : ℤ) : WithTop ℤ) + ((2 : ℕ) * (-2 * t₂) : ℤ) := by
                        rw [← WithTop.coe_add]; congr 1; push_cast; omega
                    _ ≤ _ := add_le_add hl1 le_rfl
                have p2 : ((-4 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (lam * a₂) := by
                  rw [w.v_mul, ha₂]
                  calc ((-4 * t₂ : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (-2 * t₂ : ℤ) := by
                        rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
                    _ ≤ _ := add_le_add hlam le_rfl
                exact le_trans (le_min p1 p2) (w.v_add _ _)
              have hpart1 : (B : WithTop ℤ) ≤
                  w.v (b₁ * ((b₂ ^ 2 - a₂ ^ 3) - b₁ * b₂ + a₁ ^ 3)) := by
                rw [w.v_mul, hb₁]
                have hinner : ((-6 * t₂ + 1 : ℤ) : WithTop ℤ) ≤
                    w.v ((b₂ ^ 2 - a₂ ^ 3) - b₁ * b₂ + a₁ ^ 3) := by
                  have r1 : ((-6 * t₂ + 1 : ℤ) : WithTop ℤ) ≤ w.v (b₂ ^ 2 - a₂ ^ 3) :=
                    le_trans (WithTop.coe_le_coe.mpr (by omega)) hb2a2
                  have r2 : ((-6 * t₂ + 1 : ℤ) : WithTop ℤ) ≤ w.v (b₁ * b₂) := by
                    rw [hvbb, WithTop.coe_le_coe]; omega
                  have r3 : ((-6 * t₂ + 1 : ℤ) : WithTop ℤ) ≤ w.v (a₁ ^ 3) := by
                    rw [w.v_pow_coe ha₁ 3, WithTop.coe_le_coe]; push_cast; omega
                  exact le_trans (le_min (le_trans (le_min r1 r2) (w.v_sub _ _)) r3) (w.v_add _ _)
                calc (B : WithTop ℤ)
                    = ((-3 * t₁ : ℤ) : WithTop ℤ) + ((-6 * t₂ + 1 : ℤ) : WithTop ℤ) := by
                      rw [← WithTop.coe_add]; congr 1; simp only [B]; omega
                  _ ≤ _ := add_le_add le_rfl hinner
              have hpart2 : (B : WithTop ℤ) ≤ w.v ((b₁ - b₂) *
                  (a₁ ^ 3 - ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)))) := by
                rw [w.v_mul, hvdb]
                have hinner : ((-4 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ) ≤
                    w.v (a₁ ^ 3 - ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂))) := by
                  have q1 : ((-4 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ) ≤ w.v (a₁ ^ 3) := by
                    rw [w.v_pow_coe ha₁ 3, WithTop.coe_le_coe]; push_cast; omega
                  have q2 : ((-4 * t₁ - 2 * t₂ : ℤ) : WithTop ℤ) ≤
                      w.v ((lam + 1) * a₁ * a₂ + lam * (a₁ + a₂)) :=
                    le_trans (WithTop.coe_le_coe.mpr (by omega)) hrem
                  exact le_trans (le_min q1 q2) (w.v_sub _ _)
                calc (B : WithTop ℤ) ≤ ((-3 * t₂ : ℤ) : WithTop ℤ) + (-4 * t₁ - 2 * t₂ : ℤ) := by
                      rw [← WithTop.coe_add, WithTop.coe_le_coe]; simp only [B]; omega
                  _ ≤ _ := add_le_add le_rfl hinner
              exact le_trans (le_min hpart1 hpart2) (w.v_add _ _)
            -- Actually check: v((a₃-a₁)*b₁) ≥ (t₂-3t₁)-3t₁ = t₂-6t₁, need t₁+1 after +6t₁ => t₂ ≥
            -- t₁+1! YES!!
            -- (t₂ - 6*t₁) - (-6*t₁) = t₂ ≥ t₁ + 1!! AND for a₁*(b₃-b₁): (-2t₁ + B - (-6t₂)) + 6t₁
            -- = B + 6t₂ + 4t₁
            -- = min(t₂, t₁ + 1) ≥ t₁ + 1!! EXACT!!
            have hz13 : ((t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (-a₃ / b₃ - -a₁ / b₁) := by
              have : -a₃ / b₃ - -a₁ / b₁ = (a₁ * (b₃ - b₁) - (a₃ - a₁) * b₁) / (b₁ * b₃) := by
                field_simp [hb₁0, hb₃0]; ring
              rw [this]
              have hden : w.v (b₁ * b₃) = ((-6 * t₁ : ℤ) : WithTop ℤ) := by
                rw [w.v_mul, hb₁, hvb₃, ← WithTop.coe_add]; congr 1; omega
              have hnum : ((t₁ + 1 - 6 * t₁ : ℤ) : WithTop ℤ) ≤
                  w.v (a₁ * (b₃ - b₁) - (a₃ - a₁) * b₁) := by
                have u1 : ((t₁ + 1 - 6 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₁ * (b₃ - b₁)) := by
                  rw [w.v_mul, ha₁]
                  calc ((t₁ + 1 - 6 * t₁ : ℤ) : WithTop ℤ)
                      = ((-2 * t₁ : ℤ) : WithTop ℤ) + (-3 * t₁ + 1 : ℤ) := by
                        rw [← WithTop.coe_add]; congr 1; omega
                    _ ≤ _ := add_le_add le_rfl hdiff_b
                have u2 : ((t₁ + 1 - 6 * t₁ : ℤ) : WithTop ℤ) ≤ w.v ((a₃ - a₁) * b₁) := by
                  rw [w.v_mul, hb₁]
                  calc ((t₁ + 1 - 6 * t₁ : ℤ) : WithTop ℤ)
                      ≤ ((t₂ - 3 * t₁ : ℤ) : WithTop ℤ) + (-3 * t₁ : ℤ) := by
                        rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
                    _ ≤ _ := add_le_add hdiff_a le_rfl
                exact le_trans (le_min u1 u2) (w.v_sub _ _)
              exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge hnum hden)
            have hz2 : ((t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (-a₂ / b₂) := by
              rw [w.v_div_coe (by rwa [w.v_neg]) hb₂, WithTop.coe_le_coe]; omega
            rw [show -a₃ / b₃ - (-a₁ / b₁ + -a₂ / b₂) = (-a₃ / b₃ - -a₁ / b₁) - -a₂ / b₂ by ring]
            exact le_trans (le_min hz13 hz2) (w.v_sub _ _)
          · -- Equal level t₁ = t₂ = t (a₁ ≠ a₂)
            have hda_ge : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₁ - a₂) :=
              le_trans (by rw [ha₁, ha₂]; simp) (w.v_sub _ _)
            have hdb_ge : ((-3 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (b₁ - b₂) :=
              le_trans (by rw [hb₁, hb₂]; simp) (w.v_sub _ _)
            -- Identity: (b₁ - b₂)*(b₁ + b₂) = (a₁ - a₂)*(a₁^2 + a₁*a₂ + a₂^2 - (lam+1)*(a₁+a₂) +
            -- lam)
            have hb_diff_mul : (b₁ - b₂) * (b₁ + b₂) =
                (a₁ - a₂) * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - (lam + 1) * (a₁ + a₂) + lam) := by
              calc (b₁ - b₂) * (b₁ + b₂) = b₁ ^ 2 - b₂ ^ 2 := by ring
                _ = a₁ * (a₁ - 1) * (a₁ - lam) - a₂ * (a₂ - 1) * (a₂ - lam) := by rw [hea₁, hea₂]
                _ = (a₁ - a₂) * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - (lam + 1) * (a₁ + a₂) + lam) := by ring
            have hfac_ge : ((-4 * t₁ : ℤ) : WithTop ℤ) ≤
                w.v (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - (lam + 1) * (a₁ + a₂) + lam) := by
              have f1 : ((-4 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₁ ^ 2) := by
                rw [w.v_pow_coe ha₁ 2, WithTop.coe_le_coe]; push_cast; omega
              have f2 : ((-4 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₁ * a₂) := by
                rw [w.v_mul, ha₁, ha₂, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
              have f3 : ((-4 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₂ ^ 2) := by
                rw [w.v_pow_coe ha₂ 2, WithTop.coe_le_coe]; push_cast; omega
              have f4 : ((-4 * t₁ : ℤ) : WithTop ℤ) ≤ w.v ((lam + 1) * (a₁ + a₂)) := by
                rw [w.v_mul]
                have hs : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₁ + a₂) :=
                  le_trans (by rw [ha₁, ha₂]; simp) (w.v_add _ _)
                calc ((-4 * t₁ : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (-2 * t₁ : ℤ) := by
                      rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
                  _ ≤ _ := add_le_add hl1 hs
              have f5 : ((-4 * t₁ : ℤ) : WithTop ℤ) ≤ w.v lam :=
                le_trans (WithTop.coe_le_coe.mpr (by omega)) hlam
              exact le_trans (le_min (le_trans (le_min
                (le_trans (le_min (le_trans (le_min f1 f2) (w.v_add _ _)) f3) (w.v_add _ _))
                f4) (w.v_sub _ _)) f5) (w.v_add _ _)
            obtain ⟨da, hda_v⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hda)
            have hda_le : -2 * t₁ ≤ da := WithTop.coe_le_coe.mp (hda_v ▸ hda_ge)
            by_cases hsum_b : ((-3 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (b₁ + b₂)
            · -- Cancellation case: b₁ ≈ -b₂, v(m) ≤ -t₁ - 1, v(a₃) ≤ -2*(t₁+1)
              have hdb_eq : w.v (b₁ - b₂) = (-3 * t₁ : ℤ) := by
                have hid' : b₁ - b₂ = -b₁ - (b₁ + b₂) := by
                  calc b₁ - b₂ = 3 * b₁ - b₁ - (b₁ + b₂) := by ring
                    _ = -b₁ - (b₁ + b₂) := by simp [three_eq_zero]
                rw [hid', w.v_sub_eq_left]
                · rwa [w.v_neg]
                · rw [w.v_neg, hb₁]
                  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hsum_b
              have hda_gt : -2 * t₁ + 1 ≤ da := by
                -- From (b₁ - b₂)*(b₁ + b₂) = (a₁ - a₂)*(a₁^2+a₁*a₂+a₂^2 - ...)
                -- If da = -2*t₁, check a₁^2 + a₁*a₂ + a₂^2 = (a₁ - a₂)^2 in char 3!!
                have hsq : a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 = (a₁ - a₂) ^ 2 := by
                  calc a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 = (a₁ - a₂) ^ 2 + 3 * a₁ * a₂ := by ring
                    _ = (a₁ - a₂) ^ 2 := by simp [three_eq_zero]
                have hlhs : ((-6 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v ((b₁ - b₂) * (b₁ + b₂)) := by
                  rw [w.v_mul, hdb_eq]
                  calc ((-6 * t₁ + 1 : ℤ) : WithTop ℤ)
                      = ((-3 * t₁ : ℤ) : WithTop ℤ) + (-3 * t₁ + 1 : ℤ) := by
                        rw [← WithTop.coe_add]; congr 1; omega
                    _ ≤ _ := add_le_add le_rfl hsum_b
                by_contra hnot
                have hda_eq : da = -2 * t₁ := by omega
                have hrhs : w.v ((a₁ - a₂) *
                    (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - (lam + 1) * (a₁ + a₂) + lam)) = (-6 * t₁ : ℤ) := by
                  rw [w.v_mul, ← hda_v, hda_eq, hsq]
                  have hmain : w.v ((a₁ - a₂) ^ 2) = (-4 * t₁ : ℤ) := by
                    rw [w.v_pow_coe (by rw [← hda_v, hda_eq]) 2]; congr 1; push_cast; omega
                  have hrest : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤
                      w.v (-(lam + 1) * (a₁ + a₂) + lam) := by
                    refine le_trans (le_min ?_ ?_) (w.v_add _ _)
                    · rw [w.v_mul, w.v_neg]
                      have hs : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₁ + a₂) :=
                        le_trans (by rw [ha₁, ha₂]; simp) (w.v_add _ _)
                      calc ((-2 * t₁ : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + (-2 * t₁ : ℤ) := by
                            rw [← WithTop.coe_add, zero_add]
                        _ ≤ _ := add_le_add hl1 hs
                    · exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hlam
                  have h2 : w.v ((a₁ - a₂) ^ 2 - (lam + 1) * (a₁ + a₂) + lam) = (-4 * t₁ : ℤ) := by
                    rw [show (a₁ - a₂) ^ 2 - (lam + 1) * (a₁ + a₂) + lam =
                      (a₁ - a₂) ^ 2 + (-(lam + 1) * (a₁ + a₂) + lam) by ring, w.v_add_eq_left]
                    · exact hmain
                    · rw [hmain]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hrest
                  rw [h2, ← WithTop.coe_add]; congr 1; omega
                rw [hb_diff_mul, hrhs, WithTop.coe_le_coe] at hlhs; omega
              have hvm : w.v m = ((-3 * t₁ - da : ℤ) : WithTop ℤ) :=
                w.v_div_coe hdb_eq hda_v.symm
              have hvm2 : w.v (m ^ 2) = ((2 * (-3 * t₁ - da) : ℤ) : WithTop ℤ) := by
                rw [w.v_pow_coe hvm 2]; congr 1
              have hva₃_eq : w.v a₃ = ((2 * (-3 * t₁ - da) : ℤ) : WithTop ℤ) := by
                have hrest : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v ((lam + 1) - a₁ - a₂) := by
                  have r1 : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (lam + 1) :=
                    le_trans (WithTop.coe_le_coe.mpr (by omega)) hl1
                  exact le_trans (le_min (le_trans (le_min r1 (by rw [ha₁])) (w.v_sub _ _))
                    (by rw [ha₂])) (w.v_sub _ _)
                rw [show a₃ = m ^ 2 + ((lam + 1) - a₁ - a₂) by simp only [a₃]; ring,
                  w.v_add_eq_left]
                · exact hvm2
                · rw [hvm2]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hrest
              obtain ⟨s₃, hs₃, hva₃', hvb₃'⟩ := hv_s3_from_le (B := t₁ + 1) (by omega)
                (by rw [hva₃_eq, WithTop.coe_le_coe]; omega)
              refine ⟨⟨s₃, by omega, hva₃', hvb₃'⟩, ?_⟩
              have hz3 : ((t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (-a₃ / b₃) := by
                rw [w.v_div_coe (by rwa [w.v_neg]) hvb₃', WithTop.coe_le_coe]; omega
              have hz12 : ((t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (-a₁ / b₁ + -a₂ / b₂) := by
                have : -a₁ / b₁ + -a₂ / b₂ =
                    (-(a₁ - a₂) * b₂ - a₂ * (b₁ + b₂)) / (b₁ * b₂) := by
                  field_simp [hb₁0, hb₂0]; ring
                rw [this]
                have hden : w.v (b₁ * b₂) = ((-6 * t₁ : ℤ) : WithTop ℤ) := by
                  rw [w.v_mul, hb₁, hb₂, ← WithTop.coe_add]; congr 1; omega
                have hnum : ((-5 * t₁ + 1 : ℤ) : WithTop ℤ) ≤
                    w.v (-(a₁ - a₂) * b₂ - a₂ * (b₁ + b₂)) := by
                  refine le_trans (le_min ?_ ?_) (w.v_sub _ _)
                  · rw [w.v_mul, w.v_neg, ← hda_v, hb₂, ← WithTop.coe_add,
                      WithTop.coe_le_coe]; omega
                  · rw [w.v_mul, ha₂]
                    calc ((-5 * t₁ + 1 : ℤ) : WithTop ℤ)
                        = ((-2 * t₁ : ℤ) : WithTop ℤ) + (-3 * t₁ + 1 : ℤ) := by
                          rw [← WithTop.coe_add]; congr 1; omega
                      _ ≤ _ := add_le_add le_rfl hsum_b
                exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge hnum hden)
              exact le_trans (le_min hz3 hz12) (w.v_sub _ _)
            · -- Non-cancellation case: v(b₁ + b₂) = -3*t₁, so v(m) ≥ da - t₁ ≥ t₁ ≥ 1!!
              have hvb_sum : w.v (b₁ + b₂) = (-3 * t₁ : ℤ) := by
                have hge : ((-3 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (b₁ + b₂) :=
                  le_trans (by rw [hb₁, hb₂]; simp) (w.v_add _ _)
                have hne_top : w.v (b₁ + b₂) ≠ ⊤ := fun ht => hsum_b (by simp [ht])
                obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
                rw [← hk] at hge hsum_b ⊢
                rw [WithTop.coe_le_coe] at hge
                have : ¬ -3 * t₁ + 1 ≤ k := fun h => hsum_b (WithTop.coe_le_coe.mpr h)
                congr 1; omega
              have hsq : a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 = (a₁ - a₂) ^ 2 := by
                calc a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 = (a₁ - a₂) ^ 2 + 3 * a₁ * a₂ := by ring
                  _ = (a₁ - a₂) ^ 2 := by simp [three_eq_zero]
              have hbs0 : b₁ + b₂ ≠ 0 := fun h => by
                rw [h, w.v_zero] at hvb_sum
                exact absurd hvb_sum WithTop.top_ne_coe
              have hm_alt : m =
                  ((a₁ - a₂) ^ 2 - (lam + 1) * (a₁ + a₂) + lam) / (b₁ + b₂) := by
                simp only [m]; rw [div_eq_div_iff hda hbs0, ← hsq]
                linear_combination hb_diff_mul
              have hrest : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (-(lam + 1) * (a₁ + a₂) + lam) := by
                refine le_trans (le_min ?_ (le_trans (WithTop.coe_le_coe.mpr (by omega)) hlam))
                  (w.v_add _ _)
                rw [w.v_mul, w.v_neg]
                calc ((-2 * t₁ : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + (-2 * t₁ : ℤ) := by
                      rw [← WithTop.coe_add, zero_add]
                  _ ≤ _ := add_le_add hl1 (le_trans (by rw [ha₁, ha₂]; simp) (w.v_add _ _))
              by_cases hda_eq : da = -2 * t₁
              · -- Generic equal-level case: da = -2*t₁, compute leading terms via z_k = -a_k / b_k
                have ha₁0 : a₁ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at ha₁
                  exact absurd ha₁ WithTop.top_ne_coe
                have ha₂0 : a₂ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at ha₂
                  exact absurd ha₂ WithTop.top_ne_coe
                set z₁ := -a₁ / b₁
                set z₂ := -a₂ / b₂
                set w₁ := -1 / b₁
                set w₂ := -1 / b₂
                have hvz₁ : w.v z₁ = (t₁ : ℤ) := by
                  have := w.v_div_coe (x := -a₁) (by rwa [w.v_neg]) hb₁; convert this using 2; omega
                have hvz₂ : w.v z₂ = (t₁ : ℤ) := by
                  have := w.v_div_coe (x := -a₂) (by rwa [w.v_neg]) hb₂; convert this using 2; omega
                have hz₁0 : z₁ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at hvz₁
                  exact absurd hvz₁ WithTop.top_ne_coe
                have hz₂0 : z₂ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at hvz₂
                  exact absurd hvz₂ WithTop.top_ne_coe
                have hvw₁ : w.v w₁ = ((3 * t₁ : ℤ) : WithTop ℤ) := by
                  have := w.v_div_coe (x := (-1 : F)) (by rw [w.v_neg, w.v_one]) hb₁
                  convert this using 2; omega
                have hvw₂ : w.v w₂ = ((3 * t₁ : ℤ) : WithTop ℤ) := by
                  have := w.v_div_coe (x := (-1 : F)) (by rw [w.v_neg, w.v_one]) hb₂
                  convert this using 2; omega
                have hw_approx : ∀ {a b z u : F}, b ≠ 0 →
                    z = -a / b → u = -1 / b →
                    w.v z = ((t₁ : ℤ) : WithTop ℤ) → w.v u = ((3 * t₁ : ℤ) : WithTop ℤ) →
                    b ^ 2 = a * (a - 1) * (a - lam) →
                    ((5 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (u - z ^ 3) ∧
                      (0 : WithTop ℤ) ≤ w.v (a - (z ^ 2)⁻¹) ∧
                      ((-t₁ : ℤ) : WithTop ℤ) ≤ w.v (b - -(z ^ 3)⁻¹) := by
                  intro a b z u hb0 hz hu hvz hvu hea
                  have hz0 : z ≠ 0 := fun h => by
                    rw [h, w.v_zero] at hvz
                    exact absurd hvz WithTop.top_ne_coe
                  have hu0 : u ≠ 0 := fun h => by
                    rw [h, w.v_zero] at hvu
                    exact absurd hvu WithTop.top_ne_coe
                  have hrel : u - z ^ 3 = -(lam + 1) * z ^ 2 * u + lam * z * u ^ 2 := by
                    rw [hz, hu]; field_simp [hb0]; rw [hea]; ring
                  have h5 : ((5 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (u - z ^ 3) := by
                    rw [hrel]
                    have p1 : ((5 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (-(lam + 1) * z ^ 2 * u) := by
                      rw [w.v_mul, w.v_mul, w.v_neg, w.v_pow_coe hvz 2, hvu]
                      calc ((5 * t₁ : ℤ) : WithTop ℤ)
                          = ((0 : ℤ) : WithTop ℤ) + ((2 : ℕ) * t₁ : ℤ) + (3 * t₁ : ℤ) := by
                            rw [← WithTop.coe_add, ← WithTop.coe_add]; congr 1; push_cast; omega
                        _ ≤ _ := add_le_add (add_le_add hl1 le_rfl) le_rfl
                    have p2 : ((5 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (lam * z * u ^ 2) := by
                      rw [w.v_mul, w.v_mul, hvz, w.v_pow_coe hvu 2]
                      calc ((5 * t₁ : ℤ) : WithTop ℤ)
                          ≤ ((0 : ℤ) : WithTop ℤ) + ((t₁ : ℤ) : WithTop ℤ) +
                              ((2 : ℕ) * (3 * t₁) : ℤ) := by
                            rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
                            push_cast; omega
                        _ ≤ _ := add_le_add (add_le_add hlam le_rfl) le_rfl
                    exact le_trans (le_min p1 p2) (w.v_add _ _)
                  refine ⟨h5, ?_, ?_⟩
                  · have hid : a - (z ^ 2)⁻¹ = -(u - z ^ 3) / (z ^ 2 * u) := by
                      have ha_eq : a = z / u := by rw [hz, hu]; field_simp [hb0]
                      rw [ha_eq]; field_simp [hz0, hu0]; ring
                    have hden : w.v (z ^ 2 * u) = ((5 * t₁ : ℤ) : WithTop ℤ) := by
                      rw [w.v_mul, w.v_pow_coe hvz 2, hvu, ← WithTop.coe_add]
                      congr 1; push_cast; omega
                    rw [hid]
                    have h5n : ((5 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (-(u - z ^ 3)) := by
                      rwa [w.v_neg]
                    exact le_trans (WithTop.coe_le_coe.mpr (by omega))
                      (w.v_div_ge h5n hden)
                  · have hid : b - -(z ^ 3)⁻¹ = (u - z ^ 3) / (z ^ 3 * u) := by
                      have hb_eq : b = -1 / u := by rw [hu]; field_simp [hb0]
                      rw [hb_eq]; field_simp [hz0, hu0]; ring
                    have hden : w.v (z ^ 3 * u) = ((6 * t₁ : ℤ) : WithTop ℤ) := by
                      rw [w.v_mul, w.v_pow_coe hvz 3, hvu, ← WithTop.coe_add]
                      congr 1; push_cast; omega
                    rw [hid]
                    exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge h5 hden)
                obtain ⟨hw₁5, hε₁, hδ₁⟩ := hw_approx hb₁0 rfl rfl hvz₁ hvw₁ hea₁
                obtain ⟨hw₂5, hε₂, hδ₂⟩ := hw_approx hb₂0 rfl rfl hvz₂ hvw₂ hea₂
                have hvz_sum : w.v (z₁ + z₂) = (t₁ : ℤ) := by
                  have hws : w.v (w₁ + w₂) = ((3 * t₁ : ℤ) : WithTop ℤ) := by
                    have : w₁ + w₂ = -(b₁ + b₂) / (b₁ * b₂) := by
                      simp only [w₁, w₂]; field_simp [hb₁0, hb₂0]; ring
                    have hden : w.v (b₁ * b₂) = ((-6 * t₁ : ℤ) : WithTop ℤ) := by
                      rw [w.v_mul, hb₁, hb₂, ← WithTop.coe_add]; congr 1; omega
                    rw [this, w.v_div_coe (by rwa [w.v_neg]) hden]; congr 1; omega
                  have hz3 : w.v ((z₁ + z₂) ^ 3) = ((3 * t₁ : ℤ) : WithTop ℤ) := by
                    have hid : (z₁ + z₂) ^ 3 = (w₁ + w₂) - ((w₁ - z₁ ^ 3) + (w₂ - z₂ ^ 3)) := by
                      rw [add_cube_char3]; ring
                    rw [hid, w.v_sub_eq_left]
                    · exact hws
                    · rw [hws]
                      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega))
                        (le_trans (le_min hw₁5 hw₂5) (w.v_add _ _))
                  have hzs0 : z₁ + z₂ ≠ 0 := fun h => by
                    rw [h, zero_pow (by omega), w.v_zero] at hz3
                    exact absurd hz3 WithTop.top_ne_coe
                  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hzs0)
                  rw [w.v_pow_coe hk.symm 3] at hz3
                  have : (3 : ℕ) * k = 3 * t₁ := WithTop.coe_inj.mp hz3
                  rw [← hk]; congr 1; push_cast at this; omega
                have hzs0 : z₁ + z₂ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at hvz_sum
                  exact absurd hvz_sum WithTop.top_ne_coe
                have hvz_inv2 : ∀ {z : F}, w.v z = ((t₁ : ℤ) : WithTop ℤ) →
                    w.v ((z ^ 2)⁻¹) = ((-2 * t₁ : ℤ) : WithTop ℤ) := fun {z} hvz => by
                  rw [← one_div]
                  have := w.v_div_coe w.v_one (w.v_pow_coe hvz 2)
                  convert this using 2; push_cast; omega
                have hvz_inv3 : ∀ {z : F}, w.v z = ((t₁ : ℤ) : WithTop ℤ) →
                    w.v ((z ^ 3)⁻¹) = ((-3 * t₁ : ℤ) : WithTop ℤ) := fun {z} hvz => by
                  rw [← one_div]
                  have := w.v_div_coe w.v_one (w.v_pow_coe hvz 3)
                  convert this using 2; push_cast; omega
                set N₀ : F := ((z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹) ^ 2
                set D₀ : F := -((z₁ ^ 3)⁻¹ + (z₂ ^ 3)⁻¹)
                have hvD₀ : w.v D₀ = ((-3 * t₁ : ℤ) : WithTop ℤ) := by
                  have hid : D₀ = (b₁ + b₂) - ((b₁ - -(z₁ ^ 3)⁻¹) + (b₂ - -(z₂ ^ 3)⁻¹)) := by
                    simp only [D₀]; ring
                  rw [hid, w.v_sub_eq_left]
                  · exact hvb_sum
                  · rw [hvb_sum]
                    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega))
                      (le_trans (le_min hδ₁ hδ₂) (w.v_add _ _))
                have hD₀0 : D₀ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at hvD₀
                  exact absurd hvD₀ WithTop.top_ne_coe
                set m₀ : F := N₀ / D₀
                have hv_da0 : w.v ((z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹) = ((-2 * t₁ : ℤ) : WithTop ℤ) := by
                  have hid : (z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹ =
                      (a₁ - a₂) - ((a₁ - (z₁ ^ 2)⁻¹) - (a₂ - (z₂ ^ 2)⁻¹)) := by ring
                  have hda' : w.v (a₁ - a₂) = ((-2 * t₁ : ℤ) : WithTop ℤ) := by
                    rw [← hda_v, hda_eq]
                  rw [hid, w.v_sub_eq_left]
                  · exact hda'
                  · rw [hda']
                    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega))
                      (le_trans (le_min hε₁ hε₂) (w.v_sub _ _))
                have hvN₀ : w.v N₀ = ((-4 * t₁ : ℤ) : WithTop ℤ) := by
                  have := w.v_pow_coe hv_da0 2; convert this using 2; push_cast; omega
                have hvm₀ : w.v m₀ = ((-t₁ : ℤ) : WithTop ℤ) := by
                  have := w.v_div_coe hvN₀ hvD₀; convert this using 2; omega
                have hvm_diff : (t₁ : WithTop ℤ) ≤ w.v (m - m₀) := by
                  set ΔN : F := ((a₁ - a₂) ^ 2 - (lam + 1) * (a₁ + a₂) + lam) - N₀
                  set ΔD : F := (b₁ + b₂) - D₀
                  have hvΔN : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v ΔN := by
                    have h1' : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v ((a₁ - a₂) ^ 2 - N₀) := by
                      have : (a₁ - a₂) ^ 2 - N₀ =
                          ((a₁ - (z₁ ^ 2)⁻¹) - (a₂ - (z₂ ^ 2)⁻¹)) *
                            ((a₁ - a₂) + ((z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹)) := by
                        simp only [N₀]; ring
                      rw [this, w.v_mul]
                      have q1 : (0 : WithTop ℤ) ≤ w.v ((a₁ - (z₁ ^ 2)⁻¹) - (a₂ - (z₂ ^ 2)⁻¹)) :=
                        le_trans (le_min hε₁ hε₂) (w.v_sub _ _)
                      have q2 : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤
                          w.v ((a₁ - a₂) + ((z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹)) :=
                        le_trans (by rw [← hda_v, hda_eq, hv_da0]; simp) (w.v_add _ _)
                      calc ((-2 * t₁ : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + (-2 * t₁ : ℤ) := by
                            rw [← WithTop.coe_add, zero_add]
                        _ ≤ _ := add_le_add q1 q2
                    rw [show ΔN = ((a₁ - a₂) ^ 2 - N₀) + (-(lam + 1) * (a₁ + a₂) + lam) by
                      simp only [ΔN]; ring]
                    exact le_trans (le_min h1' hrest) (w.v_add _ _)
                  have hvΔD : ((-t₁ : ℤ) : WithTop ℤ) ≤ w.v ΔD := by
                    rw [show ΔD = (b₁ - -(z₁ ^ 3)⁻¹) + (b₂ - -(z₂ ^ 3)⁻¹) by
                      simp only [ΔD, D₀]; ring]
                    exact le_trans (le_min hδ₁ hδ₂) (w.v_add _ _)
                  have hid : m - m₀ = (ΔN * D₀ - N₀ * ΔD) / ((b₁ + b₂) * D₀) := by
                    rw [hm_alt]; simp only [m₀, ΔN, ΔD]; field_simp [hbs0, hD₀0]; ring
                  have hden : w.v ((b₁ + b₂) * D₀) = ((-6 * t₁ : ℤ) : WithTop ℤ) := by
                    rw [w.v_mul, hvb_sum, hvD₀, ← WithTop.coe_add]; congr 1; omega
                  have hnum : ((-5 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (ΔN * D₀ - N₀ * ΔD) := by
                    refine le_trans (le_min ?_ ?_) (w.v_sub _ _)
                    · rw [w.v_mul, hvD₀]
                      calc ((-5 * t₁ : ℤ) : WithTop ℤ)
                          = ((-2 * t₁ : ℤ) : WithTop ℤ) + (-3 * t₁ : ℤ) := by
                            rw [← WithTop.coe_add]; congr 1; omega
                        _ ≤ _ := add_le_add hvΔN le_rfl
                    · rw [w.v_mul, hvN₀]
                      calc ((-5 * t₁ : ℤ) : WithTop ℤ)
                          = ((-4 * t₁ : ℤ) : WithTop ℤ) + (-t₁ : ℤ) := by
                            rw [← WithTop.coe_add]; congr 1; omega
                        _ ≤ _ := add_le_add le_rfl hvΔD
                  rw [hid]
                  exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge hnum hden)
                have hm₀_val : m₀ = -(z₁ - z₂) ^ 2 / (z₁ * z₂ * (z₁ + z₂)) := by
                  have hD₀_eq : D₀ = -(z₁ + z₂) ^ 3 / (z₁ ^ 3 * z₂ ^ 3) := by
                    simp only [D₀]; field_simp [hz₁0, hz₂0]; rw [add_cube_char3]; ring
                  have hN₀_eq : N₀ = (z₁ - z₂) ^ 2 * (z₁ + z₂) ^ 2 / (z₁ ^ 4 * z₂ ^ 4) := by
                    simp only [N₀]; field_simp [hz₁0, hz₂0]; ring
                  simp only [m₀, hN₀_eq, hD₀_eq]; field_simp [hz₁0, hz₂0, hzs0]
                have ha₀_id : m₀ ^ 2 - (z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹ = ((z₁ + z₂) ^ 2)⁻¹ := by
                  rw [hm₀_val, ← sub_eq_zero]
                  have hden0 : z₁ ^ 2 * z₂ ^ 2 * (z₁ + z₂) ^ 2 ≠ 0 :=
                    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz₁0) (pow_ne_zero 2 hz₂0))
                      (pow_ne_zero 2 hzs0)
                  have hmul : ((-(z₁ - z₂) ^ 2 / (z₁ * z₂ * (z₁ + z₂))) ^ 2 -
                        (z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹ - ((z₁ + z₂) ^ 2)⁻¹) *
                      (z₁ ^ 2 * z₂ ^ 2 * (z₁ + z₂) ^ 2) = 0 := by
                    calc ((-(z₁ - z₂) ^ 2 / (z₁ * z₂ * (z₁ + z₂))) ^ 2 -
                            (z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹ - ((z₁ + z₂) ^ 2)⁻¹) *
                          (z₁ ^ 2 * z₂ ^ 2 * (z₁ + z₂) ^ 2)
                        = (z₁ - z₂) ^ 4 - z₂ ^ 2 * (z₁ + z₂) ^ 2 -
                            z₁ ^ 2 * (z₁ + z₂) ^ 2 - z₁ ^ 2 * z₂ ^ 2 := by
                          field_simp [hz₁0, hz₂0, hzs0]
                      _ = 0 := by
                          linear_combination
                            (z₁ * z₂ * (-2 * z₁ ^ 2 + z₁ * z₂ - 2 * z₂ ^ 2)) *
                              (three_eq_zero (F := F))
                  exact (mul_eq_zero.mp hmul).resolve_right hden0
                have hb₀_id : m₀ * ((z₁ ^ 2)⁻¹ - ((z₁ + z₂) ^ 2)⁻¹) - -(z₁ ^ 3)⁻¹ =
                    -((z₁ + z₂) ^ 3)⁻¹ := by
                  rw [hm₀_val, ← sub_eq_zero]
                  have hden0 : z₁ ^ 3 * z₂ * (z₁ + z₂) ^ 3 ≠ 0 :=
                    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hz₁0) hz₂0) (pow_ne_zero 3 hzs0)
                  have hmul : (-(z₁ - z₂) ^ 2 / (z₁ * z₂ * (z₁ + z₂)) *
                        ((z₁ ^ 2)⁻¹ - ((z₁ + z₂) ^ 2)⁻¹) - -(z₁ ^ 3)⁻¹ -
                        -((z₁ + z₂) ^ 3)⁻¹) * (z₁ ^ 3 * z₂ * (z₁ + z₂) ^ 3) = 0 := by
                    calc (-(z₁ - z₂) ^ 2 / (z₁ * z₂ * (z₁ + z₂)) *
                            ((z₁ ^ 2)⁻¹ - ((z₁ + z₂) ^ 2)⁻¹) - -(z₁ ^ 3)⁻¹ -
                            -((z₁ + z₂) ^ 3)⁻¹) * (z₁ ^ 3 * z₂ * (z₁ + z₂) ^ 3)
                        = -(z₁ - z₂) ^ 2 * ((z₁ + z₂) ^ 2 - z₁ ^ 2) +
                            z₂ * (z₁ + z₂) ^ 3 + z₁ ^ 3 * z₂ := by
                          field_simp [hz₁0, hz₂0, hzs0]; ring
                      _ = 0 := by
                          linear_combination
                            (z₁ * z₂ ^ 2 * (2 * z₁ + z₂)) * (three_eq_zero (F := F))
                  exact (mul_eq_zero.mp hmul).resolve_right hden0
                have hε₃ : (0 : WithTop ℤ) ≤ w.v (a₃ - ((z₁ + z₂) ^ 2)⁻¹) := by
                  have hid : a₃ - ((z₁ + z₂) ^ 2)⁻¹ =
                      ((m - m₀) * ((m - m₀) - m₀) + (lam + 1)) -
                        ((a₁ - (z₁ ^ 2)⁻¹) + (a₂ - (z₂ ^ 2)⁻¹)) := by
                    rw [← ha₀_id, show a₃ = m ^ 2 + (lam + 1) - a₁ - a₂ from rfl]
                    calc m ^ 2 + (lam + 1) - a₁ - a₂ - (m₀ ^ 2 - (z₁ ^ 2)⁻¹ - (z₂ ^ 2)⁻¹)
                        = ((m - m₀) * ((m - m₀) - m₀) + (lam + 1)) -
                            ((a₁ - (z₁ ^ 2)⁻¹) + (a₂ - (z₂ ^ 2)⁻¹)) +
                            3 * (m₀ * (m - m₀)) := by ring
                      _ = _ := by simp [three_eq_zero]
                  rw [hid]
                  have hm2 : (0 : WithTop ℤ) ≤ w.v ((m - m₀) * ((m - m₀) - m₀)) := by
                    rw [w.v_mul]
                    have hsub : ((-t₁ : ℤ) : WithTop ℤ) ≤ w.v ((m - m₀) - m₀) :=
                      le_trans (le_min (le_trans (WithTop.coe_le_coe.mpr (by omega)) hvm_diff)
                        (by rw [hvm₀])) (w.v_sub _ _)
                    calc (0 : WithTop ℤ) = ((t₁ : ℤ) : WithTop ℤ) + (-t₁ : ℤ) := by
                          rw [← WithTop.coe_add, add_neg_cancel]; rfl
                      _ ≤ _ := add_le_add hvm_diff hsub
                  exact le_trans (le_min (le_trans (le_min hm2 hl1) (w.v_add _ _))
                    (le_trans (le_min hε₁ hε₂) (w.v_add _ _))) (w.v_sub _ _)
                have hva₃ : w.v a₃ = ((-2 * t₁ : ℤ) : WithTop ℤ) := by
                  rw [show a₃ = ((z₁ + z₂) ^ 2)⁻¹ + (a₃ - ((z₁ + z₂) ^ 2)⁻¹) by ring,
                    w.v_add_eq_left]
                  · exact hvz_inv2 hvz_sum
                  · rw [hvz_inv2 hvz_sum]
                    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hε₃
                have hδ₃ : ((-t₁ : ℤ) : WithTop ℤ) ≤ w.v (b₃ - -((z₁ + z₂) ^ 3)⁻¹) := by
                  have hid : b₃ - -((z₁ + z₂) ^ 3)⁻¹ =
                      ((m - m₀) * (a₁ - a₃) +
                        m₀ * ((a₁ - (z₁ ^ 2)⁻¹) - (a₃ - ((z₁ + z₂) ^ 2)⁻¹))) -
                        (b₁ - -(z₁ ^ 3)⁻¹) := by
                    rw [← hb₀_id]; simp only [b₃]; ring
                  rw [hid]
                  have p1 : ((-t₁ : ℤ) : WithTop ℤ) ≤ w.v ((m - m₀) * (a₁ - a₃)) := by
                    rw [w.v_mul]
                    have hs : ((-2 * t₁ : ℤ) : WithTop ℤ) ≤ w.v (a₁ - a₃) :=
                      le_trans (by rw [ha₁, hva₃]; simp) (w.v_sub _ _)
                    calc ((-t₁ : ℤ) : WithTop ℤ) = ((t₁ : ℤ) : WithTop ℤ) + (-2 * t₁ : ℤ) := by
                          rw [← WithTop.coe_add]; congr 1; omega
                      _ ≤ _ := add_le_add hvm_diff hs
                  have p2 : ((-t₁ : ℤ) : WithTop ℤ) ≤
                      w.v (m₀ * ((a₁ - (z₁ ^ 2)⁻¹) - (a₃ - ((z₁ + z₂) ^ 2)⁻¹))) := by
                    rw [w.v_mul, hvm₀]
                    calc ((-t₁ : ℤ) : WithTop ℤ) = ((-t₁ : ℤ) : WithTop ℤ) + (0 : ℤ) := by
                          rw [← WithTop.coe_add, add_zero]
                      _ ≤ _ := add_le_add le_rfl (le_trans (le_min hε₁ hε₃) (w.v_sub _ _))
                  exact le_trans (le_min (le_trans (le_min p1 p2) (w.v_add _ _)) hδ₁) (w.v_sub _ _)
                have hvb₃ : w.v b₃ = ((-3 * t₁ : ℤ) : WithTop ℤ) := by
                  rw [show b₃ = -((z₁ + z₂) ^ 3)⁻¹ + (b₃ - -((z₁ + z₂) ^ 3)⁻¹) by ring,
                    w.v_add_eq_left]
                  · rw [w.v_neg]; exact hvz_inv3 hvz_sum
                  · rw [w.v_neg, hvz_inv3 hvz_sum]
                    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hδ₃
                have hb₃0 : b₃ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at hvb₃
                  exact absurd hvb₃ WithTop.top_ne_coe
                refine ⟨⟨t₁, le_rfl, hva₃, hvb₃⟩, ?_⟩
                have hz_id : -a₃ / b₃ - (z₁ + z₂) =
                    -((a₃ - ((z₁ + z₂) ^ 2)⁻¹) +
                      (b₃ - -((z₁ + z₂) ^ 3)⁻¹) * (z₁ + z₂)) / b₃ := by
                  field_simp [hb₃0, hzs0]; ring
                rw [hz_id]
                have hnum : (0 : WithTop ℤ) ≤
                    w.v (-((a₃ - ((z₁ + z₂) ^ 2)⁻¹) +
                      (b₃ - -((z₁ + z₂) ^ 3)⁻¹) * (z₁ + z₂))) := by
                  rw [w.v_neg]
                  refine le_trans (le_min hε₃ ?_) (w.v_add _ _)
                  rw [w.v_mul, hvz_sum]
                  calc (0 : WithTop ℤ) = ((-t₁ : ℤ) : WithTop ℤ) + (t₁ : ℤ) := by
                        rw [← WithTop.coe_add, neg_add_cancel]; rfl
                    _ ≤ _ := add_le_add hδ₃ le_rfl
                exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge hnum hvb₃)
              · -- Close equal-level case: da ≥ -2*t₁ + 1, so v(m) ≥ -t₁ + 2 and a₃ ≈ a₁, b₃ ≈ -b₁
                have hda_gt : -2 * t₁ + 1 ≤ da := by omega
                have hvm2 : ((-t₁ + 2 : ℤ) : WithTop ℤ) ≤ w.v m := by
                  rw [hm_alt]
                  have h1' : ((-4 * t₁ + 2 : ℤ) : WithTop ℤ) ≤ w.v ((a₁ - a₂) ^ 2) := by
                    rw [w.v_pow_coe hda_v.symm 2, WithTop.coe_le_coe]; push_cast; omega
                  have h2' : ((-4 * t₁ + 2 : ℤ) : WithTop ℤ) ≤
                      w.v (-(lam + 1) * (a₁ + a₂) + lam) :=
                    le_trans (WithTop.coe_le_coe.mpr (by omega)) hrest
                  have h12' : ((-4 * t₁ + 2 : ℤ) : WithTop ℤ) ≤
                      w.v ((a₁ - a₂) ^ 2 - (lam + 1) * (a₁ + a₂) + lam) := by
                    rw [show (a₁ - a₂) ^ 2 - (lam + 1) * (a₁ + a₂) + lam =
                      (a₁ - a₂) ^ 2 + (-(lam + 1) * (a₁ + a₂) + lam) by ring]
                    exact le_trans (le_min h1' h2') (w.v_add _ _)
                  exact le_trans (WithTop.coe_le_coe.mpr (by omega))
                    (w.v_div_ge (a := -4 * t₁ + 2) (b := -3 * t₁) h12' hvb_sum)
                have hva_diff : ((-2 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (a₃ - a₁) := by
                  have hid : a₃ - a₁ = (m ^ 2 + (lam + 1)) + (a₁ - a₂) := by
                    rw [show a₃ = m ^ 2 + (lam + 1) - a₁ - a₂ from rfl]
                    calc m ^ 2 + (lam + 1) - a₁ - a₂ - a₁
                        = (m ^ 2 + (lam + 1)) + (a₁ - a₂) - 3 * a₁ := by ring
                      _ = (m ^ 2 + (lam + 1)) + (a₁ - a₂) := by simp [three_eq_zero]
                  rw [hid]
                  have hm_sq : ((-2 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (m ^ 2) :=
                    le_trans (WithTop.coe_le_coe.mpr (by push_cast; omega)) (w.v_pow_ge hvm2 2)
                  have hl1' : ((-2 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (lam + 1) :=
                    le_trans (WithTop.coe_le_coe.mpr (by omega)) hl1
                  refine le_trans (le_min (le_trans (le_min hm_sq hl1') (w.v_add _ _)) ?_)
                    (w.v_add _ _)
                  rw [← hda_v, WithTop.coe_le_coe]; omega
                have hva₃ : w.v a₃ = ((-2 * t₁ : ℤ) : WithTop ℤ) := by
                  rw [show a₃ = a₁ + (a₃ - a₁) by ring, w.v_add_eq_left]
                  · exact ha₁
                  · rw [ha₁]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hva_diff
                have hvb_add : ((-3 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (b₃ + b₁) := by
                  rw [show b₃ + b₁ = m * -(a₃ - a₁) by simp only [b₃]; ring, w.v_mul, w.v_neg]
                  calc ((-3 * t₁ + 1 : ℤ) : WithTop ℤ)
                      ≤ ((-t₁ + 2 : ℤ) : WithTop ℤ) + (-2 * t₁ + 1 : ℤ) := by
                        rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
                    _ ≤ _ := add_le_add hvm2 hva_diff
                have hvb₃ : w.v b₃ = ((-3 * t₁ : ℤ) : WithTop ℤ) := by
                  rw [show b₃ = -b₁ + (b₃ + b₁) by ring, w.v_add_eq_left]
                  · rwa [w.v_neg]
                  · rw [w.v_neg, hb₁]
                    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hvb_add
                have hb₃0 : b₃ ≠ 0 := fun h => by
                  rw [h, w.v_zero] at hvb₃
                  exact absurd hvb₃ WithTop.top_ne_coe
                have hvb_sub : ((-3 * t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (b₁ - b₂) := by
                  have : b₁ - b₂ = m * (a₁ - a₂) := by simp only [m]; field_simp [hda]
                  rw [this, w.v_mul, ← hda_v]
                  calc ((-3 * t₁ + 1 : ℤ) : WithTop ℤ)
                      ≤ ((-t₁ + 2 : ℤ) : WithTop ℤ) + (da : ℤ) := by
                        rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
                    _ ≤ _ := add_le_add hvm2 le_rfl
                refine ⟨⟨t₁, le_rfl, hva₃, hvb₃⟩, ?_⟩
                have hsplit : -a₃ / b₃ - (-a₁ / b₁ + -a₂ / b₂) =
                    (-a₃ / b₃ - a₁ / b₁) + (a₂ / b₂ - a₁ / b₁) := by
                  calc -a₃ / b₃ - (-a₁ / b₁ + -a₂ / b₂)
                      = (-a₃ / b₃ - a₁ / b₁) + (a₂ / b₂ - a₁ / b₁) + 3 * (a₁ / b₁) := by ring
                    _ = (-a₃ / b₃ - a₁ / b₁) + (a₂ / b₂ - a₁ / b₁) := by simp [three_eq_zero]
                rw [hsplit]
                have hzA : ((t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (-a₃ / b₃ - a₁ / b₁) := by
                  rw [show -a₃ / b₃ - a₁ / b₁ =
                    -((a₃ - a₁) * b₁ + a₁ * (b₃ + b₁)) / (b₁ * b₃) by
                    field_simp [hb₁0, hb₃0]; ring]
                  have hden : w.v (b₁ * b₃) = ((-6 * t₁ : ℤ) : WithTop ℤ) := by
                    rw [w.v_mul, hb₁, hvb₃, ← WithTop.coe_add]; congr 1; omega
                  have hnum : ((-5 * t₁ + 1 : ℤ) : WithTop ℤ) ≤
                      w.v (-((a₃ - a₁) * b₁ + a₁ * (b₃ + b₁))) := by
                    rw [w.v_neg]; refine le_trans (le_min ?_ ?_) (w.v_add _ _)
                    · rw [w.v_mul, hb₁]
                      calc ((-5 * t₁ + 1 : ℤ) : WithTop ℤ)
                          = ((-2 * t₁ + 1 : ℤ) : WithTop ℤ) + (-3 * t₁ : ℤ) := by
                            rw [← WithTop.coe_add]; congr 1; omega
                        _ ≤ _ := add_le_add hva_diff le_rfl
                    · rw [w.v_mul, ha₁]
                      calc ((-5 * t₁ + 1 : ℤ) : WithTop ℤ)
                          = ((-2 * t₁ : ℤ) : WithTop ℤ) + (-3 * t₁ + 1 : ℤ) := by
                            rw [← WithTop.coe_add]; congr 1; omega
                        _ ≤ _ := add_le_add le_rfl hvb_add
                  exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge hnum hden)
                have hzB : ((t₁ + 1 : ℤ) : WithTop ℤ) ≤ w.v (a₂ / b₂ - a₁ / b₁) := by
                  rw [show a₂ / b₂ - a₁ / b₁ =
                    (-(a₁ - a₂) * b₁ + a₁ * (b₁ - b₂)) / (b₁ * b₂) by
                    field_simp [hb₁0, hb₂0]; ring]
                  have hden : w.v (b₁ * b₂) = ((-6 * t₁ : ℤ) : WithTop ℤ) := by
                    rw [w.v_mul, hb₁, hb₂, ← WithTop.coe_add]; congr 1; omega
                  have hnum : ((-5 * t₁ + 1 : ℤ) : WithTop ℤ) ≤
                      w.v (-(a₁ - a₂) * b₁ + a₁ * (b₁ - b₂)) := by
                    refine le_trans (le_min ?_ ?_) (w.v_add _ _)
                    · rw [w.v_mul, w.v_neg, ← hda_v, hb₁, ← WithTop.coe_add, WithTop.coe_le_coe]
                      omega
                    · rw [w.v_mul, ha₁]
                      calc ((-5 * t₁ + 1 : ℤ) : WithTop ℤ)
                          = ((-2 * t₁ : ℤ) : WithTop ℤ) + (-3 * t₁ + 1 : ℤ) := by
                            rw [← WithTop.coe_add]; congr 1; omega
                        _ ≤ _ := add_le_add le_rfl hvb_sub
                  exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (w.v_div_ge hnum hden)
                exact le_trans (le_min hzA hzB) (w.v_add _ _)
        rcases le_total s₁ s₂ with hle | hle
        · obtain ⟨⟨s₃, hs₃, hxa, hya⟩, hz⟩ :=
            hv_sl_and_step (le_trans hr hs₁) hle hx hx₁ hy₁ hx₂ hy₂ he₁ he₂
          refine ⟨⟨s₃, le_trans hs₁ hs₃, hxa, hya⟩, ?_⟩
          simp only [zParam, mkPt]
          exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hz
        · obtain ⟨⟨s₃, hs₃, hxa, hya⟩, hz⟩ :=
            hv_sl_and_step (le_trans hr hs₂) hle (Ne.symm hx) hx₂ hy₂ hx₁ hy₁ he₂ he₁
          have hmeq : (y₂ - y₁) / (x₂ - x₁) = sl := by
            simp only [sl]; rw [← neg_sub y₁ y₂, ← neg_sub x₁ x₂, neg_div_neg_eq]
          have hxeq : ((y₂ - y₁) / (x₂ - x₁)) ^ 2 + (lam + 1) - x₂ - x₁ = x₃ := by
            rw [hmeq]; simp only [x₃]; ring
          have hyeq : (y₂ - y₁) / (x₂ - x₁) * (x₂ - x₃) - y₂ = y₃ := by
            rw [hmeq]; simp only [y₃, sl]; field_simp [sub_ne_zero.mpr hx]; ring
          have hxa' : w.v x₃ = ((-2 * s₃ : ℤ) : WithTop ℤ) := by rwa [hxeq] at hxa
          have hya' : w.v y₃ = ((-3 * s₃ : ℤ) : WithTop ℤ) := by
            change w.v ((y₂ - y₁) / (x₂ - x₁) *
              (x₂ - (((y₂ - y₁) / (x₂ - x₁)) ^ 2 + (lam + 1) - x₂ - x₁)) - y₂) = _ at hya
            rwa [hxeq, hyeq] at hya
          have hz' : ((s₂ + 1 : ℤ) : WithTop ℤ) ≤ w.v (-x₃ / y₃ - (-x₂ / y₂ + -x₁ / y₁)) := by
            change _ ≤ w.v (-(((y₂ - y₁) / (x₂ - x₁)) ^ 2 + (lam + 1) - x₂ - x₁) /
              ((y₂ - y₁) / (x₂ - x₁) *
                (x₂ - (((y₂ - y₁) / (x₂ - x₁)) ^ 2 + (lam + 1) - x₂ - x₁)) - y₂) -
              (-x₂ / y₂ + -x₁ / y₁)) at hz
            rwa [hxeq, hyeq] at hz
          refine ⟨⟨s₃, le_trans hs₂ hs₃, hxa', hya'⟩, ?_⟩
          simp only [zParam, mkPt]; rw [add_comm (-x₁ / y₁)]
          exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hz'

private lemma inFil_nsmul (w : DVal F) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hlam : (0 : WithTop ℤ) ≤ w.v lam) {r : ℤ} (hr : 1 ≤ r)
    {P : (leg lam).toAffine.Point} (hP : inFil (lam := lam) w r P) (m : ℕ) :
    inFil (lam := lam) w r (m • P) ∧
      ((r + 1 : ℤ) : WithTop ℤ) ≤ w.v (zParam (m • P) - (m : F) * zParam P) := by
  induction m with
  | zero => simp [inFil, zParam, w.v_zero]
  | succ m ih =>
    rw [succ_nsmul]
    obtain ⟨hfil, hstep⟩ := inFil_add w h0 h1 hlam hr ih.1 hP
    refine ⟨hfil, ?_⟩
    have hid : zParam (m • P + P) - ((m + 1 : ℕ) : F) * zParam P =
        (zParam (m • P + P) - (zParam (m • P) + zParam P)) +
          (zParam (m • P) - (m : F) * zParam P) := by
      push_cast; ring
    rw [hid]
    exact le_trans (le_min hstep ih.2) (w.v_add _ _)

private lemma inFil_nsmul_ne_zero (w : DVal F) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hlam : (0 : WithTop ℤ) ≤ w.v lam) {r : ℤ} (hr : 1 ≤ r)
    {x y : F} {hns : (leg lam).toAffine.Nonsingular x y}
    (hx : w.v x = ((-2 * r : ℤ) : WithTop ℤ)) (hy : w.v y = ((-3 * r : ℤ) : WithTop ℤ))
    {m : ℕ} (hm : ¬ 3 ∣ m) :
    m • (Point.some _ _ hns : (leg lam).toAffine.Point) ≠ 0 := by
  have hP : inFil (lam := lam) w r (Point.some _ _ hns) := ⟨r, le_rfl, hx, hy⟩
  have hdiff := (inFil_nsmul w h0 h1 hlam hr hP m).2
  have hvz : w.v (zParam (Point.some _ _ hns)) = (r : ℤ) := by
    simp only [zParam]
    have := w.v_div_coe (x := -x) (by rwa [w.v_neg]) hy
    convert this using 2; omega
  have hvmz : w.v ((m : F) * zParam (Point.some _ _ hns)) = (r : ℤ) := by
    rw [w.v_mul, w.v_natCast_char3 hm, hvz, ← WithTop.coe_zero, ← WithTop.coe_add, zero_add]
  intro hzero
  rw [hzero] at hdiff
  have hz0 : zParam (0 : (leg lam).toAffine.Point) = 0 := rfl
  rw [hz0, zero_sub, w.v_neg, hvmz, WithTop.coe_le_coe] at hdiff
  omega

private lemma inFil_three_nsmul (w : DVal F) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hlam1 : (1 : WithTop ℤ) ≤ w.v lam) {r : ℤ} (hr : 1 ≤ r)
    {x y : F} {hns : (leg lam).toAffine.Nonsingular x y}
    (hx : w.v x = ((-2 * r : ℤ) : WithTop ℤ)) (hy : w.v y = ((-3 * r : ℤ) : WithTop ℤ)) :
    ∃ (x₃ y₃ : F) (hns₃ : (leg lam).toAffine.Nonsingular x₃ y₃),
      (3 : ℕ) • (Point.some _ _ hns : (leg lam).toAffine.Point) = Point.some _ _ hns₃ ∧
        w.v x₃ = ((-2 * (3 * r) : ℤ) : WithTop ℤ) ∧ w.v y₃ = (-3 * (3 * r) : ℤ) := by
  have hlam : (0 : WithTop ℤ) ≤ w.v lam := le_trans (WithTop.coe_le_coe.mpr (by omega)) hlam1
  have hvl1 : w.v (lam + 1) = (0 : ℤ) := by
    rw [w.v_add_eq_right]
    · exact w.v_one
    · rw [w.v_one]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hlam1
  have he := (leg_equation lam x y).mp hns.1
  have hy0 : y ≠ 0 := fun h => by rw [h, w.v_zero] at hy; exact absurd hy WithTop.top_ne_coe
  have hP : Point.some _ _ hns = mkPt h0 h1 x y he := rfl
  obtain ⟨he₂, hd⟩ := mkPt_double h0 h1 he hy0
  set sl := ((lam + 1) * x + lam) / (-y)
  set x₂ := sl ^ 2 + (lam + 1) + x
  set y₂ := sl * (x - x₂) - y
  have hvsl : (r : WithTop ℤ) ≤ w.v sl := by
    have hnum : w.v ((lam + 1) * x + lam) = (-2 * r : ℤ) := by
      have ht : w.v ((lam + 1) * x) = (-2 * r : ℤ) := by
        rw [w.v_mul, hvl1, hx, ← WithTop.coe_add, zero_add]
      rw [w.v_add_eq_left]
      · exact ht
      · rw [ht]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hlam1
    have := w.v_div_coe hnum (by rwa [w.v_neg] : w.v (-y) = ((-3 * r : ℤ) : WithTop ℤ))
    rw [this, WithTop.coe_le_coe]; omega
  have hvdx : w.v (x₂ - x) = (0 : ℤ) := by
    rw [show x₂ - x = sl ^ 2 + (lam + 1) by simp only [x₂]; ring, w.v_add_eq_right]
    · exact hvl1
    · rw [hvl1]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by push_cast; omega)) (w.v_pow_ge hvsl 2)
  have hxne : x ≠ x₂ := fun h => by
    have : x₂ - x = 0 := sub_eq_zero.mpr h.symm
    simp [this, w.v_zero] at hvdx
  have hvx₂ : w.v x₂ = (-2 * r : ℤ) := by
    rw [show x₂ = x + (x₂ - x) by ring, w.v_add_eq_left]
    · exact hx
    · rw [hx, hvdx]; exact WithTop.coe_lt_coe.mpr (by omega)
  have hvys : (r : WithTop ℤ) ≤ w.v (y₂ + y) := by
    rw [show y₂ + y = sl * -(x₂ - x) by simp only [y₂]; ring, w.v_mul, w.v_neg, hvdx]
    calc (r : WithTop ℤ) = ((r : ℤ) : WithTop ℤ) + (0 : ℤ) := by rw [← WithTop.coe_add, add_zero]
      _ ≤ _ := add_le_add hvsl le_rfl
  have hvdy : w.v (y - y₂) = (-3 * r : ℤ) := by
    have hid : y - y₂ = -y - (y₂ + y) := by
      calc y - y₂ = 3 * y - y - (y₂ + y) := by ring
        _ = -y - (y₂ + y) := by simp [three_eq_zero]
    rw [hid, w.v_sub_eq_left]
    · rwa [w.v_neg]
    · rw [w.v_neg, hy]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hvys
  obtain ⟨he₃, hadd⟩ := mkPt_add_ne h0 h1 he he₂ hxne
  set sl₃ := (y - y₂) / (x - x₂)
  set x₃ := sl₃ ^ 2 + (lam + 1) - x - x₂
  set y₃ := sl₃ * (x - x₃) - y
  have hvsl₃ : w.v sl₃ = (-3 * r : ℤ) := by
    have hvdx' : w.v (x - x₂) = (0 : ℤ) := by rw [← neg_sub x₂ x, w.v_neg, hvdx]
    have := w.v_div_coe hvdy hvdx'; convert this using 2; omega
  have hvx₃ : w.v x₃ = ((-2 * (3 * r) : ℤ) : WithTop ℤ) := by
    have hmsq : w.v (sl₃ ^ 2) = ((-6 * r : ℤ) : WithTop ℤ) := by
      rw [w.v_pow_coe hvsl₃ 2]; congr 1; push_cast; omega
    have hrest : ((-2 * r : ℤ) : WithTop ℤ) ≤ w.v ((lam + 1) - x - x₂) := by
      have p1 : ((-2 * r : ℤ) : WithTop ℤ) ≤ w.v (lam + 1) := by
        rw [hvl1, WithTop.coe_le_coe]; omega
      exact le_trans (le_min (le_trans (le_min p1 (by rw [hx])) (w.v_sub _ _))
        (by rw [hvx₂])) (w.v_sub _ _)
    rw [show x₃ = sl₃ ^ 2 + ((lam + 1) - x - x₂) by simp only [x₃]; ring, w.v_add_eq_left]
    · convert hmsq using 2; omega
    · rw [hmsq]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hrest
  have hvy₃ : w.v y₃ = ((-3 * (3 * r) : ℤ) : WithTop ℤ) := by
    have hv1 : w.v (x₃ - 1) = ((-6 * r : ℤ) : WithTop ℤ) := by
      rw [w.v_sub_eq_left]
      · convert hvx₃ using 2; omega
      · rw [hvx₃, w.v_one]; exact WithTop.coe_lt_coe.mpr (by omega)
    have hv2 : w.v (x₃ - lam) = ((-6 * r : ℤ) : WithTop ℤ) := by
      rw [w.v_sub_eq_left]
      · convert hvx₃ using 2; omega
      · rw [hvx₃]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hlam
    have hvy2 : w.v (y₃ ^ 2) = ((-18 * r : ℤ) : WithTop ℤ) := by
      rw [he₃, w.v_mul, w.v_mul, hvx₃, hv1, hv2, ← WithTop.coe_add, ← WithTop.coe_add]
      congr 1; omega
    have hy₃0 : y₃ ≠ 0 := fun h => by
      rw [h, zero_pow (by omega), w.v_zero] at hvy2
      exact absurd hvy2 WithTop.top_ne_coe
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hy₃0)
    rw [w.v_pow_coe hk.symm 2] at hvy2
    have : (2 : ℕ) * k = -18 * r := WithTop.coe_inj.mp hvy2
    rw [← hk]; congr 1; push_cast at this; omega
  refine ⟨x₃, y₃, leg_nonsingular lam h0 h1 he₃, ?_, hvx₃, hvy₃⟩
  calc (3 : ℕ) • Point.some _ _ hns
      = mkPt h0 h1 x y he + (mkPt h0 h1 x y he + mkPt h0 h1 x y he) := by
        rw [hP, show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul, two_nsmul]
    _ = mkPt h0 h1 x₃ y₃ he₃ := by rw [hd, hadd]

private lemma inFil_not_torsion (w : DVal F) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hlam1 : (1 : WithTop ℤ) ≤ w.v lam)
    (n : ℕ) (hn : 0 < n) {r : ℤ} (hr : 1 ≤ r)
    {x y : F} {hns : (leg lam).toAffine.Nonsingular x y}
    (hx : w.v x = ((-2 * r : ℤ) : WithTop ℤ)) (hy : w.v y = ((-3 * r : ℤ) : WithTop ℤ)) :
    n • (Point.some _ _ hns : (leg lam).toAffine.Point) ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing r x y hns with
  | h n ih =>
    by_cases h3 : 3 ∣ n
    · obtain ⟨k, rfl⟩ := h3
      obtain ⟨x₃, y₃, hns₃, h3eq, hx₃, hy₃⟩ := inFil_three_nsmul w h0 h1 hlam1 hr hx hy
      rw [mul_nsmul, h3eq]
      exact ih k (by omega) (by omega) (by omega) hx₃ hy₃
    · exact inFil_nsmul_ne_zero w h0 h1
        (le_trans (WithTop.coe_le_coe.mpr (by omega)) hlam1) hr hx hy h3

/-- The characteristic-3 Ulmer point `U(a) = (a, i a (a - 1)^2)` on `leg (a^4)`. -/
private lemma ulmer_eq {a i : F} (hi : i ^ 2 = -1) :
    (i * a * (a - 1) ^ 2) ^ 2 = a * (a - 1) * (a - a ^ 4) := by
  have hc : a - a ^ 4 = -a * (a - 1) ^ 3 := by
    have : (a - 1) ^ 3 = a ^ 3 - 1 := by simpa using sub_cube_char3 a 1
    rw [this]; ring
  calc (i * a * (a - 1) ^ 2) ^ 2 = i ^ 2 * (a ^ 2 * (a - 1) ^ 4) := by ring
    _ = -1 * (a ^ 2 * (a - 1) ^ 4) := by rw [hi]
    _ = a * (a - 1) * (-a * (a - 1) ^ 3) := by ring
    _ = a * (a - 1) * (a - a ^ 4) := by rw [← hc]

private noncomputable def ulmerPt {a i lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hi : i ^ 2 = -1) (hlam : a ^ 4 = lam) : (leg lam).toAffine.Point :=
  mkPt h0 h1 a (i * a * (a - 1) ^ 2) (by rw [← hlam]; exact ulmer_eq hi)

/-- Whenever `w.v a = 1` and `i^2 = -1` in characteristic `3`, the difference
`U(i a) - U(a)` on `leg (a^4)` has infinite order (`4 • (U(i a) - U(a))` lies in the
formal-group filtration with `v(x) = -2, v(y) = -3`). -/
private lemma ulmerDiff_not_torsion (w : DVal F) {a i : F}
    (hi : i ^ 2 = -1) (ha : w.v a = ((1 : ℤ) : WithTop ℤ)) :
    let hlam : w.v (a ^ 4) = (4 : ℤ) := by
      have := w.v_pow_coe ha 4; convert this using 2; norm_num
    let h0 : a ^ 4 ≠ 0 := fun h => by rw [h, w.v_zero] at hlam; exact absurd hlam WithTop.top_ne_coe
    let h1 : a ^ 4 ≠ 1 := fun h => by simp [h, w.v_one] at hlam
    let hia4 : (i * a) ^ 4 = a ^ 4 := by
      calc (i * a) ^ 4 = (i ^ 2) ^ 2 * a ^ 4 := by ring
        _ = a ^ 4 := by rw [hi]; ring
    ∀ n : ℕ, 0 < n →
      n • (ulmerPt h0 h1 hi hia4 - ulmerPt h0 h1 hi rfl) ≠ 0 := by
  intro hlam h0 h1 hia4 n hn
  have hsq_val : ∀ {z : F} {c : ℤ}, w.v (z ^ 2) = ((2 * c : ℤ) : WithTop ℤ) → w.v z = (c : ℤ) := by
    intro z c hz2
    have hz0 : z ≠ 0 := fun h => by
      rw [h, zero_pow (by omega), w.v_zero] at hz2
      exact absurd hz2 WithTop.top_ne_coe
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hz0)
    rw [w.v_pow_coe hk.symm 2] at hz2
    have : (2 : ℕ) * k = 2 * c := WithTop.coe_inj.mp hz2
    rw [← hk]; congr 1; push_cast at this; omega
  have hvi : w.v i = (0 : ℤ) :=
    hsq_val (by rw [hi, w.v_neg, w.v_one]; rfl)
  have hvi1 : w.v (1 + i) = (0 : ℤ) := by
    have hprod : (1 + i) * (1 - i) = -1 := by
      calc (1 + i) * (1 - i) = 1 - i ^ 2 := by ring
        _ = 2 := by rw [hi]; norm_num
        _ = -1 := two_eq_neg_one
    have hp0 : 1 + i ≠ 0 := fun h => by simp [h] at hprod
    have hm0 : 1 - i ≠ 0 := fun h => by simp [h] at hprod
    obtain ⟨c₁, hc₁⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hp0)
    obtain ⟨c₂, hc₂⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hm0)
    have hge1 : 0 ≤ c₁ := WithTop.coe_le_coe.mp
      (hc₁ ▸ le_trans (by rw [w.v_one, hvi]; simp) (w.v_add 1 i))
    have hge2 : 0 ≤ c₂ := WithTop.coe_le_coe.mp
      (hc₂ ▸ le_trans (by rw [w.v_one, hvi]; simp) (w.v_sub 1 i))
    have hsum : w.v ((1 + i) * (1 - i)) = (0 : ℤ) := by rw [hprod, w.v_neg, w.v_one]
    rw [w.v_mul, ← hc₁, ← hc₂, ← WithTop.coe_add] at hsum
    have : c₁ + c₂ = 0 := WithTop.coe_inj.mp hsum
    rw [← hc₁]; congr 1; omega
  have ha0 : a ≠ 0 := fun h => by rw [h, w.v_zero] at ha; exact absurd ha WithTop.top_ne_coe
  have hi_ne1 : i ≠ 1 := fun h => by
    rw [h] at hi; exact two_ne_zero (by linear_combination hi)
  have hxa_ne : i * a ≠ a := fun h =>
    hi_ne1 (mul_right_cancel₀ ha0 (by simpa using h))
  set lam := a ^ 4
  have hlam1 : (1 : WithTop ℤ) ≤ w.v lam := by rw [hlam]; exact WithTop.coe_le_coe.mpr (by omega)
  have hlam0_le : (0 : WithTop ℤ) ≤ w.v lam := by rw [hlam]; exact WithTop.coe_le_coe.mpr (by omega)
  have hvl1 : w.v (lam + 1) = (0 : ℤ) := by
    rw [w.v_add_eq_right]
    · exact w.v_one
    · rw [w.v_one, hlam]; exact WithTop.coe_lt_coe.mpr (by omega)
  -- Step 1: D = U(i*a) + (-U(a)) = (x₁, y₁) with v(x₁ + 1) = 1, v(x₁) = 0, v(y₁) = 0
  set D := ulmerPt h0 h1 hi hia4 - ulmerPt h0 h1 hi rfl
  have heU1 : (i * (i * a) * (i * a - 1) ^ 2) ^ 2 = i * a * (i * a - 1) * (i * a - lam) := by
    rw [← hia4]; exact ulmer_eq hi
  have heU2 : (-(i * a * (a - 1) ^ 2)) ^ 2 = a * (a - 1) * (a - lam) := by
    rw [neg_sq]; exact ulmer_eq hi
  obtain ⟨he₁, hadd₁⟩ := mkPt_add_ne h0 h1 heU1 heU2 hxa_ne
  have hD_eq : D = mkPt h0 h1 _ _ he₁ := by
    rw [show D = ulmerPt h0 h1 hi hia4 + -ulmerPt h0 h1 hi rfl from sub_eq_add_neg _ _]
    simp only [ulmerPt, mkPt_neg]; exact hadd₁
  set s₁ := (i * (i * a) * (i * a - 1) ^ 2 - -(i * a * (a - 1) ^ 2)) / (i * a - a)
  set x₁ := s₁ ^ 2 + (lam + 1) - i * a - a
  set y₁ := s₁ * (i * a - x₁) - i * (i * a) * (i * a - 1) ^ 2
  have hs₁_val : s₁ = 1 - i * a ^ 2 := by
    have hsub : i * a - a ≠ 0 := sub_ne_zero.mpr hxa_ne
    simp only [s₁]; rw [div_eq_iff hsub]
    calc i * (i * a) * (i * a - 1) ^ 2 - -(i * a * (a - 1) ^ 2)
        = i ^ 2 * a * (i ^ 2 * a ^ 2 - 2 * i * a + 1) + i * a * (a ^ 2 - 2 * a + 1) := by ring
      _ = -1 * a * (-1 * a ^ 2 - 2 * i * a + 1) + i * a * (a ^ 2 - 2 * a + 1) := by rw [hi]
      _ = (i - 1) * a + (i - i ^ 2) * a ^ 3 := by rw [hi]; ring
      _ = (1 - i * a ^ 2) * (i * a - a) := by ring
  have hx₁_val : x₁ = -1 - (1 + i) * a + i * a ^ 2 := by
    simp only [x₁, hs₁_val, lam]
    calc (1 - i * a ^ 2) ^ 2 + (a ^ 4 + 1) - i * a - a
        = 2 - (1 + i) * a - 2 * (i * a ^ 2) + (i ^ 2 + 1) * a ^ 4 := by ring
      _ = -1 - (1 + i) * a + i * a ^ 2 := by rw [hi, two_eq_neg_one]; ring
  have hvx₁_p1 : w.v (x₁ + 1) = (1 : ℤ) := by
    rw [show x₁ + 1 = -(1 + i) * a + i * a ^ 2 by rw [hx₁_val]; ring]
    have ht1 : w.v (-(1 + i) * a) = (1 : ℤ) := by
      rw [w.v_mul, w.v_neg, hvi1, ha, ← WithTop.coe_add, zero_add]
    have ht2 : w.v (i * a ^ 2) = (2 : ℤ) := by
      rw [w.v_mul, hvi, w.v_pow_coe ha 2, ← WithTop.coe_add]; rfl
    rw [w.v_add_eq_left (by rw [ht1, ht2]; exact WithTop.coe_lt_coe.mpr (by omega)), ht1]
  have hvx₁ : w.v x₁ = (0 : ℤ) := by
    rw [show x₁ = -1 + (x₁ + 1) by ring, w.v_add_eq_left]
    · rw [w.v_neg]; exact w.v_one
    · rw [w.v_neg, w.v_one, hvx₁_p1]; exact WithTop.coe_lt_coe.mpr (by omega)
  have hvx₁_m1 : w.v (x₁ - 1) = (0 : ℤ) := by
    have : x₁ - 1 = 1 + (x₁ + 1) := by
      calc x₁ - 1 = 1 + (x₁ + 1) - 3 := by ring
        _ = 1 + (x₁ + 1) := by simp [three_eq_zero]
    rw [this, w.v_add_eq_left]
    · exact w.v_one
    · rw [w.v_one, hvx₁_p1]; exact WithTop.coe_lt_coe.mpr (by omega)
  have hvx₁_ml : w.v (x₁ - lam) = (0 : ℤ) :=
    (w.v_sub_eq_left (x := x₁) (y := lam) (by
      rw [hvx₁, hlam]
      exact WithTop.coe_lt_coe.mpr (by omega))).trans hvx₁
  have hvy₁ : w.v y₁ = (0 : ℤ) :=
    hsq_val (by
      rw [he₁, w.v_mul, w.v_mul, hvx₁, hvx₁_m1, hvx₁_ml, ← WithTop.coe_add, ← WithTop.coe_add]
      rfl)
  have hy₁0 : y₁ ≠ 0 := fun h => by rw [h, w.v_zero] at hvy₁; exact absurd hvy₁ WithTop.top_ne_coe
  -- Step 2: 2 • D = (x₂, y₂) with v(x₂ - 1) = 2, v(x₂) = 0, v(y₂) = 1
  have hD1 : ∃ (X₁ Y₁ : F) (hE₁ : Y₁ ^ 2 = X₁ * (X₁ - 1) * (X₁ - lam)),
      D = mkPt h0 h1 X₁ Y₁ hE₁ ∧ w.v (X₁ + 1) = ((1 : ℤ) : WithTop ℤ) ∧
        w.v X₁ = ((0 : ℤ) : WithTop ℤ) ∧ w.v Y₁ = ((0 : ℤ) : WithTop ℤ) ∧ Y₁ ≠ 0 :=
    ⟨x₁, y₁, he₁, hD_eq, hvx₁_p1, hvx₁, hvy₁, hy₁0⟩
  rcases hD1 with ⟨x₁, y₁, he₁, hD_eq, hvx₁_p1, hvx₁, hvy₁, hy₁0⟩
  obtain ⟨he₂, hd₂⟩ := mkPt_double h0 h1 he₁ hy₁0
  have hx₂_eq : (((lam + 1) * x₁ + lam) / (-y₁)) ^ 2 + (lam + 1) + x₁ =
      (x₁ ^ 2 - lam) ^ 2 / y₁ ^ 2 := mkPt_double_x h0 h1 he₁ hy₁0
  have hD2_ex : ∃ (x₂ y₂ : F) (he₂' : y₂ ^ 2 = x₂ * (x₂ - 1) * (x₂ - lam)),
      D + D = mkPt h0 h1 x₂ y₂ he₂' ∧ x₂ = (x₁ ^ 2 - lam) ^ 2 / y₁ ^ 2 :=
    ⟨_, _, he₂, by rw [hD_eq, hd₂], hx₂_eq⟩
  rcases hD2_ex with ⟨x₂, y₂, he₂, hd₂, hx₂_eq⟩
  have hvx₂_m1 : w.v (x₂ - 1) = (2 : ℤ) := by
    have hid : x₂ - 1 = (x₁ ^ 2 * (x₁ + 1) ^ 2 + lam * (-x₁ ^ 2 - x₁ + lam)) / y₁ ^ 2 := by
      rw [hx₂_eq]; field_simp [hy₁0]; rw [he₁]
      linear_combination -(x₁ ^ 3) * (three_eq_zero (F := F))
    have ht1 : w.v (x₁ ^ 2 * (x₁ + 1) ^ 2) = ((2 : ℤ) : WithTop ℤ) := by
      rw [w.v_mul, w.v_pow_coe hvx₁ 2, w.v_pow_coe hvx₁_p1 2, ← WithTop.coe_add]; rfl
    have ht2 : ((4 : ℤ) : WithTop ℤ) ≤ w.v (lam * (-x₁ ^ 2 - x₁ + lam)) := by
      rw [w.v_mul, hlam]
      have hinner : ((0 : ℤ) : WithTop ℤ) ≤ w.v (-x₁ ^ 2 - x₁ + lam) := by
        have p1 : ((0 : ℤ) : WithTop ℤ) ≤ w.v (-x₁ ^ 2) := by
          rw [w.v_neg, w.v_pow_coe hvx₁ 2]; exact le_rfl
        have p2 : ((0 : ℤ) : WithTop ℤ) ≤ w.v x₁ := by rw [hvx₁]
        exact le_trans (le_min (le_trans (le_min p1 p2) (w.v_sub _ _)) hlam0_le) (w.v_add _ _)
      calc ((4 : ℤ) : WithTop ℤ) = ((4 : ℤ) : WithTop ℤ) + ((0 : ℤ) : WithTop ℤ) := rfl
        _ ≤ _ := add_le_add le_rfl hinner
    have hnum : w.v (x₁ ^ 2 * (x₁ + 1) ^ 2 + lam * (-x₁ ^ 2 - x₁ + lam)) =
        ((2 : ℤ) : WithTop ℤ) := by
      have hlt_n : w.v (x₁ ^ 2 * (x₁ + 1) ^ 2) < w.v (lam * (-x₁ ^ 2 - x₁ + lam)) := by
        rw [ht1]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) ht2
      rw [w.v_add_eq_left hlt_n, ht1]
    have hden : w.v (y₁ ^ 2) = ((0 : ℤ) : WithTop ℤ) := by rw [w.v_pow_coe hvy₁ 2]; rfl
    rw [hid, w.v_div_coe hnum hden]; rfl
  have hvx₂ : w.v x₂ = (0 : ℤ) := by
    rw [show x₂ = 1 + (x₂ - 1) by ring, w.v_add_eq_left]
    · exact w.v_one
    · rw [w.v_one, hvx₂_m1]; exact WithTop.coe_lt_coe.mpr (by omega)
  have hvy₂ : w.v y₂ = (1 : ℤ) :=
    hsq_val (by
      have hvml : w.v (x₂ - lam) = (0 : ℤ) :=
        (w.v_sub_eq_left (x := x₂) (y := lam) (by
          rw [hvx₂, hlam]
          exact WithTop.coe_lt_coe.mpr (by omega))).trans hvx₂
      rw [he₂, w.v_mul, w.v_mul, hvx₂, hvx₂_m1, hvml, ← WithTop.coe_add, ← WithTop.coe_add]
      rfl)
  have hy₂0 : y₂ ≠ 0 := fun h => by rw [h, w.v_zero] at hvy₂; exact absurd hvy₂ WithTop.top_ne_coe
  -- Step 3: 4 • D = 2 • (2 • D) = (x₄, y₄) with v(x₄) = -2, v(y₄) = -3
  obtain ⟨he₄, hd₄⟩ := mkPt_double h0 h1 he₂ hy₂0
  set s₄ := ((lam + 1) * x₂ + lam) / (-y₂)
  set x₄ := s₄ ^ 2 + (lam + 1) + x₂
  set y₄ := s₄ * (x₂ - x₄) - y₂
  have hvs₄ : w.v s₄ = (-1 : ℤ) := by
    have ht : w.v ((lam + 1) * x₂) = (0 : ℤ) := by
      rw [w.v_mul, hvl1, hvx₂, ← WithTop.coe_add, zero_add]
    have hnum : w.v ((lam + 1) * x₂ + lam) = (0 : ℤ) := by
      rw [w.v_add_eq_left (by rw [ht, hlam]; exact WithTop.coe_lt_coe.mpr (by omega)), ht]
    rw [w.v_div_coe hnum (by rwa [w.v_neg])]; rfl
  have hvx₄ : w.v x₄ = (-2 : ℤ) := by
    have hs4sq : w.v (s₄ ^ 2) = ((-2 : ℤ) : WithTop ℤ) := by rw [w.v_pow_coe hvs₄ 2]; rfl
    have hrest : (0 : WithTop ℤ) ≤ w.v ((lam + 1) + x₂) :=
      le_trans (by rw [hvl1, hvx₂]; simp) (w.v_add _ _)
    rw [show x₄ = s₄ ^ 2 + ((lam + 1) + x₂) by simp only [x₄]; ring,
      w.v_add_eq_left (by
        rw [hs4sq]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hrest), hs4sq]
  have hvy₄ : w.v y₄ = (-3 : ℤ) :=
    hsq_val (by
      have hv1 : w.v (x₄ - 1) = (-2 : ℤ) :=
        (w.v_sub_eq_left (x := x₄) (y := 1) (by
          rw [hvx₄, w.v_one]
          exact WithTop.coe_lt_coe.mpr (by omega))).trans hvx₄
      have hv2 : w.v (x₄ - lam) = (-2 : ℤ) :=
        (w.v_sub_eq_left (x := x₄) (y := lam) (by
          rw [hvx₄, hlam]
          exact WithTop.coe_lt_coe.mpr (by omega))).trans hvx₄
      rw [he₄, w.v_mul, w.v_mul, hvx₄, hv1, hv2, ← WithTop.coe_add, ← WithTop.coe_add]
      rfl)
  have h4D : (4 : ℕ) • D = mkPt h0 h1 x₄ y₄ he₄ := by
    calc (4 : ℕ) • D = (D + D) + (D + D) := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
      _ = mkPt h0 h1 x₄ y₄ he₄ := by rw [hd₂, hd₄]
  have hnot := inFil_not_torsion w h0 h1 hlam1 n hn (r := 1) le_rfl
    (hns := leg_nonsingular lam h0 h1 he₄) (by simpa using hvx₄) (by simpa using hvy₄)
  intro hzero
  apply hnot
  change n • mkPt h0 h1 x₄ y₄ he₄ = 0
  rw [← h4D, ← mul_nsmul, mul_comm, mul_nsmul, hzero, nsmul_zero]

end Char3Helpers

/-! ### Section 6: Ramified quadratic discrete valuation extension -/

section QuadValExt

private lemma dval_sq_ne_odd {E : Type*} [Field E] (w : DVal E) {u : E} {e : ℤ}
    (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ)) (c : E) : c ^ 2 ≠ u := by
  intro hc
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_pow (by
    omega)] at hc; rw [← hc, w.v_zero] at hu
    exact WithTop.top_ne_coe hu
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hc0)
    have h2 := w.v_pow_coe hk.symm 2
    rw [hc, hu] at h2
    have : (2 : ℕ) * k = e := WithTop.coe_inj.mp h2.symm
    push_cast at this; rcases he with rfl | rfl <;> omega

private lemma dval_not_mem_of_sq {L : Type*} [Field L] {E : Subfield L}
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) : a ∉ E := by
  intro hmem
  apply dval_sq_ne_odd w he hu ⟨a, hmem⟩
  ext; simpa using ha

private lemma quad_rep_unique {L : Type*} [Field L] {E : Subfield L} {a : L} (ha : a ∉ E)
    {x₁ y₁ x₂ y₂ : E} (h : (x₁ : L) + (y₁ : L) * a = (x₂ : L) + (y₂ : L) * a) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hy : y₁ = y₂ := by
    by_contra hne
    have hsub : (y₁ : L) - (y₂ : L) ≠ 0 := sub_ne_zero.mpr (fun heq => hne (Subtype.ext heq))
    have ha_eq : a = ((x₂ : L) - (x₁ : L)) / ((y₁ : L) - (y₂ : L)) := by
      rw [eq_div_iff hsub]; linear_combination h
    exact ha (ha_eq ▸ E.div_mem (E.sub_mem x₂.2 x₁.2) (E.sub_mem y₁.2 y₂.2))
  subst hy
  have hx : (x₁ : L) = (x₂ : L) := by linear_combination h
  exact ⟨Subtype.ext hx, rfl⟩

/-- The quadratic extension subfield `E(a) = {x + y * a | x, y ∈ E}` inside `L`. -/
private noncomputable def quadSubfield {L : Type*} [Field L] (E : Subfield L)
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) : Subfield L where
  carrier := {z : L | ∃ x y : E, z = (x : L) + (y : L) * a}
  mul_mem' := by
    rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    refine ⟨x₁ * x₂ + y₁ * y₂ * u, x₁ * y₂ + y₁ * x₂, ?_⟩
    push_cast
    calc ((x₁ : L) + y₁ * a) * (x₂ + y₂ * a)
        = x₁ * x₂ + y₁ * y₂ * a ^ 2 + (x₁ * y₂ + y₁ * x₂) * a := by ring
      _ = x₁ * x₂ + y₁ * y₂ * u + (x₁ * y₂ + y₁ * x₂) * a := by rw [ha]
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    exact ⟨x₁ + x₂, y₁ + y₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨-x, -y, by push_cast; ring⟩
  inv_mem' := by
    rintro z ⟨x, y, rfl⟩
    by_cases hz : (x : L) + (y : L) * a = 0
    · rw [hz, inv_zero]; exact ⟨0, 0, by simp⟩
    · set d : E := x ^ 2 - y ^ 2 * u
      have hd0 : d ≠ 0 := by
        intro hd
        have hxy : x ^ 2 = y ^ 2 * u := sub_eq_zero.mp hd
        by_cases hy0 : y = 0
        · subst hy0; simp at hxy; subst hxy; exact hz (by simp)
        · exact dval_sq_ne_odd w he hu (x / y) (by field_simp [hy0]; exact hxy)
      have hdL : (d : L) ≠ 0 := fun h => hd0 (Subtype.ext (by simpa using h))
      refine ⟨x / d, -y / d, ?_⟩
      apply mul_left_cancel₀ hz
      rw [mul_inv_cancel₀ hz]
      push_cast
      have hnum_eq : ((x : L) + (y : L) * a) * ((x : L) - (y : L) * a) = (d : L) := by
        simp only [d]; push_cast
        calc ((x : L) + (y : L) * a) * ((x : L) - (y : L) * a)
            = (x : L) ^ 2 - (y : L) ^ 2 * a ^ 2 := by ring
          _ = (x : L) ^ 2 - (y : L) ^ 2 * u := by rw [ha]
      symm
      calc ((x : L) + (y : L) * a) * ((x : L) / (d : L) + -(y : L) / (d : L) * a)
          = ((x : L) + (y : L) * a) * ((x : L) - (y : L) * a) / (d : L) := by ring
        _ = (d : L) / (d : L) := by rw [hnum_eq]
        _ = 1 := div_self hdL

private lemma quadSubfield_le {L : Type*} [Field L] (E : Subfield L)
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) : E ≤ quadSubfield E w he hu ha :=
  fun x hx => ⟨⟨x, hx⟩, 0, by simp⟩

private lemma quadSubfield_mem_a {L : Type*} [Field L] (E : Subfield L)
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) : a ∈ quadSubfield E w he hu ha :=
  ⟨0, 1, by simp⟩

private def wtopMul2 : WithTop ℤ → WithTop ℤ
  | ⊤ => ⊤
  | (n : ℤ) => ((2 * n : ℤ) : WithTop ℤ)

private def wtopMul2Add (e : ℤ) : WithTop ℤ → WithTop ℤ
  | ⊤ => ⊤
  | (n : ℤ) => ((2 * n + e : ℤ) : WithTop ℤ)

private lemma wtopMul2_mono {x y : WithTop ℤ} (h : x ≤ y) : wtopMul2 x ≤ wtopMul2 y := by
  cases x with
  | top =>
    have : y = ⊤ := top_le_iff.mp h
    subst this; rfl
  | coe m =>
    cases y with
    | top => exact le_top
    | coe n =>
      rw [WithTop.coe_le_coe] at h
      exact WithTop.coe_le_coe.mpr (by omega)

private lemma wtopMul2Add_mono (e : ℤ) {x y : WithTop ℤ} (h : x ≤ y) :
    wtopMul2Add e x ≤ wtopMul2Add e y := by
  cases x with
  | top =>
    have : y = ⊤ := top_le_iff.mp h
    subst this; rfl
  | coe m =>
    cases y with
    | top => exact le_top
    | coe n =>
      rw [WithTop.coe_le_coe] at h
      exact WithTop.coe_le_coe.mpr (by omega)

/-- Canonical ramified extension of `w : DVal E` to `quadSubfield E w he hu ha` doubling values on
`E` and assigning `v'(a) = e ∈ {1, -1}`. -/
private noncomputable def quadDVal {L : Type*} [Field L] (E : Subfield L)
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) :
    DVal (quadSubfield E w he hu ha) := by
  set E' := quadSubfield E w he hu ha
  have haE : a ∉ E := dval_not_mem_of_sq w he hu ha
  let vf : E' → WithTop ℤ := fun z =>
    min (wtopMul2 (w.v z.2.choose)) (wtopMul2Add e (w.v z.2.choose_spec.choose))
  have hvf : ∀ (z : E') (x y : E), (z : L) = (x : L) + (y : L) * a →
      vf z = min (wtopMul2 (w.v x)) (wtopMul2Add e (w.v y)) := by
    intro z x y hxy
    have hspec : (z : L) = (z.2.choose : L) + (z.2.choose_spec.choose : L) * a :=
      z.2.choose_spec.choose_spec
    obtain ⟨rfl, rfl⟩ := quad_rep_unique haE (hspec.symm.trans hxy)
    rfl
  refine
    { v := vf
      v_zero := by
        rw [hvf 0 0 0 (by simp), w.v_zero]; rfl
      v_ne_top := fun {z} hz => by
        obtain ⟨x, y, hxy⟩ := z.2
        rw [hvf z x y hxy]
        by_cases hx : x = 0
        · have hy : y ≠ 0 := fun hy => hz (Subtype.ext (by simp [hxy, hx, hy]))
          obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hy)
          intro htop
          have h2 : wtopMul2Add e (w.v y) = ⊤ := top_le_iff.mp (htop ▸ min_le_right _ _)
          rw [← hn] at h2; exact WithTop.coe_ne_top h2
        · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (w.v_ne_top hx)
          intro htop
          have h1 : wtopMul2 (w.v x) = ⊤ := top_le_iff.mp (htop ▸ min_le_left _ _)
          rw [← hn] at h1; exact WithTop.coe_ne_top h1
      v_one := by
        rw [hvf 1 1 0 (by simp), w.v_one, w.v_zero]; rfl
      v_neg := fun z => by
        obtain ⟨x, y, hxy⟩ := z.2
        rw [hvf z x y hxy, hvf (-z) (-x) (-y) (by change -(z : L) = _; rw [hxy]; push_cast; ring),
          w.v_neg, w.v_neg]
      v_mul := fun z₁ z₂ => ?_
      v_add := fun z₁ z₂ => ?_ }
  · obtain ⟨x₁, y₁, h₁⟩ := z₁.2
    obtain ⟨x₂, y₂, h₂⟩ := z₂.2
    have hmul : ((z₁ * z₂ : E') : L) =
        ((x₁ * x₂ + y₁ * y₂ * u : E) : L) + ((x₁ * y₂ + y₁ * x₂ : E) : L) * a := by
      change (z₁ : L) * (z₂ : L) = _
      rw [h₁, h₂]; push_cast
      calc ((x₁ : L) + y₁ * a) * (x₂ + y₂ * a)
          = x₁ * x₂ + y₁ * y₂ * a ^ 2 + (x₁ * y₂ + y₁ * x₂) * a := by ring
        _ = x₁ * x₂ + y₁ * y₂ * u + (x₁ * y₂ + y₁ * x₂) * a := by rw [ha]
    rw [hvf z₁ x₁ y₁ h₁, hvf z₂ x₂ y₂ h₂, hvf (z₁ * z₂) _ _ hmul]
    set A₁ := wtopMul2 (w.v x₁)
    set B₁ := wtopMul2Add e (w.v y₁)
    set A₂ := wtopMul2 (w.v x₂)
    set B₂ := wtopMul2Add e (w.v y₂)
    have hAA : wtopMul2 (w.v (x₁ * x₂)) = A₁ + A₂ := by
      simp only [A₁, A₂]; rw [w.v_mul]
      cases w.v x₁ with
      | top => rfl
      | coe m =>
        cases w.v x₂ with
        | top => rfl
        | coe n =>
          simp only [← WithTop.coe_add, wtopMul2]; congr 1; omega
    have hBB : wtopMul2 (w.v (y₁ * y₂ * u)) = B₁ + B₂ := by
      simp only [B₁, B₂]; rw [w.v_mul, w.v_mul, hu]
      cases w.v y₁ with
      | top => rfl
      | coe m =>
        cases w.v y₂ with
        | top => rfl
        | coe n =>
          simp only [← WithTop.coe_add, wtopMul2, wtopMul2Add]; congr 1; omega
    have hAB : wtopMul2Add e (w.v (x₁ * y₂)) = A₁ + B₂ := by
      simp only [A₁, B₂]; rw [w.v_mul]
      cases w.v x₁ with
      | top => rfl
      | coe m =>
        cases w.v y₂ with
        | top => rfl
        | coe n =>
          simp only [← WithTop.coe_add, wtopMul2, wtopMul2Add]; congr 1; omega
    have hBA : wtopMul2Add e (w.v (y₁ * x₂)) = B₁ + A₂ := by
      simp only [B₁, A₂]; rw [w.v_mul]
      cases w.v y₁ with
      | top => rfl
      | coe m =>
        cases w.v x₂ with
        | top => rfl
        | coe n =>
          simp only [← WithTop.coe_add, wtopMul2, wtopMul2Add]; congr 1; omega
    have hne_parity : ∀ (p q : WithTop ℤ),
        (p = ⊤ ∨ ∃ k : ℤ, p = ((2 * k : ℤ) : WithTop ℤ)) →
        (q = ⊤ ∨ ∃ k : ℤ, q = ((2 * k + e : ℤ) : WithTop ℤ)) →
        p = q → p = ⊤ := by
      intro p q hp hq hpq
      rcases hp with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hq with rfl | ⟨k₂, rfl⟩
        · exact hpq
        · exfalso; have := WithTop.coe_inj.mp hpq
          rcases he with rfl | rfl <;> omega
    have hA1p : A₁ = ⊤ ∨ ∃ k : ℤ, A₁ = (2 * k : ℤ) := by
      simp only [A₁]; cases w.v x₁ with | top => exact Or.inl rfl | coe k => exact Or.inr ⟨k, rfl⟩
    have hA2p : A₂ = ⊤ ∨ ∃ k : ℤ, A₂ = (2 * k : ℤ) := by
      simp only [A₂]; cases w.v x₂ with | top => exact Or.inl rfl | coe k => exact Or.inr ⟨k, rfl⟩
    have hB1p : B₁ = ⊤ ∨ ∃ k : ℤ, B₁ = (2 * k + e : ℤ) := by
      simp only [B₁]; cases w.v y₁ with | top => exact Or.inl rfl | coe k => exact Or.inr ⟨k, rfl⟩
    have hB2p : B₂ = ⊤ ∨ ∃ k : ℤ, B₂ = (2 * k + e : ℤ) := by
      simp only [B₂]; cases w.v y₂ with | top => exact Or.inl rfl | coe k => exact Or.inr ⟨k, rfl⟩
    have hge_even : min (A₁ + A₂) (B₁ + B₂) ≤ wtopMul2 (w.v (x₁ * x₂ + y₁ * y₂ * u)) := by
      rw [← hAA, ← hBB]
      have hm := wtopMul2_mono (w.v_add (x₁ * x₂) (y₁ * y₂ * u))
      refine le_trans ?_ hm
      rcases le_total (w.v (x₁ * x₂)) (w.v (y₁ * y₂ * u)) with h | h
      · rw [min_eq_left h]; exact min_le_left _ _
      · rw [min_eq_right h]; exact min_le_right _ _
    have hge_odd : min (A₁ + B₂) (B₁ + A₂) ≤ wtopMul2Add e (w.v (x₁ * y₂ + y₁ * x₂)) := by
      rw [← hAB, ← hBA]
      have hm := wtopMul2Add_mono e (w.v_add (x₁ * y₂) (y₁ * x₂))
      refine le_trans ?_ hm
      rcases le_total (w.v (x₁ * y₂)) (w.v (y₁ * x₂)) with h | h
      · rw [min_eq_left h]; exact min_le_left _ _
      · rw [min_eq_right h]; exact min_le_right _ _
    have heven_lt_left : A₁ + A₂ < B₁ + B₂ → wtopMul2 (w.v (x₁ * x₂ + y₁ * y₂ * u)) = A₁ + A₂ := by
      intro hlt; rw [← hAA, ← hBB] at hlt
      have hlt' : w.v (x₁ * x₂) < w.v (y₁ * y₂ * u) := by
        by_contra hnot; exact not_le_of_gt hlt (wtopMul2_mono (le_of_not_gt hnot))
      rw [w.v_add_eq_left hlt', hAA]
    have heven_lt_right : B₁ + B₂ < A₁ + A₂ → wtopMul2 (w.v (x₁ * x₂ + y₁ * y₂ * u)) = B₁ + B₂ := by
      intro hlt; rw [← hAA, ← hBB] at hlt
      have hlt' : w.v (y₁ * y₂ * u) < w.v (x₁ * x₂) := by
        by_contra hnot; exact not_le_of_gt hlt (wtopMul2_mono (le_of_not_gt hnot))
      rw [w.v_add_eq_right hlt', hBB]
    have hodd_lt_left : A₁ + B₂ < B₁ + A₂ → wtopMul2Add e (w.v (x₁ * y₂ + y₁ * x₂)) = A₁ + B₂ := by
      intro hlt; rw [← hAB, ← hBA] at hlt
      have hlt' : w.v (x₁ * y₂) < w.v (y₁ * x₂) := by
        by_contra hnot; exact not_le_of_gt hlt (wtopMul2Add_mono e (le_of_not_gt hnot))
      rw [w.v_add_eq_left hlt', hAB]
    have hodd_lt_right : B₁ + A₂ < A₁ + B₂ → wtopMul2Add e (w.v (x₁ * y₂ + y₁ * x₂)) = B₁ + A₂ := by
      intro hlt; rw [← hAB, ← hBA] at hlt
      have hlt' : w.v (y₁ * x₂) < w.v (x₁ * y₂) := by
        by_contra hnot; exact not_le_of_gt hlt (wtopMul2Add_mono e (le_of_not_gt hnot))
      rw [w.v_add_eq_right hlt', hBA]
    have hadd_strict : ∀ {p q r s : WithTop ℤ}, p < q → r < s → p + r < q + s := by
      intro p q r s hpq hrs
      cases p with
      | top => exact absurd hpq (not_lt_of_ge le_top)
      | coe m =>
        cases r with
        | top => exact absurd hrs (not_lt_of_ge le_top)
        | coe n =>
          rw [← WithTop.coe_add]
          cases q with
          | top => simp
          | coe m' =>
            cases s with
            | top => simp
            | coe n' =>
              rw [← WithTop.coe_add, WithTop.coe_lt_coe]
              rw [WithTop.coe_lt_coe] at hpq hrs; omega
    have h1_cases : A₁ = ⊤ ∧ B₁ = ⊤ ∨ A₁ < B₁ ∨ B₁ < A₁ := by
      rcases lt_trichotomy A₁ B₁ with h | h | h
      · exact Or.inr (Or.inl h)
      · have ht := hne_parity A₁ B₁ hA1p hB1p h
        exact Or.inl ⟨ht, h.symm.trans ht⟩
      · exact Or.inr (Or.inr h)
    have h2_cases : A₂ = ⊤ ∧ B₂ = ⊤ ∨ A₂ < B₂ ∨ B₂ < A₂ := by
      rcases lt_trichotomy A₂ B₂ with h | h | h
      · exact Or.inr (Or.inl h)
      · have ht := hne_parity A₂ B₂ hA2p hB2p h
        exact Or.inl ⟨ht, h.symm.trans ht⟩
      · exact Or.inr (Or.inr h)
    rcases h1_cases with ⟨hA1, hB1⟩ | h1 | h1
    · rw [hA1, hB1]; simp
      exact ⟨top_le_iff.mp (by simpa [hA1, hB1] using hge_even),
        top_le_iff.mp (by simpa [hA1, hB1] using hge_odd)⟩
    · rcases h2_cases with ⟨hA2, hB2⟩ | h2 | h2
      · rw [hA2, hB2]; simp
        exact ⟨top_le_iff.mp (by simpa [hA2, hB2] using hge_even),
          top_le_iff.mp (by simpa [hA2, hB2] using hge_odd)⟩
      · rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2),
          heven_lt_left (hadd_strict h1 h2), min_eq_left]
        refine le_trans ?_ hge_odd
        exact le_min (add_le_add le_rfl (le_of_lt h2)) (add_le_add (le_of_lt h1) le_rfl)
      · rw [min_eq_left (le_of_lt h1), min_eq_right (le_of_lt h2),
          hodd_lt_left (hadd_strict h1 h2), min_eq_right]
        refine le_trans ?_ hge_even
        exact le_min (add_le_add le_rfl (le_of_lt h2)) (add_le_add (le_of_lt h1) le_rfl)
    · rcases h2_cases with ⟨hA2, hB2⟩ | h2 | h2
      · rw [hA2, hB2]; simp
        exact ⟨top_le_iff.mp (by simpa [hA2, hB2] using hge_even),
          top_le_iff.mp (by simpa [hA2, hB2] using hge_odd)⟩
      · rw [min_eq_right (le_of_lt h1), min_eq_left (le_of_lt h2),
          hodd_lt_right (hadd_strict h1 h2), min_eq_right]
        refine le_trans ?_ hge_even
        exact le_min (add_le_add (le_of_lt h1) le_rfl) (add_le_add le_rfl (le_of_lt h2))
      · rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2),
          heven_lt_right (hadd_strict h1 h2), min_eq_left]
        refine le_trans ?_ hge_odd
        exact le_min (add_le_add (le_of_lt h1) le_rfl) (add_le_add le_rfl (le_of_lt h2))
  · obtain ⟨x₁, y₁, h₁⟩ := z₁.2
    obtain ⟨x₂, y₂, h₂⟩ := z₂.2
    have hadd : ((z₁ + z₂ : E') : L) = ((x₁ + x₂ : E) : L) + ((y₁ + y₂ : E) : L) * a := by
      change (z₁ : L) + (z₂ : L) = _; rw [h₁, h₂]; push_cast; ring
    rw [hvf z₁ x₁ y₁ h₁, hvf z₂ x₂ y₂ h₂, hvf (z₁ + z₂) _ _ hadd]
    refine le_min ?_ ?_
    · refine le_trans ?_ (wtopMul2_mono (w.v_add x₁ x₂))
      rcases le_total (w.v x₁) (w.v x₂) with h | h
      · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    · refine le_trans ?_ (wtopMul2Add_mono e (w.v_add y₁ y₂))
      rcases le_total (w.v y₁) (w.v y₂) with h | h
      · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (min_le_right _ _)
      · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (min_le_right _ _)

private lemma quadDVal_coe {L : Type*} [Field L] (E : Subfield L)
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) (x : E) :
    (quadDVal E w he hu ha).v ⟨(x : L), quadSubfield_le E w he hu ha x.2⟩ =
      wtopMul2 (w.v x) := by
  have haE : a ∉ E := dval_not_mem_of_sq w he hu ha
  set z : quadSubfield E w he hu ha := ⟨(x : L), quadSubfield_le E w he hu ha x.2⟩
  have hspec : (z : L) = (z.2.choose : L) + (z.2.choose_spec.choose : L) * a :=
    z.2.choose_spec.choose_spec
  set cx : E := z.2.choose
  set cy : E := z.2.choose_spec.choose
  obtain ⟨hx, hy⟩ := quad_rep_unique haE
    ((show (z : L) = (cx : L) + (cy : L) * a from hspec).symm.trans
      (show (z : L) = (x : L) + ((0 : E) : L) * a by simp [z]))
  change min (wtopMul2 (w.v cx)) (wtopMul2Add e (w.v cy)) = _
  rw [hx, hy, w.v_zero]; exact min_top_right _

private lemma quadDVal_a {L : Type*} [Field L] (E : Subfield L)
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) :
    (quadDVal E w he hu ha).v ⟨a, quadSubfield_mem_a E w he hu ha⟩ = (e : ℤ) := by
  have haE : a ∉ E := dval_not_mem_of_sq w he hu ha
  set z : quadSubfield E w he hu ha := ⟨a, quadSubfield_mem_a E w he hu ha⟩
  have hspec : (z : L) = (z.2.choose : L) + (z.2.choose_spec.choose : L) * a :=
    z.2.choose_spec.choose_spec
  set cx : E := z.2.choose
  set cy : E := z.2.choose_spec.choose
  obtain ⟨hx, hy⟩ := quad_rep_unique haE
    ((show (z : L) = (cx : L) + (cy : L) * a from hspec).symm.trans
      (show (z : L) = ((0 : E) : L) + ((1 : E) : L) * a by simp [z]))
  change min (wtopMul2 (w.v cx)) (wtopMul2Add e (w.v cy)) = _
  rw [hx, hy, w.v_zero, w.v_one]; change min ⊤ ((2 * 0 + e : ℤ) : WithTop ℤ) = _; simp

/-- Given `E₀ ≤ E ≤ quadSubfield E ...`, any `E₀`-linearly independent family of size `d` in `E`
lifts to an `E₀`-linearly independent family of size `2 * d` in `quadSubfield E ...`. -/
private lemma quadSubfield_indep_double {L : Type*} [Field L] {E₀ E : Subfield L}
    (w : DVal E) {u : E} {e : ℤ} (he : e = 1 ∨ e = -1) (hu : w.v u = ((e : ℤ) : WithTop ℤ))
    {a : L} (ha : a ^ 2 = (u : L)) (hE₀ : E₀ ≤ E)
    {d : ℕ} {b : Fin d → L} (hbE : ∀ j, b j ∈ E)
    (hli : ∀ c : Fin d → E₀, (∑ j, (c j : L) * b j) = 0 → ∀ j, c j = 0) :
    ∃ b' : Fin (2 * d) → L,
      (∀ j, b' j ∈ quadSubfield E w he hu ha) ∧
      (∀ c : Fin (2 * d) → E₀, (∑ j, (c j : L) * b' j) = 0 → ∀ j, c j = 0) := by
  have haE : a ∉ E := dval_not_mem_of_sq w he hu ha
  let E' := quadSubfield E w he hu ha
  have hle : E ≤ E' := quadSubfield_le E w he hu ha
  have haM : a ∈ E' := quadSubfield_mem_a E w he hu ha
  let f : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
    (finSumFinEquiv.trans (finCongr (by omega)))
  let g : Fin d ⊕ Fin d → L
    | Sum.inl j => b j
    | Sum.inr j => b j * a
  refine ⟨g ∘ f.symm, ?_, ?_⟩
  · intro k
    rcases hfk : f.symm k with j | j <;> simp [g, hfk]
    · exact hle (hbE j)
    · exact E'.mul_mem (hle (hbE j)) haM
  · intro c hsum
    have hsum' : (∑ s : Fin d ⊕ Fin d, (c (f s) : L) * g s) = 0 := by
      have := f.sum_comp (fun k => (c k : L) * g (f.symm k))
      simpa using this.trans hsum
    rw [Fintype.sum_sum_type] at hsum'
    simp only [g] at hsum'
    have hsplit : (⟨∑ j : Fin d, (c (f (Sum.inl j)) : L) * b j,
          E.sum_mem fun j _ => E.mul_mem (hE₀ (c _).2) (hbE j)⟩ : E) +
        (⟨∑ j : Fin d, (c (f (Sum.inr j)) : L) * b j,
          E.sum_mem fun j _ => E.mul_mem (hE₀ (c _).2) (hbE j)⟩ : E) * a =
        ((0 : E) : L) + ((0 : E) : L) * a := by
      simp only [ZeroMemClass.coe_zero, zero_mul, add_zero]
      calc (∑ j : Fin d, (c (f (Sum.inl j)) : L) * b j) +
            (∑ j : Fin d, (c (f (Sum.inr j)) : L) * b j) * a
          = (∑ j : Fin d, (c (f (Sum.inl j)) : L) * b j) +
            (∑ j : Fin d, (c (f (Sum.inr j)) : L) * (b j * a)) := by
            rw [Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := hsum'
    obtain ⟨h1, h2⟩ := quad_rep_unique haE hsplit
    have hc1 := hli (fun j => c (f (Sum.inl j))) (congrArg Subtype.val h1)
    have hc2 := hli (fun j => c (f (Sum.inr j))) (congrArg Subtype.val h2)
    intro k
    obtain ⟨s, rfl⟩ := f.surjective k
    cases s with
    | inl j => exact hc1 j
    | inr j => exact hc2 j

end QuadValExt

/-! ### Section 7: Function field witness, 2-isogeny tower, and disproof of `main` -/

section Disproof

private lemma ratFunc_X_ne_zero (k : Type u) [Field k] : (RatFunc.X : RatFunc k) ≠ 0 := by
  rw [← RatFunc.algebraMap_X]
  exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

private lemma ratFunc_X_ne_one (k : Type u) [Field k] : (RatFunc.X : RatFunc k) ≠ 1 := by
  intro h
  have : algebraMap k[X] (RatFunc k) X = algebraMap k[X] (RatFunc k) 1 := by
    simpa [RatFunc.algebraMap_X] using h
  have hX1 : (X : k[X]) = 1 := RatFunc.algebraMap_injective k this
  have := congrArg Polynomial.natDegree hX1
  simp at this

private lemma ratFunc_aeval_X {k : Type u} [Field k] (f : k[X]) :
    Polynomial.aeval (RatFunc.X : RatFunc k) f = algebraMap k[X] (RatFunc k) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

private lemma ratFunc_X_transcendental (k : Type u) [Field k] :
    ¬ IsAlgebraic k (RatFunc.X : RatFunc k) := by
  rintro ⟨f, hf0, hfeval⟩
  rw [ratFunc_aeval_X] at hfeval
  exact hf0 (RatFunc.algebraMap_injective k (by simpa using hfeval))

private lemma ratFunc_isCurveFunctionField (k : Type u) [Field k] :
    OMA.S_mo_477358.IsCurveFunctionField k (RatFunc k) := by
  refine ⟨?_, RatFunc.X, ratFunc_X_transcendental k, ?_, ?_⟩
  · -- k is algebraically closed in RatFunc k
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · obtain ⟨f, hf0, hfx⟩ := hx
      set p := x.num
      set q := x.denom
      have hp0 : p ≠ 0 := RatFunc.num_ne_zero hx0
      have hq0 : q ≠ 0 := RatFunc.denom_ne_zero x
      have hq_monic : q.Monic := RatFunc.monic_denom x
      have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom x
      have hx_eq : x = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q :=
        (RatFunc.num_div_denom x).symm
      -- Clear denominators in aeval (p/q) f = 0: ∑_{j=0}^d C(f_j) p^j q^{d-j} = 0
      set d := f.natDegree
      have hclear : (∑ j ∈ Finset.range (d + 1), C (f.coeff j) * p ^ j * q ^ (d - j)) = 0 := by
        apply RatFunc.algebraMap_injective k
        have hqK : algebraMap k[X] (RatFunc k) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
        rw [map_zero]
        have hmul : algebraMap k[X] (RatFunc k)
            (∑ j ∈ Finset.range (d + 1), C (f.coeff j) * p ^ j * q ^ (d - j)) =
            Polynomial.aeval x f * (algebraMap k[X] (RatFunc k) q) ^ d := by
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hcoeff : algebraMap k[X] (RatFunc k) (C (f.coeff j)) =
              algebraMap k (RatFunc k) (f.coeff j) := rfl
          have hpow : (algebraMap k[X] (RatFunc k) q) ^ d =
              (algebraMap k[X] (RatFunc k) q) ^ j * (algebraMap k[X] (RatFunc k) q) ^ (d - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjd]
          rw [hx_eq, div_pow, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, hcoeff, hpow]
          field_simp [hqK]
        rw [hmul, hfx, zero_mul]
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hfx hf0
        simp only [Polynomial.aeval_C] at hfx
        have hc0 : f.coeff 0 = 0 :=
            (injective_iff_map_eq_zero _).mp (algebraMap k (RatFunc k)).injective _ hfx
        exact hf0 (by rw [hc0]; exact C_0)
      -- Deduce q ∣ C(f.leadingCoeff) * p^d, hence IsUnit q, hence q = 1
      have hq_dvd : q ∣ C f.leadingCoeff * p ^ d := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hclear
        have hlc : C f.leadingCoeff * p ^ d =
            -(∑ j ∈ Finset.range d, C (f.coeff j) * p ^ j * q ^ (d - j)) :=
          eq_neg_of_add_eq_zero_right hclear
        rw [hlc]; apply dvd_neg.mpr
        refine Finset.dvd_sum fun j hj => ?_
        have hjd : 1 ≤ d - j := by have := Finset.mem_range.mp hj; omega
        exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      have hlc0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      have hq_dvd_pd : q ∣ p ^ d := by
        obtain ⟨r, hr⟩ := hq_dvd
        refine ⟨C f.leadingCoeff⁻¹ * r, ?_⟩
        calc p ^ d = C f.leadingCoeff⁻¹ * (C f.leadingCoeff * p ^ d) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc0, map_one, one_mul]
          _ = q * (C f.leadingCoeff⁻¹ * r) := by rw [hr]; ring
      have hq_unit : IsUnit q := (hcop.pow_left.symm).isUnit_of_dvd' (dvd_refl q) hq_dvd_pd
      have hq_eq1 : q = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hq_monic
          (Polynomial.natDegree_eq_zero_of_isUnit hq_unit)
      -- Now x = p in k[X], and f.comp p = 0; since d ≥ 1, p.natDegree = 0
      have hcomp : (∑ j ∈ Finset.range (d + 1), C (f.coeff j) * p ^ j) = 0 := by
        simpa [hq_eq1] using hclear
      have hp_deg : p.natDegree = 0 := by
        by_contra hpd
        have htop : (C f.leadingCoeff * p ^ d).natDegree = d * p.natDegree := by
          rw [Polynomial.natDegree_C_mul hlc0, Polynomial.natDegree_pow]
        rw [Finset.sum_range_succ] at hcomp
        have heq : C f.leadingCoeff * p ^ d =
            -(∑ j ∈ Finset.range d, C (f.coeff j) * p ^ j) :=
          eq_neg_of_add_eq_zero_right hcomp
        have hlt : (-(∑ j ∈ Finset.range d, C (f.coeff j) * p ^ j)).natDegree ≤
            (d - 1) * p.natDegree := by
          rw [Polynomial.natDegree_neg]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
          have hjd : j ≤ d - 1 := by have := Finset.mem_range.mp hj; omega
          by_cases hcj : f.coeff j = 0
          · simp [hcj]
          · rw [Polynomial.natDegree_C_mul hcj, Polynomial.natDegree_pow]
            exact Nat.mul_le_mul_right _ hjd
        rw [← heq, htop] at hlt
        have : d * p.natDegree ≤ (d - 1) * p.natDegree := hlt
        have h1 : (d - 1) * p.natDegree < d * p.natDegree :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      refine ⟨p.coeff 0, ?_⟩
      rw [hx_eq, hq_eq1, map_one,
          div_one]; conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg]
      exact (RatFunc.algebraMap_C (p.coeff 0)).symm
  · -- IntermediateField.adjoin k {RatFunc.X} = ⊤, so Module.Finite is trivial
    set F := IntermediateField.adjoin k ({(RatFunc.X : RatFunc k)} : Set (RatFunc k))
    have hpoly : ∀ p : k[X], algebraMap k[X] (RatFunc k) p ∈ F := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact F.add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]
        exact F.mul_mem (F.algebraMap_mem c)
          (F.pow_mem (IntermediateField.mem_adjoin_simple_self k RatFunc.X) n)
    have htop : ∀ r : RatFunc k, r ∈ F := fun r => by
      rw [← RatFunc.num_div_denom r]
      exact F.div_mem (hpoly r.num) (hpoly r.denom)
    refine ⟨⟨{1}, eq_top_iff.mpr fun r _ => ?_⟩⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨⟨r, htop r⟩, mul_one r⟩
  · -- IntermediateField.adjoin k {RatFunc.X} = ⊤, so Algebra.IsSeparable is trivial
    set F := IntermediateField.adjoin k ({(RatFunc.X : RatFunc k)} : Set (RatFunc k))
    have hpoly : ∀ p : k[X], algebraMap k[X] (RatFunc k) p ∈ F := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact F.add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]
        exact F.mul_mem (F.algebraMap_mem c)
          (F.pow_mem (IntermediateField.mem_adjoin_simple_self k RatFunc.X) n)
    have htop : ∀ r : RatFunc k, r ∈ F := fun r => by
      rw [← RatFunc.num_div_denom r]
      exact F.div_mem (hpoly r.num) (hpoly r.denom)
    exact ⟨fun r => by
      have hr_eval : Polynomial.aeval r (X - C (⟨r, htop r⟩ : F)) = 0 := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self r
      have hmin : minpoly F r = X - C (⟨r, htop r⟩ : F) :=
        (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C _)
          hr_eval (Polynomial.monic_X_sub_C _)).symm
      rw [IsSeparable, hmin]
      exact Polynomial.separable_X_sub_C⟩

private lemma leg_X_j_not_const (k : Type u) [Field k] [CharP k 3]
    [CharP (RatFunc k) 3] [(leg (RatFunc.X : RatFunc k)).IsElliptic] :
    (leg (RatFunc.X : RatFunc k)).j ∉ Set.range (algebraMap k (RatFunc k)) := by
  rintro ⟨c, hc⟩
  rw [leg_j (RatFunc.X : RatFunc k)] at hc
  have hden : (RatFunc.X : RatFunc k) ^ 2 * (RatFunc.X - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ratFunc_X_ne_zero k))
      (pow_ne_zero 2 (sub_ne_zero.mpr (ratFunc_X_ne_one k)))
  have heqK : algebraMap k (RatFunc k) c * (RatFunc.X ^ 2 * (RatFunc.X - 1) ^ 2) =
      (RatFunc.X ^ 2 - RatFunc.X + 1) ^ 3 := ((div_eq_iff hden).mp hc.symm).symm
  have heqP : (C c * (X ^ 2 * (X - 1) ^ 2) : k[X]) = (X ^ 2 - X + 1) ^ 3 := by
    apply RatFunc.algebraMap_injective k
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using heqK
  have hrhs : ((X ^ 2 - X + 1 : k[X]) ^ 3).natDegree = 6 := by
    rw [Polynomial.natDegree_pow]
    have : (X ^ 2 - X + 1 : k[X]).natDegree = 2 := by compute_degree!
    rw [this]
  have hlhs : (C c * (X ^ 2 * (X - 1) ^ 2) : k[X]).natDegree ≤ 4 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [Polynomial.natDegree_C_mul hc0]
      have : (X ^ 2 * (X - 1) ^ 2 : k[X]).natDegree = 4 := by
        have h1 : (X - 1 : k[X]).natDegree = 1 := by compute_degree!
        have h10 : (X - 1 : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) (pow_ne_zero 2 h10),
          Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X, h1]
      omega
  rw [heqP, hrhs] at hlhs; omega

/-- Quadratic automorphism extension: if `B` is a subfield of an algebraically closed field `Kbar`
algebraic over `B` of characteristic `3`, `u ∈ B`, `α^2 = u`, and `α ∉ B`, then there exists a
field automorphism `τ : Kbar ≃+* Kbar` fixing `B` pointwise and sending `α ↦ -α`. -/
private def FieldCopy (X : Type u) : Type u := X

private lemma exists_quad_aut {Kbar : Type u} [Field Kbar] [IsAlgClosed Kbar]
    (B : Subfield Kbar) (halg : Algebra.IsAlgebraic B Kbar)
    {u α : Kbar} (huB : u ∈ B) (hα2 : α ^ 2 = u) (hαB : α ∉ B) :
    ∃ τ : Kbar ≃+* Kbar, (∀ b ∈ B, τ b = b) ∧ τ α = -α := by
  set uB : B := ⟨u, huB⟩
  set p : B[X] := X ^ 2 - C uB
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C uB (by omega)
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hp_irred : Irreducible p := by
    refine ⟨Polynomial.not_isUnit_of_natDegree_pos p (by omega), fun q r hqr => ?_⟩
    by_contra hnu; push Not at hnu
    have hq0 : q ≠ 0 := fun h => hp_monic.ne_zero (by simp [hqr, h])
    have hr0 : r ≠ 0 := fun h => hp_monic.ne_zero (by simp [hqr, h])
    have hqd : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hnu.1)
    have hrd : 0 < r.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hr0 hnu.2)
    have hsum := (congrArg Polynomial.natDegree hqr).trans (Polynomial.natDegree_mul hq0 hr0)
    rw [hp_deg] at hsum
    have hq1 : q.natDegree = 1 := by omega
    set c : B := -q.coeff 0 / q.coeff 1
    have hq1_ne : q.coeff 1 ≠ 0 := by
      rw [← hq1]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hqc : q.eval c = 0 := by
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hq1)]
      simp [c]; field_simp [hq1_ne]; ring
    have hpc : p.eval c = 0 := by rw [hqr, Polynomial.eval_mul, hqc, zero_mul]
    have hroot : c ^ 2 = uB := sub_eq_zero.mp (by simpa [p] using hpc)
    have hrootK : (c : Kbar) ^ 2 = α ^ 2 := by rw [hα2]; exact congrArg Subtype.val hroot
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrootK with h | h
    · exact hαB (h ▸ c.2)
    · exact hαB ((neg_eq_iff_eq_neg.mp h.symm) ▸ B.neg_mem c.2)
  have hα_root : Polynomial.aeval α p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr hα2
  have hnα_root : Polynomial.aeval (-α) p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq]
    exact sub_eq_zero.mpr hα2
  have hα_int : IsIntegral B α := ⟨p, hp_monic, hα_root⟩
  have hnα_int : IsIntegral B (-α) := ⟨p, hp_monic, hnα_root⟩
  have hmin1 : minpoly B α = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irred hα_root hp_monic).symm
  set F₁ := IntermediateField.adjoin B ({α} : Set Kbar)
  let e1 : AdjoinRoot (minpoly B α) ≃ₐ[B] F₁ :=
    IntermediateField.adjoinRootEquivAdjoin B hα_int
  have hnα_min : Polynomial.aeval (-α) (minpoly B α) = 0 := by rw [hmin1]; exact hnα_root
  let lift2 : AdjoinRoot (minpoly B α) →ₐ[B] Kbar :=
    AdjoinRoot.liftAlgHom (minpoly B α) (Algebra.ofId B Kbar) (-α) hnα_min
  let σ₀ : F₁ →ₐ[B] Kbar := lift2.comp e1.symm.toAlgHom
  have hσ₀_gen : σ₀ (IntermediateField.AdjoinSimple.gen B α) = -α := by
    have h1 : e1.symm (IntermediateField.AdjoinSimple.gen B α) = AdjoinRoot.root (minpoly B α) :=
      e1.injective (by
        simp only [AlgEquiv.apply_symm_apply, e1]
        exact (IntermediateField.adjoinRootEquivAdjoin_apply_root B hα_int).symm)
    change lift2 (e1.symm (IntermediateField.AdjoinSimple.gen B α)) = -α
    rw [h1]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσ₀_B : ∀ b : B, σ₀ (algebraMap B F₁ b) = (b : Kbar) := fun b => σ₀.commutes b
  have halg₁ : Algebra.IsAlgebraic F₁ Kbar := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq0, hqx⟩ := halg.isAlgebraic x
    refine ⟨q.map (algebraMap B F₁), Polynomial.map_ne_zero hq0, ?_⟩
    simpa [Polynomial.aeval_map_algebraMap] using hqx
  have icl1 : IsAlgClosure F₁ Kbar := { isAlgClosed := inferInstance, isAlgebraic := halg₁ }
  let fK' : Field (FieldCopy Kbar) := (inferInstance : Field Kbar)
  let cK' : IsAlgClosed (FieldCopy Kbar) := (inferInstance : IsAlgClosed Kbar)
  let alg' : Algebra F₁ (FieldCopy Kbar) := RingHom.toAlgebra σ₀.toRingHom
  have halg' : Algebra.IsAlgebraic F₁ (FieldCopy Kbar) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq0, hqx⟩ := halg.isAlgebraic (x : Kbar)
    refine ⟨q.map (algebraMap B F₁), Polynomial.map_ne_zero hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap F₁ (FieldCopy Kbar)).comp (algebraMap B F₁) = algebraMap B Kbar := by
      ext b; exact hσ₀_B b
    exact hcomp.symm ▸ hqx
  have icl2 : IsAlgClosure F₁ (FieldCopy Kbar) :=
    { isAlgClosed := cK', isAlgebraic := halg' }
  let τ : Kbar ≃ₐ[F₁] FieldCopy Kbar := IsAlgClosure.equiv F₁ Kbar (FieldCopy Kbar)
  let τr : Kbar ≃+* Kbar := τ.toRingEquiv
  refine ⟨τr, ?_, ?_⟩
  · intro b hb
    exact (τ.commutes (algebraMap B F₁ ⟨b, hb⟩)).trans (hσ₀_B ⟨b, hb⟩)
  · exact (τ.commutes (IntermediateField.AdjoinSimple.gen B α)).trans hσ₀_gen

/-- Packed state of level `m` of the 2-isogeny quadratic valuation tower. -/
private structure TowerStep {Kbar : Type u} [Field Kbar] (ua : ℕ → Kbar × Kbar) (m : ℕ) where
  E : Subfield Kbar
  w : DVal E
  hu_mem : (ua (m + 1)).1 ∈ E
  hvu : w.v ⟨(ua (m + 1)).1, hu_mem⟩ = ((if m = 0 then -1 else 1 : ℤ) : WithTop ℤ)
  ha_val : 2 ≤ m → ∃ ha : (ua m).2 ∈ E, w.v ⟨(ua m).2, ha⟩ = ((1 : ℤ) : WithTop ℤ)

/-- Given `k ≃+* ZMod 3`, `K = RatFunc k`, `t = RatFunc.X`, `Kbar = AlgebraicClosure K`,
`i^2 = -1`, and `a₀^4 = algebraMap K Kbar t`, constructs the subfield `E₀ = F_9(a₀) ≤ Kbar`
containing `K`, `i`, and `a₀`, together with the `(a₀ - i)`-adic discrete valuation `w₀ : DVal E₀`
satisfying `w₀(a₀ / (1 + a₀^2)) = -1`. -/
private lemma exists_base_dval {k : Type u} [Field k] (hk_equiv : ZMod 3 ≃+* k)
    {Kbar : Type u} [Field Kbar] [CharP Kbar 3] [Algebra (RatFunc k) Kbar]
    [Algebra k Kbar] [IsScalarTower k (RatFunc k) Kbar]
    (hKbar_inj : Function.Injective (algebraMap (RatFunc k) Kbar))
    {i a₀ : Kbar} (hi : i ^ 2 = -1)
    (ha₀4 : a₀ ^ 4 = algebraMap (RatFunc k) Kbar RatFunc.X) :
    ∃ (E₀ : Subfield Kbar) (w₀ : DVal E₀),
      i ∈ E₀ ∧ a₀ ∈ E₀ ∧
      (∀ r : RatFunc k, algebraMap (RatFunc k) Kbar r ∈ E₀) ∧
      ∃ hu1 : a₀ / (1 + a₀ ^ 2) ∈ E₀,
        w₀.v ⟨a₀ / (1 + a₀ ^ 2), hu1⟩ = ((-1 : ℤ) : WithTop ℤ) := by
  have hi0 : i ≠ 0 := fun h => by simp [h] at hi
  have hk_inj : Function.Injective (algebraMap k Kbar) := by
    rw [IsScalarTower.algebraMap_eq k (RatFunc k) Kbar]
    exact hKbar_inj.comp (algebraMap k (RatFunc k)).injective
  have hno_sq : ∀ x y : k, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have hz : (hk_equiv.symm x) ^ 2 + (hk_equiv.symm y) ^ 2 = 0 := by
      simpa using congrArg hk_equiv.symm hxy
    have h3sq : ∀ a : ZMod 3, a ≠ 0 → a ^ 2 = 1 := by
      intro a ha; fin_cases a
      · exact absurd rfl ha
      · exact one_pow 2
      · change ((2 : ZMod 3) ^ 2) = 1
        calc (2 : ZMod 3) ^ 2 = 1 + (3 : ℕ) := by norm_num
          _ = 1 := by rw [CharP.cast_eq_zero (ZMod 3) 3, add_zero]
    have h3 : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · exact ⟨ha, hb⟩
        · rw [ha, h3sq b hb] at h; norm_num at h
      · by_cases hb : b = 0
        · rw [h3sq a ha, hb] at h; norm_num at h
        · rw [h3sq a ha, h3sq b hb] at h
          have h2 : (2 : ZMod 3) = 0 := by linear_combination h
          have h1 : (1 : ZMod 3) = 0 := by
            calc (1 : ZMod 3) = 2 * 2 - (3 : ℕ) := by norm_num
              _ = 0 := by rw [h2, CharP.cast_eq_zero (ZMod 3) 3]; norm_num
          exact absurd h1 one_ne_zero
    obtain ⟨ha, hb⟩ := h3 _ _ hz
    exact ⟨hk_equiv.symm.injective (by simpa using ha),
      hk_equiv.symm.injective (by simpa using hb)⟩
  let F9 : Subfield Kbar :=
    { carrier := {z : Kbar | ∃ x y : k, z = algebraMap k Kbar x + algebraMap k Kbar y * i}
      mul_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ * x₂ - y₁ * y₂, x₁ * y₂ + y₁ * x₂, ?_⟩
        simp only [map_sub, map_add, map_mul]
        calc (algebraMap k Kbar x₁ + algebraMap k Kbar y₁ * i) *
              (algebraMap k Kbar x₂ + algebraMap k Kbar y₂ * i)
            = algebraMap k Kbar x₁ * algebraMap k Kbar x₂ +
                algebraMap k Kbar y₁ * algebraMap k Kbar y₂ * i ^ 2 +
                (algebraMap k Kbar x₁ * algebraMap k Kbar y₂ +
                  algebraMap k Kbar y₁ * algebraMap k Kbar x₂) * i := by ring
          _ = _ := by rw [hi]; ring
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        exact ⟨x₁ + x₂, y₁ + y₂, by simp only [map_add]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨x, y, rfl⟩
        exact ⟨-x, -y, by simp only [map_neg]; ring⟩
      inv_mem' := by
        rintro z ⟨x, y, rfl⟩
        by_cases hz : algebraMap k Kbar x + algebraMap k Kbar y * i = 0
        · rw [hz, inv_zero]; exact ⟨0, 0, by simp⟩
        · set d : k := x ^ 2 + y ^ 2
          have hd0 : d ≠ 0 := fun hd => by
            obtain ⟨rfl, rfl⟩ := hno_sq x y hd
            simp at hz
          have hdK : algebraMap k Kbar d ≠ 0 := fun h =>
            hd0 ((injective_iff_map_eq_zero _).mp hk_inj _ h)
          refine ⟨x / d, -y / d, ?_⟩
          apply mul_left_cancel₀ hz; rw [mul_inv_cancel₀ hz]
          simp only [map_div₀, map_neg]
          have hnum : (algebraMap k Kbar x + algebraMap k Kbar y * i) *
              (algebraMap k Kbar x - algebraMap k Kbar y * i) = algebraMap k Kbar d := by
            simp only [d, map_add, map_pow]
            calc (algebraMap k Kbar x + algebraMap k Kbar y * i) *
                  (algebraMap k Kbar x - algebraMap k Kbar y * i)
                = (algebraMap k Kbar x) ^ 2 - (algebraMap k Kbar y) ^ 2 * i ^ 2 := by ring
              _ = _ := by rw [hi]; ring
          symm
          calc (algebraMap k Kbar x + algebraMap k Kbar y * i) *
                (algebraMap k Kbar x / algebraMap k Kbar d +
                  -algebraMap k Kbar y / algebraMap k Kbar d * i)
              = (algebraMap k Kbar x + algebraMap k Kbar y * i) *
                  (algebraMap k Kbar x - algebraMap k Kbar y * i) / algebraMap k Kbar d := by ring
            _ = algebraMap k Kbar d / algebraMap k Kbar d := by rw [hnum]
            _ = 1 := div_self hdK }
  have ha₀_trans : ¬ IsAlgebraic F9 a₀ := by
    rintro ⟨p, hp0, hpa⟩
    let reC : F9 → k := fun z => z.2.choose
    let imC : F9 → k := fun z => z.2.choose_spec.choose
    have hre_im : ∀ z : F9, (z : Kbar) =
        algebraMap k Kbar (reC z) + algebraMap k Kbar (imC z) * i :=
      fun z => z.2.choose_spec.choose_spec
    let d := p.natDegree
    let A : k[X] := ∑ j ∈ Finset.range (d + 1), C (reC (p.coeff j)) * X ^ j
    let B : k[X] := ∑ j ∈ Finset.range (d + 1), C (imC (p.coeff j)) * X ^ j
    have heval_AB : Polynomial.aeval a₀ A + Polynomial.aeval a₀ B * i = 0 := by
      have hA : Polynomial.aeval a₀ A =
          ∑ j ∈ Finset.range (d + 1), algebraMap k Kbar (reC (p.coeff j)) * a₀ ^ j := by
        simp [A]
      have hB : Polynomial.aeval a₀ B =
          ∑ j ∈ Finset.range (d + 1), algebraMap k Kbar (imC (p.coeff j)) * a₀ ^ j := by
        simp [B]
      rw [hA, hB, Finset.sum_mul, ← Finset.sum_add_distrib, ← hpa,
        Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      change _ = (p.coeff j : Kbar) * a₀ ^ j
      rw [hre_im (p.coeff j)]; ring
    let q : k[X] := A ^ 2 + B ^ 2
    have hqa : Polynomial.aeval a₀ q = 0 := by
      simp only [q, map_add, map_pow]
      calc (Polynomial.aeval a₀ A) ^ 2 + (Polynomial.aeval a₀ B) ^ 2
          = (Polynomial.aeval a₀ A) ^ 2 - (Polynomial.aeval a₀ B) ^ 2 * i ^ 2 := by rw [hi]; ring
        _ = (Polynomial.aeval a₀ A + Polynomial.aeval a₀ B * i) *
              (Polynomial.aeval a₀ A - Polynomial.aeval a₀ B * i) := by ring
        _ = 0 := by rw [heval_AB, zero_mul]
    have hq0 : q ≠ 0 := by
      have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hcoeffA : A.coeff d = reC (p.coeff d) := by
        simp [A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hcoeffB : B.coeff d = imC (p.coeff d) := by
        simp [B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hdegA : A.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hdegB : B.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hsq_c : ∀ P : k[X], P.natDegree ≤ d → (P ^ 2).coeff (2 * d) = (P.coeff d) ^ 2 := by
        intro P hPd
        rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_eq_single d]
        · rw [show 2 * d - d = d from by omega, sq]
        · intro j _ hjd
          rcases lt_or_gt_of_ne hjd with hlt | hgt
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (show P.natDegree < 2 * d - j from by omega), mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPd hgt), zero_mul]
        · intro hd'; exact absurd (Finset.mem_range.mpr (by omega)) hd'
      intro hqz
      have hc2d : (reC (p.coeff d)) ^ 2 + (imC (p.coeff d)) ^ 2 = 0 := by
        rw [← hcoeffA, ← hcoeffB, ← hsq_c A hdegA, ← hsq_c B hdegB, ← Polynomial.coeff_add,
          show A ^ 2 + B ^ 2 = q from rfl, hqz, Polynomial.coeff_zero]
      obtain ⟨hr, him⟩ := hno_sq _ _ hc2d
      apply hlc; ext; change (p.coeff d : Kbar) = 0
      rw [hre_im, hr, him]; simp
    have hnorm2 : ∀ {z : Kbar} {r : k[X]}, r ≠ 0 → Polynomial.aeval z r = 0 →
        ∃ r' : k[X], r' ≠ 0 ∧ Polynomial.aeval (z ^ 2) r' = 0 := by
      intro z r hr0 hrz
      let m := r.natDegree
      let rE : k[X] := ∑ j ∈ Finset.range (m + 1), C (r.coeff (2 * j)) * X ^ j
      let rO : k[X] := ∑ j ∈ Finset.range (m + 1), C (r.coeff (2 * j + 1)) * X ^ j
      have hc_comp2 : ∀ (f : ℕ → k) (n : ℕ),
          ((∑ j ∈ Finset.range (m + 1), C (f j) * X ^ j).comp (X ^ 2)).coeff n =
            ∑ j ∈ Finset.range (m + 1), if n = 2 * j then f j else 0 := fun f n => by
        rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, mul_comm 2 j, Polynomial.coeff_C_mul_X_pow]
      have hdecomp : r = rE.comp (X ^ 2) + X * rO.comp (X ^ 2) := by
        ext n
        dsimp only [rE, rO]
        rw [Polynomial.coeff_add, hc_comp2 (fun j => r.coeff (2 * j))]
        cases n with
        | zero =>
          rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero,
            Finset.sum_eq_single 0 (fun j _ hj => if_neg (by omega))
              (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl]
        | succ n =>
          rw [Polynomial.coeff_X_mul, hc_comp2 (fun j => r.coeff (2 * j + 1))]
          rcases Nat.even_or_odd' (n + 1) with ⟨j, hev | hodd⟩
          · rw [hev, Finset.sum_eq_zero (s := Finset.range (m + 1))
              (fun x _ => if_neg (by omega : n ≠ 2 * x)), add_zero]
            by_cases hjm : j ≤ m
            · rw [Finset.sum_eq_single j (fun x _ hx => if_neg (by omega))
                (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show m < 2 * j from by omega),
                Finset.sum_eq_zero fun x hx =>
                  if_neg (by have := Finset.mem_range.mp hx; omega)]
          · have hn2 : n = 2 * j := by omega
            rw [hodd, hn2, Finset.sum_eq_zero fun x _ => if_neg (by omega : 2 * j + 1 ≠ 2 * x),
              zero_add]
            by_cases hjm : j ≤ m
            · rw [Finset.sum_eq_single j (fun x _ hx => if_neg (by omega))
                (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show m < 2 * j + 1 from by omega),
                Finset.sum_eq_zero fun x hx =>
                  if_neg (by have := Finset.mem_range.mp hx; omega)]
      let r' : k[X] := rE ^ 2 - X * rO ^ 2
      have hcomp_r' : r'.comp (X ^ 2) = r * r.comp (-X) := by
        have hneg : r.comp (-X) = rE.comp (X ^ 2) - X * rO.comp (X ^ 2) := by
          conv_lhs => rw [hdecomp]
          simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.comp_assoc]
          ring
        rw [hneg]; conv_rhs => rw [hdecomp]
        simp only [r', Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
          Polynomial.X_comp]
        ring
      have hr'0 : r' ≠ 0 := fun h0 => by
        rw [h0, Polynomial.zero_comp] at hcomp_r'
        have hrneg0 : r.comp (-X) ≠ 0 := fun hn => hr0 (by
          have := congrArg (fun P : k[X] => P.comp (-X)) hn
          simpa [Polynomial.comp_assoc] using this)
        exact mul_ne_zero hr0 hrneg0 hcomp_r'.symm
      have hr'z : Polynomial.aeval (z ^ 2) r' = 0 := by
        have : Polynomial.aeval z (r'.comp (X ^ 2)) = Polynomial.aeval (z ^ 2) r' := by
          rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
        rw [← this, hcomp_r', map_mul, hrz, zero_mul]
      exact ⟨r', hr'0, hr'z⟩
    obtain ⟨q₁, hq₁0, hq₁a⟩ := hnorm2 hq0 hqa
    obtain ⟨q₂, hq₂0, hq₂a⟩ := hnorm2 hq₁0 hq₁a
    rw [show (a₀ ^ 2) ^ 2 = algebraMap (RatFunc k) Kbar RatFunc.X from by
      rw [← pow_mul]; exact ha₀4] at hq₂a
    apply ratFunc_X_transcendental k
    refine ⟨q₂, hq₂0, hKbar_inj ?_⟩
    rw [map_zero, ← hq₂a, Polynomial.aeval_algebraMap_apply]
  let ev0 : F9[X] →+* Kbar := (Polynomial.aeval (R := F9) a₀).toRingHom
  have hev0_inj : ∀ p : F9[X], p ≠ 0 → ev0 p ≠ 0 := fun p hp h0 => ha₀_trans ⟨p, hp, h0⟩
  have hev0_finj : Function.Injective ev0 := fun p q hpq =>
    sub_eq_zero.mp (Classical.byContradiction fun hne =>
      hev0_inj (p - q) hne (by rw [map_sub, hpq, sub_self]))
  let ι₀ : RatFunc F9 →+* Kbar := IsFractionRing.lift (g := ev0) hev0_finj
  have hι₀_poly : ∀ p : F9[X], ι₀ (algebraMap F9[X] (RatFunc F9) p) = Polynomial.aeval a₀ p :=
    fun p => IsFractionRing.lift_algebraMap _ p
  let E₀ : Subfield Kbar := ι₀.fieldRange
  let e₀ : RatFunc F9 ≃+* E₀ := RingEquiv.ofBijective ι₀.rangeRestrict
    ⟨fun x y h => ι₀.injective (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let iF9 : F9 := ⟨i, ⟨0, 1, by simp⟩⟩
  let wR : DVal (RatFunc F9) := ratFuncRootDVal iF9
  let w₀ : DVal E₀ :=
    { v := fun z => wR.v (e₀.symm z)
      v_zero := by simp [wR.v_zero]
      v_ne_top := fun hz => wR.v_ne_top (fun h => hz (e₀.symm.injective (by simpa using h)))
      v_one := by simp [wR.v_one]
      v_neg := fun z => by simp [wR.v_neg]
      v_mul := fun x y => by simp [wR.v_mul]
      v_add := fun x y => by simp [wR.v_add] }
  have he₀_symm : ∀ r : RatFunc F9, e₀.symm ⟨ι₀ r, ⟨r, rfl⟩⟩ = r := fun r =>
    e₀.injective (by rw [RingEquiv.apply_symm_apply]; rfl)
  have hi_mem0 : i ∈ E₀ :=
    ⟨algebraMap F9[X] (RatFunc F9) (C iF9), by rw [hι₀_poly, Polynomial.aeval_C]; rfl⟩
  have ha₀_mem0 : a₀ ∈ E₀ :=
    ⟨algebraMap F9[X] (RatFunc F9) X, by rw [hι₀_poly, Polynomial.aeval_X]⟩
  have hK_le_E₀ : ∀ r : RatFunc k, algebraMap (RatFunc k) Kbar r ∈ E₀ := by
    have hpoly : ∀ p : k[X], algebraMap (RatFunc k) Kbar (algebraMap k[X] (RatFunc k) p) ∈ E₀ := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp only [map_add]; exact E₀.add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, map_mul, map_pow]
        have hc0 : algebraMap (RatFunc k) Kbar (algebraMap k (RatFunc k) c) ∈ E₀ :=
          ⟨algebraMap F9[X] (RatFunc F9) (C (⟨algebraMap k Kbar c, ⟨c, 0, by simp⟩⟩ : F9)), by
            rw [hι₀_poly, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply]; rfl⟩
        have ht_mem : algebraMap (RatFunc k) Kbar RatFunc.X ∈ E₀ :=
          ha₀4 ▸ E₀.pow_mem ha₀_mem0 4
        exact E₀.mul_mem hc0 (E₀.pow_mem ht_mem n)
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact E₀.div_mem (hpoly r.num) (hpoly r.denom)
  have hu1_mem0 : a₀ / (1 + a₀ ^ 2) ∈ E₀ :=
    E₀.div_mem ha₀_mem0 (E₀.add_mem E₀.one_mem (E₀.pow_mem ha₀_mem0 2))
  have hvu1_0 : w₀.v ⟨a₀ / (1 + a₀ ^ 2), hu1_mem0⟩ = ((-1 : ℤ) : WithTop ℤ) := by
    have hva0 : w₀.v ⟨a₀, ha₀_mem0⟩ = ((0 : ℤ) : WithTop ℤ) := by
      have hmem : (⟨a₀, ha₀_mem0⟩ : E₀) =
          ⟨ι₀ (algebraMap F9[X] (RatFunc F9) X), ⟨_, rfl⟩⟩ := by
        ext; exact (hι₀_poly X).trans (Polynomial.aeval_X a₀) |>.symm
      rw [hmem]; change wR.v _ = _; rw [he₀_symm]
      exact ratFuncDVal_const_zero iF9 (by
        rw [Polynomial.eval_X]; exact fun h => hi0 (congrArg Subtype.val h))
    have hv1u0 : w₀.v ⟨1 + a₀ ^ 2, E₀.add_mem E₀.one_mem (E₀.pow_mem ha₀_mem0 2)⟩ =
        ((1 : ℤ) : WithTop ℤ) := by
      have hfac : (⟨1 + a₀ ^ 2, E₀.add_mem E₀.one_mem (E₀.pow_mem ha₀_mem0 2)⟩ : E₀) =
          ⟨a₀ - i, E₀.sub_mem ha₀_mem0 hi_mem0⟩ * ⟨a₀ + i, E₀.add_mem ha₀_mem0 hi_mem0⟩ := by
        ext; push_cast
        calc 1 + a₀ ^ 2 = a₀ ^ 2 - i ^ 2 := by rw [hi]; ring
          _ = (a₀ - i) * (a₀ + i) := by ring
      have hv_mi : w₀.v ⟨a₀ - i, E₀.sub_mem ha₀_mem0 hi_mem0⟩ = ((1 : ℤ) : WithTop ℤ) := by
        have hmem : (⟨a₀ - i, E₀.sub_mem ha₀_mem0 hi_mem0⟩ : E₀) =
            ⟨ι₀ (algebraMap F9[X] (RatFunc F9) (X - C iF9)), ⟨_, rfl⟩⟩ := by
          refine Subtype.ext ?_
          have hp := hι₀_poly (X - C iF9)
          rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C] at hp
          exact hp.symm
        rw [hmem]; change wR.v _ = _; rw [he₀_symm]
        exact ratFuncDVal_X_sub_C iF9
      have hv_pi : w₀.v ⟨a₀ + i, E₀.add_mem ha₀_mem0 hi_mem0⟩ = ((0 : ℤ) : WithTop ℤ) := by
        have hmem : (⟨a₀ + i, E₀.add_mem ha₀_mem0 hi_mem0⟩ : E₀) =
            ⟨ι₀ (algebraMap F9[X] (RatFunc F9) (X + C iF9)), ⟨_, rfl⟩⟩ := by
          refine Subtype.ext ?_
          have hp := hι₀_poly (X + C iF9)
          rw [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_X,
            Polynomial.eval₂_C] at hp
          exact hp.symm
        rw [hmem]; change wR.v _ = _; rw [he₀_symm]
        refine ratFuncDVal_const_zero iF9 ?_
        rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        intro h
        have hii : i + i = 0 := congrArg Subtype.val h
        have h2i : (2 : Kbar) * i = 0 := by linear_combination hii
        exact (mul_eq_zero.mp h2i).elim two_ne_zero hi0
      rw [hfac, w₀.v_mul, hv_mi, hv_pi, ← WithTop.coe_add]; rfl
    have hdiv : (⟨a₀ / (1 + a₀ ^ 2), hu1_mem0⟩ : E₀) =
        ⟨a₀, ha₀_mem0⟩ / ⟨1 + a₀ ^ 2, E₀.add_mem E₀.one_mem (E₀.pow_mem ha₀_mem0 2)⟩ := by
      ext; rfl
    rw [hdiv, w₀.v_div_coe hva0 hv1u0]; rfl
  exact ⟨E₀, w₀, hi_mem0, ha₀_mem0, hK_le_E₀, hu1_mem0, hvu1_0⟩

/-- Build the inductive valuation tower `E_m` along `ua`. -/
private noncomputable def buildTower
    {Kbar : Type u} [Field Kbar] [CharP Kbar 3]
    (E₀ : Subfield Kbar) (w₀ : DVal E₀)
    (ua : ℕ → Kbar × Kbar)
    (ha_sq : ∀ m, (ua m).2 ^ 2 = (ua m).1)
    (hu_succ : ∀ m, (ua (m + 1)).1 = (ua m).2 / (1 + (ua m).1))
    (hu1_mem0 : (ua 1).1 ∈ E₀)
    (hvu1_0 : w₀.v ⟨(ua 1).1, hu1_mem0⟩ = ((-1 : ℤ) : WithTop ℤ)) :
    ∀ m : ℕ, TowerStep ua m := fun m =>
  Nat.rec
    { E := E₀
      w := w₀
      hu_mem := hu1_mem0
      hvu := hvu1_0
      ha_val := fun h => absurd h (Nat.not_succ_le_zero 1) }
    (fun m st =>
      let em : ℤ := if m = 0 then -1 else 1
      have hem : em = 1 ∨ em = -1 := by by_cases hm : m = 0 <;> simp [em, hm]
      have hvu' : st.w.v ⟨(ua (m + 1)).1, st.hu_mem⟩ = (em : ℤ) := st.hvu
      have hasq' : (ua (m + 1)).2 ^ 2 = ((⟨(ua (m + 1)).1, st.hu_mem⟩ : st.E) : Kbar) :=
        ha_sq (m + 1)
      let E' := quadSubfield st.E st.w hem hvu' hasq'
      let w' := quadDVal st.E st.w hem hvu' hasq'
      have ha_m : (ua (m + 1)).2 ∈ E' := quadSubfield_mem_a st.E st.w hem hvu' hasq'
      have hu_m : (ua (m + 1)).1 ∈ E' := quadSubfield_le st.E st.w hem hvu' hasq' st.hu_mem
      have hva' : w'.v ⟨(ua (m + 1)).2, ha_m⟩ = (em : ℤ) :=
        quadDVal_a st.E st.w hem hvu' hasq'
      have hvu2 : w'.v ⟨(ua (m + 1)).1, hu_m⟩ = ((2 * em : ℤ) : WithTop ℤ) := by
        have hcoe := quadDVal_coe st.E st.w hem hvu' hasq' ⟨(ua (m + 1)).1, st.hu_mem⟩
        have heq : (⟨(ua (m + 1)).1, hu_m⟩ : E') =
            ⟨(ua (m + 1)).1, quadSubfield_le st.E st.w hem hvu' hasq' st.hu_mem⟩ := rfl
        rw [heq, hcoe, hvu']; rfl
      have h1u_m : 1 + (ua (m + 1)).1 ∈ E' := E'.add_mem E'.one_mem hu_m
      have hu2_m : (ua (m + 2)).1 ∈ E' := by
        rw [hu_succ (m + 1)]; exact E'.div_mem ha_m h1u_m
      have hvu_next : w'.v ⟨(ua (m + 2)).1, hu2_m⟩ = ((1 : ℤ) : WithTop ℤ) := by
        have hdiv : (⟨(ua (m + 2)).1, hu2_m⟩ : E') =
            ⟨(ua (m + 1)).2, ha_m⟩ / ⟨1 + (ua (m + 1)).1, h1u_m⟩ := by
          ext; exact hu_succ (m + 1)
        rw [hdiv]
        by_cases hm0 : m = 0
        · have hem1 : em = -1 := by simp [em, hm0]
          have hv1u : w'.v ⟨1 + (ua (m + 1)).1, h1u_m⟩ = ((-2 : ℤ) : WithTop ℤ) := by
            have hadd : (⟨1 + (ua (m + 1)).1, h1u_m⟩ : E') =
                ⟨(ua (m + 1)).1, hu_m⟩ + 1 := by ext; change _ = _ + 1; ring
            rw [hadd, w'.v_add_eq_left (by
              rw [hvu2, w'.v_one, hem1]; exact WithTop.coe_lt_coe.mpr (by omega)), hvu2, hem1]
            rfl
          rw [w'.v_div_coe (hva'.trans (by rw [hem1])) hv1u]; rfl
        · have hem1 : em = 1 := by simp [em, hm0]
          have hv1u : w'.v ⟨1 + (ua (m + 1)).1, h1u_m⟩ = ((0 : ℤ) : WithTop ℤ) := by
            have hadd : (⟨1 + (ua (m + 1)).1, h1u_m⟩ : E') =
                1 + ⟨(ua (m + 1)).1, hu_m⟩ := rfl
            rw [hadd, w'.v_add_eq_left (by
              rw [w'.v_one, hvu2, hem1]; exact WithTop.coe_lt_coe.mpr (by omega)), w'.v_one]
          rw [w'.v_div_coe (hva'.trans (by rw [hem1])) hv1u]; rfl
      { E := E'
        w := w'
        hu_mem := hu2_m
        hvu := by
          have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
          simp only [if_neg hne]; exact hvu_next
        ha_val := fun _ => by
          refine ⟨ha_m, hva'.trans ?_⟩
          by_cases hm0 : m = 0
          · omega
          · simp [em, hm0] }) m

/-- Adjoining an integral element `z` to a subfield `L ≥ E₀` preserves a finite upper bound on the
size of any `E₀`-linearly independent family in `L`. -/
private lemma subfield_adjoin_bound
    {Kbar : Type u} [Field Kbar]
    (E₀ L : Subfield Kbar) (hL : E₀ ≤ L) (n : ℕ)
    (hbound : ∀ (m : ℕ) (v : Fin m → Kbar), (∀ j, v j ∈ L) →
      (∀ c : Fin m → E₀, (∑ j, (c j : Kbar) * v j) = 0 → ∀ j, c j = 0) → m ≤ n)
    {z : Kbar} (hz : IsIntegral L z) :
    ∃ (L' : Subfield Kbar) (n' : ℕ), L ≤ L' ∧ z ∈ L' ∧
      (∀ (m : ℕ) (v : Fin m → Kbar), (∀ j, v j ∈ L') →
        (∀ c : Fin m → E₀, (∑ j, (c j : Kbar) * v j) = 0 → ∀ j, c j = 0) → m ≤ n') := by
  let Fz : IntermediateField L Kbar := IntermediateField.adjoin L ({z} : Set Kbar)
  let pb := IntermediateField.adjoin.powerBasis hz
  let d := pb.dim
  have hspan : ∀ w ∈ Fz.toSubfield, ∃ cf : Fin d → L,
      w = ∑ i : Fin d, (cf i : Kbar) * (pb.basis i : Kbar) := fun w hw => by
    refine ⟨fun i => pb.basis.repr ⟨w, hw⟩ i, ?_⟩
    let wF : Fz := ⟨w, hw⟩
    have hval : w = ((∑ i : Fin d, pb.basis.repr wF i • pb.basis i : Fz) : Kbar) :=
      (congrArg Subtype.val (pb.basis.sum_repr wF)).symm
    refine hval.trans ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hind : ∀ (k : ℕ) (e : Fin k → Kbar) (s : ℕ) (u : Fin s → Kbar),
      (∀ j, ∃ cf : Fin k → L, u j = ∑ i, (cf i : Kbar) * e i) →
      n * k < s →
      ∃ c : Fin s → E₀, (∃ j, c j ≠ 0) ∧ (∑ j, (c j : Kbar) * u j) = 0 := by
    intro k; induction k with
    | zero =>
      intro e s u hcf hlt
      have hs0 : 0 < s := by omega
      have hu0 : ∀ j, u j = 0 := fun j => by obtain ⟨cf, h⟩ := hcf j; simpa using h
      exact ⟨fun j => if j = ⟨0, hs0⟩ then 1 else 0, ⟨⟨0, hs0⟩, by simp⟩, by simp [hu0]⟩
    | succ k ihk =>
      intro e s u hcf hlt
      choose cf hcf_eq using hcf
      let indep : Finset (Fin s) → Prop := fun A =>
        ∀ c : A → E₀,
          (∑ j : A, (c j : Kbar) * (cf j.1 (Fin.last k) : Kbar)) = 0 → ∀ j, c j = 0
      have hemp : indep ∅ := fun _ _ j => (Finset.notMem_empty j.1 j.2).elim
      let good := (Finset.univ : Finset (Finset (Fin s))).filter indep
      obtain ⟨A, hAin, hAmax⟩ := good.exists_max_image Finset.card
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemp⟩⟩
      have hAind : indep A := (Finset.mem_filter.mp hAin).2
      have hAcard : A.card ≤ n := by
        let eqA := A.equivFin.symm
        refine hbound A.card (fun i => (cf (eqA i).1 (Fin.last k) : Kbar))
          (fun i => (cf (eqA i).1 (Fin.last k)).2) (fun c hc i => ?_)
        have hc' : (∑ j : A, (c (eqA.symm j) : Kbar) *
            (cf j.1 (Fin.last k) : Kbar)) = 0 := by
          rw [← eqA.sum_comp]; simpa using hc
        simpa using hAind (fun j => c (eqA.symm j)) hc' (eqA i)
      let T : Finset (Fin s) := Finset.univ \ A
      have hTcard : n * k < T.card := by
        have hadd : T.card + A.card = s := by
          simpa [T] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        have hmul : n * (k + 1) = n * k + n := Nat.mul_succ n k
        omega
      have hdep : ∀ t : T, ∃ a : A → E₀,
          (cf t.1 (Fin.last k) : Kbar) =
            ∑ j : A, (a j : Kbar) * (cf j.1 (Fin.last k) : Kbar) := by
        intro t
        have htA : t.1 ∉ A := (Finset.mem_sdiff.mp t.2).2
        have hni : ¬ indep (insert t.1 A) := fun hins => by
          have hle := hAmax (insert t.1 A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
          rw [Finset.card_insert_of_notMem htA] at hle; omega
        simp only [indep] at hni; push Not at hni
        obtain ⟨c, hc0, j₀, hj₀⟩ := hni
        have hsplit : (c ⟨t.1, Finset.mem_insert_self t.1 A⟩ : Kbar) *
              (cf t.1 (Fin.last k) : Kbar) +
            ∑ j : A, (c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ : Kbar) *
              (cf j.1 (Fin.last k) : Kbar) = 0 := by
          rw [← hc0]; symm
          let fn : Fin s → Kbar := fun x =>
            (if hx : x ∈ insert t.1 A then (c ⟨x, hx⟩ : Kbar) else 0) *
              (cf x (Fin.last k) : Kbar)
          let ins : Finset (Fin s) := insert t.1 A
          have hL1 : (∑ j : ins, (c j : Kbar) * (cf j.1 (Fin.last k) : Kbar)) =
              ∑ x ∈ ins, fn x := by
            rw [← Finset.sum_attach ins fn, Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun j _ => by simp only [fn, ins, dif_pos j.2]
          have hR1 : (∑ j : A, (c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ : Kbar) *
              (cf j.1 (Fin.last k) : Kbar)) = ∑ x ∈ A, fn x := by
            rw [← Finset.sum_attach A fn, Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun j _ => by
              simp only [fn, dif_pos (Finset.mem_insert_of_mem j.2)]
          rw [hL1, hR1, Finset.sum_insert htA]
          simp only [fn, dif_pos (Finset.mem_insert_self t.1 A)]
        let ct := c ⟨t.1, Finset.mem_insert_self t.1 A⟩
        have hct : ct ≠ 0 := fun h0 => by
          have hcA : (∑ j : A, (c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ : Kbar) *
              (cf j.1 (Fin.last k) : Kbar)) = 0 := by
            have hs := hsplit; simp [ct, h0] at hs; exact hs
          rcases Finset.mem_insert.mp j₀.2 with hjt | hjA
          · exact hj₀ ((congrArg c (Subtype.ext hjt)).trans h0)
          · exact hj₀ (hAind _ hcA ⟨j₀.1, hjA⟩)
        refine ⟨fun j => -ct⁻¹ * c ⟨j.1, Finset.mem_insert_of_mem j.2⟩, ?_⟩
        have hctK : (ct : Kbar) ≠ 0 := fun h => hct (Subtype.ext h)
        have hmul0 : (cf t.1 (Fin.last k) : Kbar) =
            -(ct : Kbar)⁻¹ * ∑ j : A, (c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ : Kbar) *
              (cf j.1 (Fin.last k) : Kbar) := by
          field_simp [hctK]; linear_combination hsplit
        rw [hmul0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      choose a ha_eq using hdep
      let eqT := T.equivFin.symm
      let u' : Fin T.card → Kbar := fun r =>
        u (eqT r).1 - ∑ j : A, (a (eqT r) j : Kbar) * u j.1
      have hu'_span : ∀ r, ∃ cf' : Fin k → L,
          u' r = ∑ i : Fin k, (cf' i : Kbar) * e i.castSucc := fun r => by
        refine ⟨fun i => cf (eqT r).1 i.castSucc -
          ∑ j : A, ⟨(a (eqT r) j : Kbar), hL (a (eqT r) j).2⟩ * cf j.1 i.castSucc, ?_⟩
        simp only [u', hcf_eq, Fin.sum_univ_castSucc, ha_eq (eqT r)]
        have hcancel : (∑ i : Fin k, (cf (eqT r).1 i.castSucc : Kbar) * e i.castSucc) +
              (∑ j : A, (a (eqT r) j : Kbar) * (cf j.1 (Fin.last k) : Kbar)) *
                e (Fin.last k) -
              ∑ j : A, (a (eqT r) j : Kbar) *
                ((∑ i : Fin k, (cf j.1 i.castSucc : Kbar) * e i.castSucc) +
                  (cf j.1 (Fin.last k) : Kbar) * e (Fin.last k)) =
            (∑ i : Fin k, (cf (eqT r).1 i.castSucc : Kbar) * e i.castSucc) -
              ∑ j : A, (a (eqT r) j : Kbar) *
                ∑ i : Fin k, (cf j.1 i.castSucc : Kbar) * e i.castSucc := by
          rw [Finset.sum_mul]
          simp only [mul_add, Finset.sum_add_distrib, mul_assoc]; ring
        rw [hcancel]
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, ← sub_mul]; congr 1; push_cast; rfl
      obtain ⟨cT, ⟨r₀, hr₀⟩, hcT0⟩ := ihk (fun i => e i.castSucc) T.card u' hu'_span hTcard
      let cFull : Fin s → E₀ := fun x =>
        if hxT : x ∈ T then cT (eqT.symm ⟨x, hxT⟩)
        else if hxA : x ∈ A then -∑ r : Fin T.card, cT r * a (eqT r) ⟨x, hxA⟩
        else 0
      refine ⟨cFull, ⟨(eqT r₀).1, by simp [cFull, (eqT r₀).2, hr₀]⟩, ?_⟩
      have hpart : (∑ x : Fin s, (cFull x : Kbar) * u x) =
          (∑ x ∈ T, (cFull x : Kbar) * u x) + (∑ x ∈ A, (cFull x : Kbar) * u x) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ A)]
      have hsumT : (∑ x ∈ T, (cFull x : Kbar) * u x) =
          ∑ r : Fin T.card, (cT r : Kbar) * u (eqT r).1 := by
        rw [← Finset.sum_coe_sort T, ← eqT.sum_comp]
        exact Finset.sum_congr rfl fun r _ => by simp [cFull, (eqT r).2]
      have hsumA : (∑ x ∈ A, (cFull x : Kbar) * u x) =
          -∑ r : Fin T.card, (cT r : Kbar) *
            ∑ j : A, (a (eqT r) j : Kbar) * u j.1 := by
        rw [← Finset.sum_coe_sort A]
        have hA1 : (∑ j : A, (cFull j.1 : Kbar) * u j.1) =
            ∑ j : A, (-∑ r : Fin T.card, (cT r : Kbar) * (a (eqT r) j : Kbar)) * u j.1 :=
          Finset.sum_congr rfl fun j _ => by
            have hjT : j.1 ∉ T := fun h => (Finset.mem_sdiff.mp h).2 j.2
            simp only [cFull, dif_neg hjT, dif_pos j.2]
            push_cast; rfl
        rw [hA1]
        simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      rw [hpart, hsumT, hsumA, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← hcT0]
      exact Finset.sum_congr rfl fun r _ => by simp only [u', mul_sub]
  refine ⟨Fz.toSubfield, n * d, fun x hx => Fz.algebraMap_mem ⟨x, hx⟩,
    IntermediateField.mem_adjoin_simple_self L z, fun m v hv hli => ?_⟩
  by_contra hgt; push Not at hgt
  obtain ⟨c, ⟨j, hj⟩, hc0⟩ := hind d (fun i => (pb.basis i : Kbar)) m v
    (fun j => hspan (v j) (hv j)) hgt
  exact hj (hli c hc0 j)

/-- Given the unbounded `2^m`-degree tower over `E₀` and any finite set `C₀ ⊆ Kbar`, there exist
`m ≥ 1` and a field automorphism `τ` of `Kbar` fixing `E₀`, `C₀`, and `uSeq 0, ..., uSeq m`
while negating `aSeq m`. -/
private lemma exists_flip_aut
    {Kbar : Type u} [Field Kbar] [CharP Kbar 3] [IsAlgClosed Kbar]
    (E₀ : Subfield Kbar) (halg_E₀ : Algebra.IsAlgebraic E₀ Kbar)
    (uSeq aSeq : ℕ → Kbar)
    (ha0_mem : aSeq 0 ∈ E₀)
    (ha_sq : ∀ m, (aSeq m) ^ 2 = uSeq m)
    (hu_succ : ∀ m, uSeq (m + 1) = aSeq m / (1 + uSeq m))
    (towerE : ℕ → Subfield Kbar)
    (htE0 : towerE 0 = E₀)
    (htE_step : ∀ m z, z ∈ towerE (m + 1) →
      ∃ x y : Kbar, x ∈ towerE m ∧ y ∈ towerE m ∧ z = x + y * aSeq (m + 1))
    (hE_indep : ∀ m, ∃ b : Fin (2 ^ m) → Kbar,
      (∀ j, b j ∈ towerE m) ∧
      (∀ c : Fin (2 ^ m) → E₀, (∑ j, (c j : Kbar) * b j) = 0 → ∀ j, c j = 0))
    (C₀ : Finset Kbar) :
    ∃ (m : ℕ) (τ : Kbar ≃+* Kbar),
      1 ≤ m ∧
      (∀ x ∈ E₀, τ x = x) ∧
      (∀ c ∈ C₀, τ c = c) ∧
      (∀ j ≤ m, τ (uSeq j) = uSeq j) ∧
      τ (aSeq m) = -aSeq m := by
  have halg_over : ∀ (L : Subfield Kbar), E₀ ≤ L → Algebra.IsAlgebraic L Kbar := fun L hL => by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq0, hqx⟩ := halg_E₀.isAlgebraic x
    let ι : E₀ →+* L :=
      { toFun := fun r => ⟨r.1, hL r.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨q.map ι, Polynomial.map_ne_zero hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap L Kbar).comp ι = algebraMap E₀ Kbar := by ext r; rfl
    rw [hcomp, ← Polynomial.aeval_def]; exact hqx
  have hfin : ∀ F : Finset Kbar, ∃ (L : Subfield Kbar) (n : ℕ), E₀ ≤ L ∧
      (∀ c ∈ F, c ∈ L) ∧
      (∀ (m : ℕ) (v : Fin m → Kbar), (∀ j, v j ∈ L) →
        (∀ c : Fin m → E₀, (∑ j, (c j : Kbar) * v j) = 0 → ∀ j, c j = 0) → m ≤ n) := by
    intro F; refine Finset.induction_on F ?_ ?_
    · refine ⟨E₀, 1, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim, fun m v hv hli => ?_⟩
      by_contra hgt
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
      by_cases hv0 : v i0 = 0
      · let c : Fin m → E₀ := fun j => if j = i0 then 1 else 0
        have hc0 : (∑ j, (c j : Kbar) * v j) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            by_cases hj : j = i0 <;> simp [c, hj, hv0]
        have h10 : c i0 = 0 := hli c hc0 i0
        simp [c] at h10
      · let c : Fin m → E₀ := fun j =>
          if j = i0 then ⟨v i1, hv i1⟩ else if j = i1 then -⟨v i0, hv i0⟩ else 0
        have hc0 : (∑ j, (c j : Kbar) * v j) = 0 := by
          have hs : (∑ j, (c j : Kbar) * v j) =
              (c i0 : Kbar) * v i0 + (c i1 : Kbar) * v i1 := by
            rw [← Finset.sum_pair (f := fun j => (c j : Kbar) * v j) hne01]
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
            have hj0 : j ≠ i0 := fun h => hj (by simp [h])
            have hj1 : j ≠ i1 := fun h => hj (by simp [h])
            simp [c, hj0, hj1]
          rw [hs]; simp only [c, if_pos rfl, if_neg hne01.symm]; push_cast; ring
        have h10 : c i1 = 0 := hli c hc0 i1
        simp [c, hne01.symm] at h10
        exact hv0 (congrArg Subtype.val h10)
    · intro z A _ ih
      obtain ⟨L, n, hEL, hAL, hbL⟩ := ih
      obtain ⟨L', n', hLL', hzL', hbL'⟩ := subfield_adjoin_bound E₀ L hEL n hbL
        (((halg_over L hEL).isAlgebraic z).isIntegral)
      refine ⟨L', n', le_trans hEL hLL', fun c hc => ?_, hbL'⟩
      rcases Finset.mem_insert.mp hc with rfl | hcA
      · exact hzL'
      · exact hLL' (hAL c hcA)
  obtain ⟨M₀, d₀, hE0_M0, hC0_M0, hM0_bound⟩ := hfin C₀
  let M : ℕ → Subfield Kbar := fun m =>
    Nat.rec M₀ (fun m prev => Subfield.closure ((prev : Set Kbar) ∪ {aSeq (m + 1)})) m
  have hM_mono : ∀ m, M m ≤ M (m + 1) := fun m _ hx => Subfield.subset_closure (Or.inl hx)
  have hM0_le : ∀ m, M₀ ≤ M m := fun m => by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact le_trans ih (hM_mono m)
  have ha_mem_M : ∀ m, aSeq m ∈ M m := fun m => by
    cases m with
    | zero => exact hE0_M0 ha0_mem
    | succ m => exact Subfield.subset_closure (Or.inr rfl)
  have hE_le_M : ∀ m x, x ∈ towerE m → x ∈ M m := fun m => by
    induction m with
    | zero => intro x hx; exact hE0_M0 (htE0 ▸ hx)
    | succ m ih =>
      intro z hz
      obtain ⟨x, y, hx, hy, rfl⟩ := htE_step m z hz
      exact (M (m + 1)).add_mem (hM_mono m (ih x hx))
        ((M (m + 1)).mul_mem (hM_mono m (ih y hy)) (ha_mem_M (m + 1)))
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧ aSeq m ∉ M (m - 1) := by
    by_contra hnot; push Not at hnot
    have hM_eq : ∀ m, M m = M₀ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        refine le_antisymm ?_ (hM0_le (m + 1))
        change Subfield.closure ((M m : Set Kbar) ∪ {aSeq (m + 1)}) ≤ M₀
        rw [Subfield.closure_le, ih]
        rintro x (hx | hx)
        · exact hx
        · rw [Set.mem_singleton_iff.mp hx]; exact ih ▸ hnot (m + 1) (Nat.succ_pos m)
    obtain ⟨b, hbE, hli⟩ := hE_indep (d₀ + 1)
    have hle := hM0_bound (2 ^ (d₀ + 1)) b
      (fun j => hM_eq (d₀ + 1) ▸ hE_le_M (d₀ + 1) (b j) (hbE j)) hli
    have hlt : d₀ + 1 < 2 ^ (d₀ + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨m, hm1, ham_not⟩ := hex_m
  let B : Subfield Kbar := M (m - 1)
  have hE0_le_B : E₀ ≤ B := le_trans hE0_M0 (hM0_le (m - 1))
  have ha_le_B : ∀ j ≤ m - 1, aSeq j ∈ B := fun j hj => by
    have hmono : ∀ r s, r ≤ s → M r ≤ M s := fun r s hrs => by
      induction hrs with
      | refl => exact le_rfl
      | @step s _ ih => exact le_trans ih (hM_mono s)
    exact hmono j (m - 1) hj (ha_mem_M j)
  have hu_le_B : ∀ j ≤ m, uSeq j ∈ B := fun j hj => by
    induction j with
    | zero => rw [← ha_sq 0]; exact B.pow_mem (ha_le_B 0 (by omega)) 2
    | succ j ih =>
      rw [hu_succ j]
      exact B.div_mem (ha_le_B j (by omega)) (B.add_mem B.one_mem (ih (by omega)))
  obtain ⟨τ, hτB, hτα⟩ := exists_quad_aut B (halg_over B hE0_le_B)
    (hu_le_B m le_rfl) (ha_sq m) ham_not
  refine ⟨m, τ, hm1,
    fun x hx => hτB x (hE0_le_B hx),
    fun c hc => hτB c (hM0_le (m - 1) (hC0_M0 c hc)),
    fun j hj => hτB (uSeq j) (hu_le_B j hj),
    hτα⟩

/-- Composite `2^m`-isogeny chain `Phi m` and dual pullback `Psi m`. -/
private structure IsoChain {Kbar : Type u} [Field Kbar] [CharP Kbar 3]
    (S : Subfield Kbar) (uSeq lamSeq : ℕ → Kbar) where
  Phi : ∀ m : ℕ, (leg (lamSeq 0)).toAffine.Point →+ (leg (lamSeq m)).toAffine.Point
  Psi : ∀ m : ℕ, (leg (lamSeq m)).toAffine.Point → (leg (lamSeq 0)).toAffine.Point
  phi_psi : ∀ m Q, Phi m (Psi m Q) = (2 ^ m : ℕ) • Q
  psi_in_S : ∀ m (Q : (leg (lamSeq m)).toAffine.Point),
    (∀ x y h, Q = Point.some x y h → x ∈ S ∧ y ∈ S) →
    ∀ x y h, Psi m Q = Point.some x y h → x ∈ S ∧ y ∈ S
  phi_aut : ∀ m (τ : Kbar ≃+* Kbar), (∀ j < m, τ (uSeq j) = uSeq j) →
    ∀ (hτm : τ (lamSeq m) = lamSeq m) (hτ0 : τ (lamSeq 0) = lamSeq 0)
      (P : (leg (lamSeq 0)).toAffine.Point),
    legCast hτm (leg_point_map τ.toRingHom (Phi m P)) =
      Phi m (legCast hτ0 (leg_point_map τ.toRingHom P))

private noncomputable def buildIsoChain
    {Kbar : Type u} [Field Kbar] [CharP Kbar 3] [IsAlgClosed Kbar]
    (S : Subfield Kbar) (uSeq lamSeq : ℕ → Kbar)
    (hlam_eq : ∀ m, lamSeq m = (uSeq m) ^ 2)
    (hlam_succ : ∀ m, lamSeq (m + 1) = nextLam (uSeq m))
    (hu_nondeg : ∀ m, uSeq m ≠ 0 ∧ uSeq m ≠ 1 ∧ 1 + uSeq m ≠ 0)
    (hu_in_S : ∀ m, uSeq m ∈ S) :
    IsoChain S uSeq lamSeq := by
  let stepPhi : ∀ m, (leg (lamSeq m)).toAffine.Point →+ (leg (lamSeq (m + 1))).toAffine.Point :=
    fun m => (legCast (hlam_succ m).symm).comp
      ((phiHom (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2).comp
        (legCast (hlam_eq m)))
  let stepPsi : ∀ m, (leg (lamSeq (m + 1))).toAffine.Point → (leg (lamSeq m)).toAffine.Point :=
    fun m Q => legCast (hlam_eq m).symm
      (psiFun (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2
        (legCast (hlam_succ m) Q))
  let Phi : ∀ m, (leg (lamSeq 0)).toAffine.Point →+ (leg (lamSeq m)).toAffine.Point :=
    fun m => Nat.rec (AddMonoidHom.id _) (fun m prev => (stepPhi m).comp prev) m
  let Psi : ∀ m, (leg (lamSeq m)).toAffine.Point → (leg (lamSeq 0)).toAffine.Point :=
    fun m => Nat.rec id (fun m prev Q => prev (stepPsi m Q)) m
  have hcast_symm : ∀ {l₁ l₂ : Kbar} (heq : l₁ = l₂) (R : (leg l₁).toAffine.Point),
      legCast heq.symm (legCast heq R) = R := by
    intro l₁ l₂ heq R; subst heq; rfl
  have hcast_comp : ∀ {l₁ l₂ l₃ : Kbar} (h₁ : l₁ = l₂) (h₂ : l₂ = l₃)
      (A : (leg l₁).toAffine.Point),
      legCast h₂ (legCast h₁ A) = legCast (h₁.trans h₂) A := by
    intro l₁ l₂ l₃ h₁ h₂ A; subst h₁; subst h₂; rfl
  have hcast_map : ∀ (τ : Kbar ≃+* Kbar) {l₁ l₂ : Kbar} (hl : l₁ = l₂)
      (A : (leg l₁).toAffine.Point),
      leg_point_map τ.toRingHom (legCast hl A) =
        legCast (congrArg τ hl) (leg_point_map τ.toRingHom A) := by
    intro τ l₁ l₂ hl A; subst hl; rfl
  refine ⟨Phi, Psi, ?_, ?_, ?_⟩
  · intro m; induction m with
    | zero => intro Q; simp [Phi, Psi]
    | succ m ih =>
      intro Q
      change stepPhi m (Phi m (Psi m (stepPsi m Q))) = _
      rw [ih (stepPsi m Q), map_nsmul]
      have hstep : stepPhi m (stepPsi m Q) = (2 : ℕ) • Q := by
        simp only [stepPhi, stepPsi, AddMonoidHom.comp_apply, hcast_symm]
        change legCast (hlam_succ m).symm
          (phiFun (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2
            (psiFun (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2
              (legCast (hlam_succ m) Q))) = _
        rw [phiFun_psiFun, map_nsmul, hcast_symm]
      rw [hstep, ← mul_nsmul', pow_succ]
  · intro m; induction m with
    | zero => intro Q hQ; exact hQ
    | succ m ih =>
      intro Q hQ; apply ih
      have hcc : ∀ {l₁ l₂ : Kbar} (heq : l₁ = l₂) (R : (leg l₁).toAffine.Point)
          (x y : Kbar) (h : (leg l₂).toAffine.Nonsingular x y),
          legCast heq R = Point.some x y h →
          ∃ h' : (leg l₁).toAffine.Nonsingular x y, R = Point.some x y h' := by
        intro l₁ l₂ heq R x y h hR; subst heq; exact ⟨h, hR⟩
      intro x y h hP
      obtain ⟨_, hP₀⟩ := hcc (hlam_eq m).symm _ x y h hP
      cases hQ' : legCast (hlam_succ m) Q with
      | zero => rw [hQ'] at hP₀; simp [psiFun] at hP₀
      | some xp yp hns' =>
        obtain ⟨hQns, hQeq⟩ := hcc (hlam_succ m) Q xp yp hns' hQ'
        obtain ⟨hxpS, hypS⟩ := hQ xp yp hQns hQeq
        rw [hQ'] at hP₀
        have huS : uSeq m ∈ S := hu_in_S m
        have h1uS : 1 + uSeq m ∈ S := S.add_mem S.one_mem huS
        have hnlS : nextLam (uSeq m) ∈ S := S.div_mem huS (S.pow_mem h1uS 2)
        by_cases hxp1 : xp = 1
        · simp only [psiFun, dif_pos hxp1] at hP₀; cases hP₀
        · simp only [psiFun, dif_neg hxp1, mkPt, Point.some.injEq] at hP₀
          rcases hP₀ with ⟨rfl, rfl⟩
          refine ⟨S.div_mem (S.mul_mem (S.mul_mem (S.pow_mem h1uS 2) hxpS)
              (S.sub_mem hxpS hnlS)) (S.sub_mem hxpS S.one_mem),
            S.neg_mem (S.div_mem (S.mul_mem (S.mul_mem (S.mul_mem h1uS
              (S.add_mem (S.mul_mem h1uS hxpS) S.one_mem))
              (S.add_mem (S.mul_mem h1uS hxpS) huS)) hypS)
              (S.pow_mem (S.sub_mem hxpS S.one_mem) 2))⟩
  · intro m; induction m with
    | zero => intro τ _ _ _ _; rfl
    | succ m ih =>
      intro τ hfix hτm1 hτ0 P
      have hτu : τ (uSeq m) = uSeq m := hfix m (Nat.lt_succ_self m)
      have hτm : τ (lamSeq m) = lamSeq m := by rw [hlam_eq m, map_pow, hτu]
      have hτu2 : τ ((uSeq m) ^ 2) = (uSeq m) ^ 2 := by rw [map_pow, hτu]
      have hτnl : τ (nextLam (uSeq m)) = nextLam (uSeq m) := by simp [nextLam, hτu]
      have hstep_eq : ∀ X, Phi (m + 1) X = legCast (hlam_succ m).symm
          (phiFun (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2
            (legCast (hlam_eq m) (Phi m X))) := fun _ => rfl
      rw [hstep_eq P, hstep_eq (legCast hτ0 (leg_point_map τ.toRingHom P))]
      let Am := legCast (hlam_eq m) (Phi m P)
      let Qm := phiFun (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2 Am
      have h1 : legCast hτm1 (leg_point_map τ.toRingHom (legCast (hlam_succ m).symm Qm)) =
          legCast (hlam_succ m).symm (legCast hτnl (leg_point_map τ.toRingHom Qm)) :=
        (congrArg (legCast hτm1) (hcast_map τ (hlam_succ m).symm Qm)).trans
          ((hcast_comp (congrArg τ (hlam_succ m).symm) hτm1 _).trans
            (hcast_comp hτnl (hlam_succ m).symm _).symm)
      have h2 : legCast hτu2 (leg_point_map τ.toRingHom Am) =
          legCast (hlam_eq m) (legCast hτm (leg_point_map τ.toRingHom (Phi m P))) :=
        (congrArg (legCast hτu2) (hcast_map τ (hlam_eq m) (Phi m P))).trans
          ((hcast_comp (congrArg τ (hlam_eq m)) hτu2 _).trans
            (hcast_comp hτm (hlam_eq m) _).symm)
      refine h1.trans (congrArg (legCast (hlam_succ m).symm) ?_)
      exact (phiFun_comm_aut τ _ _ _ hτu Am).trans
        (congrArg (phiFun (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2)
          (h2.trans (congrArg (legCast (hlam_eq m))
            (ih τ (fun j hj => hfix j (Nat.lt_succ_of_lt hj)) hτm hτ0 P))))

/-- Push `N • (U(b') - U(a')) = 0` down to a subfield `Em1` with valuation `wm1(a') = 1` and apply
`ulmerDiff_not_torsion`. -/
private noncomputable def legEmbedHom
    {F G : Type u} [Field F] [CharP F 3] [Field G] [CharP G 3]
    (f : F →+* G) {lF : F} {lG : G} (hl : f lF = lG) :
    (leg lF).toAffine.Point →+ (leg lG).toAffine.Point :=
  (legCast hl).comp (leg_point_map f)

private lemma legEmbedHom_mkPt
    {F G : Type u} [Field F] [CharP F 3] [Field G] [CharP G 3]
    (f : F →+* G) {lF : F} {lG : G} (hl : f lF = lG)
    (h0F : lF ≠ 0) (h1F : lF ≠ 1) (h0G : lG ≠ 0) (h1G : lG ≠ 1)
    (x y : F) (he : y ^ 2 = x * (x - 1) * (x - lF))
    (heG : (f y) ^ 2 = f x * (f x - 1) * (f x - lG)) :
    legEmbedHom f hl (mkPt h0F h1F x y he) = mkPt h0G h1G (f x) (f y) heG := by
  subst hl
  change leg_point_map f (Point.some x y _) = Point.some (f x) (f y) _
  rfl

private lemma legEmbedHom_ulmerPt
    {F G : Type u} [Field F] [CharP F 3] [Field G] [CharP G 3]
    (f : F →+* G) {lF : F} {lG : G} (hl : f lF = lG)
    (h0F : lF ≠ 0) (h1F : lF ≠ 1) (h0G : lG ≠ 0) (h1G : lG ≠ 1)
    {aF iF : F} (hiF : iF ^ 2 = -1) (haF : aF ^ 4 = lF)
    {aG iG : G} (hfa : f aF = aG) (hfi : f iF = iG)
    (hiG : iG ^ 2 = -1) (haG : aG ^ 4 = lG) :
    legEmbedHom f hl (ulmerPt h0F h1F hiF haF) = ulmerPt h0G h1G hiG haG := by
  have heF : (iF * aF * (aF - 1) ^ 2) ^ 2 = aF * (aF - 1) * (aF - lF) := by
    rw [← haF]; exact ulmer_eq hiF
  have heG : (f (iF * aF * (aF - 1) ^ 2)) ^ 2 = f aF * (f aF - 1) * (f aF - lG) := by
    rw [← map_pow, heF]; simp only [map_mul, map_sub, map_one, hl]
  refine (legEmbedHom_mkPt f hl h0F h1F h0G h1G aF _ heF heG).trans ?_
  simp only [ulmerPt, mkPt, Point.some.injEq]
  exact ⟨hfa, by simp only [map_mul, map_pow, map_sub, map_one, hfa, hfi]⟩

private lemma legEmbedHom_eq_zero
    {F G : Type u} [Field F] [CharP F 3] [Field G] [CharP G 3]
    (f : F →+* G) {lF : F} {lG : G} (hl : f lF = lG)
    {P : (leg lF).toAffine.Point} (h0 : legEmbedHom f hl P = 0) : P = 0 := by
  subst hl
  cases P with
  | zero => rfl
  | some x y hns =>
    have hs : ∃ hns' : (leg (f lF)).toAffine.Nonsingular (f x) (f y),
        legEmbedHom f rfl (Point.some x y hns) = Point.some (f x) (f y) hns' := ⟨_, rfl⟩
    obtain ⟨_, h⟩ := hs
    rw [h] at h0; cases h0

private lemma ulmer_single_contradiction
    {Kbar : Type u} [Field Kbar] [CharP Kbar 3]
    {E : Type u} [Field E] [CharP E 3] (f : E →+* Kbar) (w : DVal E)
    {lam : Kbar} (hlm0 : lam ≠ 0) (hlm1 : lam ≠ 1)
    {iE bE : E} (hiE : iE ^ 2 = -1)
    (hvbE : w.v bE = ((1 : ℤ) : WithTop ℤ))
    (hbl : f (bE ^ 4) = lam)
    {i : Kbar} (hfi : f iE = i) (hi : i ^ 2 = -1)
    {c₁ c₂ : Kbar} (hc₁ : f (iE * bE) = c₁) (hc₂ : f bE = c₂)
    (hc₁4 : c₁ ^ 4 = lam) (hc₂4 : c₂ ^ 4 = lam)
    (N : ℕ) (hN_pos : 1 ≤ N)
    (hkill : N • (ulmerPt hlm0 hlm1 hi hc₁4 - ulmerPt hlm0 hlm1 hi hc₂4) = 0) :
    False := by
  have hb4v : w.v (bE ^ 4) = ((4 : ℤ) : WithTop ℤ) := by rw [w.v_pow_coe hvbE 4]; rfl
  have h0E : bE ^ 4 ≠ 0 := fun h => by
    rw [h, w.v_zero] at hb4v; exact absurd hb4v WithTop.top_ne_coe
  have h1E : bE ^ 4 ≠ 1 := fun h => by
    rw [h, w.v_one] at hb4v; exact absurd (WithTop.coe_inj.mp hb4v) (by omega)
  have hib4 : (iE * bE) ^ 4 = bE ^ 4 := by
    rw [mul_pow, show iE ^ 4 = (iE ^ 2) ^ 2 by ring, hiE]; ring
  have hpush : legEmbedHom f hbl
      (N • (ulmerPt h0E h1E hiE hib4 -
        ulmerPt h0E h1E hiE (rfl : bE ^ 4 = bE ^ 4))) = 0 := by
    rw [map_nsmul, map_sub,
      legEmbedHom_ulmerPt f hbl h0E h1E hlm0 hlm1 hiE hib4 hc₁ hfi hi hc₁4,
      legEmbedHom_ulmerPt f hbl h0E h1E hlm0 hlm1 hiE rfl hc₂ hfi hi hc₂4]
    exact hkill
  exact ulmerDiff_not_torsion w hiE hvbE N hN_pos (legEmbedHom_eq_zero f hbl hpush)

private lemma ulmer_tower_contradiction
    {Kbar : Type u} [Field Kbar] [CharP Kbar 3]
    (Em1 : Subfield Kbar) (wm1 : DVal Em1)
    {lam i a' b' : Kbar} (hlm0 : lam ≠ 0) (hlm1 : lam ≠ 1)
    (hi : i ^ 2 = -1) (ha'4 : a' ^ 4 = lam) (hb'4 : b' ^ 4 = lam)
    (hi_mem : i ∈ Em1) (ha_mem : a' ∈ Em1)
    (hva : wm1.v ⟨a', ha_mem⟩ = ((1 : ℤ) : WithTop ℤ))
    (hb_cases : b' = i * a' ∨ b' = -(i * a'))
    (N : ℕ) (hN_pos : 1 ≤ N)
    (hkill1 : N • (ulmerPt hlm0 hlm1 hi hb'4 - ulmerPt hlm0 hlm1 hi ha'4) = 0) :
    False := by
  let iE : Em1 := ⟨i, hi_mem⟩
  let aE : Em1 := ⟨a', ha_mem⟩
  have hiE : iE ^ 2 = -1 := Subtype.ext hi
  rcases hb_cases with hpos | hneg
  · exact ulmer_single_contradiction Em1.subtype wm1 hlm0 hlm1 hiE hva ha'4 rfl hi
      hpos.symm rfl hb'4 ha'4 N hN_pos hkill1
  · let bE : Em1 := -(iE * aE)
    have hviE : wm1.v iE = ((0 : ℤ) : WithTop ℤ) := by
      have hiE4 : iE ^ 4 = 1 := by
        calc iE ^ 4 = (iE ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hiE]; ring
      have hiE0 : iE ≠ 0 := fun h => by rw [h] at hiE4; norm_num at hiE4
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (wm1.v_ne_top hiE0)
      have h4 := wm1.v_pow_coe hk.symm 4
      rw [hiE4, wm1.v_one] at h4
      have hk0 : (4 : ℕ) * k = 0 := WithTop.coe_inj.mp h4.symm
      rw [← hk]; congr 1; push_cast at hk0; omega
    have hvbE : wm1.v bE = ((1 : ℤ) : WithTop ℤ) := by
      change wm1.v (-(iE * aE)) = _
      rw [wm1.v_neg, wm1.v_mul, hviE, hva]; rfl
    have hbl : Em1.subtype (bE ^ 4) = lam := by
      change (-(i * a')) ^ 4 = lam; rw [← hneg]; exact hb'4
    have hc₁ : Em1.subtype (iE * bE) = a' := by
      change i * -(i * a') = a'
      calc i * -(i * a') = -(i ^ 2) * a' := by ring
        _ = a' := by rw [hi]; ring
    have hkill_swap : N • (ulmerPt hlm0 hlm1 hi ha'4 - ulmerPt hlm0 hlm1 hi hb'4) = 0 := by
      rw [← neg_sub, smul_neg, hkill1, neg_zero]
    exact ulmer_single_contradiction Em1.subtype wm1 hlm0 hlm1 hiE hvbE hbl rfl hi
      hc₁ hneg.symm ha'4 hb'4 N hN_pos hkill_swap

private noncomputable def weierCast {F : Type u} [Field F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point →+ W₂.toAffine.Point := by
  subst h; exact AddMonoidHom.id _

private lemma weierCast_surj {F : Type u} [Field F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    Function.Surjective (weierCast h) := by
  subst h; exact Function.surjective_id

private lemma fg_leg_finset_aux
    {K F Kbar : Type u} [Field K] [CharP K 3] [Field F] [CharP F 3] [Algebra K F]
    [Field Kbar] [CharP Kbar 3] [Algebra K Kbar]
    (valF : F →+* Kbar) (hcomp : ∀ r : K, valF (algebraMap K F r) = algebraMap K Kbar r)
    {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    {lam0 : Kbar} (hlam0 : lam0 = algebraMap K Kbar t)
    (hFG : AddGroup.FG
      (((leg t).map (algebraMap K F)).toAffine.Point ⧸
        AddCommGroup.torsion ((leg t).map (algebraMap K F)).toAffine.Point)) :
    ∃ G : Finset ((leg lam0).toAffine.Point),
      ∀ (R : (leg lam0).toAffine.Point),
        (∀ x y h, R = Point.some x y h → x ∈ valF.fieldRange ∧ y ∈ valF.fieldRange) →
        ∀ (σ0 : (leg lam0).toAffine.Point →+ (leg lam0).toAffine.Point),
          (∀ g ∈ G, σ0 g = g) →
          ∃ n : ℕ, 0 < n ∧ n • (σ0 R - R) = 0 := by
  have htL0 : algebraMap K F t ≠ 0 := fun h =>
    ht0 ((algebraMap K F).injective (by simpa using h))
  have htL1 : algebraMap K F t ≠ 1 := fun h =>
    ht1 ((algebraMap K F).injective (by simpa using h))
  have hmapL : (leg t).map (algebraMap K F) = leg (algebraMap K F t) :=
    leg_map (algebraMap K F) t
  have hval_t : valF (algebraMap K F t) = lam0 := (hcomp t).trans hlam0.symm
  let ι : ((leg t).map (algebraMap K F)).toAffine.Point →+ (leg lam0).toAffine.Point :=
    (legEmbedHom valF hval_t).comp (weierCast hmapL)
  obtain ⟨Sset, hScl, hSfin⟩ := AddGroup.fg_iff.mp hFG
  let Sbar := hSfin.toFinset
  let liftFn : (((leg t).map (algebraMap K F)).toAffine.Point ⧸
      AddCommGroup.torsion ((leg t).map (algebraMap K F)).toAffine.Point) →
      ((leg t).map (algebraMap K F)).toAffine.Point :=
    fun q => Classical.choose (Quotient.exists_rep q)
  let G₀ : Finset ((leg t).map (algebraMap K F)).toAffine.Point := Sbar.image liftFn
  refine ⟨G₀.image ι, fun R hR σ0 hσG => ?_⟩
  have hlift : ∃ R' : ((leg t).map (algebraMap K F)).toAffine.Point, ι R' = R := by
    cases R with
    | zero => exact ⟨0, map_zero ι⟩
    | some x y hns =>
      obtain ⟨⟨xF, rfl⟩, ⟨yF, rfl⟩⟩ := hR x y hns rfl
      have he0 := (leg_equation lam0 (valF xF) (valF yF)).mp hns.1
      have heL : yF ^ 2 = xF * (xF - 1) * (xF - algebraMap K F t) :=
        valF.injective (by
          simp only [map_pow, map_mul, map_sub, map_one, hval_t]; exact he0)
      obtain ⟨R', hR'⟩ := weierCast_surj hmapL (mkPt htL0 htL1 xF yF heL)
      have hlam0_0 : lam0 ≠ 0 := by
        rw [hlam0]; exact fun h => ht0 ((algebraMap K Kbar).injective (by simpa using h))
      have hlam0_1 : lam0 ≠ 1 := by
        rw [hlam0]; exact fun h => ht1 ((algebraMap K Kbar).injective (by simpa using h))
      refine ⟨R', ?_⟩
      simp only [ι, AddMonoidHom.comp_apply, hR']
      exact legEmbedHom_mkPt valF hval_t htL0 htL1 hlam0_0 hlam0_1 xF yF heL he0
  obtain ⟨R', rfl⟩ := hlift
  have hmem : (QuotientAddGroup.mk R' : _ ⧸ AddCommGroup.torsion _) ∈
      AddSubgroup.closure Sset := by
    rw [hScl]; trivial
  have hcl : ∀ q ∈ AddSubgroup.closure Sset,
      ∃ H : ((leg t).map (algebraMap K F)).toAffine.Point,
        QuotientAddGroup.mk H = q ∧ σ0 (ι H) = ι H := fun q hq =>
    AddSubgroup.closure_induction
      (fun s hs => ⟨liftFn s, Classical.choose_spec (Quotient.exists_rep s),
        hσG _ (Finset.mem_image_of_mem ι
          (Finset.mem_image_of_mem liftFn (hSfin.mem_toFinset.mpr hs)))⟩)
      ⟨0, rfl, by rw [map_zero, map_zero]⟩
      (fun _ _ _ _ ⟨H₁, hq₁, hf₁⟩ ⟨H₂, hq₂, hf₂⟩ =>
        ⟨H₁ + H₂, by rw [QuotientAddGroup.mk_add, hq₁, hq₂],
          by rw [map_add, map_add, hf₁, hf₂]⟩)
      (fun _ _ ⟨H₁, hq₁, hf₁⟩ =>
        ⟨-H₁, by rw [QuotientAddGroup.mk_neg, hq₁],
          by rw [map_neg, map_neg, hf₁]⟩) hq
  obtain ⟨H, hHq, hHfix⟩ := hcl _ hmem
  have hT : R' - H ∈ AddCommGroup.torsion _ := by
    rw [← neg_add_eq_sub]; exact QuotientAddGroup.eq.mp hHq
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hT
  obtain ⟨n, hn, hnT⟩ := hT
  refine ⟨n, hn, ?_⟩
  have hR_sum : R' = H + (R' - H) := (add_sub_cancel H R').symm
  conv_lhs => rw [hR_sum]
  rw [map_add ι, map_add σ0, hHfix, add_sub_add_left_eq_sub, nsmul_sub,
    ← map_nsmul, ← map_nsmul, hnT, map_zero, map_zero, sub_self]

private lemma fg_leg_finset
    {K F Kbar : Type u} [Field K] [CharP K 3] [Field F] [CharP F 3] [Algebra K F]
    [dF : DecidableEq F] [Field Kbar] [CharP Kbar 3] [Algebra K Kbar]
    (valF : F →+* Kbar) (hcomp : ∀ r : K, valF (algebraMap K F r) = algebraMap K Kbar r)
    {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    {lam0 : Kbar} (hlam0 : lam0 = algebraMap K Kbar t)
    (hFG : AddGroup.FG
      (((leg t).map (algebraMap K F)).toAffine.Point ⧸
        AddCommGroup.torsion ((leg t).map (algebraMap K F)).toAffine.Point)) :
    ∃ G : Finset ((leg lam0).toAffine.Point),
      ∀ (R : (leg lam0).toAffine.Point),
        (∀ x y h, R = Point.some x y h → x ∈ valF.fieldRange ∧ y ∈ valF.fieldRange) →
        ∀ (σ0 : (leg lam0).toAffine.Point →+ (leg lam0).toAffine.Point),
          (∀ g ∈ G, σ0 g = g) →
          ∃ n : ℕ, 0 < n ∧ n • (σ0 R - R) = 0 := by
  have hd : dF = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hd
  exact fg_leg_finset_aux valF hcomp ht0 ht1 hlam0 hFG

private lemma disproof_core
    (k : Type u) [Field k] [CharP k 3] (hk_equiv : ZMod 3 ≃+* k)
    (Kbar : Type u) [Field Kbar] [CharP Kbar 3]
    [Algebra (RatFunc k) Kbar] [Algebra k Kbar] [IsScalarTower k (RatFunc k) Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic (RatFunc k) Kbar]
    (L : IntermediateField (RatFunc k) Kbar)
    (hS0 : HasTwoPowerTorsion L.toSubfield
      (algebraMap (RatFunc k) Kbar (RatFunc.X : RatFunc k)))
    (hFG : AddGroup.FG
      (((leg (RatFunc.X : RatFunc k)).map (algebraMap (RatFunc k) L)).toAffine.Point ⧸
        AddCommGroup.torsion
          ((leg (RatFunc.X : RatFunc k)).map (algebraMap (RatFunc k) L)).toAffine.Point)) :
    False := by
  let K : Type u := RatFunc k
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  let t : K := RatFunc.X
  have ht0 : t ≠ 0 := ratFunc_X_ne_zero k
  have ht1 : t ≠ 1 := ratFunc_X_ne_one k
  let S : Subfield Kbar := L.toSubfield
  let tbar : Kbar := algebraMap K Kbar t
  obtain ⟨i, hi⟩ : ∃ i : Kbar, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq (-1 : Kbar) (n := 2) (by omega)
  obtain ⟨a₀, ha₀4⟩ : ∃ a₀ : Kbar, a₀ ^ 4 = tbar :=
    IsAlgClosed.exists_pow_nat_eq tbar (n := 4) (by omega)
  -- Step 3: Obtain E₀ = F_9(a₀) ≤ Kbar and the (a₀ - i)-adic valuation w₀ with w₀(u₁) = -1
  obtain ⟨E₀, w₀, hi_mem0, ha₀_mem0, hK_le_E₀, hu1_mem0, hvu1_0⟩ :=
    exists_base_dval hk_equiv (algebraMap K Kbar).injective hi ha₀4
  -- Step 4: Define the recursive sequence (u_m, a_m) and build the valuation tower E_m
  let ua : ℕ → Kbar × Kbar := fun m =>
    Nat.rec (a₀ ^ 2, a₀)
      (fun _ prev =>
        let u' := prev.2 / (1 + prev.1)
        let a' := Classical.choose (IsAlgClosed.exists_pow_nat_eq u' (n := 2) (by omega))
        (u', a')) m
  let uSeq : ℕ → Kbar := fun m => (ua m).1
  let aSeq : ℕ → Kbar := fun m => (ua m).2
  let lamSeq : ℕ → Kbar := fun m => (uSeq m) ^ 2
  have ha_sq : ∀ m, (aSeq m) ^ 2 = uSeq m := by
    intro m; cases m with
    | zero => rfl
    | succ m =>
      exact Classical.choose_spec
        (IsAlgClosed.exists_pow_nat_eq ((ua m).2 / (1 + (ua m).1)) (n := 2) (by omega))
  have hu_succ : ∀ m, uSeq (m + 1) = aSeq m / (1 + uSeq m) := fun _ => rfl
  have hlam_zero : lamSeq 0 = tbar := by
    change (a₀ ^ 2) ^ 2 = tbar; rw [← pow_mul]; exact ha₀4
  have hlam_succ : ∀ m, lamSeq (m + 1) = nextLam (uSeq m) := fun m => by
    simp only [lamSeq, hu_succ, div_pow, ha_sq, nextLam]
  let tower : ∀ m : ℕ, TowerStep ua m :=
    buildTower E₀ w₀ ua ha_sq hu_succ hu1_mem0 hvu1_0
  have hE_mono : ∀ m, (tower m).E ≤ (tower (m + 1)).E := fun m =>
    quadSubfield_le (tower m).E (tower m).w
      (by by_cases hm : m = 0 <;> simp [hm]) (tower m).hvu (ha_sq (m + 1))
  have hE0_le : ∀ m, E₀ ≤ (tower m).E := fun m => by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact le_trans ih (hE_mono m)
  have hE_indep : ∀ m, ∃ b : Fin (2 ^ m) → Kbar,
      (∀ j, b j ∈ (tower m).E) ∧
      (∀ c : Fin (2 ^ m) → E₀, (∑ j, (c j : Kbar) * b j) = 0 →
        ∀ j, c j = 0) := by
    intro m; induction m with
    | zero =>
      refine ⟨fun _ => 1, fun _ => E₀.one_mem, fun c hc j => ?_⟩
      have hsum : (∑ k : Fin (2 ^ 0), (c k : Kbar) * (1 : Kbar)) = (c 0 : Kbar) := by
        change (∑ k : Fin 1, (c k : Kbar) * (1 : Kbar)) = (c 0 : Kbar)
        rw [Fin.sum_univ_one, mul_one]
      rw [hsum] at hc
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
      rw [hj0]; exact Subtype.ext hc
    | succ m ih =>
      obtain ⟨b, hbE, hli⟩ := ih
      obtain ⟨b', hbE', hli'⟩ := quadSubfield_indep_double (E₀ := E₀) (tower m).w
        (by by_cases hm : m = 0 <;> simp [hm]) (tower m).hvu (ha_sq (m + 1))
        (hE0_le m) hbE hli
      let eqv : Fin (2 ^ (m + 1)) ≃ Fin (2 * 2 ^ m) := finCongr (by ring)
      refine ⟨b' ∘ eqv, fun j => hbE' (eqv j), fun c hc j => ?_⟩
      have hc' : (∑ k : Fin (2 * 2 ^ m), (c (eqv.symm k) : Kbar) * b' k) = 0 := by
        have hsc := eqv.sum_comp (fun k => (c (eqv.symm k) : Kbar) * b' k)
        rw [← hsc]; simpa using hc
      simpa using hli' (c ∘ eqv.symm) hc' (eqv j)
  -- Non-degeneracy: u_m ≠ 0, u_m ≠ 1, 1 + u_m ≠ 0, a_m ≠ 0 for all m
  have hu_nondeg : ∀ m, uSeq m ≠ 0 ∧ uSeq m ≠ 1 ∧ 1 + uSeq m ≠ 0 ∧ aSeq m ≠ 0 := by
    intro m; cases m with
    | zero =>
      have htbar0 : tbar ≠ 0 :=
          fun h => ht0 ((algebraMap K Kbar).injective (h.trans (map_zero _).symm))
      have htbar1 : tbar ≠ 1 :=
          fun h => ht1 ((algebraMap K Kbar).injective (h.trans (map_one _).symm))
      have hu0 : uSeq 0 ≠ 0 := fun h => htbar0 (by rw [← hlam_zero]; simp [lamSeq, h])
      have hu1 : uSeq 0 ≠ 1 := fun h => htbar1 (by rw [← hlam_zero]; simp [lamSeq, h])
      have hum1 : 1 + uSeq 0 ≠ 0 := fun h => by
        have : uSeq 0 = -1 := eq_neg_of_add_eq_zero_right h
        exact htbar1 (by rw [← hlam_zero]; simp [lamSeq, this])
      have ha0 : aSeq 0 ≠ 0 := fun h => hu0 (by rw [← ha_sq 0, h]; simp)
      exact ⟨hu0, hu1, hum1, ha0⟩
    | succ m =>
      have hv := (tower m).hvu
      have hne_top : ((if m = 0 then -1 else 1 : ℤ) : WithTop ℤ) ≠ ⊤ := WithTop.coe_ne_top
      have hne_zero : ((if m = 0 then -1 else 1 : ℤ) : WithTop ℤ) ≠ (0 : ℤ) := by
        by_cases hm : m = 0 <;> simp [hm]
      have hu0 : uSeq (m + 1) ≠ 0 := fun h => by
        have : (⟨uSeq (m + 1), (tower m).hu_mem⟩ : (tower m).E) = 0 := Subtype.ext h
        rw [this, (tower m).w.v_zero] at hv; exact hne_top hv.symm
      have hu1 : uSeq (m + 1) ≠ 1 := fun h => by
        have : (⟨uSeq (m + 1), (tower m).hu_mem⟩ : (tower m).E) = 1 := Subtype.ext h
        rw [this, (tower m).w.v_one] at hv; exact hne_zero hv.symm
      have hum1 : 1 + uSeq (m + 1) ≠ 0 := fun h => by
        have : (⟨uSeq (m + 1), (tower m).hu_mem⟩ : (tower m).E) = -1 :=
          Subtype.ext (eq_neg_of_add_eq_zero_right h)
        rw [this, (tower m).w.v_neg, (tower m).w.v_one] at hv; exact hne_zero hv.symm
      have ha0 : aSeq (m + 1) ≠ 0 := fun h => hu0 (by rw [← ha_sq (m + 1), h]; simp)
      exact ⟨hu0, hu1, hum1, ha0⟩
  have hlam_nondeg : ∀ m, lamSeq m ≠ 0 ∧ lamSeq m ≠ 1 := fun m =>
    ⟨pow_ne_zero 2 (hu_nondeg m).1, u_sq_ne_one (hu_nondeg m).2.1 (hu_nondeg m).2.2.1⟩
  -- Step 5: Every u_m, a_m, and i lie in S = L.toSubfield
  have hS_all : ∀ m, HasTwoPowerTorsion S (lamSeq m) := fun m => by
    induction m with
    | zero => rwa [hlam_zero]
    | succ m ih =>
      rw [hlam_succ]
      exact hasTwoPowerTorsion_next S (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2.1 hi ih
  have hu_in_S : ∀ m, uSeq m ∈ S := fun m =>
    (four_torsion_mem S (hu_nondeg m).1 (hu_nondeg m).2.1 (hu_nondeg m).2.2.1 hi (hS_all m)).1
  have hi_in_S : i ∈ S :=
    (four_torsion_mem S (hu_nondeg 0).1 (hu_nondeg 0).2.1 (hu_nondeg 0).2.2.1 hi (hS_all 0)).2
  have ha_in_S : ∀ m, aSeq m ∈ S := fun m =>
    eight_torsion_mem S (hu_nondeg m).2.2.2
      (by rw [ha_sq]; exact (hu_nondeg m).2.1)
      (by rw [ha_sq]; exact (hu_nondeg m).2.2.1)
      hi (by rw [ha_sq]; exact hS_all m)
  -- Step 6: Composed 2^m-isogeny Phi m and dual map Psi m between leg (lamSeq 0) and leg (lamSeq m)
  let ic := buildIsoChain S uSeq lamSeq (fun _ => rfl) hlam_succ
    (fun m => ⟨(hu_nondeg m).1, (hu_nondeg m).2.1, (hu_nondeg m).2.2.1⟩) hu_in_S
  let Phi := ic.Phi
  let Psi := ic.Psi
  have hPhi_Psi := ic.phi_psi
  have hPsi_in_S := ic.psi_in_S
  have hPhi_aut := ic.phi_aut
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap K L).injective 3
  obtain ⟨G, hG_kill⟩ :=
    fg_leg_finset (K := K) L.val.toRingHom (fun _ => rfl) ht0 ht1 hlam_zero hFG
  let ptCoords : (leg (lamSeq 0)).toAffine.Point → Finset Kbar
    | 0 => ∅
    | Point.some x y _ => {x, y}
  let C₀ : Finset Kbar := G.biUnion ptCoords
  -- Step 8: Build the finite extension M₀ = E₀(C₀) and tower M_m = M_{m-1}(a_m), find m ≥ 1
  -- with a_m ∉ M_{m-1}
  have halg_E₀ : Algebra.IsAlgebraic E₀ Kbar := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq0, hqx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
    let κhom : K →+* E₀ :=
      { toFun := fun r => ⟨algebraMap K Kbar r, hK_le_E₀ r⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
    refine ⟨q.map κhom, Polynomial.map_ne_zero hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap E₀ Kbar).comp κhom = algebraMap K Kbar := by ext r; rfl
    rw [this, ← Polynomial.aeval_def]; exact hqx
  obtain ⟨m, τ, hm1, hτE₀, hC0_B, hτu, hτα⟩ :=
    exists_flip_aut E₀ halg_E₀ uSeq aSeq ha₀_mem0 ha_sq hu_succ
      (fun r => (tower r).E) rfl
      (fun r z hz => by
        rcases hz with ⟨x, y, rfl⟩
        exact ⟨x.1, y.1, x.2, y.2, rfl⟩)
      hE_indep C₀
  have hτi : τ i = i := hτE₀ i hi_mem0
  have hτ_um1 : τ (uSeq (m + 1)) = -uSeq (m + 1) := by
    rw [hu_succ, map_div₀, map_add, map_one, hτα, hτu m le_rfl, neg_div]
  have hτ_lam0 : τ (lamSeq 0) = lamSeq 0 := by simp [lamSeq, hτu 0 (by omega)]
  have hτ_lam1 : τ (lamSeq (m + 1)) = lamSeq (m + 1) := by simp [lamSeq, hτ_um1]
  have hτ_am1 : τ (aSeq (m + 1)) = i * aSeq (m + 1) ∨ τ (aSeq (m + 1)) = -(i * aSeq (m + 1)) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    calc (τ (aSeq (m + 1))) ^ 2 = τ ((aSeq (m + 1)) ^ 2) := (map_pow τ _ 2).symm
      _ = -uSeq (m + 1) := by rw [ha_sq (m + 1), hτ_um1]
      _ = i ^ 2 * (aSeq (m + 1)) ^ 2 := by rw [hi, ha_sq (m + 1)]; ring
      _ = (i * aSeq (m + 1)) ^ 2 := by ring
  have hτ_fix_G : ∀ g ∈ G,
      legCast hτ_lam0 (leg_point_map τ.toRingHom (g)) = g := by
    intro g hg
    cases hP : g with
    | zero =>
      rw [← Point.zero_def]
      exact map_zero (legEmbedHom τ.toRingHom hτ_lam0)
    | some x y hns =>
      have hxC : x ∈ C₀ := Finset.mem_biUnion.mpr ⟨g, hg, by simp [ptCoords, hP]⟩
      have hyC : y ∈ C₀ := Finset.mem_biUnion.mpr ⟨g, hg, by simp [ptCoords, hP]⟩
      obtain ⟨hl0, hl1⟩ := hlam_nondeg 0
      have he := (leg_equation (lamSeq 0) x y).mp hns.1
      have heG : (τ.toRingHom y) ^ 2 =
          τ.toRingHom x * (τ.toRingHom x - 1) * (τ.toRingHom x - lamSeq 0) := by
        change (τ y) ^ 2 = τ x * (τ x - 1) * (τ x - lamSeq 0)
        rw [hC0_B x hxC, hC0_B y hyC]; exact he
      change legEmbedHom τ.toRingHom hτ_lam0 (mkPt hl0 hl1 x y he) = mkPt hl0 hl1 x y he
      refine (legEmbedHom_mkPt τ.toRingHom hτ_lam0 hl0 hl1 hl0 hl1 x y he heG).trans ?_
      simp only [mkPt, Point.some.injEq]
      exact ⟨hC0_B x hxC, hC0_B y hyC⟩
  -- Step 10: Construct U_{m+1} on leg (lamSeq (m+1)), pull back via Psi (m+1) to E(L),
  -- apply τ and Phi (m+1), and contradict ulmerDiff_not_torsion on (tower (m+1)).w!
  set a' := aSeq (m + 1)
  have ha'4 : a' ^ 4 = lamSeq (m + 1) := by
    simp only [lamSeq, ← ha_sq (m + 1), a']; ring
  obtain ⟨hlm0, hlm1⟩ := hlam_nondeg (m + 1)
  set U : (leg (lamSeq (m + 1))).toAffine.Point := ulmerPt hlm0 hlm1 hi ha'4
  have hU_in_S : ∀ x y h, U = Point.some x y h → x ∈ S ∧ y ∈ S := by
    intro x y h heq
    obtain ⟨rfl, rfl⟩ := Point.some.inj heq
    have haS : a' ∈ S := ha_in_S (m + 1)
    exact ⟨haS, S.mul_mem (S.mul_mem hi_in_S haS) (S.pow_mem (S.sub_mem haS S.one_mem) 2)⟩
  let σ0 : (leg (lamSeq 0)).toAffine.Point →+ (leg (lamSeq 0)).toAffine.Point :=
    legEmbedHom τ.toRingHom hτ_lam0
  let σ1 : (leg (lamSeq (m + 1))).toAffine.Point →+ (leg (lamSeq (m + 1))).toAffine.Point :=
    legEmbedHom τ.toRingHom hτ_lam1
  obtain ⟨n, hn_pos, hkill0⟩ :=
    hG_kill (Psi (m + 1) U) (fun x y h hR =>
      let ⟨hx, hy⟩ := hPsi_in_S (m + 1) U hU_in_S x y h hR
      ⟨⟨⟨x, hx⟩, rfl⟩, ⟨⟨y, hy⟩, rfl⟩⟩) σ0 hτ_fix_G
  have hτa4 : (τ a') ^ 4 = lamSeq (m + 1) := by
    rw [← map_pow, ha'4, hτ_lam1]
  have hσ1U : σ1 U = ulmerPt hlm0 hlm1 hi hτa4 :=
    legEmbedHom_ulmerPt τ.toRingHom hτ_lam1 hlm0 hlm1 hlm0 hlm1 hi ha'4 rfl hτi hi hτa4
  have hkill1 : (n * 2 ^ (m + 1) : ℕ) •
      (ulmerPt hlm0 hlm1 hi hτa4 - ulmerPt hlm0 hlm1 hi ha'4) = 0 := by
    have hap := congrArg (Phi (m + 1)) hkill0
    rw [map_zero, map_nsmul, map_sub] at hap
    have hcomm : Phi (m + 1) (σ0 (Psi (m + 1) U)) = σ1 (Phi (m + 1) (Psi (m + 1) U)) :=
      (hPhi_aut (m + 1) τ (fun j hj => hτu j (by omega)) hτ_lam1 hτ_lam0 (Psi (m + 1) U)).symm
    rw [hcomm, hPhi_Psi, map_nsmul, ← nsmul_sub, ← mul_nsmul, hσ1U, mul_comm] at hap
    exact hap
  have hN_pos : 1 ≤ n * 2 ^ (m + 1) := Nat.mul_pos hn_pos (by positivity)
  obtain ⟨ham1_mem, hvam1⟩ := (tower (m + 1)).ha_val (by omega)
  exact ulmer_tower_contradiction (tower (m + 1)).E (tower (m + 1)).w
    hlm0 hlm1 hi ha'4 hτa4 (hE0_le (m + 1) hi_mem0) ham1_mem hvam1 hτ_am1
    (n * 2 ^ (m + 1)) hN_pos hkill1

private lemma disproof_impl : ¬ (type_of% @OMA.S_mo_477358.main.{u}) := by
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hk_equiv : ZMod 3 ≃+* ULift.{u} (ZMod 3) :=
    { Equiv.ulift.symm with
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : CharP (ULift.{u} (ZMod 3)) 3 :=
    charP_of_injective_ringHom hk_equiv.toRingHom.injective 3
  have : CharP (RatFunc (ULift.{u} (ZMod 3))) 3 :=
    charP_of_injective_algebraMap
      (algebraMap (ULift.{u} (ZMod 3)) (RatFunc (ULift.{u} (ZMod 3)))).injective 3
  have : (leg (RatFunc.X : RatFunc (ULift.{u} (ZMod 3)))).IsElliptic :=
    leg_isElliptic _ (ratFunc_X_ne_zero _) (ratFunc_X_ne_one _)
  have : CharP (AlgebraicClosure (RatFunc (ULift.{u} (ZMod 3)))) 3 :=
    charP_of_injective_algebraMap
      (algebraMap (RatFunc (ULift.{u} (ZMod 3)))
        (AlgebraicClosure (RatFunc (ULift.{u} (ZMod 3))))).injective 3
  have hS0 : ∀ {K : Type u} [Field K] [CharP K 3] (t : K)
        (Kbar : Type u) [Field Kbar] [CharP Kbar 3] [Algebra K Kbar],
      HasTwoPowerTorsion
        (OMA.S_mo_477358.primeToPTorsionField 3 (leg t) Kbar).toSubfield
        (algebraMap K Kbar t) := by
    intro K _ _ t Kbar _ _ _ r x y hns hr
    have hmap : (leg t).map (algebraMap K Kbar) = leg (algebraMap K Kbar t) :=
      leg_map (algebraMap K Kbar) t
    have hns' : ((leg t).map (algebraMap K Kbar)).toAffine.Nonsingular x y := hmap.symm ▸ hns
    have hr' : (2 ^ r : ℕ) •
        (Point.some x y hns' : ((leg t).map (algebraMap K Kbar)).toAffine.Point) = 0 := by
      revert hns'; rw [hmap]; intro hns'; exact hr
    have hpos : 0 < 2 ^ r := by positivity
    have hcop : (2 ^ r).Coprime 3 := Nat.Coprime.pow_left r (by norm_num)
    exact ⟨IntermediateField.subset_adjoin K _ ⟨2 ^ r, x, y, hns', hpos, hcop, hr', Or.inl rfl⟩,
      IntermediateField.subset_adjoin K _ ⟨2 ^ r, x, y, hns', hpos, hcop, hr', Or.inr rfl⟩⟩
  exact disproof_core (ULift.{u} (ZMod 3)) hk_equiv
    (AlgebraicClosure (RatFunc (ULift.{u} (ZMod 3))))
    (OMA.S_mo_477358.primeToPTorsionField 3 (leg RatFunc.X)
      (AlgebraicClosure (RatFunc (ULift.{u} (ZMod 3)))))
    (hS0 RatFunc.X (AlgebraicClosure (RatFunc (ULift.{u} (ZMod 3)))))
    (hmain 3 (ULift.{u} (ZMod 3)) (RatFunc (ULift.{u} (ZMod 3)))
      (ratFunc_isCurveFunctionField _) (leg RatFunc.X) (leg_X_j_not_const _)
      (AlgebraicClosure (RatFunc (ULift.{u} (ZMod 3)))))

end Disproof

end MO477358Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477358.main) :=
  MO477358Proof.disproof_impl
