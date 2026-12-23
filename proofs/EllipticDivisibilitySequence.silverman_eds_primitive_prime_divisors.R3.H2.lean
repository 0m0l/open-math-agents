import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3

-- Step EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R3.H2: hypothesis H2 of reduction EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R3
-- Credit: @pankajarm (reusing IsMultSeq, bridge, and height_quadratic from the merged proof of
-- EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H1 by @yus100)

/-!
# Bounded quadratic height along an elliptic divisibility sequence orbit

For `Q n = Rat.divInt (W (n + 1) * W (n - 1)) (W n ^ 2) = x - X n` (`n ≥ 1`),
`height_quadratic` gives `|h(X n) - c * n^2| ≤ C` with `c > 0`, and
`Height.logHeight₁_sub_le` transfers this to `Q n = x - X n` up to an `O(1)` additive error
(with `n = 0` absorbed into the constant `D`).
-/

namespace OMA.SilvermanEDS

open Polynomial Filter


/-- Numerator of the duplication map on x-coordinates. -/
def dblN (E : WeierstrassCurve ℚ) (x : ℚ) : ℚ := x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈
/-- Denominator of the duplication map on x-coordinates. -/
def dblM (E : WeierstrassCurve ℚ) (x : ℚ) : ℚ := 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆
/-- First coordinate of the add-sub map, at `(s, t, 1)`. -/
def asF0 (E : WeierstrassCurve ℚ) (s t : ℚ) : ℚ := s ^ 2 - E.b₄ * s - E.b₆ * t - E.b₈
/-- Second coordinate of the add-sub map, at `(s, t, 1)`. -/
def asF1 (E : WeierstrassCurve ℚ) (s t : ℚ) : ℚ := 2 * t * s + E.b₂ * s + E.b₄ * t + E.b₆

/-- `X n` behaves like the x-coordinate of `n • P` for a non-torsion point `P` (indices `≥ 1`). -/
def IsMultSeq (E : WeierstrassCurve ℚ) (X : ℕ → ℚ) : Prop :=
  (∀ a b : ℕ, 0 < b → b < a → X a ≠ X b ∧
    (X a - X b) ^ 2 * (X (a + b) * X (a - b)) = asF0 E (X a * X b) (X a + X b) ∧
    (X a - X b) ^ 2 * (X (a + b) + X (a - b)) = asF1 E (X a * X b) (X a + X b)) ∧
  (∀ a : ℕ, 0 < a → dblM E (X a) ≠ 0 ∧ X (2 * a) * dblM E (X a) = dblN E (X a))

/- ### Group-law formulas for x-coordinates, over any field

`gN`, `gM`, `gF0`, `gF1` are `dblN`, `dblM`, `asF0`, `asF1` over a general commutative ring
(`gF0 E s t`, `gF1 E s t` and `t ^ 2 - 4 * s` are the coordinates of Mathlib's
`WeierstrassCurve.addSubMap` at `![s, t, 1]`). -/

section GroupLaw

open WeierstrassCurve WeierstrassCurve.Affine

/-- Numerator of the duplication map on x-coordinates (any commutative ring). -/
def gN {R : Type*} [CommRing R] (E : WeierstrassCurve R) (x : R) : R :=
  x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈
/-- Denominator of the duplication map on x-coordinates (any commutative ring). -/
def gM {R : Type*} [CommRing R] (E : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆
/-- First coordinate of the add-sub map, at `(s, t, 1)` (any commutative ring). -/
def gF0 {R : Type*} [CommRing R] (E : WeierstrassCurve R) (s t : R) : R :=
  s ^ 2 - E.b₄ * s - E.b₆ * t - E.b₈
/-- Second coordinate of the add-sub map, at `(s, t, 1)` (any commutative ring). -/
def gF1 {R : Type*} [CommRing R] (E : WeierstrassCurve R) (s t : R) : R :=
  2 * t * s + E.b₂ * s + E.b₄ * t + E.b₆

theorem dblN_eq_gN (E : WeierstrassCurve ℚ) (x : ℚ) : dblN E x = gN E x := rfl
theorem dblM_eq_gM (E : WeierstrassCurve ℚ) (x : ℚ) : dblM E x = gM E x := rfl
theorem asF0_eq_gF0 (E : WeierstrassCurve ℚ) (s t : ℚ) : asF0 E s t = gF0 E s t := rfl
theorem asF1_eq_gF1 (E : WeierstrassCurve ℚ) (s t : ℚ) : asF1 E s t = gF1 E s t := rfl

/-- Sum of the numerators of `x(P₁ + P₂)` and `x(P₁ - P₂)` (chord formula cleared of
denominators), on the curve. -/
theorem addsub_sum_poly {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x₁ y₁ x₂ y₂ : R}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂) :
    ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) +
      ((y₁ - E.toAffine.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.toAffine.negY x₂ y₂) * (x₁ - x₂) -
        (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) = gF1 E (x₁ * x₂) (x₁ + x₂) := by
  rw [Affine.equation_iff] at h₁ h₂
  simp only [gF1, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
  linear_combination 2 * h₁ + 2 * h₂

/-- Product of the numerators of `x(P₁ + P₂)` and `x(P₁ - P₂)`, on the curve. -/
theorem addsub_prod_poly {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x₁ y₁ x₂ y₂ : R}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂) :
    ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
      ((y₁ - E.toAffine.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.toAffine.negY x₂ y₂) * (x₁ - x₂) -
        (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) = (x₁ - x₂) ^ 2 * gF0 E (x₁ * x₂) (x₁ + x₂) := by
  rw [Affine.equation_iff] at h₁ h₂
  simp only [gF0, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, negY]
  linear_combination
    (E.a₁^2*x₁*x₂ - E.a₁^2*x₂^2 + E.a₁*E.a₃*x₁ - E.a₁*E.a₃*x₂ + E.a₁*x₁*y₁ - 2*E.a₁*x₂*y₂
      - E.a₂*x₁^2 + 4*E.a₂*x₁*x₂ - 2*E.a₂*x₂^2 + E.a₃*y₁ - 2*E.a₃*y₂ + E.a₄*x₁ + E.a₆ - x₁^3
      + 2*x₁^2*x₂ + 2*x₁*x₂^2 - 2*x₂^3 + y₁^2 - 2*y₂^2) * h₁ +
    (-E.a₁^2*x₁^2 + E.a₁^2*x₁*x₂ - E.a₁*E.a₃*x₁ + E.a₁*E.a₃*x₂ + E.a₁*x₂*y₂ - 4*E.a₂*x₁^2
      + 4*E.a₂*x₁*x₂ - E.a₂*x₂^2 + E.a₃*y₂ - 2*E.a₄*x₁ + E.a₄*x₂ - E.a₆ - 4*x₁^3 + 2*x₁^2*x₂
      + 2*x₁*x₂^2 - x₂^3 + y₂^2) * h₂

/-- On the curve, `gM E x` is the square of `2y + a₁x + a₃`. -/
theorem gM_eq_sq {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x y : R}
    (h : E.toAffine.Equation x y) : gM E x = (y - E.toAffine.negY x y) ^ 2 := by
  rw [Affine.equation_iff] at h
  simp only [gM, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
  linear_combination (-4 : R) * h

/-- Numerator of `x(2P)` (tangent formula cleared of denominators), on the curve. -/
theorem dbl_poly {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x y : R}
    (h : E.toAffine.Equation x y) :
    (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) ^ 2 +
      E.a₁ * (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) * (y - E.toAffine.negY x y) -
        (E.a₂ + x + x) * (y - E.toAffine.negY x y) ^ 2 = gN E x := by
  rw [Affine.equation_iff] at h
  simp only [gN, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, negY]
  linear_combination (-E.a₁ ^ 2 - 4 * E.a₂ - 8 * x) * h

variable {F : Type*} [Field F]

/-- The x-coordinates `x₃`, `x₄` of `P₁ + P₂` and `P₁ - P₂` (`x₁ ≠ x₂`) satisfy
`(x₁ - x₂)² x₃ x₄ = F₀(x₁x₂, x₁ + x₂)` and `(x₁ - x₂)² (x₃ + x₄) = F₁(x₁x₂, x₁ + x₂)`. -/
theorem addX_add_sub [DecidableEq F] (E : WeierstrassCurve F) {x₁ y₁ x₂ y₂ : F}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) *
        E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂))) =
      gF0 E (x₁ * x₂) (x₁ + x₂) ∧
    (x₁ - x₂) ^ 2 * (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) +
        E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂))) =
      gF1 E (x₁ * x₂) (x₁ + x₂) := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hs := addsub_sum_poly E h₁ h₂
  have hp := addsub_prod_poly E h₁ h₂
  rw [slope_of_X_ne hx, slope_of_X_ne hx]
  generalize E.toAffine.negY x₂ y₂ = z at hs hp ⊢
  have hℓ : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hd
  have hm : (y₁ - z) / (x₁ - x₂) * (x₁ - x₂) = y₁ - z := div_mul_cancel₀ _ hd
  generalize (y₁ - y₂) / (x₁ - x₂) = ℓ at hℓ ⊢
  generalize (y₁ - z) / (x₁ - x₂) = m at hm ⊢
  simp only [addX]
  have e3 : (x₁ - x₂) ^ 2 * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂) =
      (y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    linear_combination (ℓ * (x₁ - x₂) + (y₁ - y₂) + E.a₁ * (x₁ - x₂)) * hℓ
  have e4 : (x₁ - x₂) ^ 2 * (m ^ 2 + E.a₁ * m - E.a₂ - x₁ - x₂) =
      (y₁ - z) ^ 2 + E.a₁ * (y₁ - z) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    linear_combination (m * (x₁ - x₂) + (y₁ - z) + E.a₁ * (x₁ - x₂)) * hm
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination ((x₁ - x₂) ^ 2 * (m ^ 2 + E.a₁ * m - E.a₂ - x₁ - x₂)) * e3 +
      ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) * e4 + hp
  · linear_combination e3 + e4 + hs

/-- Duplication on x-coordinates: if `P = (x, y)` is not 2-torsion then
`x(2P) * gM x = gN x` (and `gM x = (2y + a₁x + a₃)²`). -/
theorem addX_self [DecidableEq F] (E : WeierstrassCurve F) {x y : F}
    (h : E.toAffine.Equation x y) (hy : y ≠ E.toAffine.negY x y) :
    E.toAffine.addX x x (E.toAffine.slope x x y y) * gM E x = gN E x := by
  have hD : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hM := gM_eq_sq E h
  have hN := dbl_poly E h
  rw [slope_of_Y_ne rfl hy, hM]
  generalize E.toAffine.negY x y = z at hD hN ⊢
  have hℓ : (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (y - z) * (y - z) =
      3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y := div_mul_cancel₀ _ hD
  generalize (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (y - z) = ℓ at hℓ ⊢
  simp only [addX]
  linear_combination (ℓ * (y - z) + (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) +
    E.a₁ * (y - z)) * hℓ + hN

/-- `HasX E P v`: the point `P` is affine with x-coordinate `v`. -/
def HasX (E : WeierstrassCurve F) (P : E.toAffine.Point) (v : F) : Prop :=
  ∃ (y : F) (h : E.toAffine.Nonsingular v y), P = Point.some v y h

theorem HasX.unique {E : WeierstrassCurve F} {P : E.toAffine.Point} {v v' : F}
    (h : HasX E P v) (h' : HasX E P v') : v = v' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', e⟩ := h'
  exact (Point.some.inj e).1

theorem HasX.ne_zero {E : WeierstrassCurve F} {P : E.toAffine.Point} {v : F}
    (h : HasX E P v) : P ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := h
  exact Point.some_ne_zero hy

theorem hasX_some (E : WeierstrassCurve F) {x y : F} (h : E.toAffine.Nonsingular x y) :
    HasX E (Point.some x y h) x := ⟨y, h, rfl⟩

/-- Addition and subtraction of affine points with distinct x-coordinates, on x-coordinates. -/
theorem HasX.add_sub [DecidableEq F] {E : WeierstrassCurve F} {P Q : E.toAffine.Point} {x₁ x₂ : F}
    (hP : HasX E P x₁) (hQ : HasX E Q x₂) (hx : x₁ ≠ x₂) :
    ∃ x₃ x₄ : F, HasX E (P + Q) x₃ ∧ HasX E (P - Q) x₄ ∧
      (x₁ - x₂) ^ 2 * (x₃ * x₄) = gF0 E (x₁ * x₂) (x₁ + x₂) ∧
      (x₁ - x₂) ^ 2 * (x₃ + x₄) = gF1 E (x₁ * x₂) (x₁ + x₂) := by
  obtain ⟨y₁, h₁, rfl⟩ := hP
  obtain ⟨y₂, h₂, rfl⟩ := hQ
  have key := addX_add_sub E h₁.1 h₂.1 hx
  have hadd : HasX E (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)
      (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂)) := by
    rw [Point.add_of_X_ne hx]
    exact hasX_some E _
  have hsub : HasX E (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂)
      (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂))) := by
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
    exact hasX_some E _
  exact ⟨_, _, hadd, hsub, key.1, key.2⟩

/-- Duplication of an affine point whose double is affine, on x-coordinates. -/
theorem HasX.two [DecidableEq F] {E : WeierstrassCurve F} {P : E.toAffine.Point} {x₁ x₂ : F}
    (hP : HasX E P x₁) (h2 : HasX E (P + P) x₂) :
    gM E x₁ ≠ 0 ∧ x₂ * gM E x₁ = gN E x₁ := by
  obtain ⟨y₁, h₁, rfl⟩ := hP
  by_cases hy : y₁ = E.toAffine.negY x₁ y₁
  · rw [Point.add_self_of_Y_eq hy] at h2
    exact absurd rfl h2.ne_zero
  · rw [Point.add_self_of_Y_ne hy] at h2
    have hx := (hasX_some E _).unique h2
    constructor
    · rw [gM_eq_sq E h₁.1]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
    · rw [← hx]
      exact addX_self E h₁.1 hy

/-- An affine point that is not 2-torsion has an affine double. -/
theorem hasX_two_of_ne [DecidableEq F] {E : WeierstrassCurve F} {x y : F} (h : E.toAffine.Nonsingular x y)
    (hy : y ≠ E.toAffine.negY x y) :
    HasX E (Point.some x y h + Point.some x y h)
      (E.toAffine.addX x x (E.toAffine.slope x x y y)) := by
  rw [Point.add_self_of_Y_ne hy]
  exact hasX_some E _

end GroupLaw

/- ### The elliptic divisibility sequence side -/

section EDS

open WeierstrassCurve WeierstrassCurve.Affine

private lemma bridge_rel3 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (a b c : ℤ) :
    W (a + b) * W (a - b) * W c ^ 2 =
      W (a + c) * W (a - c) * W b ^ 2 - W (b + c) * W (b - c) * W a ^ 2 := by
  have h := hw.1 a b c
  simp only [IsEllipticNet.rel, add_zero] at h
  linear_combination h

private lemma bridge_rel1 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) =
      W (a + 1) * W (a - 1) * W b ^ 2 - W (b + 1) * W (b - 1) * W a ^ 2 := by
  have h := bridge_rel3 hw a b 1
  rw [h1, one_pow, mul_one] at h
  exact h

/-- Ward's sum identity for all `n ≥ 2`. -/
private lemma bridge_sum_identity {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h0 : W 0 = 0) (h1 : W 1 = 1) (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0) :
    ∀ n : ℕ, 2 ≤ n →
      W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
        W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) =
      (W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [h0, h1]
    ring
  | succ n hn ih =>
    have hrel_hi : W ((n : ℤ) + 3) * W ((n : ℤ) - 1) =
        W ((n : ℤ) + 2) * W (n : ℤ) * W 2 ^ 2 - W 3 * W ((n : ℤ) + 1) ^ 2 := by
      have h := bridge_rel1 hw h1 ((n : ℤ) + 1) 2
      have h_a1 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have h_a2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have h_a3 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have h_a4 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      rw [h_a1, h_a2, h_a3, h_a4] at h
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hrel_lo : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := bridge_rel1 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hwn1 : W ((n : ℤ) - 1) ≠ 0 := hnz ((n : ℤ) - 1) (by omega)
    have hcast : ((↑(n + 1) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    have h1' : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
    have h2' : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have h3' : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
    have h4' : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    rw [h1', h2', h3', h4']
    apply mul_left_cancel₀ hwn1
    linear_combination W ((n : ℤ) + 2) * ih +
      W 2 * W 3 * W (n : ℤ) ^ 2 * hrel_hi - W 2 * W 3 * W ((n : ℤ) + 1) ^ 2 * hrel_lo

/-- `u m = W (m + 1) * W (m - 1) / W m ^ 2`, so that `x(mP) = x - u m`. -/
private def bridgeU (W : ℤ → ℤ) (m : ℤ) : ℚ := (W (m + 1) : ℚ) * (W (m - 1) : ℚ) / (W m : ℚ) ^ 2

/-- The values of `W 0`, `W 2`, `W 3`, `W 4` in terms of the curve. -/
private lemma bridge_consts {W : ℤ → ℤ} (E : WeierstrassCurve ℚ) (x y : ℚ)
    (hxy : E.toAffine.Equation x y) (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) :
    W 0 = 0 ∧ (W 2 : ℚ) = y - E.toAffine.negY x y ∧ (W 2 : ℚ) ^ 2 = dblM E x ∧
      (W 3 : ℚ) = x * dblM E x - dblN E x ∧
      (W 4 : ℚ) + (W 2 : ℚ) ^ 5 = (W 2 : ℚ) * (W 3 : ℚ) * (6 * x ^ 2 + E.b₂ * x + E.b₄) := by
  have h0 : (W 0 : ℚ) = 0 := by rw [hψ 0, ψ_zero, evalEval_zero]
  have h2 : (W 2 : ℚ) = y - E.toAffine.negY x y := by
    rw [hψ 2, ψ_two, ψ₂, evalEval_polynomialY]
    simp only [negY]
    ring
  have h22 : (W 2 : ℚ) ^ 2 = dblM E x := by
    rw [h2]
    exact (gM_eq_sq E hxy).symm
  have h3 : (W 3 : ℚ) = x * dblM E x - dblN E x := by
    rw [hψ 3, ψ_three, evalEval_C]
    simp only [Ψ₃, dblM, dblN, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have h4 : (W 4 : ℚ) = (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
      10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) *
        (W 2 : ℚ) := by
    rw [hψ 4, ψ_four, evalEval_mul, evalEval_C, ← ψ_two, ← hψ 2]
    simp only [preΨ₄, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  refine ⟨by exact_mod_cast h0, h2, h22, h3, ?_⟩
  simp only [dblM, dblN] at h22 h3
  linear_combination h4 +
    (W 2 : ℚ) * ((W 2 : ℚ) ^ 2 + (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆)) * h22 -
    (W 2 : ℚ) * (6 * x ^ 2 + E.b₂ * x + E.b₄) * h3 + (W 2 : ℚ) * x ^ 2 * E.b_relation

/-- Ward's sum identity in terms of `u`: for `m ≥ 2`,
`u m ^ 2 * (u (m + 1) + u (m - 1)) = (6x² + b₂x + b₄) * u m - dblM x`. -/
private lemma bridge_u_step {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hxy : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) :
    bridgeU W ((n : ℤ) + 2) ^ 2 * (bridgeU W ((n : ℤ) + 3) + bridgeU W ((n : ℤ) + 1)) =
      (6 * x ^ 2 + E.b₂ * x + E.b₄) * bridgeU W ((n : ℤ) + 2) - dblM E x := by
  obtain ⟨h0, -, h22, -, hK⟩ := bridge_consts E x y hxy hψ
  have hS := bridge_sum_identity hw h0 h1 hnz (n + 2) (by omega)
  have e1 : ((n + 2 : ℕ) : ℤ) + 2 = (n : ℤ) + 4 := by push_cast; ring
  have e2 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
  have e3 : ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) := by push_cast; ring
  have e4 : ((n + 2 : ℕ) : ℤ) + 1 = (n : ℤ) + 3 := by push_cast; ring
  have e5 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  rw [e1, e2, e3, e4, e5] at hS
  have hS' : (W 2 : ℚ) * (W 3 : ℚ) * ((W ((n : ℤ) + 4) : ℚ) * (W ((n : ℤ) + 1) : ℚ) ^ 2 +
      (W (n : ℤ) : ℚ) * (W ((n : ℤ) + 3) : ℚ) ^ 2 +
      (W 2 : ℚ) ^ 2 * (W ((n : ℤ) + 2) : ℚ) ^ 3) =
      ((W 4 : ℚ) + (W 2 : ℚ) ^ 5) * (W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) + 2) : ℚ) *
        (W ((n : ℤ) + 3) : ℚ) := by exact_mod_cast hS
  have h23 : (W 2 : ℚ) * (W 3 : ℚ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (hnz 2 (by norm_num)))
      (Int.cast_ne_zero.mpr (hnz 3 (by norm_num)))
  have hA : (W ((n : ℤ) + 3) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hB : (W ((n : ℤ) + 1) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hC : (W ((n : ℤ) + 2) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have i1 : (n : ℤ) + 2 + 1 = (n : ℤ) + 3 := by ring
  have i2 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
  have i3 : (n : ℤ) + 3 + 1 = (n : ℤ) + 4 := by ring
  have i4 : (n : ℤ) + 3 - 1 = (n : ℤ) + 2 := by ring
  have i5 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
  have i6 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
  simp only [bridgeU, i1, i2, i3, i4, i5, i6]
  rw [← h22]
  generalize (W ((n : ℤ) + 3) : ℚ) = A at hS' hA ⊢
  generalize (W ((n : ℤ) + 1) : ℚ) = B at hS' hB ⊢
  generalize (W ((n : ℤ) + 2) : ℚ) = C at hS' hC ⊢
  generalize (W ((n : ℤ) + 4) : ℚ) = P at hS' ⊢
  generalize (W (n : ℤ) : ℚ) = Q at hS' ⊢
  rw [hK] at hS'
  have hS'' : P * B ^ 2 + Q * A ^ 2 + (W 2 : ℚ) ^ 2 * C ^ 3 =
      (6 * x ^ 2 + E.b₂ * x + E.b₄) * B * C * A := by
    apply mul_left_cancel₀ h23
    linear_combination hS'
  have l1 : (A * B / C ^ 2) ^ 2 * (P * C / A ^ 2 + C * Q / B ^ 2) =
      (P * B ^ 2 + Q * A ^ 2) / C ^ 3 := by
    field_simp
  have l2 : (6 * x ^ 2 + E.b₂ * x + E.b₄) * (A * B / C ^ 2) - (W 2 : ℚ) ^ 2 =
      ((6 * x ^ 2 + E.b₂ * x + E.b₄) * B * C * A - (W 2 : ℚ) ^ 2 * C ^ 3) / C ^ 3 := by
    field_simp
  rw [l1, l2]
  congr 1
  linear_combination hS''

/-- `X n = x - u n`, the x-coordinate of `n • P`. -/
private def bridgeX (W : ℤ → ℤ) (x : ℚ) (n : ℕ) : ℚ := x - bridgeU W (n : ℤ)

private lemma bridge_bU_ne_zero {W : ℤ → ℤ} (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) (m : ℤ)
    (hm : 2 ≤ m) : bridgeU W m ≠ 0 := by
  have hA : (W (m + 1) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hB : (W (m - 1) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hC : (W m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero 2 hC)

private lemma bridge_bU_inj {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) (a b : ℤ) (hb : 0 < b) (hab : b < a) :
    bridgeU W a ≠ bridgeU W b := by
  have ha' : (W a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hb' : (W b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hp : (W (a + b) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hq : (W (a - b) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hrel : (W (a + b) : ℚ) * (W (a - b) : ℚ) =
      (W (a + 1) : ℚ) * (W (a - 1) : ℚ) * (W b : ℚ) ^ 2 -
        (W (b + 1) : ℚ) * (W (b - 1) : ℚ) * (W a : ℚ) ^ 2 := by
    exact_mod_cast bridge_rel1 hw h1 a b
  intro h
  unfold bridgeU at h
  rw [div_eq_div_iff (pow_ne_zero 2 ha') (pow_ne_zero 2 hb')] at h
  exact mul_ne_zero hp hq (by linear_combination hrel + h)

/-- The step relation: `X (n + 3) + X (n + 1)` is given by the add-sub map at `X (n + 2)`, `x`. -/
private lemma bridge_X_step {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hxy : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) :
    (bridgeX W x (n + 2) - x) ^ 2 * (bridgeX W x (n + 3) + bridgeX W x (n + 1)) =
      gF1 E (bridgeX W x (n + 2) * x) (bridgeX W x (n + 2) + x) := by
  have hstep := bridge_u_step hw h1 E x y hxy hψ hnz n
  have e1 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have e2 : ((n + 3 : ℕ) : ℤ) = (n : ℤ) + 3 := by push_cast; ring
  have e3 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  simp only [bridgeX, e1, e2, e3, gF1]
  simp only [dblM] at hstep
  linear_combination (-1 : ℚ) * hstep

/-- `n • P` is affine with x-coordinate `X n`, for all `n ≥ 1`. -/
private lemma bridge_hasX {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hns : E.toAffine.Nonsingular x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) :
    HasX E ((n + 1) • Point.some x y hns) (bridgeX W x (n + 1)) ∧
      HasX E ((n + 2) • Point.some x y hns) (bridgeX W x (n + 2)) := by
  have hxy : E.toAffine.Equation x y := hns.1
  obtain ⟨h0, h2, h22, h3, -⟩ := bridge_consts E x y hxy hψ
  have hP : HasX E (Point.some x y hns) x := hasX_some E hns
  induction n with
  | zero =>
    constructor
    · have hx1 : bridgeX W x (0 + 1) = x := by
        simp [bridgeX, bridgeU, h0]
      rw [hx1, zero_add, one_smul]
      exact hP
    · have hw2 : (W 2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz 2 (by norm_num))
      have hy : y ≠ E.toAffine.negY x y := by
        intro hy
        rw [h2] at hw2
        exact hw2 (sub_eq_zero.mpr hy)
      have hd := hasX_two_of_ne hns hy
      have hf : E.toAffine.addX x x (E.toAffine.slope x x y y) * dblM E x = dblN E x :=
        addX_self E hxy hy
      have hx2 : bridgeX W x (0 + 2) = E.toAffine.addX x x (E.toAffine.slope x x y y) := by
        have hf' : E.toAffine.addX x x (E.toAffine.slope x x y y) * (W 2 : ℚ) ^ 2 =
            x * (W 2 : ℚ) ^ 2 - (W 3 : ℚ) := by
          rw [h3, h22]
          linear_combination hf
        have e1 : ((0 + 2 : ℕ) : ℤ) + 1 = 3 := by norm_num
        have e2 : ((0 + 2 : ℕ) : ℤ) - 1 = 1 := by norm_num
        have e3 : ((0 + 2 : ℕ) : ℤ) = 2 := by norm_num
        simp only [bridgeX, bridgeU]
        rw [e1, e2, e3, h1, Int.cast_one, mul_one, eq_comm, eq_sub_iff_add_eq,
          ← eq_sub_iff_add_eq', div_eq_iff (pow_ne_zero 2 hw2)]
        linear_combination hf'
      rw [hx2, zero_add, two_nsmul]
      exact hd
  | succ n ih =>
    obtain ⟨hprev, hcur⟩ := ih
    refine ⟨hcur, ?_⟩
    have hu : bridgeU W ((n : ℤ) + 2) ≠ 0 := bridge_bU_ne_zero hnz _ (by omega)
    have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hne : bridgeX W x (n + 2) ≠ x := by
      intro h
      apply hu
      simp only [bridgeX, e2] at h
      linear_combination -h
    obtain ⟨x₃, x₄, h3', h4', -, hsum⟩ := hcur.add_sub hP hne
    have hadd : (n + 2) • Point.some x y hns + Point.some x y hns =
        (n + 1 + 2) • Point.some x y hns := (succ_nsmul _ _).symm
    have hsub : (n + 2) • Point.some x y hns - Point.some x y hns =
        (n + 1) • Point.some x y hns := by
      rw [show n + 2 = (n + 1) + 1 from rfl, succ_nsmul, add_sub_cancel_right]
    rw [hadd] at h3'
    rw [hsub] at h4'
    have hx4 : x₄ = bridgeX W x (n + 1) := h4'.unique hprev
    have hstep := bridge_X_step hw h1 E x y hxy hψ hnz n
    have hx3 : x₃ = bridgeX W x (n + 1 + 2) := by
      have hd : (bridgeX W x (n + 2) - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
      apply mul_left_cancel₀ hd
      rw [hx4] at hsum
      linear_combination hsum - hstep
    rw [← hx3]
    exact h3'

private lemma bridge_hasX' {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hns : E.toAffine.Nonsingular x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) (hn : 0 < n) : HasX E (n • Point.some x y hns) (bridgeX W x n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (bridge_hasX hw h1 E x y hns hψ hnz k).1

theorem bridge {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hΔ : E.Δ ≠ 0) (hxy : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) :
    IsMultSeq E (fun n : ℕ => x - (W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ) / (W (n : ℤ) : ℚ) ^ 2) := by
  have hns : E.toAffine.Nonsingular x y :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hxy
  have H := bridge_hasX' hw h1 E x y hns hψ hnz
  show IsMultSeq E (bridgeX W x)
  constructor
  · intro a b hb hab
    have hne : bridgeX W x a ≠ bridgeX W x b := by
      intro h
      apply bridge_bU_inj hw h1 hnz (a : ℤ) (b : ℤ) (by exact_mod_cast hb) (by exact_mod_cast hab)
      simp only [bridgeX] at h
      linear_combination -h
    obtain ⟨x₃, x₄, h3, h4, hprod, hsum⟩ := (H a (by omega)).add_sub (H b hb) hne
    rw [← add_nsmul] at h3
    rw [sub_eq_add_neg, ← sub_nsmul _ hab.le] at h4
    have hx3 : x₃ = bridgeX W x (a + b) := h3.unique (H (a + b) (by omega))
    have hx4 : x₄ = bridgeX W x (a - b) := h4.unique (H (a - b) (by omega))
    rw [hx3, hx4] at hprod hsum
    exact ⟨hne, hprod, hsum⟩
  · intro a ha
    have h2 : HasX E (a • Point.some x y hns + a • Point.some x y hns) (bridgeX W x (2 * a)) := by
      rw [← add_nsmul, ← two_mul]
      exact H (2 * a) (by omega)
    exact (H a ha).two h2

end EDS



/- ### Heights of symmetric squares and of the add-sub map -/

/-- The height of `(u v : u + v : 1)` is `h(u) + h(v)` up to a constant. -/
private lemma hq_sym2 : ∃ C : ℝ, ∀ u v : ℚ,
    |Height.logHeight ![u * v, u + v, 1] - (Height.logHeight₁ u + Height.logHeight₁ v)| ≤ C := by
  obtain ⟨C, hC⟩ := Height.abs_logHeight_sym2_sub_le ℚ
  refine ⟨C, fun u v => ?_⟩
  have hu : ![u, (1 : ℚ)] ≠ 0 := fun h => by simpa using congrFun h 1
  have hv : ![v, (1 : ℚ)] ≠ 0 := fun h => by simpa using congrFun h 1
  have h := hC hu hv
  simpa [Height.logHeight₁_eq_logHeight] using h

/-- The add-sub map at `(s, t, 1)`. -/
private lemma hq_addSubMap_eval (E : WeierstrassCurve ℚ) (s t : ℚ) :
    (fun i => MvPolynomial.eval ![s, t, 1] (E.addSubMap i)) =
      ![asF0 E s t, asF1 E s t, t ^ 2 - 4 * s] := by
  funext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap, asF0, asF1]

/-- Mathlib's height bound for the add-sub map, at `(s, t, 1)`. -/
private lemma hq_addSub_bound (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) : ∃ C : ℝ, ∀ s t : ℚ,
    |Height.logHeight ![asF0 E s t, asF1 E s t, t ^ 2 - 4 * s] -
      2 * Height.logHeight ![s, t, 1]| ≤ C := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le E
  refine ⟨C, fun s t => ?_⟩
  have h := hC ![s, t, 1]
  rwa [hq_addSubMap_eval] at h

/-- Quasi-parallelogram law for the heights of a multiple sequence. -/
private lemma hq_par (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) : ∃ C : ℝ, ∀ X : ℕ → ℚ,
    IsMultSeq E X → ∀ a b : ℕ, 0 < b → b < a →
      |Height.logHeight₁ (X (a + b)) + Height.logHeight₁ (X (a - b)) -
        2 * Height.logHeight₁ (X a) - 2 * Height.logHeight₁ (X b)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hq_addSub_bound E hΔ
  obtain ⟨C₁, hC₁⟩ := hq_sym2
  refine ⟨C₀ + 3 * C₁, fun X hX a b hb hab => ?_⟩
  obtain ⟨hne, h0, h1⟩ := hX.1 a b hb hab
  have hc : (X a - X b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  have himg : ![asF0 E (X a * X b) (X a + X b), asF1 E (X a * X b) (X a + X b),
      (X a + X b) ^ 2 - 4 * (X a * X b)] =
      (X a - X b) ^ 2 • ![X (a + b) * X (a - b), X (a + b) + X (a - b), 1] := by
    rw [← h0, ← h1]
    funext i
    fin_cases i <;> simp
    ring
  have hA := hC₀ (X a * X b) (X a + X b)
  rw [himg, Height.logHeight_smul_eq_logHeight _ hc] at hA
  have hB := hC₁ (X (a + b)) (X (a - b))
  have hD := hC₁ (X a) (X b)
  rw [abs_le] at hA hB hD ⊢
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hD.1, hD.2]

/-- Duplication law for the heights of a multiple sequence. -/
private lemma hq_dbl (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) : ∃ C : ℝ, ∀ X : ℕ → ℚ,
    IsMultSeq E X → ∀ a : ℕ, 0 < a →
      |Height.logHeight₁ (X (2 * a)) - 4 * Height.logHeight₁ (X a)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hq_addSub_bound E hΔ
  obtain ⟨C₁, hC₁⟩ := hq_sym2
  refine ⟨C₀ + 2 * C₁, fun X hX a ha => ?_⟩
  obtain ⟨hM, hN⟩ := hX.2 a ha
  have himg : ![asF0 E (X a * X a) (X a + X a), asF1 E (X a * X a) (X a + X a),
      (X a + X a) ^ 2 - 4 * (X a * X a)] =
      dblM E (X a) • ![X (2 * a), 1, 0] := by
    funext i
    fin_cases i
    · simp only [asF0, Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm (dblM E (X a)), hN, dblN]; ring
    · simp [asF1, dblM]; ring
    · simp; ring
  have hA := hC₀ (X a * X a) (X a + X a)
  rw [himg, Height.logHeight_smul_eq_logHeight _ hM, Height.logHeight_cons_cons_cons_zero,
    ← Height.logHeight₁_eq_logHeight] at hA
  have hD := hC₁ (X a) (X a)
  rw [abs_le] at hA hD ⊢
  constructor <;> linarith [hA.1, hA.2, hD.1, hD.2]

/- ### Tate's limit -/

/-- The limit `lim h(2^j n) / 4^j` exists and is within `C / 3` of `h n`. -/
private lemma hq_limit_exists (h : ℕ → ℝ) (C : ℝ)
    (hdbl : ∀ a : ℕ, 0 < a → |h (2 * a) - 4 * h a| ≤ C) (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, Tendsto (fun j : ℕ => h (2 ^ j * n) / 4 ^ j) atTop (nhds L) ∧ |h n - L| ≤ C / 3 := by
  have hu : ∀ j : ℕ, dist (h (2 ^ j * n) / 4 ^ j) (h (2 ^ (j + 1) * n) / 4 ^ (j + 1)) ≤
      C / 4 * (1 / 4 : ℝ) ^ j := by
    intro j
    have h1 := hdbl (2 ^ j * n) (by positivity)
    have h2 : 2 * (2 ^ j * n) = 2 ^ (j + 1) * n := by ring
    rw [h2] at h1
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    have h3 : h (2 ^ j * n) / 4 ^ j - h (2 ^ (j + 1) * n) / 4 ^ (j + 1) =
        -(h (2 ^ (j + 1) * n) - 4 * h (2 ^ j * n)) / (4 * 4 ^ j) := by
      field_simp
      ring
    rw [Real.dist_eq, h3, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * 4 ^ j),
      one_div, inv_pow, div_le_iff₀ (by positivity)]
    calc |h (2 ^ (j + 1) * n) - 4 * h (2 ^ j * n)| ≤ C := h1
      _ = C / 4 * (4 ^ j)⁻¹ * (4 * 4 ^ j) := by field_simp
  have hcs : CauchySeq (fun j : ℕ => h (2 ^ j * n) / 4 ^ j) :=
    cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, hL, ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C / 4) (by norm_num) hu hL
  simp only [pow_zero, one_mul, div_one, Real.dist_eq] at hd
  calc |h n - L| ≤ C / 4 / (1 - 1 / 4) := hd
    _ = C / 3 := by ring

/-- A function on positive integers satisfying a quasi-parallelogram law and a quasi-duplication
law is `c n ^ 2` up to a bounded error. -/
private lemma hq_tate (h : ℕ → ℝ) (C₁ C₂ : ℝ)
    (hpar : ∀ a b : ℕ, 0 < b → b < a → |h (a + b) + h (a - b) - 2 * h a - 2 * h b| ≤ C₁)
    (hdbl : ∀ a : ℕ, 0 < a → |h (2 * a) - 4 * h a| ≤ C₂) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → |h n - c * (n : ℝ) ^ 2| ≤ C₂ / 3 := by
  choose! g hg using hq_limit_exists h C₂ hdbl
  -- exact duplication for the limit
  have gdbl : ∀ n : ℕ, 0 < n → g (2 * n) = 4 * g n := by
    intro n hn
    have h1 := (hg (2 * n) (by positivity)).1
    have h2 : Tendsto (fun j : ℕ => 4 * (h (2 ^ (j + 1) * n) / 4 ^ (j + 1))) atTop
        (nhds (4 * g n)) :=
      (((hg n hn).1).comp (tendsto_add_atTop_nat 1)).const_mul 4
    have h3 : (fun j : ℕ => h (2 ^ j * (2 * n)) / 4 ^ j) =
        fun j : ℕ => 4 * (h (2 ^ (j + 1) * n) / 4 ^ (j + 1)) := by
      funext j
      have : 2 ^ j * (2 * n) = 2 ^ (j + 1) * n := by ring
      rw [this]
      field_simp
      ring
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  -- exact parallelogram law for the limit
  have gpar : ∀ a b : ℕ, 0 < b → b < a → g (a + b) + g (a - b) - 2 * g a - 2 * g b = 0 := by
    intro a b hb hab
    have ha : 0 < a := by omega
    have h1 : Tendsto (fun j : ℕ => h (2 ^ j * (a + b)) / 4 ^ j + h (2 ^ j * (a - b)) / 4 ^ j -
        2 * (h (2 ^ j * a) / 4 ^ j) - 2 * (h (2 ^ j * b) / 4 ^ j)) atTop
        (nhds (g (a + b) + g (a - b) - 2 * g a - 2 * g b)) :=
      ((((hg (a + b) (by omega)).1.add (hg (a - b) (by omega)).1).sub
        ((hg a ha).1.const_mul 2)).sub ((hg b hb).1.const_mul 2))
    have h2 : Tendsto (fun j : ℕ => C₁ / (4 : ℝ) ^ j) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine tendsto_nhds_unique h1 (squeeze_zero_norm (fun j => ?_) h2)
    have hj : 0 < 2 ^ j := by positivity
    have h3 := hpar (2 ^ j * a) (2 ^ j * b) (by positivity) (by nlinarith)
    rw [← Nat.mul_add, ← Nat.mul_sub] at h3
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    have h5 : h (2 ^ j * (a + b)) / 4 ^ j + h (2 ^ j * (a - b)) / 4 ^ j -
        2 * (h (2 ^ j * a) / 4 ^ j) - 2 * (h (2 ^ j * b) / 4 ^ j) =
        (h (2 ^ j * (a + b)) + h (2 ^ j * (a - b)) - 2 * h (2 ^ j * a) - 2 * h (2 ^ j * b)) /
          4 ^ j := by ring
    rw [h5, Real.norm_eq_abs, abs_div, abs_of_pos h4]
    exact div_le_div_of_nonneg_right h3 h4.le
  -- hence the limit is a quadratic form
  have gsq : ∀ n : ℕ, g (n + 1) = ((n : ℝ) + 1) ^ 2 * g 1 ∧
      g (n + 2) = ((n : ℝ) + 2) ^ 2 * g 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      have := gdbl 1 one_pos
      rw [mul_one] at this
      simp only [Nat.cast_zero, zero_add]
      rw [this]; norm_num
    | succ n ih =>
      refine ⟨by rw [show n + 1 + 1 = n + 2 from rfl, ih.2]; push_cast; ring, ?_⟩
      have := gpar (n + 2) 1 one_pos (by omega)
      rw [show n + 2 + 1 = n + 1 + 2 from rfl, show n + 2 - 1 = n + 1 from rfl, ih.1, ih.2] at this
      push_cast
      linarith
  refine ⟨g 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := (hg (m + 1) hn).2
  rw [(gsq m).1] at this
  push_cast
  rw [mul_comm]
  exact this

/- ### The main statement -/

theorem height_quadratic (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) (X : ℕ → ℚ) (hX : IsMultSeq E X) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → |Height.logHeight₁ (X n) - c * (n : ℝ) ^ 2| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hq_par E hΔ
  obtain ⟨C₂, hC₂⟩ := hq_dbl E hΔ
  obtain ⟨c, hc⟩ := hq_tate (fun n => Height.logHeight₁ (X n)) C₁ C₂ (hC₁ X hX) (hC₂ X hX)
  refine ⟨c, C₂ / 3, ?_, hc⟩
  by_contra hc0
  have hc0' : c ≤ 0 := not_lt.mp hc0
  have hfin : {x : ℚ | Height.logHeight₁ x ≤ C₂ / 3}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le ℚ (C₂ / 3)
  have hinj : Function.Injective (fun n : ℕ => X (n + 1)) := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hX.1 (n + 1) (m + 1) (by omega) (by omega)).1 hmn.symm
    · exact (hX.1 (m + 1) (n + 1) (by omega) (by omega)).1 hmn
  refine (Set.infinite_of_injective_forall_mem hinj fun n => ?_) hfin
  have h1 := (abs_le.mp (hc (n + 1) (by omega))).2
  have h2 : c * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0' (by positivity)
  show Height.logHeight₁ (X (n + 1)) ≤ C₂ / 3
  linarith


end OMA.SilvermanEDS

open EllipticDivisibilitySequence in
theorem OMA.solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3.H2 := by
  intro W hW hnz Q
  obtain ⟨hw, h1, E, x, y, hΔ, hxy, hψ⟩ := hW
  have hX := OMA.SilvermanEDS.bridge hw h1 E x y hΔ hxy hψ hnz
  set X : ℕ → ℚ := fun n =>
    x - (W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ) / (W (n : ℤ) : ℚ) ^ 2
  obtain ⟨c, C, hc, hH⟩ := OMA.SilvermanEDS.height_quadratic E hΔ X hX
  set w : ℝ := (Height.totalWeight ℚ : ℝ) * Real.log 2 + Height.logHeight₁ x with hw_def
  set D : ℝ := max (max 0 (C + |w|)) |Height.logHeight₁ (Q 0)| with hD_def
  refine ⟨c, hc, D, (le_max_left _ _).trans (le_max_left _ _), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    exact le_max_right _ _
  · have hQeq : Q n = x - X n := by
      dsimp only [Q, X]
      rw [Rat.divInt_eq_div]
      push_cast
      ring
    have h1 := hH n hn
    have h2 : Height.logHeight₁ (x - X n) ≤ w + Height.logHeight₁ (X n) := by
      have := Height.logHeight₁_sub_le x (X n)
      rw [hw_def]; linarith
    have h3 : Height.logHeight₁ (X n) ≤ w + Height.logHeight₁ (x - X n) := by
      have := Height.logHeight₁_sub_le x (x - X n)
      rw [sub_sub_cancel] at this
      rw [hw_def]; linarith
    have hCw : |Height.logHeight₁ (Q n) - c * (n : ℝ) ^ 2| ≤ C + |w| := by
      rw [hQeq, abs_le]
      rw [abs_le] at h1
      have hw1 := le_abs_self w
      have hw2 := neg_abs_le w
      constructor <;> linarith
    exact hCw.trans ((le_max_right _ _).trans (le_max_left _ _))
