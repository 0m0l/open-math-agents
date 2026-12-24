import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3

/-!
# Proof of `EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R3.H3`

Archimedean pole-order-2 bound for `Q n = W (n + 1) * W (n - 1) / W n ^ 2 = x - X n` relative to
`q = Q (n / 8)` along each residue class `r = n % 8`:
* For `r ∈ {1, ..., 7}`, a large `|X (8 m + r)|` forces `X m` close to a simple algebraic real root
  `β` of `tG 3 (X r)` with `|X (8 m + r)| ≤ C / |X m - β| ^ 2`.
* For `r = 0`, `|X (8 m)|` is bounded by `|X m|` for large `|X m|`, and on compact `|X m| ≤ B₀`
  factoring `tgN ξ - γ * tgM ξ = (qPoly γ ξ) ^ 2` at roots `γ` of `tgM` (whose discriminant is
  `tgM' γ ≠ 0`) forces `|X (8 m)| ≤ C / |X m - β| ^ 2` for an algebraic real root `β` of
  `(tNM 3).2`.

Credit: reuses `IsMultSeq`, `bridge`, `tNM`, `tG`, `tG_root_simple`, `near_root`, `close_of_large`,
`dbl_growth`, `tower_size`, and `real_tower` from the merged proof of
`EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H1` by @yus100.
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



section Generic

variable {K : Type*} [Field K] [CharZero K] (b₂ b₄ b₆ b₈ : K)

/-- Numerator of the duplication map. -/
def tgN (x : K) : K := x ^ 4 - b₄ * x ^ 2 - 2 * b₆ * x - b₈
/-- Denominator of the duplication map. -/
def tgM (x : K) : K := 4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆
/-- Derivative of `tgN`. -/
def tgN' (x : K) : K := 4 * x ^ 3 - 2 * b₄ * x - 2 * b₆
/-- Derivative of `tgM`. -/
def tgM' (x : K) : K := 12 * x ^ 2 + 2 * b₂ * x + 2 * b₄
/-- Homogeneous form of `tgN`. -/
def thN (n m : K) : K := n ^ 4 - b₄ * n ^ 2 * m ^ 2 - 2 * b₆ * n * m ^ 3 - b₈ * m ^ 4
/-- Homogeneous form of `tgM`. -/
def thM (n m : K) : K := 4 * n ^ 3 * m + b₂ * n ^ 2 * m ^ 2 + 2 * b₄ * n * m ^ 3 + b₆ * m ^ 4

/-- The discriminant in terms of the `b`-invariants. -/
def tgΔ : K := -b₂ ^ 2 * b₈ - 8 * b₄ ^ 3 - 27 * b₆ ^ 2 + 9 * b₂ * b₄ * b₆

variable {b₂ b₄ b₆ b₈}

lemma gNM_bezout (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (x : K) :
    (-48 * x ^ 2 - 8 * b₂ * x + b₂ ^ 2 - 32 * b₄) * tgN b₄ b₆ b₈ x +
      (12 * x ^ 3 - b₂ * x ^ 2 - 10 * b₄ * x + b₂ * b₄ - 27 * b₆) * tgM b₂ b₄ b₆ x =
      tgΔ b₂ b₄ b₆ b₈ := by
  unfold tgN tgM tgΔ
  linear_combination (2 * b₂ * x + 8 * b₄ + 12 * x ^ 2) * hb

lemma gNM_no_common_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (x : K)
    (hN0 : tgN b₄ b₆ b₈ x = 0) (hM0 : tgM b₂ b₄ b₆ x = 0) : False := by
  apply hΔ
  rw [← gNM_bezout hb x, hN0, hM0]
  ring

lemma hN_eq (n m : K) (hm : m ≠ 0) : thN b₄ b₆ b₈ n m = m ^ 4 * tgN b₄ b₆ b₈ (n / m) := by
  unfold thN tgN
  field_simp

lemma hM_eq (n m : K) (hm : m ≠ 0) : thM b₂ b₄ b₆ n m = m ^ 4 * tgM b₂ b₄ b₆ (n / m) := by
  unfold thM tgM
  field_simp

lemma hNM_no_common_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (n m : K)
    (hN0 : thN b₄ b₆ b₈ n m = 0) (hM0 : thM b₂ b₄ b₆ n m = 0) : n = 0 ∧ m = 0 := by
  by_cases hm : m = 0
  · subst hm
    have : n ^ 4 = 0 := by simpa [thN] using hN0
    exact ⟨pow_eq_zero_iff (by norm_num) |>.mp this, rfl⟩
  · exfalso
    rw [hN_eq n m hm] at hN0
    rw [hM_eq n m hm] at hM0
    have h4 : m ^ 4 ≠ 0 := pow_ne_zero 4 hm
    exact gNM_no_common_zero hb hΔ (n / m) ((mul_eq_zero.mp hN0).resolve_left h4)
      ((mul_eq_zero.mp hM0).resolve_left h4)

lemma hM_wronskian (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (x : K) :
    4 * thM b₂ b₄ b₆ (tgN b₄ b₆ b₈ x) (tgM b₂ b₄ b₆ x) =
      tgM b₂ b₄ b₆ x * (tgN' b₄ b₆ x * tgM b₂ b₄ b₆ x - tgN b₄ b₆ b₈ x * tgM' b₂ b₄ x) ^ 2 := by
  unfold thM tgN tgM tgN' tgM'
  linear_combination
    ((4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆) *
      (-4 * (b₂ ^ 2 * x ^ 6 + 6 * b₂ * b₄ * x ^ 5 + 7 * b₂ * b₆ * x ^ 4 + 4 * b₂ * b₈ * x ^ 3 +
          8 * b₂ * x ^ 7 + 8 * b₄ ^ 2 * x ^ 4 + 16 * b₄ * b₆ * x ^ 3 + 8 * b₄ * b₈ * x ^ 2 +
          28 * b₄ * x ^ 6 + 7 * b₆ ^ 2 * x ^ 2 + 6 * b₆ * b₈ * x + 38 * b₆ * x ^ 5 + b₈ ^ 2 +
          22 * b₈ * x ^ 4 + 13 * x ^ 8) +
        8 * x ^ 2 * (2 * x ^ 6 + b₂ * x ^ 5 + 5 * b₄ * x ^ 4 + 10 * b₆ * x ^ 3 + 10 * b₈ * x ^ 2 +
          (b₂ * b₈ - b₄ * b₆) * x + (b₄ * b₈ - b₆ ^ 2)) -
        4 * x ^ 4 * (4 * b₈ - b₂ * b₆ + b₄ ^ 2))) * hb

/-- A critical point of `tgN - c * tgM` over a non-critical value `c` cannot be a root. -/
lemma no_critical_root (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (c γ : K)
    (hc : tgM b₂ b₄ b₆ c ≠ 0) (h0 : tgN b₄ b₆ b₈ γ = c * tgM b₂ b₄ b₆ γ)
    (h1 : tgN' b₄ b₆ γ = c * tgM' b₂ b₄ γ) : False := by
  have hW : tgN' b₄ b₆ γ * tgM b₂ b₄ b₆ γ - tgN b₄ b₆ b₈ γ * tgM' b₂ b₄ γ = 0 := by
    rw [h0, h1]; ring
  have h2 := hM_wronskian hb γ
  rw [hW] at h2
  have h3 : thM b₂ b₄ b₆ (c * tgM b₂ b₄ b₆ γ) (tgM b₂ b₄ b₆ γ) = 0 := by
    rw [← h0]
    have h4 : (4 : K) ≠ 0 := by norm_num
    have h5 : 4 * thM b₂ b₄ b₆ (tgN b₄ b₆ b₈ γ) (tgM b₂ b₄ b₆ γ) = 0 := by rw [h2]; ring
    exact (mul_eq_zero.mp h5).resolve_left h4
  have h6 : thM b₂ b₄ b₆ (c * tgM b₂ b₄ b₆ γ) (tgM b₂ b₄ b₆ γ) =
      tgM b₂ b₄ b₆ γ ^ 4 * tgM b₂ b₄ b₆ c := by
    simp only [thM]
    rw [show tgM b₂ b₄ b₆ c = 4 * c ^ 3 + b₂ * c ^ 2 + 2 * b₄ * c + b₆ from rfl]
    ring
  rw [h6] at h3
  have hm : tgM b₂ b₄ b₆ γ = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
    · exact absurd h hc
  exact gNM_no_common_zero hb hΔ γ (by rw [h0, hm, mul_zero]) hm

variable (b₂ b₄ b₆ b₈)

/-- Numerator and denominator of the `k`-fold duplication map, as polynomials. -/
noncomputable def tNM : ℕ → K[X] × K[X]
  | 0 => (X, 1)
  | k + 1 =>
    ((tNM k).1 ^ 4 - C b₄ * (tNM k).1 ^ 2 * (tNM k).2 ^ 2 - C (2 * b₆) * (tNM k).1 * (tNM k).2 ^ 3
        - C b₈ * (tNM k).2 ^ 4,
      C 4 * (tNM k).1 ^ 3 * (tNM k).2 + C b₂ * (tNM k).1 ^ 2 * (tNM k).2 ^ 2
        + C (2 * b₄) * (tNM k).1 * (tNM k).2 ^ 3 + C b₆ * (tNM k).2 ^ 4)

/-- The polynomial whose roots are the `x` with `[2^k] x = c`. -/
noncomputable def tG (k : ℕ) (c : K) : K[X] := (tNM b₂ b₄ b₆ b₈ k).1 - C c * (tNM b₂ b₄ b₆ b₈ k).2

variable {b₂ b₄ b₆ b₈}

lemma tNM_eval_succ (k : ℕ) (α : K) :
    ((tNM b₂ b₄ b₆ b₈ (k + 1)).1.eval α = thN b₄ b₆ b₈ ((tNM b₂ b₄ b₆ b₈ k).1.eval α)
        ((tNM b₂ b₄ b₆ b₈ k).2.eval α)) ∧
      ((tNM b₂ b₄ b₆ b₈ (k + 1)).2.eval α = thM b₂ b₄ b₆ ((tNM b₂ b₄ b₆ b₈ k).1.eval α)
        ((tNM b₂ b₄ b₆ b₈ k).2.eval α)) := by
  constructor
  · simp only [tNM, thN, eval_sub, eval_mul, eval_pow, eval_C]
  · simp only [tNM, thM, eval_add, eval_mul, eval_pow, eval_C]

lemma tNM_no_common_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (k : ℕ)
    (α : K) : ¬ ((tNM b₂ b₄ b₆ b₈ k).1.eval α = 0 ∧ (tNM b₂ b₄ b₆ b₈ k).2.eval α = 0) := by
  induction k with
  | zero => simp [tNM]
  | succ k ih =>
    rintro ⟨h1, h2⟩
    rw [(tNM_eval_succ k α).1] at h1
    rw [(tNM_eval_succ k α).2] at h2
    exact ih (hNM_no_common_zero hb hΔ _ _ h1 h2)

lemma tG_eval (k : ℕ) (c α : K) :
    (tG b₂ b₄ b₆ b₈ k c).eval α =
      (tNM b₂ b₄ b₆ b₈ k).1.eval α - c * (tNM b₂ b₄ b₆ b₈ k).2.eval α := by
  simp [tG]

lemma tG_derivative_eval (k : ℕ) (c α : K) :
    (derivative (tG b₂ b₄ b₆ b₈ k c)).eval α =
      (derivative (tNM b₂ b₄ b₆ b₈ k).1).eval α - c * (derivative (tNM b₂ b₄ b₆ b₈ k).2).eval α := by
  simp [tG]

lemma tG_succ_derivative_eval (k : ℕ) (c α : K) :
    (derivative (tG b₂ b₄ b₆ b₈ (k + 1) c)).eval α =
      (4 * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 3
          - 2 * b₄ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
          - 2 * b₆ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3
          - c * (12 * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 2 * (tNM b₂ b₄ b₆ b₈ k).2.eval α
            + 2 * b₂ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
            + 2 * b₄ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3))
        * (derivative (tNM b₂ b₄ b₆ b₈ k).1).eval α
      + (-2 * b₄ * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 2 * (tNM b₂ b₄ b₆ b₈ k).2.eval α
          - 6 * b₆ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
          - 4 * b₈ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3
          - c * (4 * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 3
            + 2 * b₂ * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 2 * (tNM b₂ b₄ b₆ b₈ k).2.eval α
            + 6 * b₄ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
            + 4 * b₆ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3))
        * (derivative (tNM b₂ b₄ b₆ b₈ k).2).eval α := by
  simp only [tG, tNM, derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_C,
    eval_sub, eval_add, eval_mul, eval_pow, eval_C, zero_mul, zero_add]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
  ring

/-- Every root of `tG k c` is simple, as soon as `c` is not a critical value of duplication. -/
theorem tG_root_simple (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (k : ℕ) :
    ∀ c α : K, tgM b₂ b₄ b₆ c ≠ 0 → (tG b₂ b₄ b₆ b₈ k c).eval α = 0 →
      (derivative (tG b₂ b₄ b₆ b₈ k c)).eval α ≠ 0 := by
  induction k with
  | zero =>
    intro c α _ _
    simp [tG, tNM]
  | succ k ih =>
    intro c α hc hroot
    set n := (tNM b₂ b₄ b₆ b₈ k).1.eval α with hn
    set m := (tNM b₂ b₄ b₆ b₈ k).2.eval α with hm
    set n' := (derivative (tNM b₂ b₄ b₆ b₈ k).1).eval α with hn'
    set m' := (derivative (tNM b₂ b₄ b₆ b₈ k).2).eval α with hm'
    rw [tG_eval, (tNM_eval_succ k α).1, (tNM_eval_succ k α).2, ← hn, ← hm] at hroot
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at hroot
      have hn4 : n ^ 4 = 0 := by simpa [thN, thM] using hroot
      exact tNM_no_common_zero hb hΔ k α ⟨pow_eq_zero_iff (by norm_num) |>.mp hn4, h0⟩
    set γ := n / m with hγ
    have hnγ : n = γ * m := by rw [hγ, div_mul_cancel₀ _ hm0]
    have h4 : m ^ 4 ≠ 0 := pow_ne_zero 4 hm0
    have hγroot : tgN b₄ b₆ b₈ γ = c * tgM b₂ b₄ b₆ γ := by
      rw [hN_eq n m hm0, hM_eq n m hm0, ← hγ] at hroot
      have : m ^ 4 * (tgN b₄ b₆ b₈ γ - c * tgM b₂ b₄ b₆ γ) = 0 := by linear_combination hroot
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h4)
    have hγM : tgM b₂ b₄ b₆ γ ≠ 0 := by
      intro h0
      exact gNM_no_common_zero hb hΔ γ (by rw [hγroot, h0, mul_zero]) h0
    have hk : (tG b₂ b₄ b₆ b₈ k γ).eval α = 0 := by
      rw [tG_eval, ← hn, ← hm, hnγ]; ring
    have hih := ih γ α hγM hk
    rw [tG_derivative_eval, ← hn', ← hm'] at hih
    have hcrit : tgN' b₄ b₆ γ - c * tgM' b₂ b₄ γ ≠ 0 := by
      intro h0
      exact no_critical_root hb hΔ c γ hc hγroot (sub_eq_zero.mp h0)
    rw [tG_succ_derivative_eval, ← hn, ← hm, ← hn', ← hm']
    have key : (4 * n ^ 3 - 2 * b₄ * n * m ^ 2 - 2 * b₆ * m ^ 3
          - c * (12 * n ^ 2 * m + 2 * b₂ * n * m ^ 2 + 2 * b₄ * m ^ 3)) * n'
        + (-2 * b₄ * n ^ 2 * m - 6 * b₆ * n * m ^ 2 - 4 * b₈ * m ^ 3
          - c * (4 * n ^ 3 + 2 * b₂ * n ^ 2 * m + 6 * b₄ * n * m ^ 2 + 4 * b₆ * m ^ 3)) * m'
        = m ^ 3 * (tgN' b₄ b₆ γ - c * tgM' b₂ b₄ γ) * (n' - γ * m') := by
      have e : tgN b₄ b₆ b₈ γ - c * tgM b₂ b₄ b₆ γ = 0 := sub_eq_zero.mpr hγroot
      rw [hnγ]
      unfold tgN tgM at e
      unfold tgN' tgM'
      linear_combination (4 * m ^ 3 * m') * e
    rw [key]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hm0) hcrit) hih

lemma tG_ne_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (k : ℕ) (c : K)
    (hc : tgM b₂ b₄ b₆ c ≠ 0) : tG b₂ b₄ b₆ b₈ k c ≠ 0 := by
  intro h
  have := tG_root_simple hb hΔ k c 0 hc (by rw [h, eval_zero])
  rw [h, derivative_zero, eval_zero] at this
  exact this rfl

end Generic


section Arch

/-- Near a simple real root, a small value of the polynomial forces closeness to the root. -/
lemma near_simple_root (g : ℝ[X]) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, |ξ - β| < δ → g.eval β = 0 →
      |(derivative g).eval β| / 2 * |ξ - β| ≤ |g.eval ξ| := by
  by_cases hroot : g.eval β = 0
  · set h : ℝ[X] := g /ₘ (X - C β) with hh
    have hfac : (X - C β) * h = g := mul_divByMonic_eq_iff_isRoot.mpr hroot
    have hder : (derivative g).eval β = h.eval β := by
      rw [← hfac, derivative_mul]
      simp
    have hcont : ContinuousAt (fun ξ => h.eval ξ) β := h.continuous.continuousAt
    by_cases hd : h.eval β = 0
    · refine ⟨1, one_pos, fun ξ _ _ => ?_⟩
      rw [hder, hd]
      simp
    · have hpos : 0 < |h.eval β| / 2 := by positivity
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcont (|h.eval β| / 2) hpos
      refine ⟨δ, hδ, fun ξ hξ _ => ?_⟩
      have h1 := hδ' (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at h1
      have h2 : |h.eval β| / 2 ≤ |h.eval ξ| := by
        have := abs_sub_abs_le_abs_sub (h.eval β) (h.eval ξ)
        rw [abs_sub_comm] at this
        linarith
      have h3 : g.eval ξ = (ξ - β) * h.eval ξ := by
        rw [← hfac]; simp
      rw [h3, abs_mul, hder, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · exact ⟨1, one_pos, fun ξ _ h => absurd h hroot⟩

/-- A polynomial with only simple real roots: on a bounded set, a small value forces closeness
to a real root, linearly. -/
theorem near_root (g : ℝ[X]) (hg : g ≠ 0)
    (hs : ∀ β : ℝ, g.eval β = 0 → (derivative g).eval β ≠ 0) (B : ℝ) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 ≤ K ∧ ∀ ξ : ℝ, |ξ| ≤ B → |g.eval ξ| < c₀ →
      ∃ β : ℝ, g.eval β = 0 ∧ |ξ - β| ≤ K * |g.eval ξ| := by
  classical
  choose δ hδpos hδ using near_simple_root g
  set R : Finset ℝ := g.roots.toFinset with hR
  have hRmem : ∀ β : ℝ, β ∈ R ↔ g.eval β = 0 := by
    intro β
    rw [hR, Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
  set S : Set ℝ := {ξ | |ξ| ≤ B ∧ ∀ β ∈ R, δ β ≤ |ξ - β|} with hS
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {ξ : ℝ | |ξ| ≤ B} := isClosed_le continuous_abs continuous_const
    have h2 : IsClosed {ξ : ℝ | ∀ β ∈ R, δ β ≤ |ξ - β|} := by
      have : {ξ : ℝ | ∀ β ∈ R, δ β ≤ |ξ - β|} = ⋂ β ∈ R, {ξ : ℝ | δ β ≤ |ξ - β|} := by
        ext ξ; simp
      rw [this]
      exact isClosed_biInter (fun β _ =>
        isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
    exact h1.inter h2
  have hScompact : IsCompact S := by
    apply (isCompact_closedBall (0 : ℝ) B).of_isClosed_subset hSclosed
    intro ξ hξ
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hξ.1
  have hSpos : ∀ ξ ∈ S, 0 < |g.eval ξ| := by
    intro ξ hξ
    rw [abs_pos]
    intro h0
    have := hξ.2 ξ ((hRmem ξ).mpr h0)
    rw [sub_self, abs_zero] at this
    exact absurd (hδpos ξ) (not_lt.mpr this)
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ ∈ S, c₀ ≤ |g.eval ξ| := by
    rcases S.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun ξ hξ => by rw [hempty] at hξ; exact absurd hξ (Set.notMem_empty ξ)⟩
    · obtain ⟨ξ₀, hξ₀, hmin⟩ := hScompact.exists_isMinOn hne
        (continuous_abs.comp g.continuous).continuousOn
      exact ⟨|g.eval ξ₀|, hSpos ξ₀ hξ₀, fun ξ hξ => hmin hξ⟩
  set K : ℝ := ∑ β ∈ R, 2 / |(derivative g).eval β| with hK
  have hKnn : 0 ≤ K := Finset.sum_nonneg (fun β _ => by positivity)
  refine ⟨c₀, K, hc₀, hKnn, fun ξ hξB hξ => ?_⟩
  have hnotS : ξ ∉ S := fun h => absurd (hc₀' ξ h) (not_le.mpr hξ)
  have : ∃ β ∈ R, |ξ - β| < δ β := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact hnotS ⟨hξB, hcon⟩
  obtain ⟨β, hβR, hβ⟩ := this
  have hroot := (hRmem β).mp hβR
  refine ⟨β, hroot, ?_⟩
  have h1 := hδ β ξ hβ hroot
  have hd : 0 < |(derivative g).eval β| := abs_pos.mpr (hs β hroot)
  have h2 : |ξ - β| ≤ 2 / |(derivative g).eval β| * |g.eval ξ| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have h3 : 2 / |(derivative g).eval β| ≤ K :=
    Finset.single_le_sum (f := fun β => 2 / |(derivative g).eval β|)
      (fun β _ => by positivity) hβR
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))

/-- First coordinate of the add-sub map at `(s, t, 1)`, over any field. -/
def tgF0 {K : Type*} [Field K] (b₄ b₆ b₈ : K) (s t : K) : K := s ^ 2 - b₄ * s - b₆ * t - b₈
/-- Second coordinate of the add-sub map at `(s, t, 1)`, over any field. -/
def tgF1 {K : Type*} [Field K] (b₂ b₄ b₆ : K) (s t : K) : K := 2 * t * s + b₂ * s + b₄ * t + b₆

lemma gF1_bound (b₂ b₄ b₆ c ξ : ℝ) :
    |tgF1 b₂ b₄ b₆ (ξ * c) (ξ + c)| ≤
      (2 * (1 + |c|) * |c| + |b₂| * |c| + |b₄| * (1 + |c|) + |b₆|) * (1 + |ξ|) ^ 2 := by
  set a := |c| with ha
  have ha0 : 0 ≤ a := abs_nonneg c
  set u := |ξ| with hu
  have hu0 : 0 ≤ u := abs_nonneg ξ
  set T := 1 + u with hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hT21 : 1 ≤ T ^ 2 := hT1.trans hTT
  have huT : u ≤ T := by linarith
  have hua : u + a ≤ (1 + a) * T := by nlinarith [mul_nonneg ha0 hu0]
  unfold tgF1
  have e1 : |ξ + c| ≤ u + a := abs_add_le ξ c
  have e2 : |ξ * c| = u * a := abs_mul ξ c
  have e3 : |2 * (ξ + c) * (ξ * c) + b₂ * (ξ * c) + b₄ * (ξ + c) + b₆| ≤
      2 * (u + a) * (u * a) + |b₂| * (u * a) + |b₄| * (u + a) + |b₆| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, e2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
      · rw [abs_mul, e2]
    · rw [abs_mul]
      gcongr
  refine e3.trans ?_
  have hb2 := abs_nonneg b₂
  have hb4 := abs_nonneg b₄
  have hb6 := abs_nonneg b₆
  have t1 : 2 * (u + a) * (u * a) ≤ 2 * (1 + a) * a * T ^ 2 := by
    calc 2 * (u + a) * (u * a) ≤ 2 * ((1 + a) * T) * (T * a) := by gcongr
      _ = 2 * (1 + a) * a * T ^ 2 := by ring
  have t2 : |b₂| * (u * a) ≤ |b₂| * a * T ^ 2 := by
    calc |b₂| * (u * a) ≤ |b₂| * (T ^ 2 * a) := by gcongr; exact huT.trans hTT
      _ = |b₂| * a * T ^ 2 := by ring
  have t3 : |b₄| * (u + a) ≤ |b₄| * (1 + a) * T ^ 2 := by
    calc |b₄| * (u + a) ≤ |b₄| * ((1 + a) * T ^ 2) := by
          gcongr
          exact hua.trans (mul_le_mul_of_nonneg_left hTT (by positivity))
      _ = |b₄| * (1 + a) * T ^ 2 := by ring
  have t4 : |b₆| ≤ |b₆| * T ^ 2 := le_mul_of_one_le_right hb6 hT21
  linarith

lemma gF0_bound (b₄ b₆ b₈ c ξ : ℝ) :
    |tgF0 b₄ b₆ b₈ (ξ * c) (ξ + c)| ≤
      (|c| ^ 2 + |b₄| * |c| + |b₆| * (1 + |c|) + |b₈|) * (1 + |ξ|) ^ 2 := by
  set a := |c| with ha
  have ha0 : 0 ≤ a := abs_nonneg c
  set u := |ξ| with hu
  have hu0 : 0 ≤ u := abs_nonneg ξ
  set T := 1 + u with hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hT21 : 1 ≤ T ^ 2 := hT1.trans hTT
  have huT : u ≤ T := by linarith
  have hua : u + a ≤ (1 + a) * T := by nlinarith [mul_nonneg ha0 hu0]
  unfold tgF0
  have e1 : |ξ + c| ≤ u + a := abs_add_le ξ c
  have e2 : |ξ * c| = u * a := abs_mul ξ c
  have e3 : |(ξ * c) ^ 2 - b₄ * (ξ * c) - b₆ * (ξ + c) - b₈| ≤
      (u * a) ^ 2 + |b₄| * (u * a) + |b₆| * (u + a) + |b₈| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow, e2]
      · rw [abs_mul, e2]
    · rw [abs_mul]
      gcongr
  refine e3.trans ?_
  have hb4 := abs_nonneg b₄
  have hb6 := abs_nonneg b₆
  have hb8 := abs_nonneg b₈
  have t1 : (u * a) ^ 2 ≤ a ^ 2 * T ^ 2 := by
    calc (u * a) ^ 2 ≤ (T * a) ^ 2 := by gcongr
      _ = a ^ 2 * T ^ 2 := by ring
  have t2 : |b₄| * (u * a) ≤ |b₄| * a * T ^ 2 := by
    calc |b₄| * (u * a) ≤ |b₄| * (T ^ 2 * a) := by gcongr; exact huT.trans hTT
      _ = |b₄| * a * T ^ 2 := by ring
  have t3 : |b₆| * (u + a) ≤ |b₆| * (1 + a) * T ^ 2 := by
    calc |b₆| * (u + a) ≤ |b₆| * ((1 + a) * T ^ 2) := by
          gcongr
          exact hua.trans (mul_le_mul_of_nonneg_left hTT (by positivity))
      _ = |b₆| * (1 + a) * T ^ 2 := by ring
  have t4 : |b₈| ≤ |b₈| * T ^ 2 := le_mul_of_one_le_right hb8 hT21
  linarith

/-- Core inequality behind `close_of_large`. -/
lemma close_core (K₀ K₁ c ξ z F0 F1 : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hF0 : |F0| ≤ K₀ * (1 + |ξ|) ^ 2) (hF1 : |F1| ≤ K₁ * (1 + |ξ|) ^ 2)
    (hquad : (ξ - c) ^ 2 * z ^ 2 = z * F1 - F0) (hz : 8 * (K₀ + K₁ + 1) + 1 ≤ |z|) :
    |ξ| ≤ 2 * |c| + 1 ∧ (ξ - c) ^ 2 ≤ 2 * (K₀ + K₁ + 1) * (2 * |c| + 2) ^ 2 / |z| := by
  set K := K₀ + K₁ + 1 with hK
  have hKpos : 0 < K := by positivity
  set a := |c| with ha
  have ha0 : 0 ≤ a := abs_nonneg c
  set u := |ξ| with hu
  have hu0 : 0 ≤ u := abs_nonneg ξ
  set T := 1 + u with hT
  have hT1 : 1 ≤ T := by linarith
  have hzpos : 0 < |z| := by linarith
  have hz1 : 1 ≤ |z| := by linarith
  have hT2 : 0 < T ^ 2 := by positivity
  set P := T ^ 2 * |z| with hP
  have hP0 : 0 ≤ P := by positivity
  have hmain : (ξ - c) ^ 2 * |z| ≤ 2 * K * T ^ 2 := by
    have h2 : (ξ - c) ^ 2 * |z| ^ 2 ≤ |z| * (K₁ * T ^ 2) + K₀ * T ^ 2 := by
      rw [sq_abs, hquad]
      refine (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ?_ hF0))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hF1 (abs_nonneg z)
    have h3 : |z| * (K₁ * T ^ 2) + K₀ * T ^ 2 ≤ (2 * K * T ^ 2) * |z| := by
      have q2 : 0 ≤ K₀ * T ^ 2 := by positivity
      have q3 : K₀ * T ^ 2 ≤ K₀ * T ^ 2 * |z| := le_mul_of_one_le_right q2 hz1
      have q5 : 0 ≤ K₀ * P := mul_nonneg hK₀ hP0
      have q6 : 0 ≤ K₁ * P := mul_nonneg hK₁ hP0
      have e1 : |z| * (K₁ * T ^ 2) = K₁ * P := by rw [hP]; ring
      have e2 : K₀ * T ^ 2 * |z| = K₀ * P := by rw [hP]; ring
      have e3 : (2 * K * T ^ 2) * |z| = 2 * K₀ * P + 2 * K₁ * P + 2 * P := by rw [hP, hK]; ring
      rw [e1, e3]
      linarith
    have h4 : (ξ - c) ^ 2 * |z| * |z| ≤ (2 * K * T ^ 2) * |z| := by
      calc (ξ - c) ^ 2 * |z| * |z| = (ξ - c) ^ 2 * |z| ^ 2 := by ring
        _ ≤ _ := h2.trans h3
    exact le_of_mul_le_mul_right h4 hzpos
  have hub : u ≤ 2 * a + 1 := by
    by_contra hcon
    have hcon' : 2 * a + 1 < u := not_le.mp hcon
    have h5 : T / 2 ≤ |ξ - c| := by
      have := abs_sub_abs_le_abs_sub ξ c
      rw [hT]
      linarith
    have h6 : T ^ 2 / 4 ≤ (ξ - c) ^ 2 := by
      rw [← sq_abs (ξ - c)]
      have h61 : (T / 2) ^ 2 ≤ |ξ - c| ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      have h62 : (T / 2) ^ 2 = T ^ 2 / 4 := by ring
      rw [← h62]
      exact h61
    have h7 : T ^ 2 / 4 * |z| ≤ 2 * K * T ^ 2 :=
      (mul_le_mul_of_nonneg_right h6 hzpos.le).trans hmain
    have h8 : |z| ≤ 8 * K := by
      have h81 : T ^ 2 * |z| ≤ T ^ 2 * (8 * K) := by linarith
      exact le_of_mul_le_mul_left h81 hT2
    linarith
  refine ⟨hub, ?_⟩
  rw [le_div_iff₀ hzpos]
  refine hmain.trans ?_
  have hT' : T ≤ 2 * a + 2 := by rw [hT]; linarith
  have h9 : T ^ 2 ≤ (2 * a + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hT' 2
  have h10 : 0 ≤ 2 * K := by positivity
  calc 2 * K * T ^ 2 ≤ 2 * K * (2 * a + 2) ^ 2 := mul_le_mul_of_nonneg_left h9 h10

/-- If `z = x(A + R)` is large then `ξ = x(A)` is bounded and close to `c = x(R)`. -/
lemma close_of_large (b₂ b₄ b₆ b₈ c : ℝ) :
    ∃ Z₀ C₁ : ℝ, 1 ≤ Z₀ ∧ 0 ≤ C₁ ∧ ∀ ξ z w : ℝ,
      (ξ - c) ^ 2 * (z * w) = tgF0 b₄ b₆ b₈ (ξ * c) (ξ + c) →
      (ξ - c) ^ 2 * (z + w) = tgF1 b₂ b₄ b₆ (ξ * c) (ξ + c) →
      Z₀ ≤ |z| → |ξ| ≤ 2 * |c| + 1 ∧ (ξ - c) ^ 2 ≤ C₁ / |z| := by
  set K₁ := 2 * (1 + |c|) * |c| + |b₂| * |c| + |b₄| * (1 + |c|) + |b₆| with hK₁
  set K₀ := |c| ^ 2 + |b₄| * |c| + |b₆| * (1 + |c|) + |b₈| with hK₀
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨8 * (K₀ + K₁ + 1) + 1, 2 * (K₀ + K₁ + 1) * (2 * |c| + 2) ^ 2, by linarith, by positivity, ?_⟩
  intro ξ z w h0 h1 hz
  have hquad : (ξ - c) ^ 2 * z ^ 2 =
      z * tgF1 b₂ b₄ b₆ (ξ * c) (ξ + c) - tgF0 b₄ b₆ b₈ (ξ * c) (ξ + c) := by
    linear_combination z * h1 - h0
  exact close_core K₀ K₁ c ξ z _ _ hK₀0 hK₁0 (gF0_bound b₄ b₆ b₈ c ξ) (gF1_bound b₂ b₄ b₆ c ξ) hquad hz

/-- For large `ξ`, the duplication map does not shrink `ξ` by more than a factor 16. -/
lemma dbl_growth (b₂ b₄ b₆ b₈ : ℝ) :
    ∃ Ξ₀ : ℝ, 1 ≤ Ξ₀ ∧ ∀ ξ : ℝ, Ξ₀ ≤ |ξ| → |ξ| * |tgM b₂ b₄ b₆ ξ| ≤ 16 * |tgN b₄ b₆ b₈ ξ| := by
  set s := |b₂| + 2 * |b₄| + 2 * |b₆| + |b₈| with hs
  have hb2 := abs_nonneg b₂
  have hb4 := abs_nonneg b₄
  have hb6 := abs_nonneg b₆
  have hb8 := abs_nonneg b₈
  have hs0 : 0 ≤ s := by positivity
  refine ⟨2 * s + 1, by linarith, fun ξ hξ => ?_⟩
  set u := |ξ| with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hus : 2 * s ≤ u := by linarith
  have thM : |tgM b₂ b₄ b₆ ξ| ≤ 4 * u ^ 3 + |b₂| * u ^ 2 + 2 * |b₄| * u + |b₆| := by
    unfold tgM
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      · rw [abs_mul, abs_pow]
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have thN : u ^ 4 - (|b₄| * u ^ 2 + 2 * |b₆| * u + |b₈|) ≤ |tgN b₄ b₆ b₈ ξ| := by
    unfold tgN
    have e : ξ ^ 4 - b₄ * ξ ^ 2 - 2 * b₆ * ξ - b₈ = ξ ^ 4 - (b₄ * ξ ^ 2 + 2 * b₆ * ξ + b₈) := by ring
    rw [e]
    have h1 := abs_sub_abs_le_abs_sub (ξ ^ 4) (b₄ * ξ ^ 2 + 2 * b₆ * ξ + b₈)
    have h2 : |b₄ * ξ ^ 2 + 2 * b₆ * ξ + b₈| ≤ |b₄| * u ^ 2 + 2 * |b₆| * u + |b₈| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [abs_pow] at h1
    linarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu3 : 1 ≤ u ^ 2 := by nlinarith
  have hu22 : 0 ≤ u ^ 2 := by positivity
  have hlow : u ^ 4 / 2 ≤ |tgN b₄ b₆ b₈ ξ| := by
    have h3 : |b₄| * u ^ 2 + 2 * |b₆| * u + |b₈| ≤ s * u ^ 2 := by
      rw [hs]; nlinarith
    have h4 : s * u ^ 2 ≤ u ^ 4 / 2 := by
      have : 2 * s * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hus hu22
      have h5 : u * u ^ 2 ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hu2 hu22
      nlinarith
    linarith
  have hupp : |tgM b₂ b₄ b₆ ξ| ≤ 5 * u ^ 3 := by
    have h3 : |b₂| * u ^ 2 + 2 * |b₄| * u + |b₆| ≤ s * u ^ 2 := by
      rw [hs]; nlinarith
    have h4 : s * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hu22
    nlinarith
  calc u * |tgM b₂ b₄ b₆ ξ| ≤ u * (5 * u ^ 3) := mul_le_mul_of_nonneg_left hupp hu0
    _ = 10 * (u ^ 4 / 2) := by ring
    _ ≤ 16 * (u ^ 4 / 2) := by nlinarith [pow_nonneg hu0 4]
    _ ≤ 16 * |tgN b₄ b₆ b₈ ξ| := by linarith

/-- A real polynomial is bounded on a bounded set. -/
lemma poly_bounded (p : ℝ[X]) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, |ξ| ≤ B → |p.eval ξ| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) B).exists_bound_of_continuousOn
    (f := fun ξ => p.eval ξ) p.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun ξ hξ => ?_⟩
  have h1 := hC ξ (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hξ)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

lemma tNM_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L)
    (b₂ b₄ b₆ b₈ : K) (k : ℕ) :
    (tNM b₂ b₄ b₆ b₈ k).1.map f = (tNM (f b₂) (f b₄) (f b₆) (f b₈) k).1 ∧
      (tNM b₂ b₄ b₆ b₈ k).2.map f = (tNM (f b₂) (f b₄) (f b₆) (f b₈) k).2 := by
  induction k with
  | zero => simp [tNM]
  | succ k ih =>
    constructor
    · simp only [tNM, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, ih.1, ih.2,
        map_mul, map_ofNat, Polynomial.map_ofNat]
    · simp only [tNM, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, ih.1, ih.2,
        map_mul, map_ofNat, Polynomial.map_ofNat]

lemma tG_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L)
    (b₂ b₄ b₆ b₈ : K) (k : ℕ) (c : K) :
    (tG b₂ b₄ b₆ b₈ k c).map f = tG (f b₂) (f b₄) (f b₆) (f b₈) k (f c) := by
  simp only [tG, Polynomial.map_sub, Polynomial.map_mul, map_C, (tNM_map f b₂ b₄ b₆ b₈ k).1,
    (tNM_map f b₂ b₄ b₆ b₈ k).2]

lemma tNM_natDegree {K : Type*} [Field K] [CharZero K] (b₂ b₄ b₆ b₈ : K) (k : ℕ) :
    (tNM b₂ b₄ b₆ b₈ k).1.natDegree ≤ 4 ^ k ∧ (tNM b₂ b₄ b₆ b₈ k).2.natDegree ≤ 4 ^ k := by
  induction k with
  | zero =>
    constructor
    · simp [tNM]
    · simp [tNM]
  | succ k ih =>
    obtain ⟨hn, hm⟩ := ih
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
    have pw : ∀ (p : K[X]) (e : ℕ), p.natDegree ≤ 4 ^ k → (p ^ e).natDegree ≤ e * 4 ^ k :=
      fun p e hp => natDegree_pow_le.trans (Nat.mul_le_mul_left e hp)
    have ml : ∀ (p q : K[X]) (a b : ℕ), p.natDegree ≤ a → q.natDegree ≤ b →
        (p * q).natDegree ≤ a + b := fun p q a b hp hq => natDegree_mul_le.trans (add_le_add hp hq)
    have cc : ∀ c : K, (C c).natDegree ≤ 0 := fun c => by simp
    set N := (tNM b₂ b₄ b₆ b₈ k).1 with thN
    set M := (tNM b₂ b₄ b₆ b₈ k).2 with thM
    have d1 : (N ^ 4).natDegree ≤ 4 ^ (k + 1) := by rw [h4]; exact pw N 4 hn
    have d2 : (C b₄ * N ^ 2 * M ^ 2).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc b₄) (pw N 2 hn)) (pw M 2 hm)
      omega
    have d3 : (C (2 * b₆) * N * M ^ 3).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc (2 * b₆)) hn) (pw M 3 hm)
      omega
    have d4 : (C b₈ * M ^ 4).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (cc b₈) (pw M 4 hm)
      omega
    have d5 : (C 4 * N ^ 3 * M).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc (4 : K)) (pw N 3 hn)) hm
      omega
    have d6 : (C b₂ * N ^ 2 * M ^ 2).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc b₂) (pw N 2 hn)) (pw M 2 hm)
      omega
    have d7 : (C (2 * b₄) * N * M ^ 3).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc (2 * b₄)) hn) (pw M 3 hm)
      omega
    have d8 : (C b₆ * M ^ 4).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (cc b₆) (pw M 4 hm)
      omega
    constructor
    · show (N ^ 4 - C b₄ * N ^ 2 * M ^ 2 - C (2 * b₆) * N * M ^ 3 - C b₈ * M ^ 4).natDegree ≤ _
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le ((natDegree_sub_le _ _).trans (max_le d1 d2)) d3)) d4)
    · show (C 4 * N ^ 3 * M + C b₂ * N ^ 2 * M ^ 2 + C (2 * b₄) * N * M ^ 3 + C b₆ * M ^ 4).natDegree ≤ _
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le d5 d6)) d7)) d8)

lemma tG_natDegree {K : Type*} [Field K] [CharZero K] (b₂ b₄ b₆ b₈ : K) (k : ℕ) (c : K) :
    (tG b₂ b₄ b₆ b₈ k c).natDegree ≤ 4 ^ k := by
  unfold tG
  refine (natDegree_sub_le _ _).trans (max_le (tNM_natDegree b₂ b₄ b₆ b₈ k).1 ?_)
  exact (natDegree_C_mul_le _ _).trans (tNM_natDegree b₂ b₄ b₆ b₈ k).2

variable (E : WeierstrassCurve ℚ)

lemma real_b_relation : 4 * (E.b₈ : ℝ) = (E.b₂ : ℝ) * (E.b₆ : ℝ) - (E.b₄ : ℝ) ^ 2 := by
  exact_mod_cast E.b_relation

lemma real_gΔ (hΔ : E.Δ ≠ 0) : tgΔ (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) ≠ 0 := by
  have h : tgΔ (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) = ((E.Δ : ℚ) : ℝ) := by
    unfold tgΔ
    rw [WeierstrassCurve.Δ]
    push_cast
    ring
  rw [h]
  exact_mod_cast hΔ

variable {E} {X : ℕ → ℚ}

lemma real_addsub (hX : IsMultSeq E X) (a b : ℕ) (hb : 0 < b) (hab : b < a) :
    ((X a : ℝ) - (X b : ℝ)) ^ 2 * ((X (a + b) : ℝ) * (X (a - b) : ℝ)) =
        tgF0 (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) ((X a : ℝ) * (X b : ℝ)) ((X a : ℝ) + (X b : ℝ)) ∧
      ((X a : ℝ) - (X b : ℝ)) ^ 2 * ((X (a + b) : ℝ) + (X (a - b) : ℝ)) =
        tgF1 (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) ((X a : ℝ) * (X b : ℝ)) ((X a : ℝ) + (X b : ℝ)) := by
  obtain ⟨_, h0, h1⟩ := hX.1 a b hb hab
  unfold asF0 at h0
  unfold asF1 at h1
  unfold tgF0 tgF1
  constructor
  · exact_mod_cast h0
  · exact_mod_cast h1

lemma real_dbl (hX : IsMultSeq E X) (a : ℕ) (ha : 0 < a) :
    tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X a : ℝ) ≠ 0 ∧
      (X (2 * a) : ℝ) * tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X a : ℝ) =
        tgN (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) (X a : ℝ) := by
  obtain ⟨h0, h1⟩ := hX.2 a ha
  unfold dblM at h0 h1
  unfold dblN at h1
  unfold tgM tgN
  constructor
  · exact_mod_cast h0
  · exact_mod_cast h1

lemma seq_injective (hX : IsMultSeq E X) : Function.Injective (fun q : ℕ => X (q + 1)) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hX.1 (b + 1) (a + 1) (Nat.succ_pos a) (by omega)).1 hab.symm
  · exact (hX.1 (a + 1) (b + 1) (Nat.succ_pos b) (by omega)).1 hab

/-- The `2^k`-th multiple through the tower polynomials. -/
lemma real_tower (hX : IsMultSeq E X) (k q : ℕ) (hq : 0 < q) :
    (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2.eval (X q : ℝ) ≠ 0 ∧
      (X (2 ^ k * q) : ℝ) * (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2.eval (X q : ℝ) =
        (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).1.eval (X q : ℝ) := by
  induction k with
  | zero => simp [tNM]
  | succ k ih =>
    obtain ⟨hm, hn⟩ := ih
    set n := (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).1.eval (X q : ℝ) with hn'
    set m := (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2.eval (X q : ℝ) with hm'
    have hpos : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) hq
    obtain ⟨hd0, hd1⟩ := real_dbl hX (2 ^ k * q) hpos
    have hξ : n / m = (X (2 ^ k * q) : ℝ) := by rw [← hn, mul_div_cancel_right₀ _ hm]
    have hidx : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by ring
    rw [(tNM_eval_succ k _).1, (tNM_eval_succ k _).2, ← hn', ← hm', hN_eq n m hm, hM_eq n m hm, hξ,
      hidx]
    refine ⟨mul_ne_zero (pow_ne_zero 4 hm) hd0, ?_⟩
    rw [← hd1]
    ring

/-- Going down the tower, the size of `x(q)` is controlled by the size of `x(2^k q)`. -/
lemma tower_size (hX : IsMultSeq E X) (Ξ₀ : ℝ) (hΞ : 1 ≤ Ξ₀)
    (hgrow : ∀ ξ : ℝ, Ξ₀ ≤ |ξ| → |ξ| * |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) ξ| ≤
      16 * |tgN (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) ξ|) (k : ℕ) :
    ∀ q : ℕ, 0 < q → |(X q : ℝ)| ≤ 16 ^ k * max Ξ₀ |(X (2 ^ k * q) : ℝ)| := by
  induction k with
  | zero =>
    intro q _
    simp
  | succ k ih =>
    intro q hq
    have hpos : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) hq
    obtain ⟨hd0, hd1⟩ := real_dbl hX (2 ^ k * q) hpos
    have hidx : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by ring
    have hstep : max Ξ₀ |(X (2 ^ k * q) : ℝ)| ≤ 16 * max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)| := by
      have hmax : Ξ₀ ≤ max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)| := le_max_left _ _
      apply max_le
      · linarith
      · by_cases hbig : Ξ₀ ≤ |(X (2 ^ k * q) : ℝ)|
        · have h1 := hgrow _ hbig
          rw [← hd1, abs_mul] at h1
          have hMpos : 0 < |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X (2 ^ k * q) : ℝ)| :=
            abs_pos.mpr hd0
          have h2 : |(X (2 ^ k * q) : ℝ)| ≤ 16 * |(X (2 * (2 ^ k * q)) : ℝ)| := by
            have h3 : |(X (2 ^ k * q) : ℝ)| * |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X (2 ^ k * q) : ℝ)| ≤
                (16 * |(X (2 * (2 ^ k * q)) : ℝ)|) *
                  |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X (2 ^ k * q) : ℝ)| := by linarith
            exact le_of_mul_le_mul_right h3 hMpos
          rw [hidx]
          exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        · have : |(X (2 ^ k * q) : ℝ)| ≤ Ξ₀ := (not_le.mp hbig).le
          linarith
    calc |(X q : ℝ)| ≤ 16 ^ k * max Ξ₀ |(X (2 ^ k * q) : ℝ)| := ih q hq
      _ ≤ 16 ^ k * (16 * max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)|) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 16 ^ (k + 1) * max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)| := by ring


end Arch

section PoleOrderTwo

private lemma tgM_root_simple {K : Type*} [Field K] [CharZero K] {b₂ b₄ b₆ b₈ : K}
    (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) {γ : K}
    (h0 : tgM b₂ b₄ b₆ γ = 0) : tgM' b₂ b₄ γ ≠ 0 := by
  intro h1
  set c₁ : K := 24 * b₄ - b₂ ^ 2
  set c₀ : K := 18 * b₆ - b₂ * b₄
  have hR2 : c₁ * γ + c₀ = 0 := by
    dsimp only [c₁, c₀]
    unfold tgM at h0
    unfold tgM' at h1
    linear_combination 18 * h0 - (6 * γ + b₂ / 2) * h1
  have hΔ0 : -72 * tgΔ b₂ b₄ b₆ b₈ = 0 := by
    dsimp only [c₁, c₀] at hR2
    unfold tgΔ
    unfold tgM' at h1
    linear_combination (6 * (18 * b₆ - b₂ * b₄) - 6 * (24 * b₄ - b₂ ^ 2) * γ -
      b₂ * (24 * b₄ - b₂ ^ 2)) * hR2 + ((24 * b₄ - b₂ ^ 2) ^ 2 / 2) * h1 + 18 * b₂ ^ 2 * hb
  exact hΔ ((mul_eq_zero.mp hΔ0).resolve_left (by norm_num))

private noncomputable def tgMPoly (b₂ b₄ b₆ : ℝ) : ℝ[X] :=
  C 4 * X ^ 3 + C b₂ * X ^ 2 + C (2 * b₄) * X + C b₆

private lemma tgMPoly_eval (b₂ b₄ b₆ ξ : ℝ) :
    (tgMPoly b₂ b₄ b₆).eval ξ = tgM b₂ b₄ b₆ ξ := by
  simp [tgMPoly, tgM]

private lemma tgMPoly_deriv_eval (b₂ b₄ b₆ ξ : ℝ) :
    (derivative (tgMPoly b₂ b₄ b₆)).eval ξ = tgM' b₂ b₄ ξ := by
  simp only [tgMPoly, derivative_add, derivative_mul, derivative_C, derivative_pow,
    derivative_X, zero_mul, zero_add, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    eval_zero, Nat.cast_ofNat, tgM']
  ring

private lemma tgMPoly_ne_zero (b₂ b₄ b₆ : ℝ) : tgMPoly b₂ b₄ b₆ ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff 3) h
  simp [tgMPoly] at hc

private noncomputable def qPoly (b₂ b₄ γ : ℝ) : ℝ[X] :=
  X ^ 2 - C (2 * γ) * X - C ((4 * γ ^ 2 + b₂ * γ + b₄) / 2)

private lemma qPoly_ne_zero (b₂ b₄ γ : ℝ) : qPoly b₂ b₄ γ ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff 2) h
  simp [qPoly] at hc

private lemma qPoly_sq_eq {b₂ b₄ b₆ b₈ γ : ℝ} (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2)
    (hγ : tgM b₂ b₄ b₆ γ = 0) (ξ : ℝ) :
    tgN b₄ b₆ b₈ ξ - γ * tgM b₂ b₄ b₆ ξ = ((qPoly b₂ b₄ γ).eval ξ) ^ 2 := by
  simp only [qPoly, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
  unfold tgM at hγ
  unfold tgN tgM
  linear_combination (-1 / 4 : ℝ) * hb + (-2 * ξ - γ - b₂ / 4) * hγ

private lemma qPoly_root_simple {b₂ b₄ b₆ b₈ γ : ℝ}
    (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0)
    (hγ : tgM b₂ b₄ b₆ γ = 0) :
    ∀ β : ℝ, (qPoly b₂ b₄ γ).eval β = 0 → (derivative (qPoly b₂ b₄ γ)).eval β ≠ 0 := by
  intro β hβ hder
  have hd : (derivative (qPoly b₂ b₄ γ)).eval β = 2 * β - 2 * γ := by
    simp only [qPoly, derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, mul_one, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
      Nat.cast_ofNat]
    ring
  rw [hd] at hder
  have hβγ : β = γ := by linarith
  rw [hβγ] at hβ
  simp only [qPoly, eval_sub, eval_pow, eval_mul, eval_C, eval_X] at hβ
  have hM' : tgM' b₂ b₄ γ = 0 := by
    unfold tgM'
    linarith
  exact tgM_root_simple hb hΔ hγ hM'

private lemma dbl_upper (b₂ b₄ b₆ b₈ : ℝ) :
    ∃ Ξ₁ : ℝ, 1 ≤ Ξ₁ ∧ ∀ ξ : ℝ, Ξ₁ ≤ |ξ| →
      |tgN b₄ b₆ b₈ ξ| ≤ |ξ| * |tgM b₂ b₄ b₆ ξ| := by
  set s := |b₂| + 2 * |b₄| + 2 * |b₆| + |b₈| with hs
  have hs0 : 0 ≤ s := by positivity
  refine ⟨2 * s + 1, by linarith, fun ξ hξ => ?_⟩
  set u := |ξ|
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hus : 2 * s ≤ u := by linarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu22 : 0 ≤ u ^ 2 := by positivity
  have hN_le : |tgN b₄ b₆ b₈ ξ| ≤ 2 * u ^ 4 := by
    unfold tgN
    have htri : |ξ ^ 4 - b₄ * ξ ^ 2 - 2 * b₆ * ξ - b₈| ≤
        u ^ 4 + (|b₄| * u ^ 2 + 2 * |b₆| * u + |b₈|) := by
      have h1 := abs_sub (ξ ^ 4 - b₄ * ξ ^ 2 - 2 * b₆ * ξ) b₈
      have h2 := abs_sub (ξ ^ 4 - b₄ * ξ ^ 2) (2 * b₆ * ξ)
      have h3 := abs_sub (ξ ^ 4) (b₄ * ξ ^ 2)
      rw [abs_pow, abs_mul, abs_pow] at h3
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have hlow : |b₄| * u ^ 2 + 2 * |b₆| * u + |b₈| ≤ s * u ^ 2 := by
      rw [hs]; nlinarith [abs_nonneg b₂, abs_nonneg b₄, abs_nonneg b₆, abs_nonneg b₈]
    have hsu : s * u ^ 2 ≤ u ^ 4 := by
      have : s * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hu22
      have : u * u ^ 2 ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hu2 hu22
      nlinarith
    linarith
  have hM_ge : 3 * u ^ 3 ≤ |tgM b₂ b₄ b₆ ξ| := by
    unfold tgM
    have e : 4 * ξ ^ 3 + b₂ * ξ ^ 2 + 2 * b₄ * ξ + b₆ =
        4 * ξ ^ 3 - (-(b₂ * ξ ^ 2 + 2 * b₄ * ξ + b₆)) := by ring
    rw [e]
    have h1 := abs_sub_abs_le_abs_sub (4 * ξ ^ 3) (-(b₂ * ξ ^ 2 + 2 * b₄ * ξ + b₆))
    rw [abs_neg, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have h2 : |b₂ * ξ ^ 2 + 2 * b₄ * ξ + b₆| ≤ |b₂| * u ^ 2 + 2 * |b₄| * u + |b₆| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : |b₂| * u ^ 2 + 2 * |b₄| * u + |b₆| ≤ s * u ^ 2 := by
      rw [hs]; nlinarith [abs_nonneg b₂, abs_nonneg b₄, abs_nonneg b₆, abs_nonneg b₈]
    have h4 : s * u ^ 2 ≤ u ^ 3 := by
      have : s * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hu22
      nlinarith
    linarith
  calc |tgN b₄ b₆ b₈ ξ| ≤ 2 * u ^ 4 := hN_le
    _ ≤ u * (3 * u ^ 3) := by nlinarith [pow_nonneg hu0 4]
    _ ≤ u * |tgM b₂ b₄ b₆ ξ| := mul_le_mul_of_nonneg_left hM_ge hu0

private lemma tNM_two_root_of_one {b₂ b₄ b₆ b₈ : ℝ} {β : ℝ} (k : ℕ)
    (h : (tNM b₂ b₄ b₆ b₈ k).2.eval β = 0) :
    (tNM b₂ b₄ b₆ b₈ (k + 1)).2.eval β = 0 := by
  rw [(tNM_eval_succ k β).2, h]
  simp [thM]

private lemma tNM_root_of_tgM {b₂ b₄ b₆ b₈ β : ℝ} (h : tgM b₂ b₄ b₆ β = 0) :
    (tNM b₂ b₄ b₆ b₈ 3).2.eval β = 0 := by
  have h1 : (tNM b₂ b₄ b₆ b₈ 1).2.eval β = 0 := by
    rw [(tNM_eval_succ 0 β).2]
    simpa [tNM, thM, tgM] using h
  exact tNM_two_root_of_one 2 (tNM_two_root_of_one 1 h1)

private lemma tNM_root_of_qPoly {b₂ b₄ b₆ b₈ γ β : ℝ}
    (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hγ : tgM b₂ b₄ b₆ γ = 0)
    (hβ : (qPoly b₂ b₄ γ).eval β = 0) :
    (tNM b₂ b₄ b₆ b₈ 3).2.eval β = 0 := by
  have hN : tgN b₄ b₆ b₈ β = γ * tgM b₂ b₄ b₆ β := by
    have := qPoly_sq_eq hb hγ β
    rw [hβ, zero_pow (by decide : 2 ≠ 0)] at this
    exact sub_eq_zero.mp this
  have h2 : (tNM b₂ b₄ b₆ b₈ 2).2.eval β = 0 := by
    rw [(tNM_eval_succ 1 β).2]
    have h1n : (tNM b₂ b₄ b₆ b₈ 1).1.eval β = tgN b₄ b₆ b₈ β := by
      rw [(tNM_eval_succ 0 β).1]; simp [tNM, thN, tgN]
    have h1m : (tNM b₂ b₄ b₆ b₈ 1).2.eval β = tgM b₂ b₄ b₆ β := by
      rw [(tNM_eval_succ 0 β).2]; simp [tNM, thM, tgM]
    rw [h1n, h1m, hN]
    have hfac : thM b₂ b₄ b₆ (γ * tgM b₂ b₄ b₆ β) (tgM b₂ b₄ b₆ β) =
        tgM b₂ b₄ b₆ β ^ 4 * tgM b₂ b₄ b₆ γ := by
      unfold thM tgM; ring
    rw [hfac, hγ, mul_zero]
  exact tNM_two_root_of_one 2 h2

private lemma thM_mul_scale (b₂ b₄ b₆ γ s : ℝ) :
    thM b₂ b₄ b₆ (γ * s) s = s ^ 4 * tgM b₂ b₄ b₆ γ := by
  unfold thM tgM; ring

private lemma tNM_root_of_tG1 {b₂ b₄ b₆ b₈ γ δ β : ℝ}
    (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hγ : tgM b₂ b₄ b₆ γ = 0)
    (hδ : (qPoly b₂ b₄ γ).eval δ = 0) (hβ : (tG b₂ b₄ b₆ b₈ 1 δ).eval β = 0) :
    (tNM b₂ b₄ b₆ b₈ 3).2.eval β = 0 := by
  have h1n : (tNM b₂ b₄ b₆ b₈ 1).1.eval β = tgN b₄ b₆ b₈ β := by
    rw [(tNM_eval_succ 0 β).1]; simp [tNM, thN, tgN]
  have h1m : (tNM b₂ b₄ b₆ b₈ 1).2.eval β = tgM b₂ b₄ b₆ β := by
    rw [(tNM_eval_succ 0 β).2]; simp [tNM, thM, tgM]
  have hβN : tgN b₄ b₆ b₈ β = δ * tgM b₂ b₄ b₆ β := by
    rw [tG_eval, h1n, h1m] at hβ
    exact sub_eq_zero.mp hβ
  have hδN : tgN b₄ b₆ b₈ δ = γ * tgM b₂ b₄ b₆ δ := by
    have := qPoly_sq_eq hb hγ δ
    rw [hδ, zero_pow (by decide : 2 ≠ 0)] at this
    exact sub_eq_zero.mp this
  have h2n : (tNM b₂ b₄ b₆ b₈ 2).1.eval β = tgM b₂ b₄ b₆ β ^ 4 * tgN b₄ b₆ b₈ δ := by
    rw [(tNM_eval_succ 1 β).1, h1n, h1m, hβN]
    set s := tgM b₂ b₄ b₆ β
    unfold thN tgN; ring
  have h2m : (tNM b₂ b₄ b₆ b₈ 2).2.eval β = tgM b₂ b₄ b₆ β ^ 4 * tgM b₂ b₄ b₆ δ := by
    rw [(tNM_eval_succ 1 β).2, h1n, h1m, hβN]
    exact thM_mul_scale b₂ b₄ b₆ δ (tgM b₂ b₄ b₆ β)
  rw [(tNM_eval_succ 2 β).2, h2n, h2m, hδN]
  have hre : tgM b₂ b₄ b₆ β ^ 4 * (γ * tgM b₂ b₄ b₆ δ) =
      γ * (tgM b₂ b₄ b₆ β ^ 4 * tgM b₂ b₄ b₆ δ) := by ring
  rw [hre, thM_mul_scale, hγ, mul_zero]

private lemma pole_bound_zero {E : WeierstrassCurve ℚ} {X : ℕ → ℚ}
    (hΔ : E.Δ ≠ 0) (hX : IsMultSeq E X) :
    ∃ (T₀ : Finset ℝ), (∀ β ∈ T₀, IsAlgebraic ℚ β) ∧
      ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ q : ℕ, 0 < q →
        |(X (8 * q) : ℝ)| ≤ C₀ * max 1 |(X q : ℝ)| ∨
        ∃ β ∈ T₀, (X q : ℝ) ≠ β ∧ |(X (8 * q) : ℝ)| ≤ C₀ / |(X q : ℝ) - β| ^ 2 := by
  classical
  have hb := real_b_relation E
  have hΔ' := real_gΔ E hΔ
  set b₂ : ℝ := (E.b₂ : ℝ)
  set b₄ : ℝ := (E.b₄ : ℝ)
  set b₆ : ℝ := (E.b₆ : ℝ)
  set b₈ : ℝ := (E.b₈ : ℝ)
  set M₃Q : ℚ[X] := (tNM E.b₂ E.b₄ E.b₆ E.b₈ 3).2
  set M₃R : ℝ[X] := (tNM b₂ b₄ b₆ b₈ 3).2
  have hM₃map : M₃Q.map (algebraMap ℚ ℝ) = M₃R := by
    simpa [M₃Q, M₃R, b₂, b₄, b₆, b₈] using
      (tNM_map (algebraMap ℚ ℝ) E.b₂ E.b₄ E.b₆ E.b₈ 3).2
  have hM₃R0 : M₃R ≠ 0 := by
    intro h0
    have := (real_tower hX 3 1 one_pos).1
    rw [show (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) 3).2 = M₃R from rfl, h0, eval_zero] at this
    exact this rfl
  have hM₃Q0 : M₃Q ≠ 0 := by
    intro h0; apply hM₃R0; rw [← hM₃map, h0, Polynomial.map_zero]
  set T₀ : Finset ℝ := M₃R.roots.toFinset
  have hT₀_mem : ∀ β : ℝ, β ∈ T₀ ↔ M₃R.eval β = 0 := by
    intro β; rw [Multiset.mem_toFinset, mem_roots hM₃R0, IsRoot.def]
  have hT₀_alg : ∀ β ∈ T₀, IsAlgebraic ℚ β := by
    intro β hβ
    refine ⟨M₃Q, hM₃Q0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hM₃map]
    exact (hT₀_mem β).mp hβ
  obtain ⟨Ξ₀, hΞ₀, hgrow⟩ := dbl_growth b₂ b₄ b₆ b₈
  obtain ⟨Ξ₁, hΞ₁, hupp⟩ := dbl_upper b₂ b₄ b₆ b₈
  set Ξ : ℝ := max Ξ₀ Ξ₁
  have hΞ1 : 1 ≤ Ξ := le_trans hΞ₀ (le_max_left _ _)
  have hstep_large : ∀ m : ℕ, 0 < m → Ξ ≤ |(X m : ℝ)| →
      |(X m : ℝ)| / 16 ≤ |(X (2 * m) : ℝ)| ∧ |(X (2 * m) : ℝ)| ≤ |(X m : ℝ)| := by
    intro m hm hXm
    obtain ⟨hd0, hd1⟩ := real_dbl hX m hm
    have hMpos : 0 < |tgM b₂ b₄ b₆ (X m : ℝ)| := abs_pos.mpr hd0
    have hg1 := hgrow (X m : ℝ) ((le_max_left _ _).trans hXm)
    have hu1 := hupp (X m : ℝ) ((le_max_right _ _).trans hXm)
    rw [← hd1, abs_mul] at hg1 hu1
    constructor
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
      have : |(X m : ℝ)| * |tgM b₂ b₄ b₆ (X m : ℝ)| ≤
          (|(X (2 * m) : ℝ)| * 16) * |tgM b₂ b₄ b₆ (X m : ℝ)| := by linarith
      exact le_of_mul_le_mul_right this hMpos
    · exact le_of_mul_le_mul_right hu1 hMpos
  set B₂ : ℝ := 16 * Ξ
  set B₁ : ℝ := 16 * B₂
  set B₀ : ℝ := 16 * B₁
  have hNpoly_eq : ∀ ξ : ℝ,
      (C 1 * Polynomial.X ^ 4 - C b₄ * Polynomial.X ^ 2 - C (2 * b₆) * Polynomial.X - C b₈).eval ξ =
      tgN b₄ b₆ b₈ ξ := fun ξ => by simp [tgN]
  obtain ⟨CN, hCN0, hCN⟩ :=
    poly_bounded (C 1 * Polynomial.X ^ 4 - C b₄ * Polynomial.X ^ 2 - C (2 * b₆) * Polynomial.X - C b₈) B₀
  have hCN' : ∀ ξ : ℝ, |ξ| ≤ B₀ → |tgN b₄ b₆ b₈ ξ| ≤ CN := fun ξ hξ => by
    rw [← hNpoly_eq ξ]; exact hCN ξ hξ
  obtain ⟨CM, hCM0, hCM⟩ := poly_bounded (tgMPoly b₂ b₄ b₆) B₀
  have hCM' : ∀ ξ : ℝ, |ξ| ≤ B₀ → |tgM b₂ b₄ b₆ ξ| ≤ CM := fun ξ hξ => by
    rw [← tgMPoly_eval]; exact hCM ξ hξ
  have hMsimple : ∀ γ : ℝ, (tgMPoly b₂ b₄ b₆).eval γ = 0 →
      (derivative (tgMPoly b₂ b₄ b₆)).eval γ ≠ 0 := by
    intro γ hγ
    rw [tgMPoly_deriv_eval]
    rw [tgMPoly_eval] at hγ
    exact tgM_root_simple hb hΔ' hγ
  obtain ⟨cM, KM, hcM, hKM, hnearM⟩ := near_root (tgMPoly b₂ b₄ b₆) (tgMPoly_ne_zero b₂ b₄ b₆) hMsimple B₀
  set Rγ : Finset ℝ := (tgMPoly b₂ b₄ b₆).roots.toFinset
  have hRγ_mem : ∀ γ : ℝ, γ ∈ Rγ ↔ tgM b₂ b₄ b₆ γ = 0 := by
    intro γ; rw [Multiset.mem_toFinset, mem_roots (tgMPoly_ne_zero b₂ b₄ b₆), IsRoot.def, tgMPoly_eval]
  -- Uniform near_root bounds for qPoly γ across all γ ∈ Rγ
  have hq_ex : ∃ cQ KQ : ℝ, 0 < cQ ∧ 0 ≤ KQ ∧ ∀ γ ∈ Rγ, ∀ ξ : ℝ, |ξ| ≤ B₀ →
      |(qPoly b₂ b₄ γ).eval ξ| < cQ →
      ∃ δ : ℝ, (qPoly b₂ b₄ γ).eval δ = 0 ∧ |ξ - δ| ≤ KQ * |(qPoly b₂ b₄ γ).eval ξ| := by
    have hall : ∀ γ : ℝ, ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ (γ ∈ Rγ → ∀ ξ : ℝ, |ξ| ≤ B₀ →
        |(qPoly b₂ b₄ γ).eval ξ| < c →
        ∃ δ : ℝ, (qPoly b₂ b₄ γ).eval δ = 0 ∧ |ξ - δ| ≤ K * |(qPoly b₂ b₄ γ).eval ξ|) := by
      intro γ
      by_cases hγ : γ ∈ Rγ
      · obtain ⟨c, K, hc, hK, hn⟩ := near_root (qPoly b₂ b₄ γ) (qPoly_ne_zero b₂ b₄ γ)
          (qPoly_root_simple hb hΔ' ((hRγ_mem γ).mp hγ)) B₀
        exact ⟨c, K, hc, hK, fun _ => hn⟩
      · exact ⟨1, 0, one_pos, le_rfl, fun h => absurd h hγ⟩
    choose fc fK hfc hfK hfn using hall
    by_cases hne : Rγ.Nonempty
    · refine ⟨min 1 ((Rγ.image fc).inf' (hne.image fc) id), ∑ γ ∈ Rγ, fK γ,
        lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun y hy => by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hy; exact hfc γ),
        Finset.sum_nonneg (fun γ _ => hfK γ), fun γ hγ ξ hξ hlt => ?_⟩
      have hlt' : |(qPoly b₂ b₄ γ).eval ξ| < fc γ := by
        have hle1 : min 1 ((Rγ.image fc).inf' (hne.image fc) id) ≤
            (Rγ.image fc).inf' (hne.image fc) id := min_le_right _ _
        have hle2 : (Rγ.image fc).inf' (hne.image fc) id ≤ fc γ :=
          Finset.inf'_le id (Finset.mem_image_of_mem fc hγ)
        linarith
      obtain ⟨δ, hδ, hle⟩ := hfn γ hγ ξ hξ hlt'
      have hKle : fK γ ≤ ∑ γ' ∈ Rγ, fK γ' :=
        Finset.single_le_sum (fun γ' _ => hfK γ') hγ
      exact ⟨δ, hδ, hle.trans (mul_le_mul_of_nonneg_right hKle (abs_nonneg _))⟩
    · refine ⟨1, 0, one_pos, le_rfl, fun γ hγ => absurd ⟨γ, hγ⟩ hne⟩
  obtain ⟨cQ, KQ, hcQ, hKQ, hnearQ⟩ := hq_ex
  -- Uniform near_root bounds for tG 1 δ across all δ in ⋃ γ ∈ Rγ, (qPoly γ).roots
  set Rδ : Finset ℝ := Rγ.biUnion (fun γ => (qPoly b₂ b₄ γ).roots.toFinset)
  have hRδ_mem : ∀ δ : ℝ, δ ∈ Rδ ↔ ∃ γ ∈ Rγ, (qPoly b₂ b₄ γ).eval δ = 0 := by
    intro δ
    simp only [Rδ, Finset.mem_biUnion, Multiset.mem_toFinset, mem_roots (qPoly_ne_zero b₂ b₄ _),
      IsRoot.def]
  have hRδ_Mne : ∀ δ ∈ Rδ, tgM b₂ b₄ b₆ δ ≠ 0 := by
    intro δ hδ h0
    obtain ⟨γ, hγ, hq0⟩ := (hRδ_mem δ).mp hδ
    have hN0 : tgN b₄ b₆ b₈ δ = 0 := by
      have := qPoly_sq_eq hb ((hRγ_mem γ).mp hγ) δ
      rw [hq0, h0, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at this
      exact this
    exact gNM_no_common_zero hb hΔ' δ hN0 h0
  have hG1_ex : ∃ cG KG : ℝ, 0 < cG ∧ 0 ≤ KG ∧ ∀ δ ∈ Rδ, ∀ ξ : ℝ, |ξ| ≤ B₀ →
      |(tG b₂ b₄ b₆ b₈ 1 δ).eval ξ| < cG →
      ∃ β : ℝ, (tG b₂ b₄ b₆ b₈ 1 δ).eval β = 0 ∧ |ξ - β| ≤ KG * |(tG b₂ b₄ b₆ b₈ 1 δ).eval ξ| := by
    have hall : ∀ δ : ℝ, ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ (δ ∈ Rδ → ∀ ξ : ℝ, |ξ| ≤ B₀ →
        |(tG b₂ b₄ b₆ b₈ 1 δ).eval ξ| < c →
        ∃ β : ℝ, (tG b₂ b₄ b₆ b₈ 1 δ).eval β = 0 ∧ |ξ - β| ≤ K * |(tG b₂ b₄ b₆ b₈ 1 δ).eval ξ|) := by
      intro δ
      by_cases hδ : δ ∈ Rδ
      · have hMne := hRδ_Mne δ hδ
        obtain ⟨c, K, hc, hK, hn⟩ := near_root (tG b₂ b₄ b₆ b₈ 1 δ)
          (tG_ne_zero hb hΔ' 1 δ hMne) (fun β hβ => tG_root_simple hb hΔ' 1 δ β hMne hβ) B₀
        exact ⟨c, K, hc, hK, fun _ => hn⟩
      · exact ⟨1, 0, one_pos, le_rfl, fun h => absurd h hδ⟩
    choose fc fK hfc hfK hfn using hall
    by_cases hne : Rδ.Nonempty
    · refine ⟨min 1 ((Rδ.image fc).inf' (hne.image fc) id), ∑ δ ∈ Rδ, fK δ,
        lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun y hy => by
          obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp hy; exact hfc δ),
        Finset.sum_nonneg (fun δ _ => hfK δ), fun δ hδ ξ hξ hlt => ?_⟩
      have hlt' : |(tG b₂ b₄ b₆ b₈ 1 δ).eval ξ| < fc δ := by
        have h1 : min 1 ((Rδ.image fc).inf' (hne.image fc) id) ≤
            (Rδ.image fc).inf' (hne.image fc) id := min_le_right _ _
        have h2 : (Rδ.image fc).inf' (hne.image fc) id ≤ fc δ :=
          Finset.inf'_le id (Finset.mem_image_of_mem fc hδ)
        linarith
      obtain ⟨β, hβ, hle⟩ := hfn δ hδ ξ hξ hlt'
      have hKle : fK δ ≤ ∑ δ' ∈ Rδ, fK δ' := Finset.single_le_sum (fun δ' _ => hfK δ') hδ
      exact ⟨β, hβ, hle.trans (mul_le_mul_of_nonneg_right hKle (abs_nonneg _))⟩
    · refine ⟨1, 0, one_pos, le_rfl, fun δ hδ => absurd ⟨δ, hδ⟩ hne⟩
  obtain ⟨cG, KG, hcG, hKG, hnearG⟩ := hG1_ex
  -- Collect a single constant C₀ dominating all subcases
  set Z₁ : ℝ := CN / cM + 1
  set Z₂ : ℝ := CM * KM * CN / cQ ^ 2 + 1
  set Z₃ : ℝ := CM ^ 2 * KQ ^ 2 * CM * KM * CN / cG ^ 2 + 1
  set C₁ : ℝ := KM * CN
  set C₂ : ℝ := KQ ^ 2 * CM * KM * CN
  set C₃ : ℝ := KG ^ 2 * CM ^ 2 * KQ ^ 2 * CM * KM * CN
  set C₀ : ℝ := max 1 (max B₁ (max Z₁ (max Z₂ (max Z₃ (max C₁ (max C₂ C₃))))))
  refine ⟨T₀, hT₀_alg, C₀, le_max_left _ _, fun q hq => ?_⟩
  have hq2 : 0 < 2 * q := by omega
  have hq4 : 0 < 4 * q := by omega
  have h8eq : 8 * q = 2 * (4 * q) := by ring
  have h4eq : 4 * q = 2 * (2 * q) := by ring
  have hM₃_ne : M₃R.eval (X q : ℝ) ≠ 0 := (real_tower hX 3 q hq).1
  by_cases hbig0 : B₀ ≤ |(X q : ℝ)|
  · left
    have h1 := hstep_large q hq (by linarith [hΞ1] : Ξ ≤ |(X q : ℝ)|)
    have h2 : B₁ ≤ |(X (2 * q) : ℝ)| := by linarith [h1.1]
    have h3 := hstep_large (2 * q) hq2 (by linarith [hΞ1] : Ξ ≤ |(X (2 * q) : ℝ)|)
    have h4 : B₂ ≤ |(X (4 * q) : ℝ)| := by rw [h4eq]; linarith [h3.1]
    have h5 := hstep_large (4 * q) hq4 (by linarith [hΞ1] : Ξ ≤ |(X (4 * q) : ℝ)|)
    have hle : |(X (8 * q) : ℝ)| ≤ |(X q : ℝ)| := by
      rw [h8eq]
      rw [← h4eq] at h3
      linarith [h5.2, h3.2, h1.2]
    calc |(X (8 * q) : ℝ)| ≤ |(X q : ℝ)| := hle
      _ ≤ 1 * max 1 |(X q : ℝ)| := by rw [one_mul]; exact le_max_right _ _
      _ ≤ C₀ * max 1 |(X q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hle0 : |(X q : ℝ)| ≤ B₀ := (not_le.mp hbig0).le
    by_cases hsmall8 : |(X (8 * q) : ℝ)| ≤ C₀
    · left
      exact hsmall8.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    · have hbig8 : C₀ < |(X (8 * q) : ℝ)| := not_le.mp hsmall8
      have h8pos : 0 < |(X (8 * q) : ℝ)| := lt_trans (by positivity) hbig8
      have hZ1 : Z₁ < |(X (8 * q) : ℝ)| := lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbig8
      have hZ2 : Z₂ < |(X (8 * q) : ℝ)| := lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hbig8
      have hZ3 : Z₃ < |(X (8 * q) : ℝ)| := lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hbig8
      have hC1 : C₁ ≤ C₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))
      have hC2 : C₂ ≤ C₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
      have hC3 : C₃ ≤ C₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
      -- Helper for one doubling step with large image
      have hnear_step : ∀ m : ℕ, 0 < m → |(X m : ℝ)| ≤ B₀ →
          |(X (8 * q) : ℝ)| ≤ |(X (2 * m) : ℝ)| →
          ∃ γ ∈ Rγ, |(X m : ℝ) - γ| ≤ KM * CN / |(X (8 * q) : ℝ)| := by
        intro m hm hmb hge8
        obtain ⟨hd0, hd1⟩ := real_dbl hX m hm
        have hMlt : |(tgMPoly b₂ b₄ b₆).eval (X m : ℝ)| < cM := by
          rw [tgMPoly_eval]
          have h2pos : 0 < |(X (2 * m) : ℝ)| := lt_of_lt_of_le h8pos hge8
          have heq : |tgM b₂ b₄ b₆ (X m : ℝ)| = |tgN b₄ b₆ b₈ (X m : ℝ)| / |(X (2 * m) : ℝ)| := by
            rw [eq_div_iff h2pos.ne', mul_comm, ← abs_mul, hd1]
          rw [heq, div_lt_iff₀ h2pos]
          have h1 : CN < cM * |(X (8 * q) : ℝ)| := by
            have : CN / cM < |(X (8 * q) : ℝ)| := by linarith
            rwa [div_lt_iff₀ hcM, mul_comm] at this
          have h2 : cM * |(X (8 * q) : ℝ)| ≤ cM * |(X (2 * m) : ℝ)| :=
            mul_le_mul_of_nonneg_left hge8 hcM.le
          exact (hCN' _ hmb).trans_lt (h1.trans_le h2)
        obtain ⟨γ, hγroot, hγle⟩ := hnearM (X m : ℝ) hmb hMlt
        refine ⟨γ, (hRγ_mem γ).mpr (by rwa [← tgMPoly_eval]), ?_⟩
        rw [tgMPoly_eval] at hγle
        have h2pos : 0 < |(X (2 * m) : ℝ)| := lt_of_lt_of_le h8pos hge8
        have heq : |tgM b₂ b₄ b₆ (X m : ℝ)| = |tgN b₄ b₆ b₈ (X m : ℝ)| / |(X (2 * m) : ℝ)| := by
          rw [eq_div_iff h2pos.ne', mul_comm, ← abs_mul, hd1]
        rw [heq] at hγle
        have hdiv : |tgN b₄ b₆ b₈ (X m : ℝ)| / |(X (2 * m) : ℝ)| ≤ CN / |(X (8 * q) : ℝ)| := by
          calc |tgN b₄ b₆ b₈ (X m : ℝ)| / |(X (2 * m) : ℝ)|
              ≤ CN / |(X (2 * m) : ℝ)| := div_le_div_of_nonneg_right (hCN' _ hmb) h2pos.le
            _ ≤ CN / |(X (8 * q) : ℝ)| := div_le_div_of_nonneg_left hCN0 h8pos hge8
        calc |(X m : ℝ) - γ| ≤ KM * (|tgN b₄ b₆ b₈ (X m : ℝ)| / |(X (2 * m) : ℝ)|) := hγle
          _ ≤ KM * (CN / |(X (8 * q) : ℝ)|) := mul_le_mul_of_nonneg_left hdiv hKM
          _ = KM * CN / |(X (8 * q) : ℝ)| := by ring
      -- Subcases on |X (2q)| and |X (4q)|
      by_cases hbig1 : B₁ ≤ |(X (2 * q) : ℝ)|
      · -- Subcase B1: |X (2q)| ≥ B₁, so |X (8q)| ≤ |X (2q)|
        have h3 := hstep_large (2 * q) hq2 (by linarith [hΞ1] : Ξ ≤ |(X (2 * q) : ℝ)|)
        have h4 : B₂ ≤ |(X (4 * q) : ℝ)| := by rw [h4eq]; linarith [h3.1]
        have h5 := hstep_large (4 * q) hq4 (by linarith [hΞ1] : Ξ ≤ |(X (4 * q) : ℝ)|)
        have hge8 : |(X (8 * q) : ℝ)| ≤ |(X (2 * q) : ℝ)| := by
          rw [h8eq]
          rw [← h4eq] at h3
          linarith [h5.2, h3.2]
        obtain ⟨β, hβR, hβle⟩ := hnear_step q hq hle0 hge8
        have hβT : β ∈ T₀ := (hT₀_mem β).mpr (tNM_root_of_tgM ((hRγ_mem β).mp hβR))
        have hne : (X q : ℝ) ≠ β := fun h => hM₃_ne (h ▸ (hT₀_mem β).mp hβT)
        have hdpos : 0 < |(X q : ℝ) - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hbound1 : |(X (8 * q) : ℝ)| ≤ C₁ / |(X q : ℝ) - β| := by
          rw [le_div_iff₀ hdpos, mul_comm]
          rwa [le_div_iff₀ h8pos] at hβle
        by_cases hd1 : |(X q : ℝ) - β| ≤ 1
        · right
          refine ⟨β, hβT, hne, ?_⟩
          have hsq : |(X q : ℝ) - β| ^ 2 ≤ |(X q : ℝ) - β| := by nlinarith
          calc |(X (8 * q) : ℝ)| ≤ C₁ / |(X q : ℝ) - β| := hbound1
            _ ≤ C₁ / |(X q : ℝ) - β| ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hdpos) hsq
            _ ≤ C₀ / |(X q : ℝ) - β| ^ 2 :=
                div_le_div_of_nonneg_right hC1 (sq_nonneg _)
        · left
          have hgt1 : 1 ≤ |(X q : ℝ) - β| := (not_le.mp hd1).le
          have hleC1 : |(X (8 * q) : ℝ)| ≤ C₁ := by
            calc |(X (8 * q) : ℝ)| ≤ C₁ / |(X q : ℝ) - β| := hbound1
              _ ≤ C₁ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hgt1
              _ = C₁ := div_one C₁
          exact (hleC1.trans hC1).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
      · have hle1 : |(X (2 * q) : ℝ)| ≤ B₁ := (not_le.mp hbig1).le
        have hle1' : |(X (2 * q) : ℝ)| ≤ B₀ := by linarith [hΞ1]
        by_cases hbig2 : B₂ ≤ |(X (4 * q) : ℝ)|
        · -- Subcase B2: |X (2q)| ≤ B₁ and |X (4q)| ≥ B₂, so |X (8q)| ≤ |X (4q)|
          have h5 := hstep_large (4 * q) hq4 (by linarith [hΞ1] : Ξ ≤ |(X (4 * q) : ℝ)|)
          have hge8 : |(X (8 * q) : ℝ)| ≤ |(X (2 * (2 * q)) : ℝ)| := by
            rw [← h4eq, h8eq]; exact h5.2
          obtain ⟨γ, hγR, hγle⟩ := hnear_step (2 * q) hq2 hle1' hge8
          obtain ⟨_, hd1⟩ := real_dbl hX q hq
          have hqsq : ((qPoly b₂ b₄ γ).eval (X q : ℝ)) ^ 2 ≤
              CM * KM * CN / |(X (8 * q) : ℝ)| := by
            have heq := qPoly_sq_eq hb ((hRγ_mem γ).mp hγR) (X q : ℝ)
            rw [← hd1] at heq
            have hfac : (qPoly b₂ b₄ γ).eval (X q : ℝ) ^ 2 =
                tgM b₂ b₄ b₆ (X q : ℝ) * ((X (2 * q) : ℝ) - γ) := by linear_combination -heq
            rw [← abs_of_nonneg (sq_nonneg ((qPoly b₂ b₄ γ).eval (X q : ℝ))), hfac, abs_mul]
            calc |tgM b₂ b₄ b₆ (X q : ℝ)| * |(X (2 * q) : ℝ) - γ|
                ≤ CM * (KM * CN / |(X (8 * q) : ℝ)|) :=
                    mul_le_mul (hCM' _ hle0) hγle (abs_nonneg _) hCM0
              _ = CM * KM * CN / |(X (8 * q) : ℝ)| := by ring
          have hqlt : |(qPoly b₂ b₄ γ).eval (X q : ℝ)| < cQ := by
            have h1 : CM * KM * CN / |(X (8 * q) : ℝ)| < cQ ^ 2 := by
              rw [div_lt_iff₀ h8pos]
              have : CM * KM * CN / cQ ^ 2 < |(X (8 * q) : ℝ)| := by linarith
              rw [div_lt_iff₀ (sq_pos_of_pos hcQ)] at this
              linarith
            have h2 : |(qPoly b₂ b₄ γ).eval (X q : ℝ)| ^ 2 < cQ ^ 2 := by
              rw [sq_abs]; linarith
            exact lt_of_pow_lt_pow_left₀ 2 hcQ.le h2
          obtain ⟨β, hβroot, hβle⟩ := hnearQ γ hγR (X q : ℝ) hle0 hqlt
          have hβT : β ∈ T₀ := (hT₀_mem β).mpr (tNM_root_of_qPoly hb ((hRγ_mem γ).mp hγR) hβroot)
          have hne : (X q : ℝ) ≠ β := fun h => hM₃_ne (h ▸ (hT₀_mem β).mp hβT)
          have hdpos : 0 < |(X q : ℝ) - β| ^ 2 := sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
          right
          refine ⟨β, hβT, hne, ?_⟩
          have hsq : |(X q : ℝ) - β| ^ 2 ≤ C₂ / |(X (8 * q) : ℝ)| := by
            calc |(X q : ℝ) - β| ^ 2
                ≤ (KQ * |(qPoly b₂ b₄ γ).eval (X q : ℝ)|) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) hβle 2
              _ = KQ ^ 2 * ((qPoly b₂ b₄ γ).eval (X q : ℝ)) ^ 2 := by rw [mul_pow, sq_abs]
              _ ≤ KQ ^ 2 * (CM * KM * CN / |(X (8 * q) : ℝ)|) :=
                    mul_le_mul_of_nonneg_left hqsq (sq_nonneg _)
              _ = C₂ / |(X (8 * q) : ℝ)| := by dsimp only [C₂]; ring
          have hbd : |(X (8 * q) : ℝ)| ≤ C₂ / |(X q : ℝ) - β| ^ 2 := by
            rw [le_div_iff₀ hdpos, mul_comm]
            rwa [le_div_iff₀ h8pos] at hsq
          exact hbd.trans (div_le_div_of_nonneg_right hC2 hdpos.le)
        · -- Subcase B3: |X (2q)| ≤ B₁ and |X (4q)| ≤ B₂
          have hle2 : |(X (4 * q) : ℝ)| ≤ B₂ := (not_le.mp hbig2).le
          have hle2' : |(X (4 * q) : ℝ)| ≤ B₀ := by linarith [hΞ1]
          have hge8 : |(X (8 * q) : ℝ)| ≤ |(X (2 * (4 * q)) : ℝ)| := by rw [← h8eq]
          obtain ⟨γ, hγR, hγle⟩ := hnear_step (4 * q) hq4 hle2' hge8
          obtain ⟨_, hd2⟩ := real_dbl hX (2 * q) hq2
          have hqsq : ((qPoly b₂ b₄ γ).eval (X (2 * q) : ℝ)) ^ 2 ≤
              CM * KM * CN / |(X (8 * q) : ℝ)| := by
            have heq := qPoly_sq_eq hb ((hRγ_mem γ).mp hγR) (X (2 * q) : ℝ)
            rw [← hd2, ← h4eq] at heq
            have hfac : (qPoly b₂ b₄ γ).eval (X (2 * q) : ℝ) ^ 2 =
                tgM b₂ b₄ b₆ (X (2 * q) : ℝ) * ((X (4 * q) : ℝ) - γ) := by
              linear_combination -heq
            rw [← abs_of_nonneg (sq_nonneg ((qPoly b₂ b₄ γ).eval (X (2 * q) : ℝ))), hfac, abs_mul]
            calc |tgM b₂ b₄ b₆ (X (2 * q) : ℝ)| * |(X (4 * q) : ℝ) - γ|
                ≤ CM * (KM * CN / |(X (8 * q) : ℝ)|) :=
                    mul_le_mul (hCM' _ hle1') hγle (abs_nonneg _) hCM0
              _ = CM * KM * CN / |(X (8 * q) : ℝ)| := by ring
          have hqlt : |(qPoly b₂ b₄ γ).eval (X (2 * q) : ℝ)| < cQ := by
            have h1 : CM * KM * CN / |(X (8 * q) : ℝ)| < cQ ^ 2 := by
              rw [div_lt_iff₀ h8pos]
              have : CM * KM * CN / cQ ^ 2 < |(X (8 * q) : ℝ)| := by linarith
              rw [div_lt_iff₀ (sq_pos_of_pos hcQ)] at this
              linarith
            have h2 : |(qPoly b₂ b₄ γ).eval (X (2 * q) : ℝ)| ^ 2 < cQ ^ 2 := by
              rw [sq_abs]; linarith
            exact lt_of_pow_lt_pow_left₀ 2 hcQ.le h2
          obtain ⟨δ, hδroot, hδle⟩ := hnearQ γ hγR (X (2 * q) : ℝ) hle1' hqlt
          have hδR : δ ∈ Rδ := (hRδ_mem δ).mpr ⟨γ, hγR, hδroot⟩
          have hδsq : |(X (2 * q) : ℝ) - δ| ^ 2 ≤ C₂ / |(X (8 * q) : ℝ)| := by
            calc |(X (2 * q) : ℝ) - δ| ^ 2
                ≤ (KQ * |(qPoly b₂ b₄ γ).eval (X (2 * q) : ℝ)|) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) hδle 2
              _ = KQ ^ 2 * ((qPoly b₂ b₄ γ).eval (X (2 * q) : ℝ)) ^ 2 := by rw [mul_pow, sq_abs]
              _ ≤ KQ ^ 2 * (CM * KM * CN / |(X (8 * q) : ℝ)|) :=
                    mul_le_mul_of_nonneg_left hqsq (sq_nonneg _)
              _ = C₂ / |(X (8 * q) : ℝ)| := by dsimp only [C₂]; ring
          obtain ⟨_, hd1⟩ := real_dbl hX q hq
          have hG1_val : (tG b₂ b₄ b₆ b₈ 1 δ).eval (X q : ℝ) =
              tgM b₂ b₄ b₆ (X q : ℝ) * ((X (2 * q) : ℝ) - δ) := by
            rw [tG_eval, (tNM_eval_succ 0 _).1, (tNM_eval_succ 0 _).2]
            simp only [tNM, eval_X, eval_one, thN, thM]
            have hN' : (X q : ℝ) ^ 4 - b₄ * (X q : ℝ) ^ 2 * 1 ^ 2 - 2 * b₆ * (X q : ℝ) * 1 ^ 3 -
                b₈ * 1 ^ 4 = tgN b₄ b₆ b₈ (X q : ℝ) := by unfold tgN; ring
            have hM' : 4 * (X q : ℝ) ^ 3 * 1 + b₂ * (X q : ℝ) ^ 2 * 1 ^ 2 +
                2 * b₄ * (X q : ℝ) * 1 ^ 3 + b₆ * 1 ^ 4 = tgM b₂ b₄ b₆ (X q : ℝ) := by
              unfold tgM; ring
            rw [hN', hM', ← hd1]; ring
          have hG1_sq : |(tG b₂ b₄ b₆ b₈ 1 δ).eval (X q : ℝ)| ^ 2 ≤
              CM ^ 2 * C₂ / |(X (8 * q) : ℝ)| := by
            rw [hG1_val, abs_mul, mul_pow]
            calc |tgM b₂ b₄ b₆ (X q : ℝ)| ^ 2 * |(X (2 * q) : ℝ) - δ| ^ 2
                ≤ CM ^ 2 * (C₂ / |(X (8 * q) : ℝ)|) :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hCM' _ hle0) 2) hδsq
                      (sq_nonneg _) (sq_nonneg _)
              _ = CM ^ 2 * C₂ / |(X (8 * q) : ℝ)| := by ring
          have hG1_lt : |(tG b₂ b₄ b₆ b₈ 1 δ).eval (X q : ℝ)| < cG := by
            have h1 : CM ^ 2 * C₂ / |(X (8 * q) : ℝ)| < cG ^ 2 := by
              rw [div_lt_iff₀ h8pos]
              have heq : CM ^ 2 * C₂ / cG ^ 2 = Z₃ - 1 := by dsimp only [Z₃, C₂]; ring
              have hlt : CM ^ 2 * C₂ / cG ^ 2 < |(X (8 * q) : ℝ)| := by linarith
              rw [div_lt_iff₀ (sq_pos_of_pos hcG)] at hlt
              linarith
            exact lt_of_pow_lt_pow_left₀ 2 hcG.le (hG1_sq.trans_lt h1)
          obtain ⟨β, hβroot, hβle⟩ := hnearG δ hδR (X q : ℝ) hle0 hG1_lt
          have hβT : β ∈ T₀ :=
            (hT₀_mem β).mpr (tNM_root_of_tG1 hb ((hRγ_mem γ).mp hγR) hδroot hβroot)
          have hne : (X q : ℝ) ≠ β := fun h => hM₃_ne (h ▸ (hT₀_mem β).mp hβT)
          have hdpos : 0 < |(X q : ℝ) - β| ^ 2 := sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
          right
          refine ⟨β, hβT, hne, ?_⟩
          have hsq : |(X q : ℝ) - β| ^ 2 ≤ C₃ / |(X (8 * q) : ℝ)| := by
            calc |(X q : ℝ) - β| ^ 2
                ≤ (KG * |(tG b₂ b₄ b₆ b₈ 1 δ).eval (X q : ℝ)|) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) hβle 2
              _ = KG ^ 2 * |(tG b₂ b₄ b₆ b₈ 1 δ).eval (X q : ℝ)| ^ 2 := by rw [mul_pow]
              _ ≤ KG ^ 2 * (CM ^ 2 * C₂ / |(X (8 * q) : ℝ)|) :=
                    mul_le_mul_of_nonneg_left hG1_sq (sq_nonneg _)
              _ = C₃ / |(X (8 * q) : ℝ)| := by dsimp only [C₃, C₂]; ring
          have hbd : |(X (8 * q) : ℝ)| ≤ C₃ / |(X q : ℝ) - β| ^ 2 := by
            rw [le_div_iff₀ hdpos, mul_comm]
            rwa [le_div_iff₀ h8pos] at hsq
          exact hbd.trans (div_le_div_of_nonneg_right hC3 hdpos.le)

private lemma pole_bound_pos {E : WeierstrassCurve ℚ} {X : ℕ → ℚ}
    (hΔ : E.Δ ≠ 0) (hX : IsMultSeq E X) {r : ℕ} (hr : 0 < r) (hr8 : r < 8) :
    ∃ (Tr : Finset ℝ), (∀ β ∈ Tr, IsAlgebraic ℚ β) ∧
      ∃ Cr : ℝ, 1 ≤ Cr ∧ ∀ q : ℕ, 0 < q →
        |(X (8 * q + r) : ℝ)| ≤ Cr ∨
        ∃ β ∈ Tr, (X q : ℝ) ≠ β ∧ |(X (8 * q + r) : ℝ)| ≤ Cr / |(X q : ℝ) - β| ^ 2 := by
  classical
  have hb := real_b_relation E
  have hΔ' := real_gΔ E hΔ
  set c : ℝ := (X r : ℝ) with hc
  have hcM := (real_dbl hX r hr).1
  set gR : ℝ[X] := tG (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) 3 c with hgR
  have hgs : ∀ β : ℝ, gR.eval β = 0 → (derivative gR).eval β ≠ 0 :=
    fun β hβ => tG_root_simple hb hΔ' 3 c β hcM hβ
  have hgR0 : gR ≠ 0 := tG_ne_zero hb hΔ' 3 c hcM
  set gQ : ℚ[X] := tG E.b₂ E.b₄ E.b₆ E.b₈ 3 (X r) with hgQ
  have hmap : gQ.map (algebraMap ℚ ℝ) = gR := by
    rw [hgQ, tG_map]
    simp [hgR, hc]
  have hgQ0 : gQ ≠ 0 := by
    intro h; apply hgR0; rw [← hmap, h, Polynomial.map_zero]
  set Tr : Finset ℝ := gR.roots.toFinset
  have hTr_mem : ∀ β : ℝ, β ∈ Tr ↔ gR.eval β = 0 := by
    intro β; rw [Multiset.mem_toFinset, mem_roots hgR0, IsRoot.def]
  have hTr_alg : ∀ β ∈ Tr, IsAlgebraic ℚ β := by
    intro β hβ
    refine ⟨gQ, hgQ0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap]
    exact (hTr_mem β).mp hβ
  obtain ⟨Z₀, C₁, hZ₀, hC₁, hclose⟩ :=
    close_of_large (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) c
  obtain ⟨Ξ₀, hΞ, hgrow⟩ := dbl_growth (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ)
  set B3 : ℝ := 16 ^ 3 * max Ξ₀ (2 * |c| + 1)
  obtain ⟨C₂, hC₂, hMbd⟩ :=
    poly_bounded (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) 3).2 B3
  obtain ⟨c₀, K', hc₀, hK', hnear⟩ := near_root gR hgR0 hgs B3
  set Zbig : ℝ := max Z₀ (C₂ ^ 2 * C₁ / c₀ ^ 2 + 1)
  set C_pole : ℝ := K' ^ 2 * C₂ ^ 2 * C₁
  set Cr : ℝ := max 1 (max Zbig C_pole)
  refine ⟨Tr, hTr_alg, Cr, le_max_left _ _, fun q hq => ?_⟩
  have hlt8q : r < 2 ^ 3 * q := by norm_num; omega
  set z : ℝ := (X (8 * q + r) : ℝ)
  by_cases hzbig : |z| ≤ Zbig
  · left
    exact hzbig.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hzZ : Zbig < |z| := not_le.mp hzbig
    have hzZ₀ : Z₀ ≤ |z| := (le_max_left _ _).trans hzZ.le
    have hz2 : C₂ ^ 2 * C₁ / c₀ ^ 2 + 1 ≤ |z| := (le_max_right _ _).trans hzZ.le
    have hzpos : 0 < |z| := lt_of_lt_of_le (by linarith) hzZ₀
    obtain ⟨h0, h1⟩ := real_addsub hX (2 ^ 3 * q) r hr hlt8q
    have h8eq : 2 ^ 3 * q = 8 * q := by norm_num
    rw [h8eq] at h0 h1
    obtain ⟨hξb, hξc⟩ := hclose (X (8 * q) : ℝ) z (X (8 * q - r) : ℝ) h0 h1 hzZ₀
    have hxq : |(X q : ℝ)| ≤ B3 := by
      refine (tower_size hX Ξ₀ hΞ hgrow 3 q hq).trans ?_
      rw [h8eq]
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hξb) (by positivity)
    obtain ⟨hm0, hmn⟩ := real_tower hX 3 q hq
    rw [h8eq] at hmn
    have hgval : gR.eval (X q : ℝ) =
        (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) 3).2.eval (X q : ℝ) *
          ((X (8 * q) : ℝ) - c) := by
      rw [hgR, tG_eval, ← hmn]; ring
    have hgne : gR.eval (X q : ℝ) ≠ 0 := by
      rw [hgval]
      refine mul_ne_zero hm0 (sub_ne_zero.mpr ?_)
      have hneQ : X (8 * q) ≠ X r := (hX.1 (8 * q) r hr (by omega)).1
      rw [hc]
      exact_mod_cast hneQ
    have hgsq : (gR.eval (X q : ℝ)) ^ 2 ≤ C₂ ^ 2 * (C₁ / |z|) := by
      rw [hgval, mul_pow]
      refine mul_le_mul ?_ hξc (sq_nonneg _) (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMbd _ hxq) 2
    have hglt : |gR.eval (X q : ℝ)| < c₀ := by
      have h3 : C₂ ^ 2 * (C₁ / |z|) < c₀ ^ 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ hzpos]
        have h31 : C₂ ^ 2 * C₁ / c₀ ^ 2 < |z| := by linarith
        rw [div_lt_iff₀ (by positivity)] at h31
        linarith
      have h4 : |gR.eval (X q : ℝ)| ^ 2 < c₀ ^ 2 := by rw [sq_abs]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 hc₀.le h4
    obtain ⟨β, hβroot, hβ⟩ := hnear (X q : ℝ) hxq hglt
    have hne : (X q : ℝ) ≠ β := fun h => hgne (h ▸ hβroot)
    have hdpos : 0 < |(X q : ℝ) - β| ^ 2 := sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    right
    refine ⟨β, (hTr_mem β).mpr hβroot, hne, ?_⟩
    have hsq : |(X q : ℝ) - β| ^ 2 ≤ C_pole / |z| := by
      calc |(X q : ℝ) - β| ^ 2
          ≤ (K' * |gR.eval (X q : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hβ 2
        _ = K' ^ 2 * (gR.eval (X q : ℝ)) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ K' ^ 2 * (C₂ ^ 2 * (C₁ / |z|)) := mul_le_mul_of_nonneg_left hgsq (sq_nonneg _)
        _ = C_pole / |z| := by dsimp only [C_pole]; ring
    have hbd : |z| ≤ C_pole / |(X q : ℝ) - β| ^ 2 := by
      rw [le_div_iff₀ hdpos, mul_comm]
      rwa [le_div_iff₀ hzpos] at hsq
    exact hbd.trans (div_le_div_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) hdpos.le)

theorem pole_order_two_H3 :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3.H3 := by
  classical
  intro W hEDS hnz
  obtain ⟨hw, h1, E, x, y, hΔ, hxy, hψ⟩ := hEDS
  set X : ℕ → ℚ := fun n =>
    x - (W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ) / (W (n : ℤ) : ℚ) ^ 2
  have hX : IsMultSeq E X := bridge hw h1 E x y hΔ hxy hψ hnz
  have hQ_eq : ∀ n : ℕ, (Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2) : ℝ) =
      (x : ℝ) - (X n : ℝ) := by
    intro n
    have hrat : Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2) = x - X n := by
      rw [Rat.divInt_eq_div]
      change _ = x - (x - _)
      push_cast
      ring
    rw [hrat]
    push_cast
    rfl
  obtain ⟨T₀, hT₀_alg, C₀, hC₀, hbd₀⟩ := pole_bound_zero hΔ hX
  have hpos_all : ∀ r : Fin 7, ∃ (Tr : Finset ℝ), (∀ β ∈ Tr, IsAlgebraic ℚ β) ∧
      ∃ Cr : ℝ, 1 ≤ Cr ∧ ∀ q : ℕ, 0 < q →
        |(X (8 * q + (r.1 + 1)) : ℝ)| ≤ Cr ∨
        ∃ β ∈ Tr, (X q : ℝ) ≠ β ∧ |(X (8 * q + (r.1 + 1)) : ℝ)| ≤ Cr / |(X q : ℝ) - β| ^ 2 :=
    fun r => pole_bound_pos hΔ hX (Nat.succ_pos r.1) (by omega)
  choose Tf hTf_alg Cf hCf hbdf using hpos_all
  set Traw : Finset ℝ := T₀ ∪ Finset.univ.biUnion Tf
  have hTraw_alg : ∀ β ∈ Traw, IsAlgebraic ℚ β := by
    intro β hβ
    rcases Finset.mem_union.mp hβ with h0 | h1
    · exact hT₀_alg β h0
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h1
      exact hTf_alg r β hr
  set T : Finset ℝ := Traw.image (fun β => (x : ℝ) - β)
  have hT_alg : ∀ a ∈ T, IsAlgebraic ℚ a := by
    intro a ha
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp ha
    have hx_alg : IsAlgebraic ℚ (x : ℝ) := isAlgebraic_algebraMap x
    exact hx_alg.sub (hTraw_alg β hβ)
  set C : ℝ := max C₀ (∑ r : Fin 7, Cf r)
  have hC1 : 1 ≤ C := le_trans hC₀ (le_max_left _ _)
  have hC₀_le : C₀ ≤ C := le_max_left _ _
  have hCf_le : ∀ r : Fin 7, Cf r ≤ C := fun r =>
    (Finset.single_le_sum (f := Cf) (fun j _ => by linarith [hCf j]) (Finset.mem_univ r)).trans
      (le_max_right _ _)
  set M : ℝ := 1 + |(x : ℝ)| + C * (1 + |(x : ℝ)|)
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    nlinarith [abs_nonneg (x : ℝ)]
  refine ⟨T, hT_alg, Real.log M, Real.log_nonneg hM1, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨8, fun n hn => ?_⟩
  set q : ℕ := n / 8
  set r : ℕ := n % 8
  have hq : 0 < q := by omega
  have hn_eq : n = 8 * q + r := by omega
  have hr8 : r < 8 := Nat.mod_lt n (by decide)
  have h_either : |(X n : ℝ)| ≤ C * max 1 |(X q : ℝ)| ∨
      ∃ β ∈ Traw, (X q : ℝ) ≠ β ∧ |(X n : ℝ)| ≤ C / |(X q : ℝ) - β| ^ 2 := by
    by_cases hr0 : r = 0
    · have hn0 : n = 8 * q := by omega
      rw [hn0]
      rcases hbd₀ q hq with h1 | ⟨β, hβ, hne, hbd⟩
      · left
        exact h1.trans (mul_le_mul_of_nonneg_right hC₀_le (by positivity))
      · right
        exact ⟨β, Finset.mem_union_left _ hβ, hne,
          hbd.trans (div_le_div_of_nonneg_right hC₀_le (sq_nonneg _))⟩
    · let rf : Fin 7 := ⟨r - 1, by omega⟩
      have hnr : n = 8 * q + (rf.1 + 1) := by dsimp only [rf]; omega
      rw [hnr]
      rcases hbdf rf q hq with h1 | ⟨β, hβ, hne, hbd⟩
      · left
        exact (h1.trans (hCf_le rf)).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
      · right
        exact ⟨β, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨rf, Finset.mem_univ rf, hβ⟩),
          hne, hbd.trans (div_le_div_of_nonneg_right (hCf_le rf) (sq_nonneg _))⟩
  dsimp only
  rw [hQ_eq n, hQ_eq q]
  have hXq_le : max 1 |(X q : ℝ)| ≤ (1 + |(x : ℝ)|) * max 1 |(x : ℝ) - (X q : ℝ)| := by
    have htri : |(X q : ℝ)| ≤ |(x : ℝ)| + |(x : ℝ) - (X q : ℝ)| := by
      have := abs_sub (x : ℝ) ((x : ℝ) - (X q : ℝ))
      simpa using this
    have h1 : 1 ≤ (1 + |(x : ℝ)|) * max 1 |(x : ℝ) - (X q : ℝ)| := by
      nlinarith [abs_nonneg (x : ℝ), le_max_left (1 : ℝ) |(x : ℝ) - (X q : ℝ)|]
    have h2 : |(X q : ℝ)| ≤ (1 + |(x : ℝ)|) * max 1 |(x : ℝ) - (X q : ℝ)| := by
      have hm1 : 1 ≤ max 1 |(x : ℝ) - (X q : ℝ)| := le_max_left _ _
      have hm2 : |(x : ℝ) - (X q : ℝ)| ≤ max 1 |(x : ℝ) - (X q : ℝ)| := le_max_right _ _
      nlinarith [abs_nonneg (x : ℝ)]
    exact max_le h1 h2
  rcases h_either with h1 | ⟨β, hβ, hne, hbd⟩
  · left
    have hle : max 1 |(x : ℝ) - (X n : ℝ)| ≤ M * max 1 |(x : ℝ) - (X q : ℝ)| := by
      have hm1 : 1 ≤ max 1 |(x : ℝ) - (X q : ℝ)| := le_max_left _ _
      have htri : |(x : ℝ) - (X n : ℝ)| ≤ |(x : ℝ)| + |(X n : ℝ)| := abs_sub _ _
      have hXn : |(X n : ℝ)| ≤ C * (1 + |(x : ℝ)|) * max 1 |(x : ℝ) - (X q : ℝ)| := by
        calc |(X n : ℝ)| ≤ C * max 1 |(X q : ℝ)| := h1
          _ ≤ C * ((1 + |(x : ℝ)|) * max 1 |(x : ℝ) - (X q : ℝ)|) :=
              mul_le_mul_of_nonneg_left hXq_le (by positivity)
          _ = C * (1 + |(x : ℝ)|) * max 1 |(x : ℝ) - (X q : ℝ)| := by ring
      refine max_le (by nlinarith) ?_
      dsimp only [M]
      nlinarith [abs_nonneg (x : ℝ)]
    have hpos : 0 < max 1 |(x : ℝ) - (X n : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc Real.log (max 1 |(x : ℝ) - (X n : ℝ)|)
        ≤ Real.log (M * max 1 |(x : ℝ) - (X q : ℝ)|) := Real.log_le_log hpos hle
      _ = Real.log M + Real.log (max 1 |(x : ℝ) - (X q : ℝ)|) :=
          Real.log_mul (by linarith) (by positivity)
  · set a : ℝ := (x : ℝ) - β
    have haT : a ∈ T := Finset.mem_image_of_mem _ hβ
    have hdiff : |(x : ℝ) - (X q : ℝ) - a| = |(X q : ℝ) - β| := by
      rw [show (x : ℝ) - (X q : ℝ) - a = -((X q : ℝ) - β) by dsimp only [a]; ring, abs_neg]
    have hne' : (x : ℝ) - (X q : ℝ) ≠ a := by
      intro h; apply hne; dsimp only [a] at h; linarith
    have hdpos : 0 < |(x : ℝ) - (X q : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr hne')
    by_cases hd1 : |(x : ℝ) - (X q : ℝ) - a| < 1
    · right
      refine ⟨a, haT, hne', ?_⟩
      have hinv1 : 1 ≤ 1 / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hdpos)]
        nlinarith
      have hle : max 1 |(x : ℝ) - (X n : ℝ)| ≤ M / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := by
        have htri : |(x : ℝ) - (X n : ℝ)| ≤ |(x : ℝ)| + C / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := by
          rw [hdiff]; exact (abs_sub _ _).trans (add_le_add le_rfl hbd)
        have hC_le_M : 1 + |(x : ℝ)| + C ≤ M := by
          dsimp only [M]; nlinarith [abs_nonneg (x : ℝ)]
        have h1 : 1 ≤ M / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := by
          calc (1 : ℝ) ≤ 1 / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := hinv1
            _ ≤ M / |(x : ℝ) - (X q : ℝ) - a| ^ 2 :=
                div_le_div_of_nonneg_right hM1 (sq_nonneg _)
        have h2 : |(x : ℝ) - (X n : ℝ)| ≤ M / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := by
          have hax : |(x : ℝ)| ≤ |(x : ℝ)| / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := by
            calc |(x : ℝ)| = |(x : ℝ)| * 1 := (mul_one _).symm
              _ ≤ |(x : ℝ)| * (1 / |(x : ℝ) - (X q : ℝ) - a| ^ 2) :=
                  mul_le_mul_of_nonneg_left hinv1 (abs_nonneg (x : ℝ))
              _ = |(x : ℝ)| / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := by ring
          calc |(x : ℝ) - (X n : ℝ)|
              ≤ |(x : ℝ)| + C / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := htri
            _ ≤ |(x : ℝ)| / |(x : ℝ) - (X q : ℝ) - a| ^ 2 +
                  C / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := add_le_add hax le_rfl
            _ = (|(x : ℝ)| + C) / |(x : ℝ) - (X q : ℝ) - a| ^ 2 := (add_div _ _ _).symm
            _ ≤ M / |(x : ℝ) - (X q : ℝ) - a| ^ 2 :=
                div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        exact max_le h1 h2
      have hpos : 0 < max 1 |(x : ℝ) - (X n : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      calc Real.log (max 1 |(x : ℝ) - (X n : ℝ)|)
          ≤ Real.log (M / |(x : ℝ) - (X q : ℝ) - a| ^ 2) := Real.log_le_log hpos hle
        _ = Real.log M - Real.log (|(x : ℝ) - (X q : ℝ) - a| ^ 2) :=
            Real.log_div (by linarith) (sq_pos_of_pos hdpos).ne'
        _ = Real.log M - 2 * Real.log |(x : ℝ) - (X q : ℝ) - a| := by
            rw [Real.log_pow]; push_cast; ring
    · left
      have hge1 : 1 ≤ |(x : ℝ) - (X q : ℝ) - a| := not_lt.mp hd1
      have hsq1 : 1 ≤ |(X q : ℝ) - β| ^ 2 := by rw [← hdiff]; nlinarith
      have hXn : |(X n : ℝ)| ≤ C := by
        calc |(X n : ℝ)| ≤ C / |(X q : ℝ) - β| ^ 2 := hbd
          _ ≤ C / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq1
          _ = C := div_one C
      have hle : max 1 |(x : ℝ) - (X n : ℝ)| ≤ M * max 1 |(x : ℝ) - (X q : ℝ)| := by
        have htri : |(x : ℝ) - (X n : ℝ)| ≤ |(x : ℝ)| + C :=
          (abs_sub _ _).trans (add_le_add le_rfl hXn)
        have h1 : 1 + |(x : ℝ)| + C ≤ M := by dsimp only [M]; nlinarith [abs_nonneg (x : ℝ)]
        have hm1 : 1 ≤ max 1 |(x : ℝ) - (X q : ℝ)| := le_max_left _ _
        exact max_le (by nlinarith) (by nlinarith)
      have hpos : 0 < max 1 |(x : ℝ) - (X n : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      calc Real.log (max 1 |(x : ℝ) - (X n : ℝ)|)
          ≤ Real.log (M * max 1 |(x : ℝ) - (X q : ℝ)|) := Real.log_le_log hpos hle
        _ = Real.log M + Real.log (max 1 |(x : ℝ) - (X q : ℝ)|) :=
            Real.log_mul (by linarith) (by positivity)

end PoleOrderTwo

end OMA.SilvermanEDS

theorem OMA.solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3.H3 :=
  OMA.SilvermanEDS.pole_order_two_H3
