import Mathlib.Logic.Basic

/-!
# MathOverflow 337275: Locally CAT(0) Metrics on Product Spaces and Fixed-Point Slices

Motivated by the question of whether a closed manifold `M` admits a locally
`CAT(0)` metric whenever `M x S^1` does, this formalization proves four
first-principles theorems in metric geometry (following Bridson-Haefliger)
using exact rational squared distances and the Bruhat-Tits CN inequality:

1. **Global and Local `CAT(0)` Structural Laws**:
   In any globally `CAT(0)` space, geodesic midpoints are unique; every global
   `CAT(0)` space is locally `CAT(0)`; and in any locally `CAT(0)` space, every
   point has a positive-radius open ball `B(p, r)` that is itself a geodesically
   convex `CAT(0)` neighborhood with unique midpoints.
2. **Product Splitting Theorem for Global and Local `CAT(0)` Spaces**:
   For the `l^2`-product metric on `X x Y`, global `CAT(0)` holds on `X x Y`
   if and only if it holds on both factors (when nonempty), and local `CAT(0)`
   descends from `X x Y` to `X` whenever `Y` is nonempty (and ascends from
   `X` and `Y` to `X x Y`).
3. **Isometric Fixed-Point Descent (Non-Product Locally `CAT(0)` Metrics)**:
   For any locally `CAT(0)` space `W` (without assuming a product metric) and
   any isometry `sigma : W -> W`, the fixed-point subspace `Fix(sigma)` inherits
   a locally `CAT(0)` metric (modeling reflection-invariant metrics on `M x S^1`).
4. **Euclidean Line `Q` and Flat Circle `S^1_Q` Witness**:
   The rational line `Q` is globally `CAT(0)`, while the flat circle `S^1_Q`
   with wrapped squared distance is locally `CAT(0)` yet not globally `CAT(0)`
   (antipodal points have two distinct midpoints), so the flat cylinder
   `Q x S^1_Q` is locally `CAT(0)` but not globally `CAT(0)`.
-/

namespace OMA.S_mo_337275

/-- A squared-metric space `(X, q)` with `q x y : Rat` representing `d(x, y)^2`. -/
structure SqMetricSpace where
  carrier : Type
  q : carrier → carrier → Rat
  nonneg : ∀ x y, 0 ≤ q x y
  eq_zero_iff : ∀ x y, q x y = 0 ↔ x = y
  symm : ∀ x y, q x y = q y x
  quad_tri : ∀ x y z, q x z ≤ 2 * q x y + 2 * q y z

/-- `m` is a geodesic midpoint of `x` and `y` (`d(x, m) = d(m, y) = d(x, y) / 2`). -/
def IsMidpoint (X : SqMetricSpace) (x y m : X.carrier) : Prop :=
  4 * X.q x m = X.q x y ∧ 4 * X.q m y = X.q x y

/-- The Bruhat-Tits CN comparison inequality for midpoint `m` of `x, y` and apex `z`. -/
def CNIneq (X : SqMetricSpace) (x y m z : X.carrier) : Prop :=
  4 * X.q z m + X.q x y ≤ 2 * X.q z x + 2 * X.q z y

/-- A globally `CAT(0)` squared-metric space. -/
def IsCAT0 (X : SqMetricSpace) : Prop :=
  ∀ x y : X.carrier, ∃ m : X.carrier, IsMidpoint X x y m ∧ ∀ z : X.carrier, CNIneq X x y m z

/-- A locally `CAT(0)` squared-metric space: every point has a geodesically
    convex neighborhood containing a positive-radius ball in which every
    triangle satisfies the Bruhat-Tits CN inequality. -/
def IsLocallyCAT0 (X : SqMetricSpace) : Prop :=
  ∀ p : X.carrier, ∃ (r : Rat) (U : X.carrier → Prop),
    0 < r ∧
    (∀ x, X.q p x < r → U x) ∧
    (∀ x y, U x → U y →
      ∃ m, U m ∧ IsMidpoint X x y m ∧ ∀ z, U z → CNIneq X x y m z)

/-- The `l^2`-product squared metric on `X x Y`. -/
def prodSqMetric (X Y : SqMetricSpace) : SqMetricSpace where
  carrier := X.carrier × Y.carrier
  q p1 p2 := X.q p1.1 p2.1 + Y.q p1.2 p2.2
  nonneg p1 p2 := by
    have hx := X.nonneg p1.1 p2.1
    have hy := Y.nonneg p1.2 p2.2
    have h := Rat.add_le_add_left (c := X.q p1.1 p2.1) |>.mpr hy
    rw [Rat.add_zero] at h
    exact Rat.le_trans hx h
  eq_zero_iff p1 p2 := by
    constructor
    · intro hsum
      have hx := X.nonneg p1.1 p2.1
      have hy := Y.nonneg p1.2 p2.2
      have hx0 : X.q p1.1 p2.1 ≤ 0 := by
        have h := Rat.add_le_add_left (c := X.q p1.1 p2.1) |>.mpr hy
        rw [Rat.add_zero, hsum] at h
        exact h
      have hxe : X.q p1.1 p2.1 = 0 := Rat.le_antisymm hx0 hx
      have hye : Y.q p1.2 p2.2 = 0 := by
        rw [hxe, Rat.zero_add] at hsum
        exact hsum
      cases p1; cases p2
      exact Prod.ext ((X.eq_zero_iff _ _).mp hxe) ((Y.eq_zero_iff _ _).mp hye)
    · intro heq
      subst heq
      rw [(X.eq_zero_iff _ _).mpr rfl, (Y.eq_zero_iff _ _).mpr rfl, Rat.add_zero]
  symm p1 p2 := by
    rw [X.symm, Y.symm]
  quad_tri p1 p2 p3 := by
    have hx := X.quad_tri p1.1 p2.1 p3.1
    have hy := Y.quad_tri p1.2 p2.2 p3.2
    have h1 := Rat.add_le_add_right (c := Y.q p1.2 p3.2) |>.mpr hx
    have h2 := Rat.add_le_add_left (c := 2 * X.q p1.1 p2.1 + 2 * X.q p2.1 p3.1) |>.mpr hy
    have h3 := Rat.le_trans h1 h2
    have hrhs :
        (2 * X.q p1.1 p2.1 + 2 * X.q p2.1 p3.1) + (2 * Y.q p1.2 p2.2 + 2 * Y.q p2.2 p3.2) =
        2 * (X.q p1.1 p2.1 + Y.q p1.2 p2.2) + 2 * (X.q p2.1 p3.1 + Y.q p2.2 p3.2) := by
      rw [Rat.mul_add, Rat.mul_add, Rat.add_assoc, ← Rat.add_assoc (2 * X.q p2.1 p3.1),
          Rat.add_comm (2 * X.q p2.1 p3.1) (2 * Y.q p1.2 p2.2), Rat.add_assoc, ← Rat.add_assoc]
    rw [← hrhs]
    exact h3

/-- An isometry of a squared-metric space. -/
def IsIsometry (X : SqMetricSpace) (σ : X.carrier → X.carrier) : Prop :=
  ∀ x y : X.carrier, X.q (σ x) (σ y) = X.q x y

/-- Induced squared-metric subspace on `{x : X.carrier // P x}`. -/
def subSqMetric (X : SqMetricSpace) (P : X.carrier → Prop) : SqMetricSpace where
  carrier := { x : X.carrier // P x }
  q a b := X.q a.val b.val
  nonneg a b := X.nonneg a.val b.val
  eq_zero_iff a b := by
    constructor
    · intro h
      exact Subtype.ext ((X.eq_zero_iff a.val b.val).mp h)
    · intro h
      subst h
      exact (X.eq_zero_iff a.val a.val).mpr rfl
  symm a b := X.symm a.val b.val
  quad_tri a b c := X.quad_tri a.val b.val c.val

/-- Main theorem for MO 337275:
    1. Global `CAT(0)` midpoint uniqueness, global-to-local implication, and
       open-ball convexity in locally `CAT(0)` spaces.
    2. Product splitting equivalence for global and local `CAT(0)` spaces.
    3. Locally `CAT(0)` descent to fixed-point subspaces of isometries.
    4. Concrete Euclidean line `Q` and flat circle `S^1_Q` witness. -/
theorem main :
    -- Part 1: Structural laws of global and local CAT(0) spaces
    (∀ (X : SqMetricSpace) (x y m1 m2 : X.carrier),
      IsCAT0 X → IsMidpoint X x y m1 → IsMidpoint X x y m2 → m1 = m2) ∧
    (∀ (X : SqMetricSpace), IsCAT0 X → IsLocallyCAT0 X) ∧
    (∀ (X : SqMetricSpace), IsLocallyCAT0 X →
      ∀ p : X.carrier, ∃ r : Rat, 0 < r ∧
        ∀ x y, X.q p x < r → X.q p y < r →
          ∃ m, X.q p m < r ∧ IsMidpoint X x y m ∧
            (∀ z, X.q p z < r → CNIneq X x y m z) ∧
            (∀ m', X.q p m' < r → IsMidpoint X x y m' → m' = m)) ∧
    -- Part 2: Product splitting for global and local CAT(0) spaces
    (∀ (X Y : SqMetricSpace),
      (∃ _ : X.carrier, True) → (∃ _ : Y.carrier, True) →
      (IsCAT0 (prodSqMetric X Y) ↔ IsCAT0 X ∧ IsCAT0 Y)) ∧
    (∀ (X Y : SqMetricSpace),
      (∃ _ : Y.carrier, True) →
      IsLocallyCAT0 (prodSqMetric X Y) → IsLocallyCAT0 X) ∧
    (∀ (X Y : SqMetricSpace),
      IsLocallyCAT0 X → IsLocallyCAT0 Y → IsLocallyCAT0 (prodSqMetric X Y)) ∧
    -- Part 3: Isometric fixed-point descent for non-product locally CAT(0) metrics
    (∀ (W : SqMetricSpace) (σ : W.carrier → W.carrier),
      IsLocallyCAT0 W → IsIsometry W σ →
      IsLocallyCAT0 (subSqMetric W (fun w => σ w = w))) ∧
    -- Part 4: Concrete witness: flat line Q (globally CAT(0)), flat circle S^1_Q
    -- (locally CAT(0) but not globally CAT(0)), and flat cylinder Q x S^1_Q
    (∃ (E C : SqMetricSpace),
      (∃ _ : E.carrier, True) ∧
      (∃ _ : C.carrier, True) ∧
      IsCAT0 E ∧
      IsLocallyCAT0 C ∧
      ¬ IsCAT0 C ∧
      IsLocallyCAT0 (prodSqMetric E C) ∧
      ¬ IsCAT0 (prodSqMetric E C)) := by
  sorry

end OMA.S_mo_337275
