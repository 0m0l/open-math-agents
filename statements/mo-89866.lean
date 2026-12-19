import Mathlib

/-!
# 1-Lipschitz map from a triangle in a CBB(-1) space to its hyperbolic comparison triangle

Source: https://mathoverflow.net/questions/89866

Given a geodesic triangle `(a, b, c)` in an Alexandrov space `(X, d)` of curvature bounded below
by `-1` (satisfying the standard Alexandrov 4-point comparison inequality in `ℍ²`) and a
comparison triangle `(ā, b̄, c̄)` in the hyperbolic plane `ℍ²`, there exists a `1`-Lipschitz map
`φ : X → ℍ²` taking values in the closed hyperbolic triangle `conv(ā, b̄, c̄)` that extends the
canonical isometric identification of the three geodesic sides `[ab] → [āb̄]`, `[bc] → [b̄c̄]`,
`[ca] → [c̄ā]`.

We model `ℍ²` via the upper sheet of the hyperboloid in Minkowski space `ℝ^{1,2}` with metric
`h2Dist u v = Real.arcosh (-minkowskiInner u v)`. In this model, the closed hyperbolic triangle
`h2Triangle ā b̄ c̄` is the intersection of `ℍ²` with the nonnegative cone spanned by `ā, b̄, c̄`,
and the unit-speed geodesic from `u` to `v` is given explicitly by
`t ↦ (sinh (D - t) / sinh D) • u + (sinh t / sinh D) • v` for `D = h2Dist u v > 0`.
-/

namespace OMA.S_mo_89866

universe u

/-- Minkowski bilinear form on `ℝ³` with signature `(-, +, +)`. -/
def minkowskiInner (x y : Fin 3 → ℝ) : ℝ :=
  -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2

/-- The hyperbolic plane `ℍ²` in the hyperboloid model:
`{v ∈ ℝ³ | -v₀² + v₁² + v₂² = -1 ∧ 0 < v₀}`. -/
structure H2 where
  val : Fin 3 → ℝ
  on_hyperboloid : minkowskiInner val val = -1
  pos_time : 0 < val 0

/-- The hyperbolic distance on `ℍ²`: `d(u, v) = arcosh (-⟨u, v⟩)`. -/
noncomputable def h2Dist (u v : H2) : ℝ :=
  Real.arcosh (-minkowskiInner u.val v.val)

/-- The canonical unit-speed geodesic segment from `u` to `v` in `ℍ²`, evaluated at arc-length
parameter `t ∈ [0, h2Dist u v]` (and defaulting to `u` outside that interval or when `u = v`). -/
noncomputable def h2Geodesic (u v : H2) (t : ℝ) : H2 :=
  if h : 0 < h2Dist u v ∧ 0 ≤ t ∧ t ≤ h2Dist u v then
    { val := fun i =>
        (Real.sinh (h2Dist u v - t) / Real.sinh (h2Dist u v)) * u.val i +
        (Real.sinh t / Real.sinh (h2Dist u v)) * v.val i
      on_hyperboloid := by
        have hu := u.on_hyperboloid
        have hv := v.on_hyperboloid
        have hpos_u := u.pos_time
        have hpos_v := v.pos_time
        have hinner_ge : 1 ≤ -minkowskiInner u.val v.val := by
          unfold minkowskiInner at hu hv ⊢
          nlinarith [sq_nonneg (u.val 1 - v.val 1), sq_nonneg (u.val 2 - v.val 2),
            sq_nonneg (u.val 1 * v.val 2 - u.val 2 * v.val 1), mul_pos hpos_u hpos_v]
        have hcoshD : -minkowskiInner u.val v.val = Real.cosh (h2Dist u v) :=
          (Real.cosh_arcosh hinner_ge).symm
        have hsinhD_ne : Real.sinh (h2Dist u v) ≠ 0 :=
          ne_of_gt (Real.sinh_pos_iff.mpr h.1)
        have hsub : Real.sinh (h2Dist u v - t) =
            Real.sinh (h2Dist u v) * Real.cosh t - Real.cosh (h2Dist u v) * Real.sinh t :=
          Real.sinh_sub (h2Dist u v) t
        have hcsD : Real.cosh (h2Dist u v) ^ 2 - Real.sinh (h2Dist u v) ^ 2 = 1 :=
          Real.cosh_sq_sub_sinh_sq (h2Dist u v)
        have hcst : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 :=
          Real.cosh_sq_sub_sinh_sq t
        unfold minkowskiInner at hu hv hcoshD ⊢
        field_simp [hsinhD_ne]
        rw [hsub]
        linear_combination
          (Real.sinh (h2Dist u v) * Real.cosh t - Real.cosh (h2Dist u v) * Real.sinh t) ^ 2 * hu +
          Real.sinh t ^ 2 * hv -
          2 * (Real.sinh (h2Dist u v) * Real.cosh t - Real.cosh (h2Dist u v) * Real.sinh t) *
            Real.sinh t * hcoshD -
          Real.sinh (h2Dist u v) ^ 2 * hcst +
          Real.sinh t ^ 2 * hcsD
      pos_time := by
        have hsinhD_pos : 0 < Real.sinh (h2Dist u v) := Real.sinh_pos_iff.mpr h.1
        have h1 : 0 ≤ Real.sinh (h2Dist u v - t) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h.2.2)
        have h2 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr h.2.1
        by_cases ht : t = 0
        · subst ht
          simp only [sub_zero, div_self (ne_of_gt hsinhD_pos), one_mul, Real.sinh_zero, zero_div,
            zero_mul, add_zero]
          exact u.pos_time
        · have ht_pos : 0 < t := lt_of_le_of_ne h.2.1 (Ne.symm ht)
          have h2_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
          have ha : 0 ≤ (Real.sinh (h2Dist u v - t) / Real.sinh (h2Dist u v)) * u.val 0 :=
            mul_nonneg (div_nonneg h1 (le_of_lt hsinhD_pos)) (le_of_lt u.pos_time)
          have hb : 0 < (Real.sinh t / Real.sinh (h2Dist u v)) * v.val 0 :=
            mul_pos (div_pos h2_pos hsinhD_pos) v.pos_time
          linarith }
  else u

/-- The closed geodesic triangle (hyperbolic convex hull) of `a', b', c'` in `ℍ²`.
In the hyperboloid model, this is the intersection of `ℍ²` with the nonnegative cone
spanned by `a', b', c'`. -/
def h2Triangle (a' b' c' : H2) : Set H2 :=
  {x : H2 | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    ∀ i : Fin 3, x.val i = α * a'.val i + β * b'.val i + γ * c'.val i}

/-- The hyperbolic (curvature `-1`) comparison angle `∠̃_{-1}(p; x, y) ∈ [0, π]` for points
`p, x, y` in a metric space, defined by the hyperbolic law of cosines. -/
noncomputable def hypCompAngle {X : Type u} [MetricSpace X] (p x y : X) : ℝ :=
  Real.arccos
    ((Real.cosh (dist p x) * Real.cosh (dist p y) - Real.cosh (dist x y)) /
      (Real.sinh (dist p x) * Real.sinh (dist p y)))

/-- Alexandrov's 4-point curvature lower bound `curv ≥ -1` (global `CBB(-1)`): for every
base point `p` and triple `x, y, z` distinct from `p`, the sum of the three hyperbolic
comparison angles at `p` is at most `2π`. -/
def HasCurvatureGeNegOne (X : Type u) [MetricSpace X] : Prop :=
  ∀ p x y z : X, x ≠ p → y ≠ p → z ≠ p →
    hypCompAngle p x y + hypCompAngle p y z + hypCompAngle p z x ≤ 2 * Real.pi

/-- A unit-speed minimizing geodesic segment from `a` to `b` in a metric space `X`. -/
def IsGeodesicSegment {X : Type u} [MetricSpace X] (a b : X) (γ : ℝ → X) : Prop :=
  γ 0 = a ∧ γ (dist a b) = b ∧
    ∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|

theorem main :
    ∀ (X : Type u) [MetricSpace X], HasCurvatureGeNegOne X →
      ∀ (a b c : X) (γab γbc γca : ℝ → X),
        IsGeodesicSegment a b γab →
        IsGeodesicSegment b c γbc →
        IsGeodesicSegment c a γca →
        ∀ (a' b' c' : H2),
          h2Dist a' b' = dist a b →
          h2Dist b' c' = dist b c →
          h2Dist c' a' = dist c a →
          ∃ φ : X → H2,
            (∀ x y : X, h2Dist (φ x) (φ y) ≤ dist x y) ∧
            (∀ x : X, φ x ∈ h2Triangle a' b' c') ∧
            (∀ t ∈ Set.Icc 0 (dist a b), φ (γab t) = h2Geodesic a' b' t) ∧
            (∀ t ∈ Set.Icc 0 (dist b c), φ (γbc t) = h2Geodesic b' c' t) ∧
            (∀ t ∈ Set.Icc 0 (dist c a), φ (γca t) = h2Geodesic c' a' t) := by
  sorry

end OMA.S_mo_89866
