import OMAStatements.S_mo_286183

/-!
# Proof for MathOverflow 286183

Taking both utilities to be the smooth strictly concave paraboloid `u (x, y) = -(x ^ 2 + y ^ 2)`
and `T = {(0, 0)}`, the origin `(0, 0)` strictly dominates every other point in both utilities,
while no point strictly dominates itself. Hence `T = {(0, 0)}` is a maximal internally stable set
consisting of a single point.
-/

/-- Proof of `OMA.S_mo_286183.main`: there exist `C^1` strictly concave utilities `u, v` on `ℝ²`
admitting a singleton maximal internally stable set `{(0, 0)}`. -/
theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  let u : OMA.S_mo_286183.Plane → ℝ := fun z => -(z.1 ^ 2 + z.2 ^ 2)
  have hu_cd : ContDiff ℝ 1 u := by
    dsimp [u]
    fun_prop
  have hu_sc : StrictConcaveOn ℝ Set.univ u := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hdiff : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
      by_contra hle
      push Not at hle
      have hx1 : x.1 = y.1 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      have hx2 : x.2 = y.2 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      exact hxy (Prod.ext hx1 hx2)
    have hpos : 0 < a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) :=
      mul_pos (mul_pos ha hb) hdiff
    have hb_eq : b = 1 - a := by linarith
    have hid : u (a • x + b • y) - (a • u x + b • u y) =
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      simp only [u, smul_eq_mul]
      change -((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) -
          (a * -(x.1 ^ 2 + x.2 ^ 2) + b * -(y.1 ^ 2 + y.2 ^ 2)) =
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)
      rw [hb_eq]
      ring
    linarith
  refine ⟨u, u, {(0, 0)}, (0, 0), hu_cd, hu_sc, hu_cd, hu_sc, ?_, rfl⟩
  intro x
  simp only [Set.mem_singleton_iff, forall_eq, OMA.S_mo_286183.better]
  constructor
  · rintro rfl
    simp [u]
  · rintro ⟨h1, _⟩
    by_contra hx0
    apply h1
    have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have hx2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      exact hx0 (Prod.ext hx1 hx2)
    have hu_neg : u x < u (0, 0) := by
      dsimp [u]
      linarith
    exact ⟨hu_neg, hu_neg⟩
