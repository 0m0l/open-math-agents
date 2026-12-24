import OMAReductions.R_oeis_a342843_R1

/-!
# Density bound for disks in a triangle or regular hexagon

Each disk centre has a truncated Voronoi cell of area at least `√3 / 2` when
the disk diameter is scaled to one. For each centre separately, add its
reflection in every supporting line. The extra centres preserve unit
separation and force the cell between the supporting lines. Cells from
different original centres remain disjoint because they still compare against
every original centre. Summing the areas and undoing the scaling gives H3.

The interstitial-hole and truncated Voronoi preliminaries are adapted from
Google DeepMind's formal-papers (Apache-2.0), with its packing assumption
replaced by the corresponding pairwise distance inequalities:
* https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/SpherePacking/InterstitialHole.lean
* https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/SpherePacking/TruncatedVoronoi.lean
-/

namespace OMA.A342843PackingDensity

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Pointwise Real Topology

section InterstitialHoleRadius

/-- The radius of the maximal disk fitting into the interstitial hole bounded by three mutually
tangent disks of radius `R`, namely `(2 / √3 - 1) * R`. -/
noncomputable def interstitialHoleRadius (R : ℝ) : ℝ := (2 / Real.sqrt 3 - 1) * R

theorem interstitialHoleRadius_def (R : ℝ) :
    interstitialHoleRadius R = (2 / Real.sqrt 3 - 1) * R := rfl

@[simp]
theorem interstitialHoleRadius_zero : interstitialHoleRadius 0 = 0 := by
  simp [interstitialHoleRadius]

@[simp]
theorem interstitialHoleRadius_one : interstitialHoleRadius 1 = 2 / Real.sqrt 3 - 1 := by
  simp [interstitialHoleRadius]

private theorem sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- For every positive packing radius `R`, `interstitialHoleRadius R` is strictly positive. -/
theorem interstitialHoleRadius_pos {R : ℝ} (hR : 0 < R) : 0 < interstitialHoleRadius R := by
  rw [interstitialHoleRadius_def]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < 2 / Real.sqrt 3 := by
    rw [lt_div_iff₀ hsqrt]; linarith [sqrt_three_lt_two]
  exact mul_pos (sub_pos.mpr h1) hR

/-- For every nonnegative packing radius `R`, `interstitialHoleRadius R` is nonnegative. -/
theorem interstitialHoleRadius_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ interstitialHoleRadius R := by
  rcases hR.eq_or_lt with rfl | hpos
  · simp
  · exact (interstitialHoleRadius_pos hpos).le

/-- The center-to-center distance `R + interstitialHoleRadius R` equals `2 / √3 * R`. -/
theorem add_interstitialHoleRadius (R : ℝ) :
    R + interstitialHoleRadius R = 2 / Real.sqrt 3 * R := by
  rw [interstitialHoleRadius_def]; ring

/-- For every positive radius `R`, `R + interstitialHoleRadius R` is positive. -/
theorem add_interstitialHoleRadius_pos {R : ℝ} (hR : 0 < R) :
    0 < R + interstitialHoleRadius R :=
  add_pos hR (interstitialHoleRadius_pos hR)

/-- Squared center-to-center distance `(R + interstitialHoleRadius R) ^ 2 = 4 / 3 * R ^ 2`. -/
theorem add_interstitialHoleRadius_sq (R : ℝ) :
    (R + interstitialHoleRadius R) ^ 2 = 4 / 3 * R ^ 2 := by
  rw [add_interstitialHoleRadius, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Clearing the denominator: `√3 * interstitialHoleRadius R = (2 - √3) * R`. -/
theorem sqrt_three_mul_interstitialHoleRadius (R : ℝ) :
    Real.sqrt 3 * interstitialHoleRadius R = (2 - Real.sqrt 3) * R := by
  rw [interstitialHoleRadius_def]
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]

/-- Scaling homogeneity: `interstitialHoleRadius (c * R) = c * interstitialHoleRadius R`. -/
theorem interstitialHoleRadius_mul (c R : ℝ) :
    interstitialHoleRadius (c * R) = c * interstitialHoleRadius R := by
  rw [interstitialHoleRadius_def, interstitialHoleRadius_def]; ring

/-- Additivity of `interstitialHoleRadius`. -/
theorem interstitialHoleRadius_add (R₁ R₂ : ℝ) :
    interstitialHoleRadius (R₁ + R₂) = interstitialHoleRadius R₁ + interstitialHoleRadius R₂ := by
  rw [interstitialHoleRadius_def, interstitialHoleRadius_def, interstitialHoleRadius_def]; ring

/-- For every positive radius `R`, the interstitial hole radius is strictly smaller than `R`. -/
theorem interstitialHoleRadius_lt_self {R : ℝ} (hR : 0 < R) : interstitialHoleRadius R < R := by
  rw [interstitialHoleRadius_def]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < Real.sqrt 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have h2 : 2 / Real.sqrt 3 < 2 := by rw [div_lt_iff₀ hsqrt]; linarith
  nlinarith

end InterstitialHoleRadius
section ThreeSphereRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-vector polarization identity in any real inner product space:
`‖u₀ + u₁ + u₂‖^2 + ‖u₀ - u₁‖^2 + ‖u₁ - u₂‖^2 + ‖u₂ - u₀‖^2 = 3 * (‖u₀‖^2 + ‖u₁‖^2 + ‖u₂‖^2)`. -/
theorem norm_add_three_sq_add_pairwise_sub_sq (u₀ u₁ u₂ : E) :
    ‖u₀ + u₁ + u₂‖ ^ 2 + ‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2 =
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  rw [norm_add_sq_real (u₀ + u₁) u₂, norm_add_sq_real u₀ u₁,
    norm_sub_sq_real u₀ u₁, norm_sub_sq_real u₁ u₂, norm_sub_sq_real u₂ u₀,
    inner_add_left, real_inner_comm u₂ u₀]
  ring

/-- Three-sphere interstitial rigidity: if three centers `c₀, c₁, c₂` in a real inner product space
are pairwise at distance at least `2 * R` (`R > 0`), no point `h` can simultaneously satisfy
`dist h c₀ ≤ R + interstitialHoleRadius R`, `dist h c₁ < R + interstitialHoleRadius R`, and
`dist h c₂ < R + interstitialHoleRadius R`. -/
theorem not_dist_lt_interstitial_triple {R : ℝ} (hR : 0 < R) {c₀ c₁ c₂ h : E}
    (h01 : 2 * R ≤ dist c₀ c₁) (h12 : 2 * R ≤ dist c₁ c₂) (h20 : 2 * R ≤ dist c₂ c₀) :
    ¬ (dist h c₀ ≤ R + interstitialHoleRadius R ∧
      dist h c₁ < R + interstitialHoleRadius R ∧
      dist h c₂ < R + interstitialHoleRadius R) := by
  rintro ⟨hd₀, hd₁, hd₂⟩
  let D : ℝ := R + interstitialHoleRadius R
  have hD_pos : 0 < D := add_interstitialHoleRadius_pos hR
  have hD_sq : D ^ 2 = 4 / 3 * R ^ 2 := add_interstitialHoleRadius_sq R
  let u₀ : E := c₀ - h
  let u₁ : E := c₁ - h
  let u₂ : E := c₂ - h
  have hu₀ : ‖u₀‖ = dist h c₀ := by rw [dist_comm, dist_eq_norm]
  have hu₁ : ‖u₁‖ = dist h c₁ := by rw [dist_comm, dist_eq_norm]
  have hu₂ : ‖u₂‖ = dist h c₂ := by rw [dist_comm, dist_eq_norm]
  have hu01 : 2 * R ≤ ‖u₀ - u₁‖ := by
    simpa [u₀, u₁, dist_eq_norm, sub_sub_sub_cancel_right] using h01
  have hu12 : 2 * R ≤ ‖u₁ - u₂‖ := by
    simpa [u₁, u₂, dist_eq_norm, sub_sub_sub_cancel_right] using h12
  have hu20 : 2 * R ≤ ‖u₂ - u₀‖ := by
    simpa [u₂, u₀, dist_eq_norm, sub_sub_sub_cancel_right] using h20
  have h01_sq : (2 * R) ^ 2 ≤ ‖u₀ - u₁‖ ^ 2 := by nlinarith [norm_nonneg (u₀ - u₁)]
  have h12_sq : (2 * R) ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by nlinarith [norm_nonneg (u₁ - u₂)]
  have h20_sq : (2 * R) ^ 2 ≤ ‖u₂ - u₀‖ ^ 2 := by nlinarith [norm_nonneg (u₂ - u₀)]
  have hu₀_sq : ‖u₀‖ ^ 2 ≤ D ^ 2 := by rw [hu₀]; nlinarith [dist_nonneg (x := h) (y := c₀)]
  have hu₁_sq : ‖u₁‖ ^ 2 < D ^ 2 := by rw [hu₁]; nlinarith [dist_nonneg (x := h) (y := c₁)]
  have hu₂_sq : ‖u₂‖ ^ 2 < D ^ 2 := by rw [hu₂]; nlinarith [dist_nonneg (x := h) (y := c₂)]
  have hid := norm_add_three_sq_add_pairwise_sub_sq u₀ u₁ u₂
  have hsum_nonneg : 0 ≤ ‖u₀ + u₁ + u₂‖ ^ 2 := sq_nonneg _
  linarith


end ThreeSphereRigidity

/-- The point at radius `R` and polar angle `θ` on the circle centered at `c` in `ℝ²`. -/
noncomputable def planarCirclePoint (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  c + WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ]

theorem planarCirclePoint_def (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ = c + WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ] := rfl

@[simp]
theorem planarCirclePoint_apply_zero (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ 0 = c 0 + R * Real.cos θ := rfl

@[simp]
theorem planarCirclePoint_apply_one (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ 1 = c 1 + R * Real.sin θ := rfl

theorem planarCirclePoint_eq_add_smul (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ = c + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext i; fin_cases i <;> simp

/-- Periodicity of `planarCirclePoint` under adding `2 * π` to the angle. -/
@[simp]
private theorem norm_unit_circle_vec (θ : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])]

/-- The distance from `planarCirclePoint c R θ` to the center `c` equals `|R|`. -/
theorem dist_planarCirclePoint_center (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    dist (planarCirclePoint c R θ) c = |R| := by
  rw [dist_eq_norm, planarCirclePoint_eq_add_smul, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, norm_unit_circle_vec, mul_one]

/-- For `0 ≤ R`, the distance from `planarCirclePoint c R θ` to `c` equals `R`. -/
theorem dist_planarCirclePoint_center_of_nonneg (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 ≤ R) (θ : ℝ) : dist (planarCirclePoint c R θ) c = R := by
  rw [dist_planarCirclePoint_center, abs_of_nonneg hR]

/-! ### Truncated planar Voronoi cells -/

section TruncatedVoronoi

/-- The truncated Voronoi cell of `x` relative to a subset `X ⊆ ℝ²`, intersected with the open
disk of radius `1 / √3` centered at `x`. -/
noncomputable def truncatedVoronoiCell (X : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | dist z x < 1 / Real.sqrt 3 ∧ ∀ y ∈ X, y ≠ x → dist z x < dist z y}

/-- Definitional unfolding of `truncatedVoronoiCell`. -/
theorem truncatedVoronoiCell_def (X : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    truncatedVoronoiCell X x =
      {z | dist z x < 1 / Real.sqrt 3 ∧ ∀ y ∈ X, y ≠ x → dist z x < dist z y} := rfl

/-- Membership characterization for `truncatedVoronoiCell`. -/
@[simp]
theorem mem_truncatedVoronoiCell_iff {X : Set (EuclideanSpace ℝ (Fin 2))}
    {x z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ truncatedVoronoiCell X x ↔
      dist z x < 1 / Real.sqrt 3 ∧ ∀ y ∈ X, y ≠ x → dist z x < dist z y := Iff.rfl

/-- For every finite set `X ⊆ ℝ²` and every `x : ℝ²`, `truncatedVoronoiCell X x` is open. -/
theorem isOpen_truncatedVoronoiCell {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (x : EuclideanSpace ℝ (Fin 2)) : IsOpen (truncatedVoronoiCell X x) := by
  have hEq : truncatedVoronoiCell X x =
      Metric.ball x (1 / Real.sqrt 3) ∩ ⋂ y ∈ (hX.toFinset.erase x),
        {z : EuclideanSpace ℝ (Fin 2) | dist z x < dist z y} := by
    ext z
    simp only [mem_truncatedVoronoiCell_iff, mem_inter_iff, Metric.mem_ball, mem_iInter,
      Finset.mem_erase, hX.mem_toFinset, mem_ofPred_eq, and_imp]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hy1 hy2 ↦ h2 y hy2 hy1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hy1 hy2 ↦ h2 y hy2 hy1⟩⟩
  rw [hEq]
  refine Metric.isOpen_ball.inter (isOpen_biInter_finset fun y _ ↦ ?_)
  exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Distinct points of `X` have pairwise disjoint truncated Voronoi cells. -/
theorem pairwiseDisjoint_truncatedVoronoiCell (X : Set (EuclideanSpace ℝ (Fin 2))) :
    X.PairwiseDisjoint (truncatedVoronoiCell X) := by
  intro x₁ hx₁ x₂ hx₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  have h12 : dist z x₁ < dist z x₂ := hz₁.2 x₂ hx₂ hne.symm
  have h21 : dist z x₂ < dist z x₁ := hz₂.2 x₁ hx₁ hne
  linarith

/-- If `X` lies in `[-R, R]²`, every truncated Voronoi cell `truncatedVoronoiCell X x` for `x ∈ X`
lies inside `[-(R + 1 / √3), R + 1 / √3]²`. -/
theorem truncatedVoronoiCell_subset_box {X : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ}
    (hX : ∀ x ∈ X, |x 0| ≤ R ∧ |x 1| ≤ R) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) :
    truncatedVoronoiCell X x ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0| ≤ R + 1 / Real.sqrt 3 ∧ |z 1| ≤ R + 1 / Real.sqrt 3} := by
  intro z hz
  have hsub : ∀ i : Fin 2, |z i - x i| < 1 / Real.sqrt 3 := fun i ↦ by
    have hi : |z i - x i| ≤ dist z x := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) i
    exact hi.trans_lt hz.1
  have hxR := hX x hx
  refine ⟨?_, ?_⟩
  · have htri := abs_add_le (z 0 - x 0) (x 0)
    have h0 : z 0 - x 0 + x 0 = z 0 := by ring
    rw [h0] at htri
    linarith [hsub 0, hxR.1]
  · have htri := abs_add_le (z 1 - x 1) (x 1)
    have h1 : z 1 - x 1 + x 1 = z 1 := by ring
    rw [h1] at htri
    linarith [hsub 1, hxR.2]

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma exists_polar_planar {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ φ : ℝ, v 0 = ‖v‖ * Real.cos φ ∧ v 1 = ‖v‖ * Real.sin φ := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  let x : ℝ := v 0 / ‖v‖
  let y : ℝ := v 1 / ‖v‖
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]
    rw [div_pow, div_pow, ← add_div, hnorm_sq, div_self (sq_pos_of_pos hnorm_pos).ne']
  have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx_le : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_arccos hx_ge hx_le]; dsimp only [x]; field_simp [hnorm_pos.ne']
    · have hsin_eq : Real.sin (Real.arccos x) = y := by
        nlinarith [Real.sin_arccos x ▸ Real.sqrt_nonneg (1 - x ^ 2)]
      rw [hsin_eq]; dsimp only [y]; field_simp [hnorm_pos.ne']
  · push Not at hy
    refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx_ge hx_le]; dsimp only [x]; field_simp [hnorm_pos.ne']
    · have hsin_eq : Real.sin (Real.arccos x) = -y := by
        nlinarith [Real.sin_arccos x ▸ Real.sqrt_nonneg (1 - x ^ 2)]
      rw [Real.sin_neg, hsin_eq, neg_neg]; dsimp only [y]; field_simp [hnorm_pos.ne']

private noncomputable def planeEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma planeEquiv_apply (p : ℝ × ℝ) : planeEquiv p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma continuous_planeEquiv : Continuous planeEquiv := by
  have hfun : (planeEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ WithLp.toLp 2 ![p.1, p.2] := funext planeEquiv_apply
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma measurePreserving_planeEquiv : MeasurePreserving planeEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma dist_polar_gt_iff {d r θ α : ℝ} (hr : 0 < r) (hd : 0 < d) :
    r < dist (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
        (WithLp.toLp 2 ![d * Real.cos α, d * Real.sin α]) ↔
      r * Real.cos (θ - α) < d / 2 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d * Real.cos α, d * Real.sin α]
  have hsq_lt : r < dist u v ↔ r ^ 2 < dist u v ^ 2 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [dist_nonneg (x := u) (y := v)]⟩
  have hdv : dist u v ^ 2 = r ^ 2 - 2 * r * d * Real.cos (θ - α) + d ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, v, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hcs1 := Real.cos_sq_add_sin_sq θ
    have hcs2 := Real.cos_sq_add_sin_sq α
    rw [Real.cos_sub]
    change (r * Real.cos θ - d * Real.cos α) ^ 2 + (r * Real.sin θ - d * Real.sin α) ^ 2 = _
    nlinarith
  rw [hsq_lt, hdv]
  set c : ℝ := r * Real.cos (θ - α)
  have heq : r ^ 2 - 2 * r * d * Real.cos (θ - α) + d ^ 2 = r ^ 2 - 2 * d * c + d ^ 2 := by
    dsimp only [c]; ring
  rw [heq]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    nlinarith
  · intro h
    nlinarith

private lemma lintegral_Ioi_lt_ofReal_mul {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * (if r < a then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (a ^ 2 / 2) := by
  have hEq : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * (if r < a then (1 : ℝ≥0∞) else 0) =
      ∫⁻ r in Set.Ioo (0 : ℝ) a, ENNReal.ofReal r := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r <;> by_cases hra : r < a <;> simp [hr0, hra]
  rw [hEq, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have hint : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 a :=
      continuous_id.intervalIntegrable 0 a
    have hftc : ∫ r in (0 : ℝ)..a, r = a ^ 2 / 2 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
          HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hev : ∫ r in (0 : ℝ)..a, r = a ^ 2 / 2 - 0 ^ 2 / 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      linarith
    have hint_on : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioc 0 a) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mp hint
    have hnn : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 a)), (0 : ℝ) ≤ r :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hr.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le ha_pos.le]
    exact congrArg ENNReal.ofReal hftc

private lemma sin_ge_linear_on_zero_pi_div_three {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 3) :
    3 * Real.sqrt 3 / (2 * Real.pi) * u ≤ Real.sin u := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let t : ℝ := 3 * u / Real.pi
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one hpi]
    linarith
  have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 3) = u := by
    dsimp only [t]; simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hpi.ne']
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, hpi.le⟩
  have h1mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 h0mem h1mem
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  rw [hcomb, Real.sin_zero, Real.sin_pi_div_three, smul_eq_mul, smul_eq_mul, mul_zero,
    zero_add] at hconc
  calc 3 * Real.sqrt 3 / (2 * Real.pi) * u
      = (3 * u / Real.pi) * (Real.sqrt 3 / 2) := by ring
    _ ≤ Real.sin u := hconc

private lemma one_sixth_ge_sqrt_three_div_four_pi :
    Real.sqrt 3 / (4 * Real.pi) ≤ 1 / 6 := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hprod : 3 * Real.sqrt 3 ≤ 2 * Real.pi := by
    have hsq : (3 * Real.sqrt 3) ^ 2 < (2 * Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    nlinarith [Real.sqrt_nonneg 3, Real.pi_pos]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma intervalIntegrable_of_bounded_measurable {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hbd : ∀ x, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) < ⊤ := measure_Ioc_lt_top
  exact IntegrableOn.of_bound hfin hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

private lemma intervalIntegral_split_three {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (a b c d : ℝ) :
    ∫ t in a..d, f t = (∫ t in a..b, f t) + (∫ t in b..c, f t) + ∫ t in c..d, f t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b c)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hf a c) (hf c d)
  linarith

private lemma periodic_shift_integral {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (α : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ t in (-Real.pi)..Real.pi, f (t + α) := by
  have hper := hf.intervalIntegral_add_eq (α - Real.pi) (-Real.pi)
  rw [show α - Real.pi + 2 * Real.pi = α + Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring,
    show α - Real.pi = -Real.pi + α by ring,
    show α + Real.pi = Real.pi + α by ring] at hper
  rw [← hper, intervalIntegral.integral_comp_add_right f α]

private lemma cut_angle_bounds {d : ℝ} (hd1 : 1 ≤ d) (hd2 : d < 2 / Real.sqrt 3) :
    let δ := Real.arccos (Real.sqrt 3 / 2 * d)
    0 < δ ∧ δ ≤ Real.pi / 6 ∧ Real.cos δ = Real.sqrt 3 / 2 * d ∧
      ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        (Real.sqrt 3 / 2 * d < Real.cos t) ↔ t ∈ Set.Ioo (-δ) δ := by
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  have hratio_ge : Real.sqrt 3 / 2 ≤ Real.sqrt 3 / 2 * d :=
    le_mul_of_one_le_right (by positivity) hd1
  have hratio_lt : Real.sqrt 3 / 2 * d < 1 := by
    have : Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 := by field_simp [hsqrt.ne']
    nlinarith
  have hratio_pos : 0 < Real.sqrt 3 / 2 * d := by positivity
  set δ : ℝ := Real.arccos (Real.sqrt 3 / 2 * d)
  have hδ_pos : 0 < δ := by
    rw [show δ = Real.arccos (Real.sqrt 3 / 2 * d) from rfl, ← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨by linarith, hratio_lt.le⟩ ⟨by norm_num, le_rfl⟩ hratio_lt
  have hδ_le : δ ≤ Real.pi / 6 := by
    have hpi6 : Real.arccos (Real.sqrt 3 / 2) = Real.pi / 6 := by
      rw [← Real.cos_pi_div_six,
        Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [show δ = Real.arccos (Real.sqrt 3 / 2 * d) from rfl, ← hpi6]
    have hsqrt_le_two : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.strictAntiOn_arccos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, hratio_lt.le⟩ hratio_ge
  have hcos_δ : Real.cos δ = Real.sqrt 3 / 2 * d := Real.cos_arccos (by linarith) hratio_lt.le
  refine ⟨hδ_pos, hδ_le, hcos_δ, fun t ht ↦ ?_⟩
  rw [← hcos_δ, ← Real.cos_abs t]
  have habs_le : |t| ≤ Real.pi := abs_le.mpr ht
  constructor
  · intro hlt
    by_contra hnot
    have hge : δ ≤ |t| := not_lt.mp fun h ↦ hnot (abs_lt.mp h)
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hδ_pos.le, hδ_le.trans (by linarith [Real.pi_pos])⟩ ⟨abs_nonneg t, habs_le⟩ hge
    linarith
  · intro hmem
    have habs_lt : |t| < δ := abs_lt.mpr hmem
    exact Real.strictAntiOn_cos
      ⟨abs_nonneg t, habs_lt.le.trans (hδ_le.trans (by linarith [Real.pi_pos]))⟩
      ⟨hδ_pos.le, hδ_le.trans (by linarith [Real.pi_pos])⟩ habs_lt

private lemma cut_piece_integral {d α : ℝ} (hd1 : 1 ≤ d) (hd2 : d < 2 / Real.sqrt 3) :
    let δ := Real.arccos (Real.sqrt 3 / 2 * d)
    0 < δ ∧ δ ≤ Real.pi / 6 ∧
    (∫ θ in (-Real.pi)..Real.pi,
      (if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then
        (d / (2 * Real.cos (θ - α))) ^ 2 / 2 else 0)) =
      1 / 6 * Real.sin (2 * δ) ∧
    (∫ θ in (-Real.pi)..Real.pi,
      (if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then (1 : ℝ) else 0)) = 2 * δ := by
  rcases cut_angle_bounds hd1 hd2 with ⟨hδ_pos, hδ_le, hcos_δ, hcut_iff⟩
  set δ : ℝ := Real.arccos (Real.sqrt 3 / 2 * d)
  let f : ℝ → ℝ := fun θ ↦
    if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then
      (d / (2 * Real.cos (θ - α))) ^ 2 / 2 else 0
  let g : ℝ → ℝ := fun θ ↦ if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then 1 else 0
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f, show θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, show θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  let f₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo (-δ) δ then d ^ 2 / 8 * (1 / Real.cos t ^ 2) else 0
  let g₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo (-δ) δ then 1 else 0
  have hf_congr : ∫ t in (-Real.pi)..Real.pi, f (t + α) = ∫ t in (-Real.pi)..Real.pi, f₀ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [f, add_sub_cancel_right]
    rw [if_congr (hcut_iff t ht) rfl rfl]
    dsimp only [f₀]
    split_ifs <;> [ring; rfl]
  have hg_congr : ∫ t in (-Real.pi)..Real.pi, g (t + α) = ∫ t in (-Real.pi)..Real.pi, g₀ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [g, add_sub_cancel_right]
    exact if_congr (hcut_iff t ht) rfl rfl
  have hf_bd : ∀ t, |f₀ t| ≤ 1 / 6 := fun t ↦ by
    dsimp only [f₀]
    split_ifs with ht
    · have hcos_ge : Real.sqrt 3 / 2 * d < Real.cos t :=
        (hcut_iff t ⟨by linarith [ht.1, hδ_le, Real.pi_pos],
          by linarith [ht.2, hδ_le, Real.pi_pos]⟩).mpr ht
      have hsq : 3 / 4 * d ^ 2 ≤ Real.cos t ^ 2 := by
        have hsq_eq : (Real.sqrt 3 / 2 * d) ^ 2 = 3 / 4 * d ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
        have hd_pos : 0 < Real.sqrt 3 / 2 * d := by
          have : 0 < Real.sqrt 3 := sqrt_three_pos; positivity
        nlinarith [sq_nonneg (Real.cos t - Real.sqrt 3 / 2 * d)]
      have hcos_sq_pos : 0 < Real.cos t ^ 2 := by
        have : 0 < d := by linarith
        nlinarith
      have hp : 0 ≤ d ^ 2 / 8 * (1 / Real.cos t ^ 2) := by positivity
      rw [abs_of_nonneg hp]
      calc d ^ 2 / 8 * (1 / Real.cos t ^ 2)
          = d ^ 2 / (8 * Real.cos t ^ 2) := by ring
        _ ≤ 1 / 6 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    · norm_num
  have hf_meas : Measurable f₀ :=
    Measurable.ite measurableSet_Ioo
      (measurable_const.mul (measurable_const.div (Real.continuous_cos.measurable.pow_const 2)))
      measurable_const
  have hg_meas : Measurable g₀ := Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hg_bd : ∀ t, |g₀ t| ≤ 1 := fun t ↦ by dsimp only [g₀]; split_ifs <;> norm_num
  have hf_int : ∀ a b, IntervalIntegrable f₀ volume a b := fun a b ↦
    intervalIntegrable_of_bounded_measurable hf_meas hf_bd
  have hg_int : ∀ a b, IntervalIntegrable g₀ volume a b := fun a b ↦
    intervalIntegrable_of_bounded_measurable hg_meas hg_bd
  have hpi_le_neg : -Real.pi ≤ -δ := by linarith [hδ_le, Real.pi_pos]
  have hneg_le_pos : -δ ≤ δ := by linarith
  have hpos_le_pi : δ ≤ Real.pi := by linarith [hδ_le, Real.pi_pos]
  have hf_z1 : ∫ t in (-Real.pi)..(-δ), f₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpi_le_neg]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [f₀, ht.2]
  have hf_z2 : ∫ t in δ..Real.pi, f₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpos_le_pi]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [f₀, ht.1.not_gt]
  have hf_mid : ∫ t in (-δ)..δ, f₀ t =
      ∫ t in (-δ)..δ, d ^ 2 / 8 * (1 / Real.cos t ^ 2) := by
    rw [intervalIntegral.integral_of_le hneg_le_pos, intervalIntegral.integral_of_le hneg_le_pos,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      dsimp only [f₀]; split_ifs <;> [rfl; contradiction]
  have hftc_f : ∫ t in (-δ)..δ, d ^ 2 / 8 * (1 / Real.cos t ^ 2) =
      d ^ 2 / 8 * Real.tan δ - d ^ 2 / 8 * Real.tan (-δ) := by
    have hderiv : ∀ t ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ ↦ d ^ 2 / 8 * Real.tan x)
          (d ^ 2 / 8 * (1 / Real.cos t ^ 2)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hneg_le_pos] at ht
      have hcos_t : Real.cos t ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hδ_le, Real.pi_pos],
          by linarith [ht.2, hδ_le, Real.pi_pos]⟩).ne'
      exact ((Real.hasDerivAt_tan hcos_t).const_mul (d ^ 2 / 8)).congr_deriv (by rw [one_div])
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hneg_le_pos]
    refine (ContinuousOn.integrableOn_Icc fun t ht ↦ ?_).mono_set Ioc_subset_Icc_self
    have hcos_t : Real.cos t ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hδ_le, Real.pi_pos],
        by linarith [ht.2, hδ_le, Real.pi_pos]⟩).ne'
    exact (continuousAt_const.mul (continuousAt_const.div
      (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hcos_t))).continuousWithinAt
  have htrig : d ^ 2 / 8 * Real.tan δ - d ^ 2 / 8 * Real.tan (-δ) =
      1 / 6 * Real.sin (2 * δ) := by
    rw [Real.tan_neg, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
    have hcos_ne : Real.cos δ ≠ 0 := by
      have : 0 < Real.sqrt 3 / 2 * d := by have := sqrt_three_pos; positivity
      linarith
    have hd_sq : d ^ 2 = 4 / 3 * Real.cos δ ^ 2 := by
      rw [hcos_δ, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hd_sq]
    field_simp [hcos_ne]
    ring
  have hg_z1 : ∫ t in (-Real.pi)..(-δ), g₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpi_le_neg]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [g₀, ht.2]
  have hg_z2 : ∫ t in δ..Real.pi, g₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpos_le_pi]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [g₀, ht.1.not_gt]
  have hg_mid : ∫ t in (-δ)..δ, g₀ t = 2 * δ := by
    have hEq : ∫ t in (-δ)..δ, g₀ t = ∫ _ in (-δ)..δ, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le hneg_le_pos, intervalIntegral.integral_of_le hneg_le_pos,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        dsimp only [g₀]; split_ifs <;> [rfl; contradiction]
    rw [hEq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨hδ_pos, hδ_le, ?_, ?_⟩
  · change ∫ θ in (-Real.pi)..Real.pi, f θ = _
    rw [periodic_shift_integral hf_per α, hf_congr,
      intervalIntegral_split_three hf_int (-Real.pi) (-δ) δ Real.pi, hf_z1, hf_z2, hf_mid,
      hftc_f, htrig]
    ring
  · change ∫ θ in (-Real.pi)..Real.pi, g θ = _
    rw [periodic_shift_integral hg_per α, hg_congr,
      intervalIntegral_split_three hg_int (-Real.pi) (-δ) δ Real.pi, hg_z1, hg_z2, hg_mid]
    ring

private lemma voronoi_neighbors_polar {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) :
    let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ Nfin, (y - x) 0 = dist y x * Real.cos (φ y) ∧
        (y - x) 1 = dist y x * Real.sin (φ y)) ∧
      (∀ {y₁ y₂}, y₁ ∈ Nfin → y₂ ∈ Nfin → y₁ ≠ y₂ → ∀ θ : ℝ,
        ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
           Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) := by
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
  have hNfin_mem : ∀ {y}, y ∈ Nfin ↔ y ∈ X ∧ y ≠ x ∧ dist y x < 2 / Real.sqrt 3 := fun {y} ↦ by
    simp [Nfin, hX.mem_toFinset]
  have hpolar : ∀ y : EuclideanSpace ℝ (Fin 2), ∃ φ : ℝ,
      y ∈ Nfin → (y - x) 0 = dist y x * Real.cos φ ∧ (y - x) 1 = dist y x * Real.sin φ := by
    intro y
    by_cases hy : y ∈ Nfin
    · obtain ⟨φ, hφ0, hφ1⟩ := exists_polar_planar (sub_ne_zero.mpr (hNfin_mem.mp hy).2.1)
      rw [← dist_eq_norm] at hφ0 hφ1
      exact ⟨φ, fun _ ↦ ⟨hφ0, hφ1⟩⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose φ hφ using hpolar
  refine ⟨φ, hφ, fun {y₁ y₂} hy₁ hy₂ hne θ ⟨h1, h2⟩ ↦ ?_⟩
  have hcut : ∀ {y} (hy : y ∈ Nfin),
      Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) →
        dist (planarCirclePoint x (1 / Real.sqrt 3) θ) y < 1 / Real.sqrt 3 := by
    intro y hy hlt
    let h := planarCirclePoint x (1 / Real.sqrt 3) θ
    have hsq : dist h y ^ 2 = (1 / Real.sqrt 3) ^ 2 -
        2 * (1 / Real.sqrt 3) * dist y x * Real.cos (θ - φ y) + dist y x ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [h, PiLp.sub_apply, planarCirclePoint_apply_zero, planarCirclePoint_apply_one,
        Real.norm_eq_abs, sq_abs]
      have h0 : x 0 + 1 / Real.sqrt 3 * Real.cos θ - y 0 =
          1 / Real.sqrt 3 * Real.cos θ - (y - x) 0 := by simp [PiLp.sub_apply]; ring
      have h1' : x 1 + 1 / Real.sqrt 3 * Real.sin θ - y 1 =
          1 / Real.sqrt 3 * Real.sin θ - (y - x) 1 := by simp [PiLp.sub_apply]; ring
      rw [h0, h1', (hφ y hy).1, (hφ y hy).2, Real.cos_sub]
      have hcsθ := Real.cos_sq_add_sin_sq θ
      have hcsφ := Real.cos_sq_add_sin_sq (φ y)
      nlinarith
    have hd_pos : 0 < dist y x := dist_pos.mpr (hNfin_mem.mp hy).2.1
    have hprod : 2 * (1 / Real.sqrt 3) * (Real.sqrt 3 / 2 * dist y x) = dist y x := by
      field_simp [hsqrt.ne']
    have hlt_sq : dist h y ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      rw [hsq]
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * (1 / Real.sqrt 3) * dist y x)
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  have h1' := hcut hy₁ h1
  have h2' := hcut hy₂ h2
  have hD_eq : 1 / 2 + interstitialHoleRadius (1 / 2) = 1 / Real.sqrt 3 := by
    rw [add_interstitialHoleRadius]; ring
  have hd₀ : dist (planarCirclePoint x (1 / Real.sqrt 3) θ) x ≤
      1 / 2 + interstitialHoleRadius (1 / 2) := by
    rw [hD_eq, dist_planarCirclePoint_center_of_nonneg x (by positivity)]
  have hsep01 : 2 * (1 / 2 : ℝ) ≤ dist x y₁ := by
    norm_num
    exact hsep x hx y₁ (hNfin_mem.mp hy₁).1 (hNfin_mem.mp hy₁).2.1.symm
  have hsep12 : 2 * (1 / 2 : ℝ) ≤ dist y₁ y₂ := by
    norm_num
    exact hsep y₁ (hNfin_mem.mp hy₁).1 y₂ (hNfin_mem.mp hy₂).1 hne
  have hsep20 : 2 * (1 / 2 : ℝ) ≤ dist y₂ x := by
    norm_num
    exact hsep y₂ (hNfin_mem.mp hy₂).1 x hx (hNfin_mem.mp hy₂).2.1
  exact not_dist_lt_interstitial_triple (by norm_num) hsep01 hsep12 hsep20
    ⟨hd₀, hD_eq.symm ▸ h1', hD_eq.symm ▸ h2'⟩

private lemma voronoi_radial_iff {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    {x : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ∀ y ∈ hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3),
      (y - x) 0 = dist y x * Real.cos (φ y) ∧ (y - x) 1 = dist y x * Real.sin (φ y))
    (hdisj : ∀ {y₁ y₂},
      y₁ ∈ hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3) →
      y₂ ∈ hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3) →
      y₁ ≠ y₂ → ∀ θ : ℝ,
        ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
           Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) :
    let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
    let cutArc : EuclideanSpace ℝ (Fin 2) → ℝ → Prop :=
      fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    (∀ {y₀}, y₀ ∈ Nfin → ∀ {θ r : ℝ}, cutArc y₀ θ → 0 < r →
      (x + planeEquiv (r * Real.cos θ, r * Real.sin θ) ∈ truncatedVoronoiCell X x ↔
        r < dist y₀ x / (2 * Real.cos (θ - φ y₀)))) ∧
    (∀ {θ r : ℝ}, (∀ y ∈ Nfin, ¬ cutArc y θ) → 0 < r →
      (x + planeEquiv (r * Real.cos θ, r * Real.sin θ) ∈ truncatedVoronoiCell X x ↔
        r < 1 / Real.sqrt 3)) := by
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
  let cutArc : EuclideanSpace ℝ (Fin 2) → ℝ → Prop :=
    fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
  have hNfin_mem : ∀ {y}, y ∈ Nfin ↔ y ∈ X ∧ y ≠ x ∧ dist y x < 2 / Real.sqrt 3 := fun {y} ↦ by
    simp [Nfin, hX.mem_toFinset]
  have hpoint_eq : ∀ {θ r : ℝ}, 0 < r →
      x + planeEquiv (r * Real.cos θ, r * Real.sin θ) = planarCirclePoint x r θ := fun _ ↦ by
    ext i; fin_cases i <;> simp [planeEquiv_apply, planarCirclePoint_def]
  have hdist_pt_y : ∀ {y} (hy : y ∈ Nfin) {θ r : ℝ}, 0 < r →
      (r < dist (planarCirclePoint x r θ) y ↔ r * Real.cos (θ - φ y) < dist y x / 2) := by
    intro y hy θ r hr
    have heq_y : y = x + WithLp.toLp 2 ![dist y x * Real.cos (φ y), dist y x * Real.sin (φ y)] := by
      ext i
      fin_cases i
      · have h0 := (hφ y hy).1; simp only [PiLp.sub_apply] at h0
        change y 0 = x 0 + dist y x * Real.cos (φ y); linarith
      · have h1 := (hφ y hy).2; simp only [PiLp.sub_apply] at h1
        change y 1 = x 1 + dist y x * Real.sin (φ y); linarith
    have hd_eq : dist (planarCirclePoint x r θ) y =
        dist (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
          (WithLp.toLp 2 ![dist y x * Real.cos (φ y), dist y x * Real.sin (φ y)]) := by
      rw [planarCirclePoint_def]
      conv_lhs => rw [heq_y]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
    rw [hd_eq]
    exact dist_polar_gt_iff hr (dist_pos.mpr (hNfin_mem.mp hy).2.1)
  have hfar_ok : ∀ {y} (_ : y ∈ X) (_ : y ≠ x) (_ : y ∉ Nfin) {θ r : ℝ},
      0 < r → r < 1 / Real.sqrt 3 → r < dist (planarCirclePoint x r θ) y := by
    intro y hy hne hnotin θ r hr0 hrl
    have hge : 2 / Real.sqrt 3 ≤ dist y x := by
      by_contra hlt
      exact hnotin (hNfin_mem.mpr ⟨hy, hne, not_le.mp hlt⟩)
    have htri := dist_triangle x (planarCirclePoint x r θ) y
    have hdc : dist x (planarCirclePoint x r θ) = r := by
      rw [dist_comm]; exact dist_planarCirclePoint_center_of_nonneg x hr0.le θ
    have h2 : (1 / Real.sqrt 3 : ℝ) + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by ring
    linarith [dist_comm y x]
  have hnoncut_ok : ∀ {y} (hy : y ∈ Nfin) {θ r : ℝ}, ¬ cutArc y θ →
      0 < r → r < 1 / Real.sqrt 3 → r < dist (planarCirclePoint x r θ) y := by
    intro y hy θ r hnc hr0 hrl
    rw [hdist_pt_y hy hr0]
    have hcos_le : Real.cos (θ - φ y) ≤ Real.sqrt 3 / 2 * dist y x := not_lt.mp hnc
    have hd_pos : 0 < dist y x := dist_pos.mpr (hNfin_mem.mp hy).2.1
    have hmul : r * Real.cos (θ - φ y) < (1 / Real.sqrt 3) * (Real.sqrt 3 / 2 * dist y x) := by
      have hr_le : r * Real.cos (θ - φ y) ≤ r * (Real.sqrt 3 / 2 * dist y x) :=
        mul_le_mul_of_nonneg_left hcos_le hr0.le
      have hpos_m : 0 < Real.sqrt 3 / 2 * dist y x := by positivity
      exact hr_le.trans_lt (mul_lt_mul_of_pos_right hrl hpos_m)
    have hsimp : 1 / Real.sqrt 3 * (Real.sqrt 3 / 2 * dist y x) = dist y x / 2 := by
      field_simp [hsqrt.ne']
    linarith
  refine ⟨?_, ?_⟩
  · intro y₀ hy₀ θ r hcut₀ hr0
    rw [hpoint_eq hr0, mem_truncatedVoronoiCell_iff,
      dist_planarCirclePoint_center_of_nonneg x hr0.le θ]
    have hd_pos : 0 < dist y₀ x := dist_pos.mpr (hNfin_mem.mp hy₀).2.1
    have hcut₀' : Real.sqrt 3 / 2 * dist y₀ x < Real.cos (θ - φ y₀) := hcut₀
    have hcos_pos : 0 < Real.cos (θ - φ y₀) :=
      lt_trans (by positivity : 0 < Real.sqrt 3 / 2 * dist y₀ x) hcut₀'
    have hlim_lt : dist y₀ x / (2 * Real.cos (θ - φ y₀)) < 1 / Real.sqrt 3 := by
      rw [div_lt_div_iff₀ (by positivity) hsqrt]
      nlinarith
    constructor
    · rintro ⟨_, hall⟩
      have hgt := (hdist_pt_y hy₀ hr0).mp (hall y₀ (hNfin_mem.mp hy₀).1 (hNfin_mem.mp hy₀).2.1)
      exact (lt_div_iff₀ (by positivity : 0 < 2 * Real.cos (θ - φ y₀))).mpr (by linarith)
    · intro hlt
      have hrl : r < 1 / Real.sqrt 3 := hlt.trans hlim_lt
      refine ⟨hrl, fun y hy hne ↦ ?_⟩
      by_cases hyN : y ∈ Nfin
      · by_cases hyy₀ : y = y₀
        · subst hyy₀
          rw [hdist_pt_y hy₀ hr0]
          have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * Real.cos (θ - φ y))).mp hlt
          linarith
        · exact hnoncut_ok hyN (fun hcy ↦ hdisj hy₀ hyN (Ne.symm hyy₀) θ ⟨hcut₀, hcy⟩) hr0 hrl
      · exact hfar_ok hy hne hyN hr0 hrl
  · intro θ r hunc hr0
    rw [hpoint_eq hr0, mem_truncatedVoronoiCell_iff,
      dist_planarCirclePoint_center_of_nonneg x hr0.le θ]
    refine ⟨fun h ↦ h.1, fun hrl ↦ ⟨hrl, fun y hy hne ↦ ?_⟩⟩
    by_cases hyN : y ∈ Nfin
    · exact hnoncut_ok hyN (hunc y hyN) hr0 hrl
    · exact hfar_ok hy hne hyN hr0 hrl

private lemma voronoi_cut_piece_meas_bd {Nfin : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ y ∈ Nfin, 1 ≤ dist y x ∧ dist y x < 2 / Real.sqrt 3) :
    let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    let cutInd := fun y θ ↦ if cutArc y θ then (1 : ℝ) else 0
    let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
    (∀ y, Measurable (cutInd y)) ∧ (∀ y, Measurable (piece y)) ∧
    (∀ y θ, |cutInd y θ| ≤ 1) ∧ (∀ y ∈ Nfin, ∀ θ, |piece y θ| ≤ 1 / 6) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y θ ↦ ?_, fun y hy θ ↦ ?_⟩
  · exact Measurable.ite (isOpen_lt continuous_const (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).measurableSet measurable_const measurable_const
  · exact Measurable.ite (isOpen_lt continuous_const (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).measurableSet
      (((measurable_const.div (measurable_const.mul (Real.continuous_cos.comp
        (continuous_id.sub continuous_const)).measurable)).pow_const 2).div_const 2)
      measurable_const
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    split_ifs with hcut
    · have hd1 : 1 ≤ dist y x := (hsep y hy).1
      have hsq : 3 / 4 * dist y x ^ 2 ≤ Real.cos (θ - φ y) ^ 2 := by
        have hsq_eq : (Real.sqrt 3 / 2 * dist y x) ^ 2 = 3 / 4 * dist y x ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
        have hpos_l : 0 < Real.sqrt 3 / 2 * dist y x := by have := sqrt_three_pos; positivity
        nlinarith [sq_nonneg (Real.cos (θ - φ y) - Real.sqrt 3 / 2 * dist y x)]
      have hcos_pos : 0 < Real.cos (θ - φ y) ^ 2 := by nlinarith
      rw [abs_of_nonneg (by positivity)]
      calc (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2
          = dist y x ^ 2 / (8 * Real.cos (θ - φ y) ^ 2) := by ring
        _ ≤ 1 / 6 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    · norm_num

private lemma voronoi_uncovered_eq {Nfin : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hdisj : ∀ {y₁ y₂}, y₁ ∈ Nfin → y₂ ∈ Nfin → y₁ ≠ y₂ → ∀ θ : ℝ,
      ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
         Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) :
    let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    let cutInd := fun y θ ↦ if cutArc y θ then (1 : ℝ) else 0
    let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
    ∀ θ : ℝ, uncovered θ = 1 / 6 * (1 - ∑ y ∈ Nfin, cutInd y θ) := fun θ ↦ by
  dsimp only
  by_cases hex : ∃ y₀ ∈ Nfin, Real.sqrt 3 / 2 * dist y₀ x < Real.cos (θ - φ y₀)
  · rcases hex with ⟨y₀, hy₀, hcut₀⟩
    have hunc0 : (if ∀ y ∈ Nfin, ¬ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then
        (1 / 6 : ℝ) else 0) = 0 := by
      split_ifs with h
      · exact absurd hcut₀ (h y₀ hy₀)
      · rfl
    have hsum :
        ∑ y ∈ Nfin, (if Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then (1 : ℝ) else 0) =
          1 := by
      rw [Finset.sum_eq_single_of_mem y₀ hy₀ fun y hy hyne ↦ by
        split_ifs with hc
        · exact absurd ⟨hcut₀, hc⟩ (hdisj hy₀ hy hyne.symm θ)
        · rfl]
      split_ifs; rfl
    rw [hunc0, hsum]; ring
  · push Not at hex
    have hunc : (if ∀ y ∈ Nfin, ¬ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then
        (1 / 6 : ℝ) else 0) = 1 / 6 := by
      split_ifs with h
      · rfl
      · exact False.elim (h fun y hy hc ↦ (hex y hy).not_gt hc)
    have hsum :
        ∑ y ∈ Nfin, (if Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then (1 : ℝ) else 0) =
          0 := Finset.sum_eq_zero fun y hy ↦ by
      split_ifs with hc
      · exact False.elim ((hex y hy).not_gt hc)
      · rfl
    rw [hunc, hsum]; ring

private lemma voronoi_angular_integral_ge {Nfin : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ y ∈ Nfin, 1 ≤ dist y x ∧ dist y x < 2 / Real.sqrt 3)
    (hdisj : ∀ {y₁ y₂}, y₁ ∈ Nfin → y₂ ∈ Nfin → y₁ ≠ y₂ → ∀ θ : ℝ,
      ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
         Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) :
    let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
    let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
    let totalDensity := fun θ ↦ uncovered θ + ∑ y ∈ Nfin, piece y θ
    (∀ θ, 0 ≤ totalDensity θ) ∧
    (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (totalDensity θ)) =
      ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, totalDensity θ) ∧
    Real.sqrt 3 / 2 ≤ ∫ θ in (-Real.pi)..Real.pi, totalDensity θ := by
  let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
  let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
  let cutInd := fun y θ ↦ if cutArc y θ then (1 : ℝ) else 0
  let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
  let totalDensity := fun θ ↦ uncovered θ + ∑ y ∈ Nfin, piece y θ
  have hunc_eq := voronoi_uncovered_eq hdisj
  obtain ⟨hcut_meas, hpiece_meas, hcut_bd, hpiece_bd⟩ := voronoi_cut_piece_meas_bd hsep
  have hdens_nonneg : ∀ θ, 0 ≤ totalDensity θ := fun θ ↦
    add_nonneg (by dsimp only [uncovered]; split_ifs <;> norm_num)
      (Finset.sum_nonneg fun y _ ↦ by dsimp only [piece]; split_ifs <;> positivity)
  have hunc_meas : Measurable uncovered := by
    have hfun : uncovered = fun θ ↦ 1 / 6 * (1 - ∑ y ∈ Nfin, cutInd y θ) := funext hunc_eq
    rw [hfun]
    exact measurable_const.mul
      (measurable_const.sub (Finset.measurable_sum _ fun y _ ↦ hcut_meas y))
  have hunc_bd : ∀ θ, |uncovered θ| ≤ 1 / 6 := fun θ ↦ by
    dsimp only [uncovered]; split_ifs <;> norm_num
  have hdens_bd : ∀ θ, |totalDensity θ| ≤ 1 / 6 + Nfin.card * (1 / 6) := fun θ ↦ by
    have hsum_le : ∑ y ∈ Nfin, |piece y θ| ≤ ∑ _ ∈ Nfin, (1 / 6 : ℝ) :=
      Finset.sum_le_sum fun y hy ↦ hpiece_bd y hy θ
    calc |totalDensity θ| ≤ |uncovered θ| + |∑ y ∈ Nfin, piece y θ| := abs_add_le _ _
      _ ≤ 1 / 6 + ∑ y ∈ Nfin, |piece y θ| := add_le_add (hunc_bd θ) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 1 / 6 + Nfin.card * (1 / 6) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using add_le_add_right hsum_le (1 / 6)
  have hdens_int_eq :
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (totalDensity θ)) =
        ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, totalDensity θ) := by
    have hint_on : IntegrableOn totalDensity (Set.Ioc (-Real.pi) Real.pi) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp
        (intervalIntegrable_of_bounded_measurable
          (hunc_meas.add (Finset.measurable_sum _ fun y _ ↦ hpiece_meas y)) hdens_bd)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hdens_nonneg),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.arccos (Real.sqrt 3 / 2 * dist y x)
  have hcut_eval : ∀ y ∈ Nfin,
      0 < δ y ∧ δ y ≤ Real.pi / 6 ∧
      (∫ θ in (-Real.pi)..Real.pi, piece y θ) = 1 / 6 * Real.sin (2 * δ y) ∧
      (∫ θ in (-Real.pi)..Real.pi, cutInd y θ) = 2 * δ y := fun y hy ↦
    cut_piece_integral (hsep y hy).1 (hsep y hy).2
  have hsum_cut_int : IntervalIntegrable (fun θ ↦ ∑ y ∈ Nfin, cutInd y θ) volume
      (-Real.pi) Real.pi := by
    rw [show (fun θ ↦ ∑ y ∈ Nfin, cutInd y θ) = ∑ y ∈ Nfin, cutInd y from
      funext fun θ ↦ (Finset.sum_apply θ Nfin cutInd).symm]
    exact IntervalIntegrable.sum Nfin fun y _ ↦
      intervalIntegrable_of_bounded_measurable (hcut_meas y) (hcut_bd y)
  have hsum_piece_int : IntervalIntegrable (fun θ ↦ ∑ y ∈ Nfin, piece y θ) volume
      (-Real.pi) Real.pi := by
    rw [show (fun θ ↦ ∑ y ∈ Nfin, piece y θ) = ∑ y ∈ Nfin, piece y from
      funext fun θ ↦ (Finset.sum_apply θ Nfin piece).symm]
    exact IntervalIntegrable.sum Nfin fun y hy ↦
      intervalIntegrable_of_bounded_measurable (hpiece_meas y) (hpiece_bd y hy)
  have hunc_eval : (∫ θ in (-Real.pi)..Real.pi, uncovered θ) =
      1 / 6 * (2 * Real.pi - ∑ y ∈ Nfin, 2 * δ y) := by
    rw [show uncovered = fun θ ↦ 1 / 6 * (1 - ∑ y ∈ Nfin, cutInd y θ) from funext hunc_eq,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hsum_cut_int,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_finsetSum fun y _ ↦
        intervalIntegrable_of_bounded_measurable (hcut_meas y) (hcut_bd y)]
    congr 1
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    exact congrArg (2 * Real.pi - ·) (Finset.sum_congr rfl fun y hy ↦ (hcut_eval y hy).2.2.2)
  have hunc_int_nonneg : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, uncovered θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ by
      dsimp only [uncovered]; split_ifs <;> norm_num
  have hunc_lb : Real.sqrt 3 / (4 * Real.pi) * (2 * Real.pi - ∑ y ∈ Nfin, 2 * δ y) ≤
      ∫ θ in (-Real.pi)..Real.pi, uncovered θ :=
    hunc_eval ▸ mul_le_mul_of_nonneg_right one_sixth_ge_sqrt_three_div_four_pi (by linarith)
  have hpiece_lb : ∀ y ∈ Nfin,
      Real.sqrt 3 / (4 * Real.pi) * (2 * δ y) ≤ ∫ θ in (-Real.pi)..Real.pi, piece y θ := by
    intro y hy
    rcases hcut_eval y hy with ⟨hδ₀, hδ₁, hp, _⟩
    rw [hp]
    have hsin := sin_ge_linear_on_zero_pi_div_three (u := 2 * δ y) (by linarith) (by linarith)
    calc Real.sqrt 3 / (4 * Real.pi) * (2 * δ y)
        = 1 / 6 * (3 * Real.sqrt 3 / (2 * Real.pi) * (2 * δ y)) := by ring
      _ ≤ 1 / 6 * Real.sin (2 * δ y) := mul_le_mul_of_nonneg_left hsin (by norm_num)
  have htot_lb : Real.sqrt 3 / 2 ≤ ∫ θ in (-Real.pi)..Real.pi, totalDensity θ := by
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, totalDensity θ =
        (∫ θ in (-Real.pi)..Real.pi, uncovered θ) +
          ∑ y ∈ Nfin, ∫ θ in (-Real.pi)..Real.pi, piece y θ := by
      dsimp only [totalDensity]
      rw [intervalIntegral.integral_add
        (intervalIntegrable_of_bounded_measurable hunc_meas hunc_bd) hsum_piece_int,
        intervalIntegral.integral_finsetSum fun y hy ↦
          intervalIntegrable_of_bounded_measurable (hpiece_meas y) (hpiece_bd y hy)]
    have hsum_lb := Finset.sum_le_sum hpiece_lb
    have hS1 : ∑ y ∈ Nfin, 2 * δ y = 2 * ∑ y ∈ Nfin, δ y := by rw [← Finset.mul_sum]
    have hS2 : ∑ y ∈ Nfin, Real.sqrt 3 / (4 * Real.pi) * (2 * δ y) =
        (Real.sqrt 3 / (4 * Real.pi) * 2) * ∑ y ∈ Nfin, δ y := by
      simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
    have hcombine : Real.sqrt 3 / (4 * Real.pi) * (2 * Real.pi - ∑ y ∈ Nfin, 2 * δ y) +
        ∑ y ∈ Nfin, Real.sqrt 3 / (4 * Real.pi) * (2 * δ y) = Real.sqrt 3 / 2 := by
      rw [hS1, hS2]; field_simp [Real.pi_pos.ne']; ring
    linarith
  exact ⟨hdens_nonneg, hdens_int_eq, htot_lb⟩

/-- **Thue's single-cell Voronoi area bound**: for every finite `1`-separated set `X ⊆ ℝ²` and
every `x ∈ X`, the truncated Voronoi cell `truncatedVoronoiCell X x` has area at least
`√3 / 2`. -/
theorem measure_real_truncatedVoronoiCell_ge {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) :
    Real.sqrt 3 / 2 ≤ MeasureTheory.volume.real (truncatedVoronoiCell X x) := by
  classical
  let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
  have hNfin_mem : ∀ {y}, y ∈ Nfin ↔ y ∈ X ∧ y ≠ x ∧ dist y x < 2 / Real.sqrt 3 := fun {y} ↦ by
    simp [Nfin, hX.mem_toFinset]
  obtain ⟨φ, hφ, hdisj⟩ := voronoi_neighbors_polar hX hsep hx
  obtain ⟨hrad_cut, hrad_uncut⟩ := voronoi_radial_iff hX hφ hdisj
  let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
  let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
  let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
  let totalDensity := fun θ ↦ uncovered θ + ∑ y ∈ Nfin, piece y θ
  have hlim_uncut_sq : (1 / Real.sqrt 3) ^ 2 / 2 = (1 / 6 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let S₀ : Set (ℝ × ℝ) := {p | x + planeEquiv p ∈ truncatedVoronoiCell X x}
  have hinner_eq : ∀ θ : ℝ,
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r *
        S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ)) =
      ENNReal.ofReal (totalDensity θ) := by
    intro θ
    by_cases hex : ∃ y₀ ∈ Nfin, cutArc y₀ θ
    · rcases hex with ⟨y₀, hy₀, hcut₀⟩
      have hcos_pos : 0 < Real.cos (θ - φ y₀) := by
        have hd : 0 < dist y₀ x := dist_pos.mpr (hNfin_mem.mp hy₀).2.1
        have hs := sqrt_three_pos
        exact lt_trans (by positivity : 0 < Real.sqrt 3 / 2 * dist y₀ x) hcut₀
      have hlim_nonneg : 0 ≤ dist y₀ x / (2 * Real.cos (θ - φ y₀)) := by positivity
      have hdens : totalDensity θ = (dist y₀ x / (2 * Real.cos (θ - φ y₀))) ^ 2 / 2 := by
        have hunc0 : uncovered θ = 0 := by
          dsimp only [uncovered]; split_ifs with h
          · exact absurd hcut₀ (h y₀ hy₀)
          · rfl
        have hpiece_eq : piece y₀ θ = (dist y₀ x / (2 * Real.cos (θ - φ y₀))) ^ 2 / 2 := by
          dsimp only [piece]; split_ifs; rfl
        have hsum : ∑ y ∈ Nfin, piece y θ = piece y₀ θ :=
          Finset.sum_eq_single_of_mem y₀ hy₀ fun y hy hyne ↦ by
            dsimp only [piece]; split_ifs with hc
            · exact absurd ⟨hcut₀, hc⟩ (hdisj hy₀ hy hyne.symm θ)
            · rfl
        simp only [totalDensity, hunc0, zero_add, hsum, hpiece_eq]
      rw [hdens, ← lintegral_Ioi_lt_ofReal_mul hlim_nonneg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      by_cases hmem : (r * Real.cos θ, r * Real.sin θ) ∈ S₀
      · have hlt := (hrad_cut hy₀ hcut₀ hr).mp hmem
        rw [Set.indicator_of_mem hmem]
        split_ifs
        rw [mul_one]
      · have hnot : ¬ r < dist y₀ x / (2 * Real.cos (θ - φ y₀)) :=
          fun hlt ↦ hmem ((hrad_cut hy₀ hcut₀ hr).mpr hlt)
        rw [Set.indicator_of_notMem hmem]
        split_ifs
        rw [mul_zero]
    · push Not at hex
      have hdens : totalDensity θ = 1 / 6 := by
        have hunc : uncovered θ = 1 / 6 := by dsimp only [uncovered]; split_ifs; rfl
        have hsum : ∑ y ∈ Nfin, piece y θ = 0 := Finset.sum_eq_zero fun y hy ↦ by
          dsimp only [piece]; split_ifs with hc
          · exact absurd hc (hex y hy)
          · rfl
        simp only [totalDensity, hunc, hsum, add_zero]
      rw [hdens, ← hlim_uncut_sq, ← lintegral_Ioi_lt_ofReal_mul (by positivity)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      by_cases hmem : (r * Real.cos θ, r * Real.sin θ) ∈ S₀
      · have hlt := (hrad_uncut hex hr).mp hmem
        rw [Set.indicator_of_mem hmem]
        split_ifs
        rw [mul_one]
      · have hnot : ¬ r < 1 / Real.sqrt 3 := fun hlt ↦ hmem ((hrad_uncut hex hr).mpr hlt)
        rw [Set.indicator_of_notMem hmem]
        split_ifs
        rw [mul_zero]
  have hS₀_open : IsOpen S₀ :=
    (isOpen_truncatedVoronoiCell hX x).preimage (continuous_const.add continuous_planeEquiv)
  have hS₀_meas : MeasurableSet S₀ := hS₀_open.measurableSet
  have hvol_eq : volume (truncatedVoronoiCell X x) = volume S₀ := by
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {w | x + w ∈ truncatedVoronoiCell X x}
    have h1 : volume (truncatedVoronoiCell X x) = volume S₁ :=
      ((measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) x).measure_preimage
        (isOpen_truncatedVoronoiCell hX x).measurableSet.nullMeasurableSet).symm
    have h2 : volume S₁ = volume S₀ :=
      (measurePreserving_planeEquiv.measure_preimage
        ((isOpen_truncatedVoronoiCell hX x).preimage
          (continuous_const.add continuous_id)).measurableSet.nullMeasurableSet).symm
    exact h1.trans h2
  have hlint_eq :
      volume S₀ = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (totalDensity θ) := by
    have hind : volume S₀ = ∫⁻ p : ℝ × ℝ, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) p :=
      (lintegral_indicator_one hS₀_meas).symm
    rw [hind, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
    have hmeas_int : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarCoord.symm p) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (((measurable_indicator_const_iff 1).mpr hS₀_meas).comp
          continuous_polarCoord_symm.measurable)
    simp_rw [smul_eq_mul]
    rw [setLIntegral_prod_symm _ hmeas_int.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simpa [polarCoord_symm_apply] using hinner_eq θ
  obtain ⟨_, hdens_int_eq, htot_lb⟩ := voronoi_angular_integral_ge
    (fun y hy ↦ ⟨hsep y (hNfin_mem.mp hy).1 x hx (hNfin_mem.mp hy).2.1, (hNfin_mem.mp hy).2.2⟩)
    hdisj
  have hvol_bound : ENNReal.ofReal (Real.sqrt 3 / 2) ≤ volume (truncatedVoronoiCell X x) := by
    rw [hvol_eq, hlint_eq, hdens_int_eq]
    exact ENNReal.ofReal_le_ofReal htot_lb
  have hfin : volume (truncatedVoronoiCell X x) < ⊤ :=
    (measure_mono fun _ hz ↦ (mem_truncatedVoronoiCell_iff.mp hz).1).trans_lt measure_ball_lt_top
  rw [MeasureTheory.measureReal_def]
  have hr := ENNReal.toReal_mono hfin.ne hvol_bound
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt 3 / 2)] using hr

end TruncatedVoronoi

end OMA.A342843PackingDensity

namespace OMA.A342843PackingDensity

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Pointwise Real Topology

private abbrev E := EuclideanSpace ℝ (Fin 2)

private def dot (x y : E) : ℝ := x 0 * y 0 + x 1 * y 1

private theorem dist_sq (x y : E) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem dot_le_dist (u x y : E) (hu : dot u u = 1) :
    dot u x - dot u y ≤ dist x y := by
  have he : (dot u x - dot u y)^2 +
      (u 0 * (x 1 - y 1) - u 1 * (x 0 - y 0))^2 = dot u u * dist x y ^ 2 := by
    rw [dist_sq]
    unfold dot
    ring
  rw [hu, one_mul] at he
  have hsq : (dot u x - dot u y)^2 ≤ dist x y ^ 2 := by
    nlinarith only [he, sq_nonneg (u 0 * (x 1 - y 1) - u 1 * (x 0 - y 0))]
  rw [← sq_abs] at hsq
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq)

/-- Reflection in the line with unit normal u and offset t. -/
private def mirror (u : E) (t : ℝ) (x : E) : E :=
  x + (2 * (t - dot u x)) • u

private theorem dot_mirror (u x : E) (t : ℝ) (hu : dot u u = 1) :
    dot u (mirror u t x) = 2*t - dot u x := by
  unfold mirror dot at *
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (2 * (t - (u 0 * x 0 + u 1 * x 1))) * hu

private theorem mirror_sep_center {u x y : E} {t : ℝ} (hu : dot u u = 1)
    (hx : dot u x ≤ t - 1/2) (hy : dot u y ≤ t - 1/2) :
    1 ≤ dist (mirror u t x) y := by
  have h := dot_le_dist u (mirror u t x) y hu
  rw [dot_mirror u x t hu] at h
  linarith

private theorem mirror_sep_mirror {u v x : E} {t : ℝ}
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v ≤ 1/2)
    (hx : dot u x ≤ t - 1/2) (hy : dot v x ≤ t - 1/2) :
    1 ≤ dist (mirror u t x) (mirror v t x) := by
  let a := 2 * (t - dot u x)
  let b := 2 * (t - dot v x)
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hsq : dist (mirror u t x) (mirror v t x)^2 =
      a^2 + b^2 - 2*a*b*dot u v := by
    change dist (x + a • u) (x + b • v)^2 = _
    rw [dist_sq]
    unfold dot at *
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a^2 * hu + b^2 * hv
  have hab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha hb
  have hbound := mul_le_mul_of_nonneg_left huv
    (by positivity : 0 ≤ 2*a*b)
  apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
  rw [hsq]
  norm_num
  nlinarith only [hab, hbound, sq_nonneg (a-b)]

private theorem closer_implies_inside {u x z : E} {t : ℝ} (hu : dot u u = 1)
    (hx : dot u x ≤ t - 1/2) (hz : dist z x < dist z (mirror u t x)) :
    dot u z < t := by
  let a := 2*(t-dot u x)
  have ha : 0 < 2*a := by dsimp [a]; linarith
  have he : dist z (mirror u t x)^2 - dist z x ^2 = (2*a)*(t-dot u z) := by
    change dist z (x + a • u)^2 - dist z x^2 = _
    rw [dist_sq, dist_sq]
    dsimp only [a]
    unfold dot at *
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (2 * (t - (u 0 * x 0 + u 1 * x 1)))^2 * hu
  have hs : 0 < (2*a)*(t-dot u z) := by
    rw [← he]
    exact sub_pos.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hz)
  exact sub_pos.mp ((mul_pos_iff_of_pos_left ha).mp hs)

private def augmented {n s : ℕ} (u : Fin s → E) (t : ℝ)
    (c : Fin n → E) (i : Fin n) : Set E :=
  Set.range c ∪ Set.range (fun j => mirror (u j) t (c i))

private theorem augmented_sep {n s : ℕ} (u : Fin s → E) (t : ℝ)
    (c : Fin n → E) (hunit : ∀ i, dot (u i) (u i) = 1)
    (hangle : ∀ i j, i ≠ j → dot (u i) (u j) ≤ 1/2)
    (hin : ∀ i j, dot (u j) (c i) ≤ t - 1/2)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (c i) (c j)) (i : Fin n) :
    ∀ x ∈ augmented u t c i, ∀ y ∈ augmented u t c i, x ≠ y → 1 ≤ dist x y := by
  intro x hx y hy hne
  rcases hx with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> rcases hy with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact hsep j k (fun h => hne (congrArg c h))
  · rw [dist_comm]
    exact mirror_sep_center (hunit k) (hin i k) (hin j k)
  · exact mirror_sep_center (hunit j) (hin i j) (hin k j)
  · exact mirror_sep_mirror (hunit j) (hunit k)
      (hangle j k (fun h => hne (congrArg (fun l => mirror (u l) t (c i)) h)))
      (hin i j) (hin i k)

/-- Each truncated Voronoi cell includes reflections of its own center.
Different cells are disjoint because each still sees all the original centers. -/
private theorem packing_volume_bound {n s : ℕ} (u : Fin s → E) (t : ℝ)
    (c : Fin n → E) (hunit : ∀ i, dot (u i) (u i) = 1)
    (hangle : ∀ i j, i ≠ j → dot (u i) (u j) ≤ 1/2)
    (hin : ∀ i j, dot (u j) (c i) ≤ t - 1/2)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (c i) (c j))
    (R : Set E) (hR : ∀ z, (∀ j, dot (u j) z < t) → z ∈ R)
    (A : ℝ) (hA : 0 ≤ A) (hvol : volume R = ENNReal.ofReal A) :
    (n : ℝ) * (Real.sqrt 3 / 2) ≤ A := by
  let S (i : Fin n) := truncatedVoronoiCell (augmented u t c i) (c i)
  have hX (i : Fin n) : (augmented u t c i).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  have hSm (i : Fin n) : MeasurableSet (S i) :=
    (isOpen_truncatedVoronoiCell (hX i) _).measurableSet
  have hc (i j : Fin n) : c j ∈ augmented u t c i := Or.inl ⟨j, rfl⟩
  have hS (i : Fin n) : S i ⊆ R := by
    intro z hz
    apply hR
    intro j
    have hm : mirror (u j) t (c i) ∈ augmented u t c i := Or.inr ⟨j, rfl⟩
    have hne : mirror (u j) t (c i) ≠ c i := by
      intro he
      have hh := mirror_sep_center (hunit j) (hin i j) (hin i j)
      rw [he, dist_self] at hh
      norm_num at hh
    exact closer_implies_inside (hunit j) (hin i j)
      ((mem_truncatedVoronoiCell_iff.mp hz).2 _ hm hne)
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have he : c i ≠ c j := by
      intro h
      have hh := hsep i j hij
      rw [h, dist_self] at hh
      norm_num at hh
    have hi := (mem_truncatedVoronoiCell_iff.mp hzi).2 _ (hc i j) he.symm
    have hj := (mem_truncatedVoronoiCell_iff.mp hzj).2 _ (hc j i) he
    exact hi.not_ge hj.le
  have hsum : ∑ i : Fin n, volume (S i) ≤ volume R := by
    rw [← measure_biUnion_finset hdisj (fun i _ => hSm i)]
    exact measure_mono (Set.iUnion_subset fun i => Set.iUnion_subset fun _ => hS i)
  have hft : volume R ≠ ⊤ := by simp [hvol]
  have hfin (i : Fin n) : volume (S i) ≠ ⊤ := ne_top_of_le_ne_top hft (measure_mono (hS i))
  have hre : ∑ i, volume.real (S i) ≤ A := by
    simp only [MeasureTheory.measureReal_def]
    rw [← ENNReal.toReal_sum (fun i _ => hfin i), ← ENNReal.toReal_ofReal hA, ← hvol]
    exact ENNReal.toReal_mono hft hsum
  calc
    (n : ℝ) * (Real.sqrt 3 / 2) = ∑ _ : Fin n, Real.sqrt 3 / 2 := by simp
    _ ≤ ∑ i, volume.real (S i) := Finset.sum_le_sum fun i _ =>
      measure_real_truncatedVoronoiCell_ge (hX i)
        (augmented_sep u t c hunit hangle hin hsep i) (hc i i)
    _ ≤ A := hre

end OMA.A342843PackingDensity

namespace OMA.A342843PackingDensity

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Pointwise Real Topology


/-- The same planar region in the product and Euclidean-space coordinates. -/
private noncomputable def strip (a b : ℝ) (f : ℝ → ℝ) : Set E :=
  planeEquiv.symm ⁻¹' regionBetween (fun x => -f x) f (Set.Ioo a b)

private theorem planeEquiv_symm_apply (z : E) :
    planeEquiv.symm z = (z 0, z 1) := by
  apply planeEquiv.injective
  rw [MeasurableEquiv.apply_symm_apply, planeEquiv_apply]
  ext i; fin_cases i <;> rfl

private theorem mem_strip {a b : ℝ} {f : ℝ → ℝ} {z : E} :
    z ∈ strip a b f ↔ a < z 0 ∧ z 0 < b ∧ -f (z 0) < z 1 ∧ z 1 < f (z 0) := by
  unfold strip
  rw [Set.mem_preimage, planeEquiv_symm_apply]
  unfold regionBetween
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  tauto

private theorem volume_strip {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) :
    volume (strip a b f) = ENNReal.ofReal (∫ x in a..b, 2 * f x) := by
  have hm := MeasurePreserving.symm planeEquiv measurePreserving_planeEquiv
  unfold strip
  have hmeas : MeasurableSet (regionBetween (fun x => -f x) f (Set.Ioo a b)) :=
    measurableSet_regionBetween hf.neg.measurable hf.measurable measurableSet_Ioo
  rw [hm.measure_preimage hmeas.nullMeasurableSet]
  have hi : IntegrableOn f (Set.Ioo a b) volume :=
    hf.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hj : IntegrableOn (fun x => -f x) (Set.Ioo a b) volume :=
    hf.neg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  change (volume : Measure ℝ).prod volume (regionBetween (fun x => -f x) f (Set.Ioo a b)) = _
  rw [volume_regionBetween_eq_integral hj hi measurableSet_Ioo (fun x hx => by
    have := hpos x hx
    linarith)]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp; ring

private noncomputable def triTop (t x : ℝ) : ℝ := (2*t-x)/Real.sqrt 3

private noncomputable def hexTop (t x : ℝ) : ℝ := (2*t-|x|)/Real.sqrt 3

private theorem integral_sub_id (a b A : ℝ) :
    (∫ x in a..b, A - x) = (b-a)*A - (b^2-a^2)/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ => A) (g := fun x => x)
      (continuous_const.intervalIntegrable a b) (continuous_id.intervalIntegrable a b),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]

private theorem tri_area (t : ℝ) (ht : 0 ≤ t) :
    volume (strip (-t) (2*t) (triTop t)) = ENNReal.ofReal (3*Real.sqrt 3*t^2) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  rw [volume_strip (by linarith) (by unfold triTop; fun_prop)]
  · congr 1
    calc
      (∫ x in -t..2*t, 2 * triTop t x) =
          ∫ x in -t..2*t, (2/Real.sqrt 3) * (2*t-x) := by
            apply intervalIntegral.integral_congr
            intro x _; unfold triTop; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_sub_id]
        field_simp [hs.ne']
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
          mul_assoc (Real.sqrt 3) (Real.sqrt 3) (t^2)]
  · intro x hx
    exact div_nonneg (sub_nonneg.mpr hx.2.le) hs.le

private theorem integral_sub_abs (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in -t..t, 2*t - |x|) = 3*t^2 := by
  have hcont : Continuous fun x : ℝ => 2*t - |x| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-t) 0) (hcont.intervalIntegrable 0 t)]
  have hleft : (∫ x in -t..0, 2*t - |x|) = ∫ x in -t..0, 2*t+x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    change 2*t - |x| = 2*t + x
    rw [abs_of_nonpos hx.2]; ring
  have hright : (∫ x in 0..t, 2*t - |x|) = ∫ x in 0..t, 2*t-x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    change 2*t - |x| = 2*t - x
    rw [abs_of_nonneg hx.1]
  rw [hleft, hright, integral_sub_id, intervalIntegral.integral_add (f := fun _ => 2*t) (g := fun x => x)
    (continuous_const.intervalIntegrable (-t) 0) (continuous_id.intervalIntegrable (-t) 0),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem hex_area (t : ℝ) (ht : 0 ≤ t) :
    volume (strip (-t) t (hexTop t)) = ENNReal.ofReal (2*Real.sqrt 3*t^2) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  rw [volume_strip (by linarith) (by unfold hexTop; fun_prop)]
  · congr 1
    calc
      (∫ x in -t..t, 2 * hexTop t x) =
          ∫ x in -t..t, (2/Real.sqrt 3) * (2*t-|x|) := by
            apply intervalIntegral.integral_congr
            intro x _; unfold hexTop; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_sub_abs t ht]
        field_simp [hs.ne']
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
          mul_assoc (Real.sqrt 3) (Real.sqrt 3) (t^2)]
  · intro x hx
    have h := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    exact div_nonneg (sub_nonneg.mpr (h.trans (by linarith))) hs.le

end OMA.A342843PackingDensity

namespace OMA.A342843PackingDensity

open Filter MeasureTheory Metric Set
open OMA.S_oeis_a342843
open scoped ENNReal Matrix Pointwise Real Topology

private noncomputable abbrev Sqrt3 : ℝ := Real.sqrt 3

private theorem sq_Sqrt3 : Sqrt3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private noncomputable def pt (p : Point) : E := WithLp.toLp 2 ![p.1, p.2]

@[simp] private theorem pt_zero (p : Point) : pt p 0 = p.1 := rfl
@[simp] private theorem pt_one (p : Point) : pt p 1 = p.2 := rfl

private def orient (flip : Bool) (p : Point) : Point :=
  if flip then (p.2, p.1) else p

private noncomputable def normal3 : Fin 3 → E :=
  ![pt (-1, 0), pt (1/2, Sqrt3/2), pt (1/2, -Sqrt3/2)]

private noncomputable def normal6 : Fin 6 → E :=
  ![pt (-1, 0), pt (1/2, Sqrt3/2), pt (1/2, -Sqrt3/2),
    pt (1, 0), pt (-1/2, -Sqrt3/2), pt (-1/2, Sqrt3/2)]

private theorem normal3_unit (i : Fin 3) : dot (normal3 i) (normal3 i) = 1 := by
  fin_cases i <;> norm_num [normal3, dot] <;> nlinarith only [sq_Sqrt3]

private theorem normal6_unit (i : Fin 6) : dot (normal6 i) (normal6 i) = 1 := by
  fin_cases i <;> norm_num [normal6, dot] <;> nlinarith only [sq_Sqrt3]

private theorem normal3_sep (i j : Fin 3) (hne : i ≠ j) :
    dot (normal3 i) (normal3 j) ≤ 1/2 := by
  fin_cases i <;> fin_cases j <;> norm_num [normal3, dot] at * <;> nlinarith only [sq_Sqrt3]

private theorem normal6_sep (i j : Fin 6) (hne : i ≠ j) :
    dot (normal6 i) (normal6 j) ≤ 1/2 := by
  fin_cases i <;> fin_cases j <;> norm_num [normal6, dot] at * <;> nlinarith only [sq_Sqrt3]

private noncomputable def vertex3 : Fin 3 → Point :=
  ![(1,0), (-(1/2),Sqrt3/2), (-(1/2),-(Sqrt3/2))]

/-- Hexagon vertices in the coordinates with the axes exchanged. -/
private noncomputable def vertex6 : Fin 6 → Point :=
  ![(0,1), (Sqrt3/2,1/2), (Sqrt3/2,-(1/2)), (0,-1),
    (-(Sqrt3/2),-(1/2)), (-(Sqrt3/2),1/2)]

private theorem true_vertex3 (i : Fin 3) : vertex 3 i = vertex3 i := by
  fin_cases i
  · norm_num [vertex, vertex3]
  · change (Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 3),
      Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / 3)) = _
    rw [Nat.cast_one, show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    rfl
  · change (Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 3),
      Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / 3)) = _
    rw [Nat.cast_ofNat, show 2 * Real.pi * 2 / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    rfl

private theorem true_vertex6 (i : Fin 6) : orient true (vertex 6 i) = vertex6 i := by
  fin_cases i
  · norm_num [vertex, orient, vertex6]
  · change (Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / 6),
      Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 6)) = _
    rw [Nat.cast_one, show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    rfl
  · change (Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / 6),
      Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 6)) = _
    rw [Nat.cast_ofNat, show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    rfl
  · change (Real.sin (2 * Real.pi * ((3 : ℕ) : ℝ) / 6),
      Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / 6)) = _
    rw [Nat.cast_ofNat, show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.sin_pi, Real.cos_pi]
    rfl
  · change (Real.sin (2 * Real.pi * ((4 : ℕ) : ℝ) / 6),
      Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / 6)) = _
    rw [Nat.cast_ofNat, show 2 * Real.pi * 4 / 6 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.sin_two_pi_sub, Real.cos_two_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    rfl
  · change (Real.sin (2 * Real.pi * ((5 : ℕ) : ℝ) / 6),
      Real.cos (2 * Real.pi * ((5 : ℕ) : ℝ) / 6)) = _
    rw [Nat.cast_ofNat, show 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.cos_two_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    rfl

private theorem vertex3_support (i j : Fin 3) :
    dot (normal3 i) (pt (orient false (vertex 3 j))) ≤ 1/2 := by
  rw [true_vertex3]
  fin_cases i <;> fin_cases j <;> norm_num [normal3, vertex3, orient, dot] <;>
    nlinarith only [sq_Sqrt3]

private theorem vertex6_support (i j : Fin 6) :
    dot (normal6 i) (pt (orient true (vertex 6 j))) ≤ Sqrt3/2 := by
  rw [true_vertex6]
  have hs : 0 ≤ Sqrt3 := Real.sqrt_nonneg _
  fin_cases i <;> fin_cases j <;> norm_num [normal6, vertex6, dot] <;>
    nlinarith only [hs]

private noncomputable def support (flip : Bool) (u : E) (p : Point) : ℝ :=
  dot u (pt (orient flip p))

private theorem support_smul_add (flip : Bool) (u : E) (x y : Point) (a b : ℝ) :
    support flip u (a • x + b • y) = a * support flip u x + b * support flip u y := by
  cases flip <;> simp [support, orient, dot, smul_eq_mul] <;> ring

private theorem support_container {m : ℕ} (hm : m ≠ 0) (flip : Bool) (u : E) (a : ℝ)
    (hv : ∀ i : Fin m, support flip u (vertex m i) ≤ a) :
    ∀ p ∈ container m, support flip u p ≤ a := by
  let H : Set Point := {p | support flip u p ≤ a}
  have hh : Convex ℝ H := by
    intro x hx y hy d e hd he hde
    change support flip u x ≤ a at hx
    change support flip u y ≤ a at hy
    change support flip u (d • x + e • y) ≤ a
    rw [support_smul_add]
    calc
      _ ≤ d*a + e*a := add_le_add (mul_le_mul_of_nonneg_left hx hd)
        (mul_le_mul_of_nonneg_left hy he)
      _ = a := by rw [← add_mul, hde, one_mul]
  have hs : Set.range (vertex m) ⊆ H := by
    rintro _ ⟨i,rfl⟩
    exact hv i
  rw [container, if_neg hm]
  exact fun _ hp => convexHull_min hs hh hp

/-- Move a center through its radius in the normal direction to get the margin
from each supporting line. -/
private theorem center_support {m n : ℕ} {r : ℝ} {c : Fin n → Point}
    (hp : IsPacking m r c) (hm : m ≠ 0) (flip : Bool) (u : E) (a : ℝ)
    (hu : dot u u = 1) (hv : ∀ i : Fin m, support flip u (vertex m i) ≤ a) (i : Fin n) :
    support flip u (c i) + r ≤ a := by
  let v : Point := orient flip (u 0, u 1)
  have he : distSq (c i + r • v) (c i) = r^2 := by
    unfold distSq dot at *
    cases flip <;> simp only [v, orient, Bool.false_eq_true, if_false, if_true,
       Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      linear_combination r^2 * hu
  have hh : support flip u (c i + r • v) = support flip u (c i) + r := by
    have hu' : support flip u v = 1 := by
      cases flip <;> simpa [support, v, orient, dot] using hu
    have h := support_smul_add flip u (c i) v 1 r
    simpa [hu'] using h
  have hmem := hp.2.1 i (c i + r • v) he.le
  exact hh ▸ support_container hm _ _ _ hv _ hmem

private noncomputable def scaled (flip : Bool) (r : ℝ) (p : Point) : E :=
  (2*r)⁻¹ • pt (orient flip p)

private theorem scaled_support {m n : ℕ} {r : ℝ} {c : Fin n → Point}
    (hp : IsPacking m r c) (hm : m ≠ 0) (flip : Bool) (u : E) (a : ℝ)
    (hu : dot u u = 1) (hv : ∀ i : Fin m, support flip u (vertex m i) ≤ a) (i : Fin n) :
    dot u (scaled flip r (c i)) ≤ a/(2*r) - 1/2 := by
  have hr := hp.1
  have hr2 : 0 < 2*r := by positivity
  have he : dot u (scaled flip r (c i)) = support flip u (c i) / (2*r) := by
    unfold scaled support dot
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he, show a/(2*r) - 1/2 = (a-r)/(2*r) by field_simp]
  exact (div_le_div_iff_of_pos_right hr2).mpr (le_sub_iff_add_le.mpr
    (center_support hp hm flip u a hu hv i))

private theorem scaled_sep {m n : ℕ} {r : ℝ} {c : Fin n → Point}
    (hp : IsPacking m r c) (flip : Bool) (i j : Fin n) (hne : i ≠ j) :
    1 ≤ dist (scaled flip r (c i)) (scaled flip r (c j)) := by
  have hr := hp.1
  have hr2 : 0 < 2*r := by positivity
  have he : dist (pt (orient flip (c i))) (pt (orient flip (c j)))^2 = distSq (c i) (c j) := by
    rw [dist_sq]
    cases flip <;> simp [orient, distSq, add_comm]
  have hd : 2*r ≤ dist (pt (orient flip (c i))) (pt (orient flip (c j))) := by
    apply (sq_le_sq₀ hr2.le dist_nonneg).mp
    rw [he]
    nlinarith only [hp.2.2 i j hne]
  rw [scaled, scaled, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr2)]
  calc
    (1 : ℝ) = (2*r)⁻¹ * (2*r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hr2.le)

private theorem tri_strip_member (z : E) (t : ℝ)
    (h : ∀ j, dot (normal3 j) z < t) : z ∈ strip (-t) (2*t) (triTop t) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change (-1 : ℝ) * z 0 + 0 * z 1 < t at h0
  change (1/2 : ℝ) * z 0 + (Sqrt3/2) * z 1 < t at h1
  change (1/2 : ℝ) * z 0 + (-Sqrt3/2) * z 1 < t at h2
  have hs : 0 < Sqrt3 := by positivity
  rw [mem_strip]
  unfold triTop
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [← neg_div, div_lt_iff₀ hs]
    linarith
  · rw [lt_div_iff₀ hs]
    linarith

private theorem hex_strip_member (z : E) (t : ℝ)
    (h : ∀ j, dot (normal6 j) z < t) : z ∈ strip (-t) t (hexTop t) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  change (-1 : ℝ) * z 0 + 0 * z 1 < t at h0
  change (1/2 : ℝ) * z 0 + (Sqrt3/2) * z 1 < t at h1
  change (1/2 : ℝ) * z 0 + (-Sqrt3/2) * z 1 < t at h2
  change (1 : ℝ) * z 0 + 0 * z 1 < t at h3
  change (-1/2 : ℝ) * z 0 + (-Sqrt3/2) * z 1 < t at h4
  change (-1/2 : ℝ) * z 0 + (Sqrt3/2) * z 1 < t at h5
  have hs : 0 < Sqrt3 := by positivity
  rw [mem_strip]
  unfold hexTop
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [← neg_div, div_lt_iff₀ hs]
    rcases le_total 0 (z 0) with hz | hz
    · rw [abs_of_nonneg hz]; linarith
    · rw [abs_of_nonpos hz]; linarith
  · rw [lt_div_iff₀ hs]
    rcases le_total 0 (z 0) with hz | hz
    · rw [abs_of_nonneg hz]; linarith
    · rw [abs_of_nonpos hz]; linarith

private theorem density_of_volume {n m : ℕ} {r : ℝ} (hr : 0 < r)
    (ha : 0 < containerArea m)
    (h : (n : ℝ) * (Sqrt3/2) ≤ containerArea m / (4*r^2)) :
    density n m r ≤ Sqrt3 * Real.pi / 6 := by
  have hs : 0 < Sqrt3 := by positivity
  have hr2 : 0 < 4*r^2 := by positivity
  have h1 := (le_div_iff₀ hr2).mp h
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Sqrt3 * Real.pi)
  unfold density
  apply (div_le_iff₀ ha).mpr
  nlinarith [sq_Sqrt3, congrArg (fun x : ℝ => x * ((n : ℝ) * Real.pi * r^2)) sq_Sqrt3]

private theorem density_three {n : ℕ} {r : ℝ} {c : Fin n → Point}
    (hp : IsPacking 3 r c) : density n 3 r ≤ Sqrt3 * Real.pi / 6 := by
  have hr := hp.1
  let t : ℝ := (1/2)/(2*r)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hvol := packing_volume_bound normal3 t (fun i => scaled false r (c i))
    normal3_unit normal3_sep
    (fun i j => scaled_support hp (by decide) false (normal3 j) (1/2)
      (normal3_unit j) (fun k => vertex3_support j k) i)
    (scaled_sep hp false) _ (fun z hz => tri_strip_member z t hz) _
    (by positivity) (tri_area t ht)
  have ha : containerArea 3 = 3*Sqrt3/4 := by
    unfold containerArea
    norm_num
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    ring
  apply density_of_volume hr (by rw [ha]; positivity)
  rw [ha]
  convert hvol using 1
  dsimp [t]
  field_simp
  ring

private theorem density_six {n : ℕ} {r : ℝ} {c : Fin n → Point}
    (hp : IsPacking 6 r c) : density n 6 r ≤ Sqrt3 * Real.pi / 6 := by
  have hr := hp.1
  let t : ℝ := (Sqrt3/2)/(2*r)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hvol := packing_volume_bound normal6 t (fun i => scaled true r (c i))
    normal6_unit normal6_sep
    (fun i j => scaled_support hp (by decide) true (normal6 j) (Sqrt3/2)
      (normal6_unit j) (fun k => vertex6_support j k) i)
    (scaled_sep hp true) _ (fun z hz => hex_strip_member z t hz) _
    (by positivity) (hex_area t ht)
  have ha : containerArea 6 = 3*Sqrt3/2 := by
    unfold containerArea
    norm_num
    rw [show 2*Real.pi/6 = Real.pi/3 by ring, Real.sin_pi_div_three]
    ring
  apply density_of_volume hr (by rw [ha]; positivity)
  rw [ha]
  convert hvol using 1
  dsimp [t]
  field_simp
  nlinarith [sq_Sqrt3, congrArg (fun x : ℝ => x*Sqrt3) sq_Sqrt3]

end OMA.A342843PackingDensity

theorem OMA.solution : OMA.R_oeis_a342843_R1.H3 := by
  intro n m hm r c hp
  rcases hm with rfl | rfl
  · exact OMA.A342843PackingDensity.density_three hp
  · exact OMA.A342843PackingDensity.density_six hp
