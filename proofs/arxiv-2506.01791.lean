import OMAStatements.S_arxiv_2506_01791

open scoped RealInnerProductSpace
open OMA.S_arxiv_2506_01791

private noncomputable def first (x : ℝ) : ℝ := x ^ 2 / 2 + 2 * (max (x - 8) 0) ^ 2

private noncomputable def second (x : ℝ) : ℝ := x ^ 2 - (29 / 20) * (max (-x) 0) ^ 2

private theorem hingeSupport (x y : ℝ) :
    (max x 0) ^ 2 + 2 * max x 0 * (y - x) ≤ (max y 0) ^ 2 := by
  rcases le_total x 0 with hx | hx
  · simp [max_eq_right hx]
  · rcases le_total y 0 with hy | hy
    · rw [max_eq_left hx, max_eq_right hy]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hy, sq_nonneg x]
    · rw [max_eq_left hx, max_eq_left hy]
      nlinarith [sq_nonneg (y - x)]

private theorem hingeConvex (a b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (max (a * x + b) 0) ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  dsimp only [smul_eq_mul]
  let z := u * x + v * y
  change (max (a * z + b) 0) ^ 2 ≤
    u * (max (a * x + b) 0) ^ 2 + v * (max (a * y + b) 0) ^ 2
  have hx := mul_le_mul_of_nonneg_left (hingeSupport (a * z + b) (a * x + b)) hu
  have hy := mul_le_mul_of_nonneg_left (hingeSupport (a * z + b) (a * y + b)) hv
  have hz : u * (a * x + b - (a * z + b)) + v * (a * y + b - (a * z + b)) = 0 := by
    have hzDef : z = u * x + v * y := rfl
    linear_combination -(a * z) * huv - a * hzDef
  linear_combination hx + hy - (max (a * z + b) 0) ^ 2 * huv -
    2 * max (a * z + b) 0 * hz

private theorem firstSubgradient (x : ℝ) :
    subgradient first 1 x (x + 4 * max (x - 8) 0) := by
  intro y
  have h := hingeSupport (x - 8) (y - 8)
  simp only [first, Real.inner_apply, Real.norm_eq_abs, sq_abs]
  nlinarith

private theorem squares (x : ℝ) :
    (max x 0) ^ 2 + (max (-x) 0) ^ 2 = x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring

private theorem secondSubgradient (x : ℝ) :
    subgradient second (-9 / 10) x (-9 / 10 * x + 29 / 10 * max x 0) := by
  intro y
  have h := hingeSupport x y
  simp only [second, Real.inner_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [squares x, squares y]

private theorem firstCurvature : curvature first 1 ⊤ := by
  refine ⟨?_, ?_, by simp⟩
  · unfold first
    exact (by fun_prop : Continuous _).lowerSemicontinuous
  · have h := (hingeConvex 1 (-8)).smul (show 0 ≤ (2 : ℝ) by norm_num)
    refine Eq.mpr (congrArg (ConvexOn ℝ Set.univ) (?_ : _ = _)) h
    ext x
    simp only [first, Real.norm_eq_abs, sq_abs, one_mul, smul_eq_mul]
    ring_nf

private theorem secondCurvature : curvature second (-9 / 10) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold second
    exact (by fun_prop : Continuous _).lowerSemicontinuous
  · have h := (hingeConvex 1 0).smul (show 0 ≤ (29 / 20 : ℝ) by norm_num)
    refine Eq.mpr (congrArg (ConvexOn ℝ Set.univ) (?_ : _ = _)) h
    ext x
    simp only [second, Real.norm_eq_abs, sq_abs, one_mul, add_zero,
      smul_eq_mul]
    nlinarith [squares x]
  · intro l hl
    have hl' : (2 : ℝ) = l := WithTop.coe_inj.mp (by exact hl)
    subst l
    have h := (hingeConvex (-1) 0).smul (show 0 ≤ (29 / 20 : ℝ) by norm_num)
    refine Eq.mpr (congrArg (ConvexOn ℝ Set.univ) (?_ : _ = _)) h
    ext x
    simp only [second, Real.norm_eq_abs, sq_abs, neg_one_mul, add_zero,
      smul_eq_mul]
    ring

private theorem data : assumptions first second 1 (-9 / 10) ⊤ 2 := by
  refine ⟨by norm_num, by simp, ?_, firstCurvature, secondCurvature,
    ⟨0, _, firstSubgradient 0⟩, ?_, ?_, ?_⟩
  · change ((-9 / 10 : ℝ) : WithTop ℝ) < ((2 : ℝ) : WithTop ℝ)
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  · intro x _
    exact ⟨_, secondSubgradient x⟩
  · intro g _
    by_cases h : g ≤ 8
    · refine ⟨g, ?_⟩
      convert firstSubgradient g using 2
      rw [max_eq_right (sub_nonpos.mpr h)]
      ring
    · let x : ℝ := (g + 32) / 5
      have hx : 0 ≤ x - 8 := by dsimp [x]; linarith
      refine ⟨x, ?_⟩
      convert firstSubgradient x using 2
      rw [max_eq_left hx]
      dsimp [x]
      ring
  · refine ⟨-64, ?_⟩
    rintro _ ⟨x, rfl⟩
    change -64 ≤ first x - second x
    rcases le_total x 0 with hx | hx
    · have hx' : x - 8 ≤ 0 := by linarith
      rw [first, second, max_eq_right hx', max_eq_left (neg_nonneg.mpr hx)]
      nlinarith [sq_nonneg x]
    · rw [first, second, max_eq_right (neg_nonpos.mpr hx)]
      have h : x ≤ max (x - 8) 0 + 8 := by linarith [le_max_left (x - 8) 0]
      have hm : 0 ≤ max (x - 8) 0 := le_max_right _ _
      nlinarith [mul_nonneg (show 0 ≤ max (x - 8) 0 + 8 - x by linarith)
        (show 0 ≤ max (x - 8) 0 + 8 + x by linarith), sq_nonneg (max (x - 8) 0 - 8)]

private noncomputable def iterates : Fin 4 → ℝ := ![1, 2, 4, 8]

private theorem trajectory : dca (N := 2) first second 1 (-9 / 10) iterates := by
  refine ⟨⟨_, firstSubgradient (iterates 0)⟩, ?_⟩
  intro k
  refine ⟨2 * iterates k.castSucc, ?_, ?_⟩
  · convert secondSubgradient (iterates k.castSucc) using 2
    fin_cases k
    · change 2 * 1 = -9 / 10 * 1 + 29 / 10 * max (1 : ℝ) 0
      norm_num
    · change 2 * 2 = -9 / 10 * 2 + 29 / 10 * max (2 : ℝ) 0
      norm_num
    · change 2 * 4 = -9 / 10 * 4 + 29 / 10 * max (4 : ℝ) 0
      norm_num
  · convert firstSubgradient (iterates k.succ) using 2
    fin_cases k
    · change 2 * 1 = 2 + 4 * max (2 - 8 : ℝ) 0
      norm_num
    · change 2 * 2 = 4 + 4 * max (4 - 8 : ℝ) 0
      norm_num
    · change 2 * 4 = 8 + 4 * max (8 - 8 : ℝ) 0
      norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2506_01791.main) := by
  intro main
  have h := (main first second 1 (-9 / 10) ⊤ 2 iterates
    (by norm_num) (by norm_num) data trajectory).1 2 rfl
    (by norm_num) (by norm_num) (by norm_num)
  have hStep : 0 ≤ bestStep (N := 2) iterates := by
    apply Finset.le_inf'
    intro k _
    exact sq_nonneg _
  have hGap : (0 : ℝ) < (first - second) (iterates 0) -
      (first - second) (iterates (Fin.last 3)) := by
    norm_num [iterates, Fin.last, first, second, max_def]
  have hDen :
      1 + (-9 / 10 : ℝ) / 1 +
        min (rate 2 (2 / 1) ((-9 / 10) / 1)) (geom 2 ((-9 / 10) / 1)) < 0 := by
    norm_num [rate, geom, Finset.sum_range_succ, max_def, min_def]
  exact (not_lt_of_ge (le_trans (by positivity : 0 ≤ (1 : ℝ) / 2 * bestStep iterates) h))
    (div_neg_of_pos_of_neg hGap hDen)
