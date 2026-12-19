import OMAStatements.S_mo_368145

namespace OMA.S_mo_368145

open Set

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkE (a b : ℝ) : E :=
  a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ)

@[simp]
private lemma mkE_apply_zero (a b : ℝ) : mkE a b 0 = a := by
  simp [mkE]

@[simp]
private lemma mkE_apply_one (a b : ℝ) : mkE a b 1 = b := by
  simp [mkE]

private lemma eq_mkE (v : E) : v = mkE (v 0) (v 1) := by
  ext i
  fin_cases i <;> simp

private lemma norm_sq_eq (v : E) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_eq (u v : E) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

private noncomputable def ALin : E →ₗ[ℝ] E where
  toFun v := mkE (2 * v 1) (-(1 / 2 : ℝ) * v 0 - v 1)
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

private noncomputable def A₀ : E →L[ℝ] E := ALin.toContinuousLinearMap

private noncomputable def A₂ : E →L[ℝ] E := A₀.comp A₀

@[simp]
private lemma A₀_apply (v : E) : A₀ v = mkE (2 * v 1) (-(1 / 2 : ℝ) * v 0 - v 1) := rfl

@[simp]
private lemma A₂_apply (v : E) : A₂ v = mkE (-v 0 - 2 * v 1) ((1 / 2 : ℝ) * v 0) := by
  ext i
  fin_cases i <;> simp [A₂] <;> ring

private lemma A₀_comp_A₂ : A₀.comp A₂ = ContinuousLinearMap.id ℝ E := by
  ext v i
  fin_cases i <;> (simp; try ring)

private lemma A₂_comp_A₀ : A₂.comp A₀ = ContinuousLinearMap.id ℝ E := by
  ext v i
  fin_cases i <;> (simp; try ring)

private lemma A₀_A₂_id (v : E) : A₀ (A₂ v) = v :=
  DFunLike.congr_fun A₀_comp_A₂ v

private lemma A₂_A₀_id (v : E) : A₂ (A₀ v) = v :=
  DFunLike.congr_fun A₂_comp_A₀ v

private lemma norm_A₀_le (v : E) : ‖A₀ v‖ ≤ 3 * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rw [mul_pow, norm_sq_eq, norm_sq_eq]
  simp only [A₀_apply, mkE_apply_zero, mkE_apply_one]
  nlinarith [sq_nonneg (v 0 + 2 * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma norm_A₂_le (v : E) : ‖A₂ v‖ ≤ 3 * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rw [mul_pow, norm_sq_eq, norm_sq_eq]
  simp only [A₂_apply, mkE_apply_zero, mkE_apply_one]
  nlinarith [sq_nonneg (v 0 - 2 * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

private noncomputable def p₀ : E := mkE 2 0
private noncomputable def p₁ : E := mkE 0 (-1)
private noncomputable def p₂ : E := mkE (-2) 1

private lemma A₀_p₀ : A₀ p₀ = p₁ := by
  ext i
  fin_cases i <;> simp [p₀, p₁]

private lemma A₂_p₀ : A₂ p₀ = p₂ := by
  ext i
  fin_cases i <;> simp [p₀, p₂]

private noncomputable def W : Set E :=
  ⋃ t ∈ Icc (0 : ℝ) 1, Metric.ball (t • p₀) (1 / 1000)

private noncomputable def U : Set E := W ∪ A₀ '' W ∪ A₂ '' W

private lemma zero_mem_W : (0 : E) ∈ W := by
  refine mem_biUnion (left_mem_Icc.mpr zero_le_one) ?_
  simp [Metric.mem_ball]

private lemma p₀_mem_W : p₀ ∈ W := by
  refine mem_biUnion (right_mem_Icc.mpr zero_le_one) ?_
  simp [Metric.mem_ball]

private lemma p₀_mem_U : p₀ ∈ U := Or.inl (Or.inl p₀_mem_W)
private lemma p₁_mem_U : p₁ ∈ U := Or.inl (Or.inr ⟨p₀, p₀_mem_W, A₀_p₀⟩)
private lemma p₂_mem_U : p₂ ∈ U := Or.inr ⟨p₀, p₀_mem_W, A₂_p₀⟩

private lemma isOpen_U : IsOpen U := by
  have hW : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let e₀ : E ≃ₜ E :=
    { toFun := A₀
      invFun := A₂
      left_inv := A₂_A₀_id
      right_inv := A₀_A₂_id
      continuous_toFun := A₀.continuous
      continuous_invFun := A₂.continuous }
  let e₂ : E ≃ₜ E := e₀.symm
  exact (hW.union (e₀.isOpen_image.mpr hW)).union (e₂.isOpen_image.mpr hW)

private lemma isConnected_U : IsConnected U := by
  have hconv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    rcases mem_iUnion₂.mp hx with ⟨t₁, ht₁, hx₁⟩
    rcases mem_iUnion₂.mp hy with ⟨t₂, ht₂, hy₂⟩
    refine mem_iUnion₂.mpr ⟨a * t₁ + b * t₂,
      ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx₁ hy₂ ⊢
    have hdiff : (a • x + b • y) - (a * t₁ + b * t₂) • p₀ =
        a • (x - t₁ • p₀) + b • (y - t₂ • p₀) := by
      simp only [smul_sub, add_smul, mul_smul]
      abel
    rw [hdiff]
    calc ‖a • (x - t₁ • p₀) + b • (y - t₂ • p₀)‖
        ≤ ‖a • (x - t₁ • p₀)‖ + ‖b • (y - t₂ • p₀)‖ := norm_add_le _ _
      _ = a * ‖x - t₁ • p₀‖ + b * ‖y - t₂ • p₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * (1 / 1000) + b * (1 / 1000) := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy₂
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith
      _ = 1 / 1000 := by linarith
  have hW : IsConnected W := hconv.isConnected ⟨0, zero_mem_W⟩
  have h1 : IsConnected (A₀ '' W) := hW.image A₀ A₀.continuous.continuousOn
  have h2 : IsConnected (A₂ '' W) := hW.image A₂ A₂.continuous.continuousOn
  have h01 : (0 : E) ∈ W ∩ A₀ '' W := ⟨zero_mem_W, 0, zero_mem_W, map_zero A₀⟩
  have h02 : (0 : E) ∈ (W ∪ A₀ '' W) ∩ A₂ '' W :=
    ⟨Or.inl zero_mem_W, 0, zero_mem_W, map_zero A₂⟩
  exact ⟨⟨0, Or.inl (Or.inl zero_mem_W)⟩,
    (hW.isPreconnected.union (0 : E) h01.1 h01.2 h1.isPreconnected).union
      (0 : E) h02.1 h02.2 h2.isPreconnected⟩

private lemma mem_U_branch (q : E) (hq : q ∈ U) :
    (∃ t ∈ Icc (0 : ℝ) 1, dist q (t • p₀) < 3 / 1000) ∨
    (∃ t ∈ Icc (0 : ℝ) 1, dist q (t • p₁) < 3 / 1000) ∨
    (∃ t ∈ Icc (0 : ℝ) 1, dist q (t • p₂) < 3 / 1000) := by
  rcases hq with (hqW | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · rcases mem_iUnion₂.mp hqW with ⟨t, ht, h⟩
    exact Or.inl ⟨t, ht, lt_trans (Metric.mem_ball.mp h) (by norm_num)⟩
  · rcases mem_iUnion₂.mp hy with ⟨t, ht, h⟩
    refine Or.inr (Or.inl ⟨t, ht, ?_⟩)
    rw [dist_eq_norm, ← A₀_p₀, ← map_smul, ← map_sub]
    calc ‖A₀ (y - t • p₀)‖ ≤ 3 * ‖y - t • p₀‖ := norm_A₀_le _
      _ = 3 * dist y (t • p₀) := by rw [dist_eq_norm]
      _ < 3 * (1 / 1000) := by linarith [Metric.mem_ball.mp h]
      _ = 3 / 1000 := by norm_num
  · rcases mem_iUnion₂.mp hy with ⟨t, ht, h⟩
    refine Or.inr (Or.inr ⟨t, ht, ?_⟩)
    rw [dist_eq_norm, ← A₂_p₀, ← map_smul, ← map_sub]
    calc ‖A₂ (y - t • p₀)‖ ≤ 3 * ‖y - t • p₀‖ := norm_A₂_le _
      _ = 3 * dist y (t • p₀) := by rw [dist_eq_norm]
      _ < 3 * (1 / 1000) := by linarith [Metric.mem_ball.mp h]
      _ = 3 / 1000 := by norm_num

private lemma norm_le_dist_add_norm (q r : E) : ‖q‖ ≤ dist q r + ‖r‖ := by
  calc ‖q‖ = dist q 0 := (dist_zero_right q).symm
    _ ≤ dist q r + dist r 0 := dist_triangle q r 0
    _ = dist q r + ‖r‖ := by rw [dist_zero_right]

private lemma dist_le_norm_add (x y : E) : dist x y ≤ ‖x‖ + ‖y‖ := by
  calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
    _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]

private lemma A₂_A₂ (y : E) : A₂ (A₂ y) = A₀ y := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma isBounded_U : Bornology.IsBounded U := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨10, fun q hq => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases mem_U_branch q hq with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · have hp : ‖p₀‖ ≤ 3 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq]; simp [p₀]; norm_num
    calc ‖q‖ ≤ dist q (t • p₀) + ‖t • p₀‖ := norm_le_dist_add_norm _ _
      _ = dist q (t • p₀) + t * ‖p₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ 3 / 1000 + 1 * 3 := by nlinarith [ht.2, norm_nonneg p₀]
      _ ≤ 10 := by norm_num
  · have hp : ‖p₁‖ ≤ 3 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq]; simp [p₁]
    calc ‖q‖ ≤ dist q (t • p₁) + ‖t • p₁‖ := norm_le_dist_add_norm _ _
      _ = dist q (t • p₁) + t * ‖p₁‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ 3 / 1000 + 1 * 3 := by nlinarith [ht.2, norm_nonneg p₁]
      _ ≤ 10 := by norm_num
  · have hp : ‖p₂‖ ≤ 3 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq]; simp [p₂]; norm_num
    calc ‖q‖ ≤ dist q (t • p₂) + ‖t • p₂‖ := norm_le_dist_add_norm _ _
      _ = dist q (t • p₂) + t * ‖p₂‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ 3 / 1000 + 1 * 3 := by nlinarith [ht.2, norm_nonneg p₂]
      _ ≤ 10 := by norm_num

private lemma mapsTo_A₀ : MapsTo A₀ U U := by
  intro x hx
  rcases hx with (hxW | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact Or.inl (Or.inr ⟨x, hxW, rfl⟩)
  · exact Or.inr ⟨y, hy, rfl⟩
  · rw [A₀_A₂_id]
    exact Or.inl (Or.inl hy)

private lemma mapsTo_A₂ : MapsTo A₂ U U := by
  intro x hx
  rcases hx with (hxW | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨x, hxW, rfl⟩
  · rw [A₂_A₀_id]
    exact Or.inl (Or.inl hy)
  · exact Or.inl (Or.inr ⟨y, hy, (A₂_A₂ y).symm⟩)

private lemma norm_p₀_sq : ‖p₀‖ ^ 2 = 4 := by rw [norm_sq_eq]; simp [p₀]; norm_num
private lemma norm_p₁_sq : ‖p₁‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [p₁]
private lemma norm_p₂_sq : ‖p₂‖ ^ 2 = 5 := by rw [norm_sq_eq]; simp [p₂]; norm_num

private lemma dist_p₀_p₂_sq : dist p₀ p₂ ^ 2 = 17 := by rw [dist_sq_eq]; simp [p₀, p₂]; norm_num
private lemma dist_p₁_p₂_sq : dist p₁ p₂ ^ 2 = 8 := by rw [dist_sq_eq]; simp [p₁, p₂]; norm_num
private lemma dist_p₀_p₁_sq : dist p₀ p₁ ^ 2 = 5 := by rw [dist_sq_eq]; simp [p₀, p₁]; norm_num

private lemma norm_p₀_le : ‖p₀‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_p₀_sq]; norm_num
private lemma norm_p₁_le : ‖p₁‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_p₁_sq]; norm_num
private lemma norm_p₂_le : ‖p₂‖ ≤ 23 / 10 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_p₂_sq]; norm_num

private lemma branch_dist_p₀ (q : E)
    (h : ∃ t ∈ Icc (0 : ℝ) 1, dist q (t • p₀) < 3 / 1000) :
    ‖q‖ ≤ 2003 / 1000 ∧ dist q p₀ ≤ 2003 / 1000 := by
  rcases h with ⟨t, ht, hqt⟩
  have h1 : ‖q‖ ≤ 2003 / 1000 := calc
    ‖q‖ ≤ dist q (t • p₀) + ‖t • p₀‖ := norm_le_dist_add_norm _ _
    _ = dist q (t • p₀) + t * ‖p₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
    _ ≤ 3 / 1000 + 1 * 2 := by nlinarith [hqt, ht.2, norm_p₀_le, norm_nonneg p₀]
    _ = 2003 / 1000 := by norm_num
  have h2 : dist q p₀ ≤ 2003 / 1000 := calc
    dist q p₀ ≤ dist q (t • p₀) + dist (t • p₀) p₀ := dist_triangle _ _ _
    _ = dist q (t • p₀) + ‖(1 - t) • p₀‖ := by
      rw [dist_comm (t • p₀) p₀, dist_eq_norm p₀ (t • p₀), sub_smul, one_smul]
    _ = dist q (t • p₀) + (1 - t) * ‖p₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    _ ≤ 3 / 1000 + 1 * 2 := by nlinarith [hqt, ht.1, norm_p₀_le, norm_nonneg p₀]
    _ = 2003 / 1000 := by norm_num
  exact ⟨h1, h2⟩

private lemma branch_dist_p₁ (q : E)
    (h : ∃ t ∈ Icc (0 : ℝ) 1, dist q (t • p₁) < 3 / 1000) :
    ‖q‖ ≤ 1003 / 1000 ∧ dist q p₀ ≤ 224 / 100 ∧ dist q p₂ ≤ 284 / 100 := by
  rcases h with ⟨t, ht, hqt⟩
  have h1 : ‖q‖ ≤ 1003 / 1000 := calc
    ‖q‖ ≤ dist q (t • p₁) + ‖t • p₁‖ := norm_le_dist_add_norm _ _
    _ = dist q (t • p₁) + t * ‖p₁‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
    _ ≤ 3 / 1000 + 1 * 1 := by nlinarith [hqt, ht.2, norm_p₁_le, norm_nonneg p₁]
    _ = 1003 / 1000 := by norm_num
  have htp0 : dist (t • p₁) p₀ ≤ 2237 / 1000 := by
    rw [← sq_le_sq₀ dist_nonneg (by norm_num), dist_sq_eq]
    simp [p₀, p₁]
    nlinarith [ht.1, ht.2]
  have htp2 : dist (t • p₁) p₂ ≤ 2829 / 1000 := by
    rw [← sq_le_sq₀ dist_nonneg (by norm_num), dist_sq_eq]
    simp [p₁, p₂]
    nlinarith [ht.1, ht.2]
  refine ⟨h1, ?_, ?_⟩
  · calc dist q p₀ ≤ dist q (t • p₁) + dist (t • p₁) p₀ := dist_triangle _ _ _
      _ ≤ 3 / 1000 + 2237 / 1000 := by linarith
      _ = 224 / 100 := by norm_num
  · calc dist q p₂ ≤ dist q (t • p₁) + dist (t • p₁) p₂ := dist_triangle _ _ _
      _ ≤ 3 / 1000 + 2829 / 1000 := by linarith
      _ ≤ 284 / 100 := by norm_num

private lemma branch_dist_p₂ (q : E)
    (h : ∃ t ∈ Icc (0 : ℝ) 1, dist q (t • p₂) < 3 / 1000) :
    ‖q‖ ≤ 2303 / 1000 ∧ dist q p₂ ≤ 2303 / 1000 := by
  rcases h with ⟨t, ht, hqt⟩
  have h1 : ‖q‖ ≤ 2303 / 1000 := calc
    ‖q‖ ≤ dist q (t • p₂) + ‖t • p₂‖ := norm_le_dist_add_norm _ _
    _ = dist q (t • p₂) + t * ‖p₂‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
    _ ≤ 3 / 1000 + 1 * (23 / 10) := by nlinarith [hqt, ht.2, norm_p₂_le, norm_nonneg p₂]
    _ = 2303 / 1000 := by norm_num
  have h2 : dist q p₂ ≤ 2303 / 1000 := calc
    dist q p₂ ≤ dist q (t • p₂) + dist (t • p₂) p₂ := dist_triangle _ _ _
    _ = dist q (t • p₂) + ‖(1 - t) • p₂‖ := by
      rw [dist_comm (t • p₂) p₂, dist_eq_norm p₂ (t • p₂), sub_smul, one_smul]
    _ = dist q (t • p₂) + (1 - t) * ‖p₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    _ ≤ 3 / 1000 + 1 * (23 / 10) := by nlinarith [hqt, ht.1, norm_p₂_le, norm_nonneg p₂]
    _ = 2303 / 1000 := by norm_num
  exact ⟨h1, h2⟩

private lemma pair_far_implies_branches (x y : E) (hx : x ∈ U) (hy : y ∈ U)
    (hxy : dist x y ^ 2 = 17) :
    ((∃ t ∈ Icc (0 : ℝ) 1, dist x (t • p₀) < 3 / 1000) ∧
     (∃ s ∈ Icc (0 : ℝ) 1, dist y (s • p₂) < 3 / 1000)) ∨
    ((∃ s ∈ Icc (0 : ℝ) 1, dist x (s • p₂) < 3 / 1000) ∧
     (∃ t ∈ Icc (0 : ℝ) 1, dist y (t • p₀) < 3 / 1000)) := by
  rcases mem_U_branch x hx with hx0 | hx1 | hx2 <;>
  rcases mem_U_branch y hy with hy0 | hy1 | hy2
  · have h1 := (branch_dist_p₀ x hx0).1
    have h2 := (branch_dist_p₀ y hy0).1
    have hd : dist x y ≤ 4006 / 1000 := calc
      dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add _ _
      _ ≤ 2003 / 1000 + 2003 / 1000 := add_le_add h1 h2
      _ = 4006 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4006 / 1000) |>.mpr hd]
  · have h1 := (branch_dist_p₀ x hx0).1
    have h2 := (branch_dist_p₁ y hy1).1
    have hd : dist x y ≤ 3006 / 1000 := calc
      dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add _ _
      _ ≤ 2003 / 1000 + 1003 / 1000 := add_le_add h1 h2
      _ = 3006 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3006 / 1000) |>.mpr hd]
  · exact Or.inl ⟨hx0, hy2⟩
  · have h1 := (branch_dist_p₁ x hx1).1
    have h2 := (branch_dist_p₀ y hy0).1
    have hd : dist x y ≤ 3006 / 1000 := calc
      dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add _ _
      _ ≤ 1003 / 1000 + 2003 / 1000 := add_le_add h1 h2
      _ = 3006 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3006 / 1000) |>.mpr hd]
  · have h1 := (branch_dist_p₁ x hx1).1
    have h2 := (branch_dist_p₁ y hy1).1
    have hd : dist x y ≤ 2006 / 1000 := calc
      dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add _ _
      _ ≤ 1003 / 1000 + 1003 / 1000 := add_le_add h1 h2
      _ = 2006 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2006 / 1000) |>.mpr hd]
  · have h1 := (branch_dist_p₁ x hx1).1
    have h2 := (branch_dist_p₂ y hy2).1
    have hd : dist x y ≤ 3306 / 1000 := calc
      dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add _ _
      _ ≤ 1003 / 1000 + 2303 / 1000 := add_le_add h1 h2
      _ = 3306 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3306 / 1000) |>.mpr hd]
  · exact Or.inr ⟨hx2, hy0⟩
  · have h1 := (branch_dist_p₂ x hx2).1
    have h2 := (branch_dist_p₁ y hy1).1
    have hd : dist x y ≤ 3306 / 1000 := calc
      dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add _ _
      _ ≤ 2303 / 1000 + 1003 / 1000 := add_le_add h1 h2
      _ = 3306 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3306 / 1000) |>.mpr hd]
  · rcases hx2 with ⟨t, ht, hxt⟩
    rcases hy2 with ⟨s, hs, hys⟩
    have hts : dist (t • p₂) (s • p₂) ≤ 23 / 10 := by
      rw [← sq_le_sq₀ dist_nonneg (by norm_num), dist_sq_eq]
      simp [p₂]
      nlinarith [ht.1, ht.2, hs.1, hs.2, sq_nonneg (t - s)]
    have hd : dist x y ≤ 2306 / 1000 := calc
      dist x y ≤ dist x (t • p₂) + dist (t • p₂) (s • p₂) + dist (s • p₂) y :=
        dist_triangle4 _ _ _ _
      _ ≤ 3 / 1000 + 23 / 10 + 3 / 1000 := by rw [dist_comm (s • p₂) y]; linarith
      _ = 2306 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2306 / 1000) |>.mpr hd]

private lemma far_0_2_near_tips (x y : E)
    (hx : ∃ t ∈ Icc (0 : ℝ) 1, dist x (t • p₀) < 3 / 1000)
    (hy : ∃ s ∈ Icc (0 : ℝ) 1, dist y (s • p₂) < 3 / 1000)
    (hxy : dist x y ^ 2 = 17) :
    dist x p₀ < 11 / 100 ∧ dist y p₂ < 12 / 100 := by
  rcases hx with ⟨t, ht, hxt⟩
  rcases hy with ⟨s, hs, hys⟩
  have hnot : ¬ (t ≤ 95 / 100 ∨ s ≤ 95 / 100) := by
    intro hor
    have hts : dist (t • p₀) (s • p₂) ^ 2 ≤ 1621 / 100 := by
      rw [dist_sq_eq]
      simp [p₀, p₂]
      rcases hor with ht' | hs' <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
    have hts' : dist (t • p₀) (s • p₂) ≤ 403 / 100 := by
      rw [← sq_le_sq₀ dist_nonneg (by norm_num)]
      linarith
    have hd : dist x y ≤ 4036 / 1000 := calc
      dist x y ≤ dist x (t • p₀) + dist (t • p₀) (s • p₂) + dist (s • p₂) y :=
        dist_triangle4 _ _ _ _
      _ ≤ 3 / 1000 + 403 / 100 + 3 / 1000 := by rw [dist_comm (s • p₂) y]; linarith
      _ = 4036 / 1000 := by norm_num
    nlinarith [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4036 / 1000) |>.mpr hd]
  push Not at hnot
  constructor
  · calc dist x p₀ ≤ dist x (t • p₀) + dist (t • p₀) p₀ := dist_triangle _ _ _
      _ = dist x (t • p₀) + ‖(1 - t) • p₀‖ := by
        rw [dist_comm (t • p₀) p₀, dist_eq_norm p₀ (t • p₀), sub_smul, one_smul]
      _ = dist x (t • p₀) + (1 - t) * ‖p₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      _ < 3 / 1000 + (5 / 100) * 2 := by nlinarith [hxt, norm_p₀_le, norm_nonneg p₀]
      _ < 11 / 100 := by norm_num
  · calc dist y p₂ ≤ dist y (s • p₂) + dist (s • p₂) p₂ := dist_triangle _ _ _
      _ = dist y (s • p₂) + ‖(1 - s) • p₂‖ := by
        rw [dist_comm (s • p₂) p₂, dist_eq_norm p₂ (s • p₂), sub_smul, one_smul]
      _ = dist y (s • p₂) + (1 - s) * ‖p₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
      _ < 3 / 1000 + (5 / 100) * (23 / 10) := by nlinarith [hys, norm_p₂_le, norm_nonneg p₂]
      _ < 12 / 100 := by norm_num

private lemma affine_iso_mapsTo_U_near (φ : AffineIsometry ℝ E E) (hφ : MapsTo φ U U) :
    dist (φ p₀) p₀ < 11 / 100 ∧ dist (φ p₁) p₁ < 21 / 100 ∧ dist (φ p₂) p₂ < 12 / 100 := by
  have h0U : φ p₀ ∈ U := hφ p₀_mem_U
  have h1U : φ p₁ ∈ U := hφ p₁_mem_U
  have h2U : φ p₂ ∈ U := hφ p₂_mem_U
  have hd02 : dist (φ p₀) (φ p₂) ^ 2 = 17 := by simp [φ.isometry.dist_eq, dist_p₀_p₂_sq]
  have hd12 : dist (φ p₁) (φ p₂) ^ 2 = 8 := by simp [φ.isometry.dist_eq, dist_p₁_p₂_sq]
  have hd01 : dist (φ p₀) (φ p₁) ^ 2 = 5 := by simp [φ.isometry.dist_eq, dist_p₀_p₁_sq]
  have h_gt_2828 : 2828 / 1000 < dist (φ p₁) (φ p₂) := by
    nlinarith [dist_nonneg (x := φ p₁) (y := φ p₂)]
  have h_gt_2236 : 2236 / 1000 < dist (φ p₀) (φ p₁) := by
    nlinarith [dist_nonneg (x := φ p₀) (y := φ p₁)]
  rcases pair_far_implies_branches (φ p₀) (φ p₂) h0U h2U hd02 with
      ⟨h0b, h2b⟩ | ⟨h0b, h2b⟩
  · have ⟨h0p0, h2p2⟩ := far_0_2_near_tips (φ p₀) (φ p₂) h0b h2b hd02
    rcases mem_U_branch (φ p₁) h1U with h10 | h11 | h12
    · have h10' := (branch_dist_p₀ (φ p₁) h10).2
      have htri := dist_triangle (φ p₀) p₀ (φ p₁)
      rw [dist_comm p₀ (φ p₁)] at htri
      linarith
    · rcases h11 with ⟨t, ht, h1t⟩
      have htp2_gt : 270 / 100 < dist (t • p₁) p₂ := by
        have htri := dist_triangle4 (φ p₁) (t • p₁) p₂ (φ p₂)
        rw [dist_comm p₂ (φ p₂)] at htri
        linarith
      have ht_gt : 8 / 10 < t := by
        by_contra ht_le
        push Not at ht_le
        have hsq : dist (t • p₁) p₂ ^ 2 ≤ 724 / 100 := by
          rw [dist_sq_eq]; simp [p₁, p₂]; nlinarith [ht.1]
        nlinarith [sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 270 / 100) dist_nonneg |>.mpr (le_of_lt htp2_gt)]
      have h1p1 : dist (φ p₁) p₁ < 21 / 100 := calc
        dist (φ p₁) p₁ ≤ dist (φ p₁) (t • p₁) + dist (t • p₁) p₁ := dist_triangle _ _ _
        _ = dist (φ p₁) (t • p₁) + ‖(1 - t) • p₁‖ := by
          rw [dist_comm (t • p₁) p₁, dist_eq_norm p₁ (t • p₁), sub_smul, one_smul]
        _ = dist (φ p₁) (t • p₁) + (1 - t) * ‖p₁‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        _ < 3 / 1000 + (2 / 10) * 1 := by nlinarith [h1t, norm_p₁_le, norm_nonneg p₁]
        _ < 21 / 100 := by norm_num
      exact ⟨h0p0, h1p1, h2p2⟩
    · have h12' := (branch_dist_p₂ (φ p₁) h12).2
      have htri := dist_triangle (φ p₁) p₂ (φ p₂)
      rw [dist_comm p₂ (φ p₂)] at htri
      linarith
  · have ⟨h2p0, h0p2⟩ := far_0_2_near_tips (φ p₂) (φ p₀) h2b h0b (by rw [dist_comm]; exact hd02)
    have h1p0_gt : 270 / 100 < dist (φ p₁) p₀ := by
      have htri := dist_triangle (φ p₁) p₀ (φ p₂)
      rw [dist_comm p₀ (φ p₂)] at htri
      linarith
    rcases mem_U_branch (φ p₁) h1U with h10 | h11 | h12
    · have := (branch_dist_p₀ (φ p₁) h10).2
      linarith
    · have := (branch_dist_p₁ (φ p₁) h11).2.1
      linarith
    · rcases h12 with ⟨t, ht, h1t⟩
      have htp2_gt : 210 / 100 < dist (t • p₂) p₂ := by
        have htri := dist_triangle4 (φ p₁) (t • p₂) p₂ (φ p₀)
        rw [dist_comm p₂ (φ p₀), dist_comm (φ p₁) (φ p₀)] at htri
        linarith
      have ht_lt : t < 15 / 100 := by
        by_contra ht_ge
        push Not at ht_ge
        have hsq : dist (t • p₂) p₂ ^ 2 ≤ 4 := by
          rw [dist_sq_eq]; simp [p₂]; nlinarith [ht.2]
        nlinarith [sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 210 / 100) dist_nonneg |>.mpr (le_of_lt htp2_gt)]
      have htp0_le : dist (t • p₂) p₀ ≤ 235 / 100 := by
        rw [← sq_le_sq₀ dist_nonneg (by norm_num), dist_sq_eq]
        simp [p₀, p₂]
        nlinarith [ht.1]
      have htri := dist_triangle (φ p₁) (t • p₂) p₀
      linarith

private lemma linear_near_id (φ : AffineIsometry ℝ E E) (hφ : MapsTo φ U U) :
    ‖φ.linear (mkE 1 0) - mkE 1 0‖ < 1 / 10 ∧
    ‖φ.linear (mkE 0 1) - mkE 0 1‖ < 3 / 10 := by
  have ⟨h0, h1, h2⟩ := affine_iso_mapsTo_U_near φ hφ
  have hlin01 : ‖φ.linear (p₀ - p₁) - (p₀ - p₁)‖ < 32 / 100 := by
    have heq : φ.linear (p₀ - p₁) - (p₀ - p₁) = (φ p₀ - p₀) - (φ p₁ - p₁) := by
      have hv : φ p₀ - φ p₁ = φ.linear (p₀ - p₁) := by
        rw [← vsub_eq_sub, ← φ.map_vsub, vsub_eq_sub]; rfl
      rw [← hv]
      abel
    rw [heq]
    calc ‖(φ p₀ - p₀) - (φ p₁ - p₁)‖ ≤ ‖φ p₀ - p₀‖ + ‖φ p₁ - p₁‖ := norm_sub_le _ _
      _ = dist (φ p₀) p₀ + dist (φ p₁) p₁ := by simp [dist_eq_norm]
      _ < 11 / 100 + 21 / 100 := add_lt_add h0 h1
      _ = 32 / 100 := by norm_num
  have hlin02 : ‖φ.linear (p₀ - p₂) - (p₀ - p₂)‖ < 23 / 100 := by
    have heq : φ.linear (p₀ - p₂) - (p₀ - p₂) = (φ p₀ - p₀) - (φ p₂ - p₂) := by
      have hv : φ p₀ - φ p₂ = φ.linear (p₀ - p₂) := by
        rw [← vsub_eq_sub, ← φ.map_vsub, vsub_eq_sub]; rfl
      rw [← hv]
      abel
    rw [heq]
    calc ‖(φ p₀ - p₀) - (φ p₂ - p₂)‖ ≤ ‖φ p₀ - p₀‖ + ‖φ p₂ - p₂‖ := norm_sub_le _ _
      _ = dist (φ p₀) p₀ + dist (φ p₂) p₂ := by simp [dist_eq_norm]
      _ < 11 / 100 + 12 / 100 := add_lt_add h0 h2
      _ = 23 / 100 := by norm_num
  have he1 : mkE 1 0 = (1 / 6 : ℝ) • ((p₀ - p₁) + (p₀ - p₂)) := by
    ext i; fin_cases i <;> simp [p₀, p₁, p₂] <;> norm_num
  have he2 : mkE 0 1 = (1 / 3 : ℝ) • ((2 : ℝ) • (p₀ - p₁) - (p₀ - p₂)) := by
    ext i; fin_cases i <;> simp [p₀, p₁, p₂] <;> norm_num
  constructor
  · rw [he1, map_smul, map_add, ← smul_sub]
    have heq : (φ.linear (p₀ - p₁) + φ.linear (p₀ - p₂)) - (p₀ - p₁ + (p₀ - p₂)) =
        (φ.linear (p₀ - p₁) - (p₀ - p₁)) + (φ.linear (p₀ - p₂) - (p₀ - p₂)) := by abel
    rw [heq]
    calc ‖(1 / 6 : ℝ) • ((φ.linear (p₀ - p₁) - (p₀ - p₁)) + (φ.linear (p₀ - p₂) - (p₀ - p₂)))‖
        = (1 / 6 : ℝ) * ‖(φ.linear (p₀ - p₁) - (p₀ - p₁)) + (φ.linear (p₀ - p₂) - (p₀ - p₂))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 6 : ℝ) * (‖φ.linear (p₀ - p₁) - (p₀ - p₁)‖ + ‖φ.linear (p₀ - p₂) - (p₀ - p₂)‖) := by
          gcongr; exact norm_add_le _ _
      _ < (1 / 6 : ℝ) * (32 / 100 + 23 / 100) := by gcongr
      _ < 1 / 10 := by norm_num
  · rw [he2, map_smul, map_sub, map_smul, ← smul_sub]
    have heq : ((2 : ℝ) • φ.linear (p₀ - p₁) - φ.linear (p₀ - p₂)) -
        ((2 : ℝ) • (p₀ - p₁) - (p₀ - p₂)) =
        (2 : ℝ) • (φ.linear (p₀ - p₁) - (p₀ - p₁)) - (φ.linear (p₀ - p₂) - (p₀ - p₂)) := by
      simp [smul_sub]; abel
    rw [heq]
    calc ‖(1 / 3 : ℝ) • ((2 : ℝ) • (φ.linear (p₀ - p₁) - (p₀ - p₁)) -
            (φ.linear (p₀ - p₂) - (p₀ - p₂)))‖
        = (1 / 3 : ℝ) * ‖(2 : ℝ) • (φ.linear (p₀ - p₁) - (p₀ - p₁)) -
            (φ.linear (p₀ - p₂) - (p₀ - p₂))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 3 : ℝ) * (2 * ‖φ.linear (p₀ - p₁) - (p₀ - p₁)‖ + ‖φ.linear (p₀ - p₂) - (p₀ - p₂)‖) := by
          gcongr
          calc ‖(2 : ℝ) • (φ.linear (p₀ - p₁) - (p₀ - p₁)) - (φ.linear (p₀ - p₂) - (p₀ - p₂))‖
              ≤ ‖(2 : ℝ) • (φ.linear (p₀ - p₁) - (p₀ - p₁))‖ + ‖φ.linear (p₀ - p₂) - (p₀ - p₂)‖ :=
                norm_sub_le _ _
            _ = 2 * ‖φ.linear (p₀ - p₁) - (p₀ - p₁)‖ + ‖φ.linear (p₀ - p₂) - (p₀ - p₂)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ < (1 / 3 : ℝ) * (2 * (32 / 100) + 23 / 100) := by gcongr
      _ < 3 / 10 := by norm_num

end OMA.S_mo_368145

open scoped ContDiff in
open OMA.S_mo_368145 in
theorem OMA.solution : type_of% @OMA.S_mo_368145.main := by
  intro hall
  let r1 : ℝ := Real.sqrt (13 / 4)
  let r2 : ℝ := Real.sqrt (29 / 4)
  let σ₁ : ℝ := (r2 - r1) / 2
  let σ₂ : ℝ := (r2 + r1) / 2
  have hsq1 : r1 ^ 2 = 13 / 4 := Real.sq_sqrt (by norm_num)
  have hsq2 : r2 ^ 2 = 29 / 4 := Real.sq_sqrt (by norm_num)
  have hrt1 : 0 < r1 := Real.sqrt_pos.mpr (by norm_num)
  have hlt_sqrt : r1 < r2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσ₁_pos : 0 < σ₁ := div_pos (sub_pos.mpr hlt_sqrt) (by norm_num)
  have hσ₁_lt_σ₂ : σ₁ < σ₂ := by
    change (r2 - r1) / 2 < (r2 + r1) / 2
    linarith
  have hprod : σ₁ * σ₂ = 1 := by
    have h : σ₁ * σ₂ = (r2 ^ 2 - r1 ^ 2) / 4 := by dsimp [σ₁, σ₂]; ring
    rw [h, hsq2, hsq1]
    norm_num
  have hsum_sq : σ₁ ^ 2 + σ₂ ^ 2 = 21 / 4 := by
    have h : σ₁ ^ 2 + σ₂ ^ 2 = (r2 ^ 2 + r1 ^ 2) / 2 := by dsimp [σ₁, σ₂]; ring
    rw [h, hsq2, hsq1]
    norm_num
  have hcont_f : ContDiffOn ℝ ∞ (fun x => A₀ x) U := A₀.contDiff.contDiffOn
  have hcont_g : ContDiffOn ℝ ∞ (fun x => A₂ x) U := A₂.contDiff.contDiffOn
  have hchar : ∀ x ∈ U,
      let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
        fderiv ℝ (fun y => A₀ y) x (EuclideanSpace.single j (1 : ℝ)) i
      (A.transpose * A).charpoly =
        (Polynomial.X - Polynomial.C (σ₁ ^ 2)) * (Polynomial.X - Polynomial.C (σ₂ ^ 2)) := by
    intro x _
    have hfderiv : fderiv ℝ (fun y => A₀ y) x = A₀ := A₀.fderiv
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      A₀ (EuclideanSpace.single j (1 : ℝ)) i
    have hM : M = !![0, 2; -(1 / 2 : ℝ), -1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, PiLp.single_apply] <;> norm_num
    have hGram : M.transpose * M = !![(1 / 4 : ℝ), 1 / 2; 1 / 2, 5] := by
      rw [hM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      fderiv ℝ (fun y => A₀ y) x (EuclideanSpace.single j (1 : ℝ)) i
    have hA_eq : A = M := by
      ext i j
      dsimp only [A, M]
      rw [hfderiv]
    change (A.transpose * A).charpoly = _
    rw [hA_eq, hGram, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue]
    have h01 : ((0 : Fin 2) = 1) = False := eq_false (by decide)
    have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
    simp only [h01, h10, ↓reduceIte, sub_zero, zero_sub]
    have h_eq : ((1 / 4 : ℝ) + 5) = σ₁ ^ 2 + σ₂ ^ 2 := by rw [hsum_sq]; norm_num
    have h_det : (1 / 4 : ℝ) * 5 - 1 / 2 * (1 / 2) = σ₁ ^ 2 * σ₂ ^ 2 := by
      have : σ₁ ^ 2 * σ₂ ^ 2 = (σ₁ * σ₂) ^ 2 := by ring
      rw [this, hprod]
      norm_num
    have hpoly : (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) * (Polynomial.X - Polynomial.C 5) -
        (-Polynomial.C (1 / 2 : ℝ)) * (-Polynomial.C (1 / 2 : ℝ)) =
        Polynomial.X ^ 2 - Polynomial.C ((1 / 4 : ℝ) + 5) * Polynomial.X +
          Polynomial.C ((1 / 4 : ℝ) * 5 - 1 / 2 * (1 / 2)) := by
      simp only [map_add, map_sub, map_mul]
      ring
    rw [hpoly, h_eq, h_det]
    simp only [map_add, map_mul]
    ring
  obtain ⟨φ₁, φ₂, hφ₁U, hφ₂U, hconj⟩ :=
    hall U σ₁ σ₂ A₀ A₂ isOpen_U isConnected_U isBounded_U
      hσ₁_pos hσ₁_lt_σ₂ hprod mapsTo_A₀ mapsTo_A₂
      (fun x _ => A₂_A₀_id x) (fun x _ => A₀_A₂_id x) hcont_f hcont_g hchar
  have hderiv : fderiv ℝ (fun x => φ₁ (A₀ (φ₂ x))) 0 =
      φ₁.linear.toContinuousLinearMap.comp
        (A₀.comp φ₂.linear.toContinuousLinearMap) := by
    have h1 : HasFDerivAt (fun x => φ₁ (A₀ (φ₂ x)))
        (φ₁.linear.toContinuousLinearMap.comp (A₀.comp φ₂.linear.toContinuousLinearMap)) 0 := by
      have hφ₂_eq : (fun x => φ₂ x) = fun x => φ₂.linear.toContinuousLinearMap x + φ₂ 0 := by
        ext1 x
        have hv : φ₂ x - φ₂ 0 = φ₂.linear x := by
          rw [← vsub_eq_sub, ← φ₂.map_vsub, vsub_eq_sub, sub_zero]; rfl
        exact eq_add_of_sub_eq hv
      have hφ₁_eq : (fun x => φ₁ x) = fun x => φ₁.linear.toContinuousLinearMap x + φ₁ 0 := by
        ext1 x
        have hv : φ₁ x - φ₁ 0 = φ₁.linear x := by
          rw [← vsub_eq_sub, ← φ₁.map_vsub, vsub_eq_sub, sub_zero]; rfl
        exact eq_add_of_sub_eq hv
      have hφ₂ : HasFDerivAt (fun x => φ₂ x) φ₂.linear.toContinuousLinearMap 0 := by
        rw [hφ₂_eq]
        exact φ₂.linear.toContinuousLinearMap.hasFDerivAt.add_const (φ₂ 0)
      have hA₀ : HasFDerivAt A₀ A₀ (φ₂ 0) := A₀.hasFDerivAt
      have hφ₁ : HasFDerivAt (fun x => φ₁ x) φ₁.linear.toContinuousLinearMap (A₀ (φ₂ 0)) := by
        rw [hφ₁_eq]
        exact φ₁.linear.toContinuousLinearMap.hasFDerivAt.add_const (φ₁ 0)
      exact hφ₁.comp 0 (hA₀.comp 0 hφ₂)
    exact h1.fderiv
  have heq_fderiv : fderiv ℝ (fun x => φ₁ (A₀ (φ₂ x))) 0 = fderiv ℝ (fun x => A₂ x) 0 := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_U.mem_nhds (Or.inl (Or.inl zero_mem_W))] with x hx
    exact hconj x hx
  rw [hderiv, A₂.fderiv] at heq_fderiv
  have hcomp_e1 : φ₁.linear (A₀ (φ₂.linear (mkE 1 0))) = A₂ (mkE 1 0) :=
    DFunLike.congr_fun heq_fderiv (mkE 1 0)
  have ⟨h1e1, h1e2⟩ := linear_near_id φ₁ hφ₁U
  have ⟨h2e1, _⟩ := linear_near_id φ₂ hφ₂U
  have hAe1 : A₀ (mkE 1 0) = -(1 / 2 : ℝ) • mkE 0 1 := by
    ext i; fin_cases i <;> simp <;> norm_num
  have hdiff_bound : ‖φ₁.linear (A₀ (φ₂.linear (mkE 1 0))) - A₀ (mkE 1 0)‖ < 1 / 2 := by
    have heq : φ₁.linear (A₀ (φ₂.linear (mkE 1 0))) - A₀ (mkE 1 0) =
        φ₁.linear (A₀ (φ₂.linear (mkE 1 0) - mkE 1 0)) +
          (φ₁.linear (A₀ (mkE 1 0)) - A₀ (mkE 1 0)) := by
      simp [map_sub]
    rw [heq]
    have hb1 : ‖φ₁.linear (A₀ (φ₂.linear (mkE 1 0) - mkE 1 0))‖ < 3 / 10 := by
      change ‖φ₁.linearIsometry (A₀ (φ₂.linear (mkE 1 0) - mkE 1 0))‖ < 3 / 10
      rw [φ₁.linearIsometry.norm_map]
      calc ‖A₀ (φ₂.linear (mkE 1 0) - mkE 1 0)‖
          ≤ 3 * ‖φ₂.linear (mkE 1 0) - mkE 1 0‖ := norm_A₀_le _
        _ < 3 * (1 / 10) := by gcongr
        _ = 3 / 10 := by norm_num
    have hb2 : ‖φ₁.linear (A₀ (mkE 1 0)) - A₀ (mkE 1 0)‖ < 3 / 20 := by
      rw [hAe1, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith
    calc ‖φ₁.linear (A₀ (φ₂.linear (mkE 1 0) - mkE 1 0)) +
            (φ₁.linear (A₀ (mkE 1 0)) - A₀ (mkE 1 0))‖
        ≤ ‖φ₁.linear (A₀ (φ₂.linear (mkE 1 0) - mkE 1 0))‖ +
            ‖φ₁.linear (A₀ (mkE 1 0)) - A₀ (mkE 1 0)‖ := norm_add_le _ _
      _ < 3 / 10 + 3 / 20 := add_lt_add hb1 hb2
      _ < 1 / 2 := by norm_num
  rw [hcomp_e1] at hdiff_bound
  have h_lower : 1 ≤ ‖A₂ (mkE 1 0) - A₀ (mkE 1 0)‖ ^ 2 := by
    rw [norm_sq_eq]
    simp [A₂_apply, A₀_apply]
  have h_upper : ‖A₂ (mkE 1 0) - A₀ (mkE 1 0)‖ ^ 2 < 1 / 4 := by
    nlinarith [norm_nonneg (A₂ (mkE 1 0) - A₀ (mkE 1 0))]
  linarith
