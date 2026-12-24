import OMAStatements.S_mo_136724
import Mathlib

-- Credit: @pankajarm
-- Counterexample: g = 2, twelve triangles and one 24-gon. As the triangle areas tend to 0 the
-- perimeter sum tends to that of a 24-gon of area 4π, which is below the right-angled 12-gon.

open OMA.S_mo_136724

lemma x410_arcosh_contAt (x : ℝ) (hx : 0 < x) : ContinuousAt Real.arcosh x := by
  have h : ContinuousAt (fun y : ℝ => Real.log (y + √(y ^ 2 - 1))) x := by
    apply ContinuousAt.log (by fun_prop)
    have := Real.sqrt_nonneg (x ^ 2 - 1)
    linarith
  exact h

lemma x410_cos_pos (m : ℕ) (hm : 3 ≤ m) : 0 < Real.cos (Real.pi / (m : ℝ)) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := Real.pi_pos
  have h1 : Real.pi / (m : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left hp.le (by norm_num) hm'
  have h2 : 0 < Real.pi / (m : ℝ) := by positivity
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

lemma x410_perim_contAt (m : ℕ) (hm : 3 ≤ m) (A : ℝ)
    (h : 0 < Real.cos (Real.pi / (m : ℝ) + A / (2 * (m : ℝ)))) :
    ContinuousAt (regularHyperbolicPolygonPerimeter m) A := by
  unfold regularHyperbolicPolygonPerimeter
  have hc := x410_cos_pos m hm
  apply ContinuousAt.mul continuousAt_const
  have hg : ContinuousAt (fun A : ℝ => Real.cos (Real.pi / (m : ℝ)) /
      Real.cos (Real.pi / (m : ℝ) + A / (2 * (m : ℝ)))) A :=
    ContinuousAt.div continuousAt_const (by fun_prop) h.ne'
  exact ContinuousAt.comp (g := Real.arcosh) (x410_arcosh_contAt _ (div_pos hc h)) hg

lemma x410_perim_zero (m : ℕ) (hm : 3 ≤ m) : regularHyperbolicPolygonPerimeter m 0 = 0 := by
  unfold regularHyperbolicPolygonPerimeter
  rw [zero_div, add_zero, div_self (x410_cos_pos m hm).ne']
  simp [Real.arcosh]

lemma x410_key : regularHyperbolicPolygonPerimeter 24 (4 * Real.pi) <
    regularHyperbolicPolygonPerimeter 12 (4 * Real.pi) := by
  unfold regularHyperbolicPolygonPerimeter
  have hp := Real.pi_pos
  have e1 : Real.pi / ((24 : ℕ) : ℝ) + 4 * Real.pi / (2 * ((24 : ℕ) : ℝ)) = Real.pi / 8 := by
    push_cast; ring
  have e2 : Real.pi / ((12 : ℕ) : ℝ) + 4 * Real.pi / (2 * ((12 : ℕ) : ℝ)) = Real.pi / 4 := by
    push_cast; ring
  have e3 : Real.pi / ((12 : ℕ) : ℝ) = Real.pi / 3 - Real.pi / 4 := by push_cast; ring
  have e4 : Real.cos (Real.pi / ((12 : ℕ) : ℝ)) = 2 * Real.cos (Real.pi / ((24 : ℕ) : ℝ)) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; push_cast; ring
  have e5 : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have c0 := x410_cos_pos 24 (by norm_num)
  have c8 : 0 < Real.cos (Real.pi / 8) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith
  have hmono : Real.cos (Real.pi / 8) ≤ Real.cos (Real.pi / ((24 : ℕ) : ℝ)) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · linarith
    · push_cast; linarith
  have e6 : Real.cos (Real.pi / ((12 : ℕ) : ℝ)) = √2 / 2 * ((1 + √3) / 2) := by
    rw [e3, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; ring
  rw [e1, e2]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < √2 := by positivity
  have h3p : 0 < √3 := by positivity
  have h2l : 1.414 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2u : √2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3l : 1.732 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3u : √3 < 1.733 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ey : Real.cos (Real.pi / ((12 : ℕ) : ℝ)) / Real.cos (Real.pi / 4) = (1 + √3) / 2 := by
    rw [e6, Real.cos_pi_div_four]; field_simp
  rw [ey]
  set c := Real.cos (Real.pi / ((24 : ℕ) : ℝ))
  set d := Real.cos (Real.pi / 8)
  have hc : c ^ 2 = (1 + √2 / 2 * ((1 + √3) / 2)) / 2 := by rw [← e6, e4]; ring
  have hd : d ^ 2 = (1 + √2 / 2) / 2 := by rw [← Real.cos_pi_div_four, e5]; ring
  have ha1 : 1 ≤ c / d := by rwa [one_le_div c8]
  have hcosh : 2 * Real.arcosh (c / d) = Real.arcosh (2 * (c / d) ^ 2 - 1) := by
    have : Real.cosh (2 * Real.arcosh (c / d)) = 2 * (c / d) ^ 2 - 1 := by
      rw [Real.cosh_two_mul, Real.cosh_arcosh ha1, Real.sinh_arcosh ha1,
        Real.sq_sqrt (by nlinarith)]; ring
    rw [← this, Real.arcosh_cosh (by have := Real.arcosh_nonneg ha1; linarith)]
  have hsq : (c / d) ^ 2 < 1.16 := by
    rw [div_pow, div_lt_iff₀ (by positivity), hc, hd]
    nlinarith
  have hlt : Real.arcosh (2 * (c / d) ^ 2 - 1) < Real.arcosh ((1 + √3) / 2) :=
    (Real.arcosh_lt_arcosh (by nlinarith) (by linarith)).2 (by linarith)
  push_cast
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136724.main) := by
  intro H
  have hp := Real.pi_pos
  let μ : Fin 13 → ℕ := Fin.cons 24 (fun _ : Fin 12 => 3)
  let a : ℝ → Fin 13 → ℝ := fun t => Fin.cons (4 * Real.pi - 12 * t) (fun _ : Fin 12 => t)
  have hA : hyperbolicClosedSurfaceArea 2 = 4 * Real.pi := by
    unfold hyperbolicClosedSurfaceArea; push_cast; ring
  have hadm : ∀ t : ℝ, 0 < t → t < Real.pi / 3 → AdmissibleAreaVector μ (4 * Real.pi) (a t) := by
    intro t h0 h1
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp only [μ, a, Fin.cons_zero]
        constructor
        · linarith
        · push_cast; linarith
      · simp only [μ, a, Fin.cons_succ]
        constructor
        · exact h0
        · push_cast; linarith
    · rw [Fin.sum_univ_succ]
      simp [a]
  have hsum : ∀ t : ℝ, polygonPerimeterSum μ (a t) =
      regularHyperbolicPolygonPerimeter 24 (4 * Real.pi - 12 * t) +
        12 * regularHyperbolicPolygonPerimeter 3 t := by
    intro t
    unfold polygonPerimeterSum
    rw [Fin.sum_univ_succ]
    simp [μ, a]
  have hside : AdmissibleSideData 2 μ := by
    refine ⟨le_refl _, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j <;> simp [μ]
    · rw [Fin.sum_univ_succ]
      simp [μ]; norm_num
  have h := H 2 μ hside (by rw [hA]; exact ⟨a 1, hadm 1 one_pos (by linarith [Real.pi_gt_three])⟩)
  unfold rightAngledRegularHyperbolicPolygonPerimeter at h
  rw [hA] at h
  norm_num at h
  have hcont : ContinuousAt (fun t : ℝ =>
      regularHyperbolicPolygonPerimeter 24 (4 * Real.pi - 12 * t) +
        12 * regularHyperbolicPolygonPerimeter 3 t) 0 := by
    apply ContinuousAt.add
    · refine ContinuousAt.comp (g := regularHyperbolicPolygonPerimeter 24)
        (x410_perim_contAt 24 (by norm_num) _ ?_) (by fun_prop)
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> · push_cast; linarith
    · apply ContinuousAt.mul continuousAt_const
      refine x410_perim_contAt 3 le_rfl _ ?_
      rw [zero_div, add_zero]; exact x410_cos_pos 3 le_rfl
  have hval : (fun t : ℝ => regularHyperbolicPolygonPerimeter 24 (4 * Real.pi - 12 * t) +
        12 * regularHyperbolicPolygonPerimeter 3 t) 0 <
      regularHyperbolicPolygonPerimeter 12 (4 * Real.pi) := by
    simp only [mul_zero, sub_zero, x410_perim_zero 3 le_rfl, add_zero]
    exact x410_key
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hval))
  have hpos : 0 < regularHyperbolicPolygonPerimeter 12 (4 * Real.pi) := by
    refine lt_of_le_of_lt ?_ x410_key
    unfold regularHyperbolicPolygonPerimeter
    apply mul_nonneg (by positivity)
    apply Real.arcosh_nonneg
    rw [one_le_div]
    · apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · push_cast; linarith
      · push_cast; linarith
    · apply Real.cos_pos_of_mem_Ioo
      constructor <;> · push_cast; linarith
  unfold perimeterInfimum at h
  have hbdd : BddBelow {p : ℝ | ∃ α : Fin 13 → ℝ,
      AdmissibleAreaVector μ (4 * Real.pi) α ∧ p = polygonPerimeterSum μ α} := by
    by_contra hb
    rw [Real.sInf_of_not_bddBelow hb] at h
    linarith
  let t := min (ε / 2) 1
  have ht0 : 0 < t := lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have ht2 : t ≤ ε / 2 := min_le_left _ _
  have h1 := csInf_le hbdd ⟨a t, hadm t ht0 (by linarith [Real.pi_gt_three]), rfl⟩
  have h2 := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith)
  rw [hsum t, h] at h1
  linarith
