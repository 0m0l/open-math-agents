import OMAStatements.S_mo_349145

open OMA.S_mo_349145
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_349145.main := by
  intro V _ _ G _ hG
  let d : V → ℝ := fun i => Real.sqrt (G.degree i)
  let a : V → V → ℝ := fun i j => if G.Adj i j then 1 else 0
  have hd : ∀ i, 0 < d i := by
    intro i
    apply Real.sqrt_pos.mpr
    exact_mod_cast hG i
  have hd0 : ∀ i, d i ≠ 0 := fun i => (hd i).ne'
  have hd2 : ∀ i, d i ^ 2 = (G.degree i : ℝ) := fun i =>
    Real.sq_sqrt (Nat.cast_nonneg _)
  have ha : ∀ i, (∑ j, a i j) = (G.degree i : ℝ) := fun i =>
    (G.degree_eq_sum_if_adj (R := ℝ) i).symm
  have hw : ∀ i j, walkMat G i j = a i j / d i ^ 2 := by
    intro i j
    rw [hd2]
    rfl
  have hn : ∀ i j, normMat G i j = a i j / (d i * d j) := by
    intro i j
    rfl
  have hnonneg : ∀ i j, 0 ≤ walkMat G i j := by
    intro i j
    rw [hw]
    apply div_nonneg _ (sq_nonneg _)
    change 0 ≤ (if G.Adj i j then (1 : ℝ) else 0)
    split <;> norm_num
  have hrow : ∀ i, (∑ j, walkMat G i j) = 1 := by
    intro i
    simp_rw [hw]
    rw [← Finset.sum_div, ha, hd2]
    apply div_self
    exact_mod_cast (hG i).ne'
  have hscale (x : V → ℝ) (i : V) :
      (normMat G).mulVec x i / d i =
        ∑ j, walkMat G i j * (x j / d j) := by
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [hn, hw]
    field_simp [hd0 i, hd0 j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    rw [hn, hn, mul_comm (d j) (d i)]
    change (if G.Adj j i then (1 : ℝ) else 0) / _ =
      (if G.Adj i j then 1 else 0) / _
    by_cases h : G.Adj i j
    · simp [h, h.symm]
    · have h' : ¬ G.Adj j i := fun hji => h (hji.symm)
      simp [h, h']
  · let B : Matrix V V ℝ := Matrix.diagonal d * walkMat G
    let C : Matrix V V ℝ := Matrix.diagonal (fun i => (d i)⁻¹)
    have hBC : B * C = normMat G := by
      ext i j
      change (Matrix.diagonal d * walkMat G *
        Matrix.diagonal (fun k => (d k)⁻¹)) i j = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hw, hn]
      field_simp [hd0 i, hd0 j]
    have hCB : C * B = walkMat G := by
      ext i j
      change (Matrix.diagonal (fun k => (d k)⁻¹) *
        (Matrix.diagonal d * walkMat G)) i j = _
      rw [Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, inv_mul_cancel₀ (hd0 i), one_mul]
    rw [← hBC, Matrix.charpoly_mul_comm, hCB]
  · change (normMat G).mulVec d = d
    funext i
    have h := hscale d i
    simp only [div_self (hd0 _), mul_one, hrow] at h
    exact (div_eq_iff (hd0 i)).mp h |>.trans (one_mul _)
  · intro μ hμ
    obtain ⟨x, hx, heig⟩ := hμ
    let y : V → ℝ := fun i => x i / d i
    have hy : y ≠ 0 := by
      intro hz
      apply hx
      funext i
      have hi : y i = 0 := congrFun hz i
      exact (div_eq_zero_iff.mp hi).resolve_right (hd0 i)
    have hy' : ∃ j, y j ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    obtain ⟨j, hj⟩ := hy'
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun k => |y k|) ⟨j, Finset.mem_univ j⟩
    have hpos : 0 < |y i| :=
      lt_of_lt_of_le (abs_pos.mpr hj) (hi j (Finset.mem_univ j))
    have he : μ * y i = ∑ k, walkMat G i k * y k := by
      have h := hscale x i
      rw [heig] at h
      change (μ * x i) / d i = _ at h
      rw [mul_div_assoc] at h
      exact h
    have hb : |μ| * |y i| ≤ |y i| := calc
      |μ| * |y i| = |μ * y i| := (abs_mul _ _).symm
      _ = |∑ k, walkMat G i k * y k| := by rw [he]
      _ ≤ ∑ k, |walkMat G i k * y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, walkMat G i k * |y i| := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (hnonneg i k)]
        exact mul_le_mul_of_nonneg_left (hi k hk) (hnonneg i k)
      _ = |y i| := by rw [← Finset.sum_mul, hrow, one_mul]
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hb) hpos
