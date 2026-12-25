import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1

open Set Filter Topology

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1.H1
  intro Φ M _ _ _ _ _ _ _
  -- Choose the terminal width zero and keep the rescaled quantity constant.
  let C := 2 * Real.pi * (5 : ℝ) ^ (1 / 4 : ℝ)
  let w := fun x : ℝ => (C - 2 * Real.pi * (4 * x + 1) ^ (1 / 4 : ℝ)) *
    (4 * x + 1) ^ (3 / 4 : ℝ)
  have hw (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ w x := by
    have h : 0 < 4 * x + 1 := by linarith [hx.1]
    refine mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      (by positivity)
    exact Real.rpow_le_rpow h.le (by linarith [hx.2]) (by norm_num)
  have hΦ (x : ℝ) (hx : 0 ≤ x) : Φ w x = C := by
    have h : 0 < 4 * x + 1 := by positivity
    dsimp [Φ, w]
    rw [mul_assoc, ← Real.rpow_add h, add_neg_cancel, Real.rpow_zero, mul_one, sub_add_cancel]
  refine ⟨w 0, hw 0 (by simp), Or.inr ⟨1, fun i => i, fun _ => w, by simp, by simp,
    fun _ _ hij => Nat.cast_le.mpr hij, rfl, by simpa using hw 1 (by simp), ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    simpa using hw
  · intro i hi
    unfold w
    fun_prop (disch := norm_num)
  · intro i hi x hx r hr
    have hx0 : 0 ≤ x := (Nat.cast_nonneg i).trans hx.1
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with y hy
    change x < y at hy
    rw [hΦ y (hx0.trans hy.le), hΦ x hx0, sub_self, mul_zero]
    exact hr
  · exact fun _ _ => le_rfl
