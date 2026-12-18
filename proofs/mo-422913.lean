import OMAStatements.S_mo_422913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  intro X hX hX0 Y hY
  constructor
  · intro hc
    have hx : ∀ i j, X j i = - X i j := fun i j => by
      have h := congrFun (congrFun hX i) j
      simpa [Matrix.transpose_apply] using h
    have hy : ∀ i j, Y j i = - Y i j := fun i j => by
      have h := congrFun (congrFun hY i) j
      simpa [Matrix.transpose_apply] using h
    have hX00 : X 0 0 = 0 := by linarith [hx 0 0]
    have hX11 : X 1 1 = 0 := by linarith [hx 1 1]
    have hX22 : X 2 2 = 0 := by linarith [hx 2 2]
    have hX10 : X 1 0 = - X 0 1 := hx 0 1
    have hX20 : X 2 0 = - X 0 2 := hx 0 2
    have hX21 : X 2 1 = - X 1 2 := hx 1 2
    have hY00 : Y 0 0 = 0 := by linarith [hy 0 0]
    have hY11 : Y 1 1 = 0 := by linarith [hy 1 1]
    have hY22 : Y 2 2 = 0 := by linarith [hy 2 2]
    have hY10 : Y 1 0 = - Y 0 1 := hy 0 1
    have hY20 : Y 2 0 = - Y 0 2 := hy 0 2
    have hY21 : Y 2 1 = - Y 1 2 := hy 1 2
    have e01 := congrFun (congrFun hc 0) 1
    have e02 := congrFun (congrFun hc 0) 2
    have e12 := congrFun (congrFun hc 1) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hX00, hX11, hX22, hX10, hX20, hX21,
      hY00, hY11, hY22, hY10, hY20, hY21] at e01 e02 e12
    have c1 : X 0 2 * Y 1 2 = X 1 2 * Y 0 2 := by linarith
    have c2 : X 0 1 * Y 1 2 = X 1 2 * Y 0 1 := by linarith
    have c3 : X 0 1 * Y 0 2 = X 0 2 * Y 0 1 := by linarith
    have reduce : ∀ k : ℝ, Y 0 1 = k * X 0 1 → Y 0 2 = k * X 0 2 → Y 1 2 = k * X 1 2 →
        Y = k • X := by
      intro k h1 h2 h3
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, hX00, hX11, hX22, hX10, hX20, hX21,
          hY00, hY11, hY22, hY10, hY20, hY21, h1, h2, h3]
    have fin : ∀ p q : ℝ, q ≠ 0 → Y 0 1 * q = p * X 0 1 → Y 0 2 * q = p * X 0 2 →
        Y 1 2 * q = p * X 1 2 → ∃ c : ℝ, Y = c • X := by
      intro p q hq h1 h2 h3
      refine ⟨p / q, reduce _ ?_ ?_ ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hq]; exact h1
      · rw [div_mul_eq_mul_div, eq_div_iff hq]; exact h2
      · rw [div_mul_eq_mul_div, eq_div_iff hq]; exact h3
    by_cases ha : X 0 1 = 0
    · by_cases hb : X 0 2 = 0
      · by_cases hc' : X 1 2 = 0
        · exfalso
          apply hX0
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [hX00, hX11, hX22, hX10, hX20, hX21, ha, hb, hc']
        · exact fin (Y 1 2) (X 1 2) hc' (by linarith) (by linarith) (by linarith)
      · exact fin (Y 0 2) (X 0 2) hb (by linarith) (by linarith) (by linarith)
    · exact fin (Y 0 1) (X 0 1) ha (by linarith) (by linarith) (by linarith)
  · rintro ⟨c, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
