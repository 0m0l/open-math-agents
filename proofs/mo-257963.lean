import OMAStatements.S_mo_257963
open MeasureTheory Matrix OMA.S_mo_257963
-- The diagonal sum is rotation invariant (orthogonal U preserves the dot product), so integrating
-- it with integral_finsetSum gives area times the sum equal to N; the four claims then follow by field_simp.
theorem OMA.solution : type_of% @OMA.S_mo_257963.main := by
  intro d N m μ _ Y hA ho hr x r
  have hc y : ∑ i, Y i y * Y i y = ∑ i, Y i x * Y i x := by
    obtain ⟨U, hU, h⟩ := hr x y
    rw [← dotProduct, ← h, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU, vecMul_one]
    rfl
  have := integral_finsetSum .univ fun i _ => (ho i i).1
  simp [hc, (ho _ _).2] at this
  have hs : ∑ i, Y i x ^ 2 = N / μ.real Set.univ := eq_div_of_mul_eq hA.ne' (by simpa [sq, mul_comm] using this)
  simp only [mul_pow, ← Finset.mul_sum, hs, Real.sq_sqrt hA.le]
  refine ⟨by ring, by field_simp; ring, by field_simp; ring, ?_⟩
  rcases eq_or_ne N 0 with h | h <;> field_simp [h] <;> simp [h] <;> constructor <;> intro <;> nlinarith
