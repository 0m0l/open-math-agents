import OMAStatements.S_oeis_a282089

/-
b n = tan (pi / 2^(n+3)) by the sqrtTwoAddSeries formulas, so c n = tan (pi/4 - pi / 2^(n+3))
by the tangent addition formula. The limit is the derivative of tan at pi/4 (which is 2), and
summability follows because 1 - c n is O(2^(-n)).
-/

open Filter Real Asymptotics OMA.S_oeis_a282089 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282089.main := by
  have A : ∀ n, a n = sqrtTwoAddSeries 0 (n + 1) := fun n => by
    induction n <;> simp [a, sqrtTwoAddSeries, *]
  have p : ∀ n, 0 < π / 2 ^ (n + 3) ∧ π / 2 ^ (n + 3) ≤ π / 2 ^ 3 := fun n => ⟨by positivity, by gcongr <;> simp⟩
  have B : ∀ n, b n = tan (π / 2 ^ (n + 3)) := fun n => by
    rw [b, A, A, tan_eq_sin_div_cos, sin_pi_over_two_pow_succ, cos_pi_over_two_pow]
    ring
  have C : ∀ n, c n = tan (π / 4 - π / 2 ^ (n + 3)) := fun n => n.recAux (by rw [c, B]; ring_nf) fun n i => by
    rw [c, i, B, ← tan_add' (by constructor <;> refine cos_ne_zero_iff.1 (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> linarith [p n, p (n + 1)])]
    ring_nf
  refine ⟨?_, summable_of_isBigO_nat (summable_geometric_two' 2⁻¹) (isBigO_of_div_tendsto_nhds (by simp) π ?_)⟩ <;>
  convert ((hasDerivAt_tan (x := π / 4) (by simp)).tendsto_slope_zero_left.comp (tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds (x := -π)).div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 3)),
      by simp [neg_div, p]⟩)).const_mul (π / 2) using 2 <;> simp [C, div_pow] <;> field_simp <;> ring
