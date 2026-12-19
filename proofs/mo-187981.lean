import OMAStatements.S_mo_187981

open OMA.S_mo_187981
open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_187981.main := by
  intro h E hh hE
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hc : phaseCount h E = E / h := by
    unfold phaseCount
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * E)]
    field_simp
    <;> ring
  refine ⟨hc, ?_, ?_⟩
  · intro x
    unfold momentumDensity
    by_cases hs : 0 ≤ 2 * E - x ^ 2
    · have hr := Real.sqrt_nonneg (2 * E - x ^ 2)
      have hsq := Real.sq_sqrt hs
      have he : {p : ℝ | (p^2 + x^2) / 2 ≤ E} =
          Set.Icc (-Real.sqrt (2 * E - x^2)) (Real.sqrt (2 * E - x^2)) := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_Icc]
        constructor
        · intro hle
          exact abs_le_of_sq_le_sq' (by nlinarith : p^2 ≤ (Real.sqrt (2 * E - x^2))^2) hr
        · rintro ⟨hl, hu⟩
          have hz := sq_le_sq' hl hu
          nlinarith
      rw [he, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ Real.sqrt (2 * E - x^2) - -Real.sqrt (2 * E - x^2))]
      field_simp
      <;> ring
    · have he : {p : ℝ | (p^2 + x^2) / 2 ≤ E} = ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hle
        nlinarith [sq_nonneg p]
      rw [he, measure_empty, ENNReal.toReal_zero, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hs)]
      simp
  · have ht : 0 ≤ E / h + 1 / 2 := by positivity
    refine ⟨⌊E / h + 1 / 2⌋₊, ?_, ?_⟩
    · intro k
      rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff ht, Nat.cast_add, Nat.cast_one,
        mul_comm h, ← le_div_iff₀ hh]
      constructor <;> intro hk <;> linarith
    · rw [hc, abs_le]
      have hl := Nat.floor_le ht
      have hu := Nat.lt_floor_add_one (E / h + 1 / 2)
      constructor <;> linarith
