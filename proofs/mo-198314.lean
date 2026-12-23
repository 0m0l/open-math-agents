import OMAStatements.S_mo_198314

open OMA.S_mo_198314 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro u v p q hu hv hnn hu1 hv1 hu0 hv0 hp hp1 hq hq1
  have hpq : 0 < p + q := by linarith
  have c1 : 0 ≤ q / (p + q) := div_nonneg hq.le hpq.le
  have c2 : 0 ≤ p / (p + q) := div_nonneg hp.le hpq.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨a, b⟩ := hnn y
    unfold g
    split_ifs
    · have : 0 ≤ 1 - p := by linarith
      exact add_nonneg (mul_nonneg this a) (mul_nonneg hp.le b)
    · have : 0 ≤ 1 - q := by linarith
      exact add_nonneg (mul_nonneg hq.le a) (mul_nonneg this b)
  · intro x
    unfold g
    split_ifs
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
        integral_const_mul, hu1, hv1]
      ring
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
        integral_const_mul, hu1, hv1]
      ring
  · intro x
    obtain ⟨a, b⟩ := hnn x
    unfold f
    exact add_nonneg (mul_nonneg c1 a) (mul_nonneg c2 b)
  · unfold f
    rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
      integral_const_mul, hu1, hv1]
    field_simp
    ring
  · intro y
    have key : (fun x => f u v p q x * g u v p q x y) = fun x =>
        u x * (q / (p + q) * ((1 - p) * u y + p * v y)) +
          v x * (p / (p + q) * (q * u y + (1 - q) * v y)) := by
      funext x
      unfold f g
      split_ifs with h
      · rw [hv0 x h]; ring
      · rw [hu0 x (not_lt.mp h)]; ring
    rw [key, integral_add (hu.mul_const _) (hv.mul_const _), integral_mul_const,
      integral_mul_const, hu1, hv1]
    unfold f
    field_simp
    ring
