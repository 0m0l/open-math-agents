import OMAStatements.S_mo_186504

open OMA.S_mo_186504
open scoped Matrix

private theorem preserves_mul (a b : Matrix (Fin 2) (Fin 2) ℤ)
    (ha : ∀ v, qG2 (a.mulVec v) = qG2 v)
    (hb : ∀ v, qG2 (b.mulVec v) = qG2 v) :
    ∀ v, qG2 ((a * b).mulVec v) = qG2 v := by
  intro v
  rw [← Matrix.mulVec_mulVec, ha, hb]

private theorem preserves_first (v : Fin 2 → ℤ) :
    qG2 (s1G2.mulVec v) = qG2 v := by
  simp [qG2, s1G2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem preserves_second (v : Fin 2 → ℤ) :
    qG2 (s2G2.mulVec v) = qG2 v := by
  simp [qG2, s2G2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem preserves_power (k : ℕ) :
    ∀ v, qG2 (((s1G2 * s2G2) ^ k).mulVec v) = qG2 v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact preserves_mul _ _ ih (preserves_mul _ _ preserves_first preserves_second)

private theorem sym_expansion (x : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, x i * (symF4 i j : ℝ) * x j) =
    2 * (x 0 - x 1 / 2) ^ 2 + (3 / 2 : ℝ) * (x 1 - 4 * x 2 / 3) ^ 2 +
      (4 / 3 : ℝ) * (x 2 - 3 * x 3 / 2) ^ 2 + x 3 ^ 2 := by
  simp [Fin.sum_univ_succ, symF4]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_186504.main := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ?_, ⟨?_, ?_, ?_⟩, sym_expansion, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro k hk₁ hk₂
    interval_cases k <;> decide
  · decide
  · intro w hw
    simp only [weylG2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> interval_cases k <;> decide
  · intro w hw
    simp only [weylG2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact preserves_power k
    · exact preserves_mul _ _ preserves_first (preserves_power k)
  · decide
  · intro r hr
    unfold g2Roots at hr
    fin_cases hr <;> decide
  · intro r hr
    unfold g2Roots at hr
    fin_cases hr <;> decide
  · decide
  · decide
  · decide
  · decide
  · intro x hx
    rw [sym_expansion] at hx
    have h0 : (x 0 - x 1 / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - 4 * x 2 / 3),
        sq_nonneg (x 2 - 3 * x 3 / 2), sq_nonneg (x 3)]
    have h1 : (x 1 - 4 * x 2 / 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - 4 * x 2 / 3),
        sq_nonneg (x 2 - 3 * x 3 / 2), sq_nonneg (x 3)]
    have h2 : (x 2 - 3 * x 3 / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - 4 * x 2 / 3),
        sq_nonneg (x 2 - 3 * x 3 / 2), sq_nonneg (x 3)]
    have h3 : x 3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - 4 * x 2 / 3),
        sq_nonneg (x 2 - 3 * x 3 / 2), sq_nonneg (x 3)]
    have z0 : x 0 - x 1 / 2 = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using h0)).elim id id
    have z1 : x 1 - 4 * x 2 / 3 = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using h1)).elim id id
    have z2 : x 2 - 3 * x 3 / 2 = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using h2)).elim id id
    have z3 : x 3 = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using h3)).elim id id
    funext i
    fin_cases i
    · change x 0 = 0
      linarith
    · change x 1 = 0
      linarith
    · change x 2 = 0
      linarith
    · exact z3
  · decide
