import OMAStatements.S_mo_117409
theorem OMA.solution : type_of% @OMA.S_mo_117409.main := by
  intro J _ a b δ L W w C F U S K _ _ _ _ gain nonneg init reg embed estimate glue
  let r (n : ℕ) := max a (b - n * δ)
  have lower (n) : a ≤ r n := le_max_left _ _
  have upper (n) : r n ≤ max a b := by
    exact max_le_max le_rfl (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) gain.le))
  have improve (n : ℕ) : L (r n) := by
    induction n with
    | zero => simpa [r] using init
    | succ n ih =>
      have next := embed _ (lower n) (upper n) (reg _ (lower n) (upper n) ih)
      have step : r (n+1) = max a (r n - δ) := by
        unfold r
        rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
        rcases le_total a (b - n*δ) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, max_eq_left (by linarith : b - n*δ - δ ≤ a),
            max_eq_left (by linarith : a - δ ≤ a)]
      rwa [step]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  have hit : r n = a :=
    max_eq_left (by linarith [(div_lt_iff₀ gain).mp hn])
  have low : L a := hit ▸ improve n
  have high := reg a le_rfl (le_max_left _ _) low
  refine ⟨low, high, (glue high).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    estimate j low (high j)) nonneg
