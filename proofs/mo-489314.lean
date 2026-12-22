import OMAStatements.S_mo_489314

private lemma iter_deriv_X_pow (k : ℕ) :
    ∀ m : ℕ, k ≤ m →
      (Polynomial.derivative^[k]) ((Polynomial.X : Polynomial ℚ) ^ m) =
        Polynomial.C (∏ i ∈ Finset.range k, ((m - i : ℕ) : ℚ)) *
          (Polynomial.X : Polynomial ℚ) ^ (m - k) := by
  induction k with
  | zero =>
    intro m _
    simp
  | succ k ih =>
    intro m hm
    rw [Function.iterate_succ_apply', ih m (Nat.le_of_succ_le hm)]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    rw [Polynomial.derivative_X_pow]
    have hmk : m - k - 1 = m - (k + 1) := by omega
    rw [hmk, Finset.prod_range_succ, map_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_489314.main := by
  intro d hd
  refine ⟨∏ j ∈ Finset.Icc 1 d, (Polynomial.X + Polynomial.C ((j : ℚ) / d)), ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)
  · rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := d) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩) ?_
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hd0]
  · intro r hr
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hr
    rcases hr with ⟨j, hj, hjeq⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hjeq
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpos : (0 : ℚ) < (j : ℚ) / d := by positivity
    linarith
  · intro s
    have hle : d ≤ d * (s + 1) := by nlinarith
    rw [iter_deriv_X_pow d (d * (s + 1)) hle]
    have hsub : d * (s + 1) - d = d * s := by rw [mul_add, mul_one, Nat.add_sub_cancel]
    rw [hsub]
    congr 2
    rw [Polynomial.eval_prod]
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (d : ℚ) ^ d = ∏ _j ∈ Finset.Icc 1 d, (d : ℚ) := by
      rw [Finset.prod_const, Nat.card_Icc]
      simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun i _ => d - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hnat : d * (s + 1) - i = d * s + (d - i) := by
        rw [mul_add, mul_one]
        omega
      rw [hnat]
      push_cast
      field_simp [hd0]
