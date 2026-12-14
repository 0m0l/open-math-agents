import OMAStatements.S_arxiv_2104_07492

open OMA.S_arxiv_2104_07492

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07492.main := by
  intro ι eigen q n a₀ a heigen hanti hq
  obtain ⟨c, C, hc, hbounds⟩ := hq
  let d : ℝ := (c / 2) / ((n + 1 : ℕ) : ℝ)
  have hcard : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hd : 0 < d := div_pos (half_pos hc) hcard
  have hscale : ((n + 1 : ℕ) : ℝ) * d = c / 2 := by
    dsimp [d]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hcard)]
  have heigen_pos (k : ι) : 0 < eigen k := lt_of_lt_of_le zero_lt_one (heigen k)
  have ha (i : Fin (n + 1)) : a i ≤ a₀ := by
    simpa using (hanti (Fin.succ_pos i)).le
  let noise : Fin (n + 1) → ι → ℝ := fun i k => Real.sqrt (d * eigen k ^ a i)
  have hnoise (i : Fin (n + 1)) (k : ι) :
      (noise i k)^2 = d * eigen k ^ a i :=
    Real.sq_sqrt (mul_nonneg hd.le (Real.rpow_nonneg (heigen_pos k).le _))
  have hsum (k : ι) : (∑ i, (noise i k)^2) ≤ (c / 2) * eigen k ^ a₀ := by
    calc
      (∑ i, (noise i k)^2) ≤ ∑ _i : Fin (n + 1), d * eigen k ^ a₀ := by
        apply Finset.sum_le_sum
        intro i _
        rw [hnoise]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (heigen k) (ha i)) hd.le
      _ = (c / 2) * eigen k ^ a₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, hscale]
  let r : ι → ℝ := fun k => (q k)^2 - ∑ i, (noise i k)^2
  have hr_lower (k : ι) : (c / 2) * eigen k ^ a₀ ≤ r k := by
    dsimp [r]
    linarith [(hbounds k).1, hsum k]
  have hr_nonneg (k : ι) : 0 ≤ r k :=
    le_trans (mul_nonneg (half_pos hc).le (Real.rpow_nonneg (heigen_pos k).le _))
      (hr_lower k)
  have hr_upper (k : ι) : r k ≤ C * eigen k ^ a₀ := by
    have hnonneg : 0 ≤ ∑ i, (noise i k)^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (noise i k))
    exact (sub_le_self _ hnonneg).trans (hbounds k).2
  let q₀ : ι → ℝ := fun k => Real.sqrt (r k)
  have hq₀ (k : ι) : (q₀ k)^2 = r k := Real.sq_sqrt (hr_nonneg k)
  refine ⟨q₀, noise, ⟨c / 2, C, half_pos hc, ?_⟩, ?_, ?_⟩
  · intro k
    rw [hq₀]
    exact ⟨hr_lower k, hr_upper k⟩
  · intro i
    refine ⟨d, d, hd, ?_⟩
    intro k
    rw [hnoise]
    exact ⟨le_rfl, le_rfl⟩
  · intro k
    rw [hq₀]
    exact (sub_add_cancel _ _).symm
