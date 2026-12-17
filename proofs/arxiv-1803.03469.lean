import OMAStatements.S_arxiv_1803_03469
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply Nat.le_floor
  have hs : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have tele : ∀ m, m ≤ n → ∑ k ∈ Finset.Icc 1 m, (q (k + 1) - q k) = q (m + 1) - q 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      ring
  have hsum : ∑ k ∈ Finset.Icc 1 n, |q (k + 1) - q k| ≤ 1 := by
    have h : ∀ k ∈ Finset.Icc 1 n, |q (k + 1) - q k| = q (k + 1) - q k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact abs_of_nonneg (sub_nonneg.2 (hmono k (k + 1) hk.1 (by omega) (by omega)))
    rw [Finset.sum_congr rfl h, tele n le_rfl]
    have h1 := hbd (n + 1) (by omega) le_rfl
    have h2 := hbd 1 le_rfl (by omega)
    linarith
  have h2 := Finset.sum_le_sum (fun k hk => (Finset.mem_filter.1 hk).2.le :
    ∀ k ∈ (Finset.Icc 1 n).filter
      (fun k => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) < |q (k + 1) - q k|),
      1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ |q (k + 1) - q k|)
  have h3 : ∑ k ∈ (Finset.Icc 1 n).filter
      (fun k => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) < |q (k + 1) - q k|), |q (k + 1) - q k| ≤
      ∑ k ∈ Finset.Icc 1 n, |q (k + 1) - q k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h4 := h2.trans (h3.trans hsum)
  rw [mul_one_div, div_le_one hs] at h4
  exact h4
