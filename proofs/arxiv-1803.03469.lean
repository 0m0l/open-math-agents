import OMAStatements.S_arxiv_1803_03469

theorem OMA.tele (q : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (q (k + 1) - q k) = q (m + 1) - q 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set S := (Finset.Icc 1 (N - 1)).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hnn : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := hmono k (k + 1) hk.1 (by omega) (by omega)
    linarith
  have h1 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ ∑ k ∈ S, (q (k + 1) - q k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_filter] at hk
    have := hnn k hk.1
    rw [abs_of_nonneg this] at hk
    exact hk.2.le
  have h2 : ∑ k ∈ S, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k hk _ => hnn k hk)
  have h3 := OMA.tele q (N - 1)
  rw [show N - 1 + 1 = N by omega] at h3
  have hb1 := hbd 1 le_rfl hN
  have hbN := hbd N hN le_rfl
  have h4 : (S.card : ℝ) ≤ Real.sqrt N := by
    have : (S.card : ℝ) * (1 / Real.sqrt N) ≤ 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hs] at this
    linarith
  exact Nat.le_floor h4
