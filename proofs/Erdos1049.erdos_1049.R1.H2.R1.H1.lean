import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R1

-- Step Erdos1049.erdos_1049.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1049.erdos_1049.R1.H2.R1
-- Credit: @poyih
-- H1 := ∀ r : ℝ, 0 < r → r < 1 → ∀ N : ℕ,     let f : ℕ → ℝ := fun n => ((n + 1).divisors.card : ℝ) * r ^ (n + 1)     let R := (∑' n, f n) - ∑ n ∈ Finset.range N, f n     0 ≤ R ∧ R ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2

/-
Proof: the tail `R = ∑' n, f (n + N)` is a sum of nonnegative terms, and `d(m) ≤ m` gives
`f (n + N) ≤ (n + N + 1) r ^ (n + N + 1) = r ^ (N + 1) * (n r ^ n + (N + 1) r ^ n)`, whose sum is
`r ^ (N + 1) * (r / (1 - r) ^ 2 + (N + 1) / (1 - r)) = r ^ (N + 1) * ((N + 1) - N r) / (1 - r) ^ 2`,
which is at most `(N + 1) r ^ (N + 1) / (1 - r) ^ 2`.
-/

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R1.H1 := by
  intro r hr0 hr1 N
  show 0 ≤ (∑' n : ℕ, ((n + 1).divisors.card : ℝ) * r ^ (n + 1)) -
        ∑ n ∈ Finset.range N, ((n + 1).divisors.card : ℝ) * r ^ (n + 1) ∧
      (∑' n : ℕ, ((n + 1).divisors.card : ℝ) * r ^ (n + 1)) -
        ∑ n ∈ Finset.range N, ((n + 1).divisors.card : ℝ) * r ^ (n + 1) ≤
      (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ,
      f = fun n : ℕ => ((n + 1).divisors.card : ℝ) * r ^ (n + 1) := ⟨_, rfl⟩
  have e1 : (∑' n : ℕ, ((n + 1).divisors.card : ℝ) * r ^ (n + 1)) = ∑' n : ℕ, f n := by
    simp only [hf]
  have e2 : (∑ n ∈ Finset.range N, ((n + 1).divisors.card : ℝ) * r ^ (n + 1)) =
      ∑ n ∈ Finset.range N, f n := by
    simp only [hf]
  rw [e1, e2]
  have hr0' : 0 ≤ r := hr0.le
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  -- the comparison series `g n = (n + N + 1) r ^ (n + N + 1)`
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs0 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0' hr1
  have hs2 : Summable (fun n : ℕ => ((N : ℝ) + 1) * r ^ n) := hs0.mul_left ((N : ℝ) + 1)
  have hs3 : Summable (fun n : ℕ => (n : ℝ) * r ^ n + ((N : ℝ) + 1) * r ^ n) := hs1.add hs2
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ,
      g = fun n : ℕ => r ^ (N + 1) * ((n : ℝ) * r ^ n + ((N : ℝ) + 1) * r ^ n) := ⟨_, rfl⟩
  have hgs : Summable g := by
    rw [hg]
    exact hs3.mul_left (r ^ (N + 1))
  have hgt : ∑' n : ℕ, g n = r ^ (N + 1) * (r / (1 - r) ^ 2 + ((N : ℝ) + 1) * (1 - r)⁻¹) := by
    simp only [hg]
    rw [hs3.tsum_mul_left (r ^ (N + 1)), hs1.tsum_add hs2, hs0.tsum_mul_left ((N : ℝ) + 1),
      tsum_coe_mul_geometric_of_norm_lt_one hnorm, tsum_geometric_of_lt_one hr0' hr1]
  -- termwise facts
  have hnn : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    simp only [hf]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0' _)
  have hle : ∀ n : ℕ, f (n + N) ≤ g n := by
    intro n
    simp only [hf, hg]
    have hc : ((n + N + 1).divisors.card : ℝ) ≤ (n : ℝ) + N + 1 := by
      exact_mod_cast Nat.card_divisors_le_self (n + N + 1)
    have hp : 0 ≤ r ^ (n + N + 1) := pow_nonneg hr0' _
    have heq : ((n : ℝ) + N + 1) * r ^ (n + N + 1) =
        r ^ (N + 1) * ((n : ℝ) * r ^ n + ((N : ℝ) + 1) * r ^ n) := by
      ring
    calc ((n + N + 1).divisors.card : ℝ) * r ^ (n + N + 1)
        ≤ ((n : ℝ) + N + 1) * r ^ (n + N + 1) := mul_le_mul_of_nonneg_right hc hp
      _ = r ^ (N + 1) * ((n : ℝ) * r ^ n + ((N : ℝ) + 1) * r ^ n) := heq
  have hshift : Summable (fun n : ℕ => f (n + N)) :=
    Summable.of_nonneg_of_le (fun n => hnn (n + N)) hle hgs
  have hfs : Summable f := (summable_nat_add_iff N).1 hshift
  have hsplit := hfs.sum_add_tsum_nat_add N
  have hR : (∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n = ∑' n : ℕ, f (n + N) := by
    linarith
  -- the closed form is below the claimed bound
  have hfin : r ^ (N + 1) * (r / (1 - r) ^ 2 + ((N : ℝ) + 1) * (1 - r)⁻¹) ≤
      (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 := by
    have hs : (0 : ℝ) < 1 - r := sub_pos.mpr hr1
    have hs' : (1 - r) ≠ 0 := hs.ne'
    have hkey : (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 -
        r ^ (N + 1) * (r / (1 - r) ^ 2 + ((N : ℝ) + 1) * (1 - r)⁻¹) =
        r ^ (N + 1) * ((N : ℝ) * r) / (1 - r) ^ 2 := by
      field_simp
      ring
    have hnn' : 0 ≤ r ^ (N + 1) * ((N : ℝ) * r) / (1 - r) ^ 2 :=
      div_nonneg (mul_nonneg (pow_nonneg hr0' _) (mul_nonneg (Nat.cast_nonneg N) hr0'))
        (sq_nonneg _)
    linarith
  rw [hR]
  refine ⟨tsum_nonneg (fun n => hnn (n + N)), ?_⟩
  calc ∑' n : ℕ, f (n + N) ≤ ∑' n : ℕ, g n := hshift.tsum_le_tsum hle hgs
    _ = r ^ (N + 1) * (r / (1 - r) ^ 2 + ((N : ℝ) + 1) * (1 - r)⁻¹) := hgt
    _ ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 := hfin
