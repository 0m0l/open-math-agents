import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1

open CollatzConjecture Nat Finset

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H1.R3.H2.R1.H1`

We prove that uniform boundedness of the dyadic consecutive-triple density sums implies uniform
boundedness of the reciprocal-weighted mixed-triple prefix sums:
1. `collatz_iter_zero` proves `collatzStep^[t] 0 = 0`, so `0` does not reach `1` while `1` reaches
   `1` in `0` steps; hence `n = 0` is never a mixed triple.
2. `mixed_triple_shortcut_iff` replaces `(n, n + 1, 3 * n + 2)` by `(2 * n, 2 * n + 1, 2 * n + 2)`
   using `basin_double_iff` and `basin_odd_iff`.
3. `dyadic_sum_Ico` partitions `[1, 2 ^ K)` into dyadic blocks `[2 ^ k, 2 ^ (k + 1))` for
   `K = log 2 N + 1`, and `1 / (n + 1) ≤ 1 / 2 ^ k` on each block yields the bound `C`.
-/

private lemma collatz_iter_zero (t : ℕ) : collatzStep^[t] 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [collatzStep]

private lemma mixed_triple_shortcut_iff (n : ℕ) :
    (((∃ t : ℕ, collatzStep^[t] n = 1) ↔
      (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
     ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))) ↔
    (((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
      (∃ t : ℕ, collatzStep^[t] (2 * n + 2) = 1)) ∧
     ¬ ((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (2 * n + 1) = 1))) := by
  have h0 := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff n
  have h1 := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff (n + 1)
  have h2eq : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h2eq] at h1
  have hodd := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff n
  generalize (∃ t : ℕ, collatzStep^[t] n = 1) = P0 at h0 hodd ⊢
  generalize (∃ t : ℕ, collatzStep^[t] (n + 1) = 1) = P1 at h1 ⊢
  generalize (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1) = P2 at hodd ⊢
  generalize (∃ t : ℕ, collatzStep^[t] (2 * n) = 1) = Q0 at h0 ⊢
  generalize (∃ t : ℕ, collatzStep^[t] (2 * n + 2) = 1) = Q1 at h1 ⊢
  generalize (∃ t : ℕ, collatzStep^[t] (2 * n + 1) = 1) = Q2 at hodd ⊢
  tauto

private lemma dyadic_sum_Ico (f : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ Ico 1 (2 ^ K), f n =
      ∑ k ∈ range K, ∑ n ∈ Ico (2 ^ k) (2 ^ (k + 1)), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih]
    exact (sum_Ico_consecutive f
      (one_le_pow K 2 (by omega))
      (Nat.pow_le_pow_right (by omega) (le_succ K))).symm

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1.H1 := by
  intro C hdyad N
  classical
  let S : Set ℕ :=
    {n : ℕ | ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
              (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
             ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
                (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))}
  let f : ℕ → ℝ := Set.indicator S (fun n => (1 : ℝ) / ((n : ℝ) + 1))
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp only [f]
    by_cases hn : n ∈ S
    · rw [Set.indicator_of_mem hn]
      positivity
    · rw [Set.indicator_of_notMem hn]
  have h0_notMem : 0 ∉ S := by
    intro h0
    have h0' : ((∃ t : ℕ, collatzStep^[t] 0 = 1) ↔
        (∃ t : ℕ, collatzStep^[t] 1 = 1)) := h0.1
    have hzero_reaches : ∃ t : ℕ, collatzStep^[t] 0 = 1 :=
      h0'.mpr ⟨0, rfl⟩
    obtain ⟨t, ht⟩ := hzero_reaches
    rw [collatz_iter_zero t] at ht
    omega
  have hf0 : f 0 = 0 := Set.indicator_of_notMem h0_notMem _
  let K : ℕ := log 2 N + 1
  have hNK : N ≤ 2 ^ K :=
    le_of_lt (lt_pow_succ_log_self (by norm_num : 1 < 2) N)
  have hrange_eq : range (2 ^ K) = insert 0 (Ico 1 (2 ^ K)) := by
    have hpos : 0 < 2 ^ K := by positivity
    ext n
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have hprefix_le : ∑ n ∈ range N, f n ≤ ∑ n ∈ Ico 1 (2 ^ K), f n := by
    calc ∑ n ∈ range N, f n
        ≤ ∑ n ∈ range (2 ^ K), f n :=
          sum_le_sum_of_subset_of_nonneg (range_mono hNK) (fun n _ _ => hf_nn n)
      _ = ∑ n ∈ insert 0 (Ico 1 (2 ^ K)), f n := by rw [hrange_eq]
      _ = f 0 + ∑ n ∈ Ico 1 (2 ^ K), f n :=
          sum_insert (by simp only [mem_Ico]; omega)
      _ = ∑ n ∈ Ico 1 (2 ^ K), f n := by rw [hf0, zero_add]
  have hblock_le : ∀ k : ℕ,
      ∑ n ∈ Ico (2 ^ k) (2 ^ (k + 1)), f n ≤
        (({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
          ((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
           (∃ t : ℕ, collatzStep^[t] (2 * n + 2) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
             (∃ t : ℕ, collatzStep^[t] (2 * n + 1) = 1))} : Set ℕ).ncard : ℝ) /
        (2 ^ k : ℝ) := by
    intro k
    let A : Finset ℕ := (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n => n ∈ S)
    have hsum_A : ∑ n ∈ Ico (2 ^ k) (2 ^ (k + 1)), f n =
        ∑ n ∈ A, (1 : ℝ) / ((n : ℝ) + 1) := by
      dsimp only [A]
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [f]
      by_cases hn : n ∈ S
      · rw [Set.indicator_of_mem hn, if_pos hn]
      · rw [Set.indicator_of_notMem hn, if_neg hn]
    have hA_card : A.card =
        ({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
          ((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
           (∃ t : ℕ, collatzStep^[t] (2 * n + 2) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
             (∃ t : ℕ, collatzStep^[t] (2 * n + 1) = 1))} : Set ℕ).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp only [A, S, mem_coe, mem_filter, mem_Ico, Set.mem_ofPred_eq]
      exact and_assoc.trans
        (and_congr_right fun _ => and_congr_right fun _ => mixed_triple_shortcut_iff n)
    rw [hsum_A, ← hA_card]
    have hpt : ∀ n ∈ A, (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / (2 ^ k : ℝ) := by
      intro n hn
      have hlo : 2 ^ k ≤ n := (mem_Ico.mp (mem_filter.mp hn).1).1
      have hpos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hle : (2 ^ k : ℝ) ≤ (n : ℝ) + 1 := by
        have hloR : (2 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
        linarith
      exact one_div_le_one_div_of_le hpos hle
    calc ∑ n ∈ A, (1 : ℝ) / ((n : ℝ) + 1)
        ≤ ∑ _n ∈ A, (1 : ℝ) / (2 ^ k : ℝ) := sum_le_sum hpt
      _ = (A.card : ℝ) / (2 ^ k : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
  calc ∑ n ∈ range N, f n
      ≤ ∑ n ∈ Ico 1 (2 ^ K), f n := hprefix_le
    _ = ∑ k ∈ range K, ∑ n ∈ Ico (2 ^ k) (2 ^ (k + 1)), f n :=
        dyadic_sum_Ico f K
    _ ≤ ∑ k ∈ range K,
        (({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
          ((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
           (∃ t : ℕ, collatzStep^[t] (2 * n + 2) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
             (∃ t : ℕ, collatzStep^[t] (2 * n + 1) = 1))} : Set ℕ).ncard : ℝ) /
        (2 ^ k : ℝ) :=
        sum_le_sum (fun k _ => hblock_le k)
    _ ≤ C := hdyad K

