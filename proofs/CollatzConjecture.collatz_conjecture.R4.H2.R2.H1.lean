import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2

-- Step CollatzConjecture.collatz_conjecture.R4.H2.R2.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R4.H2.R2
-- Credit: @aaddbda

/-!
# Dyadic shell comparison

The reciprocal mass in a dyadic shell is at most its population divided by the
left endpoint. The same partition gives a logarithmic lower bound for the full
harmonic sum.
-/

private lemma dyadic_sum_Ico_Q (f : ℕ → ℚ) (K : ℕ) :
    ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K : ℕ), f n =
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (Finset.sum_Ico_consecutive f
        (Nat.one_le_pow K 2 (by omega))
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ K))).symm

set_option maxHeartbeats 500000 in
private lemma shell_harmonic_bound (S : ℕ → Prop) (K : ℕ) :
    ∑ n ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
      (Finset.Ico (1 : ℕ) (2 ^ K : ℕ)), (1 : ℚ) / n ≤
      ∑ j ∈ Finset.range K,
        ((@Finset.filter ℕ S (fun _ => Classical.propDecidable _)
          (Finset.Ico (2 ^ j) (2 ^ (j + 1)))).card : ℚ) / (2 ^ j : ℚ) := by
  classical
  have hfilter : (∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K : ℕ)).filter S, (1 : ℚ) / n) =
      ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K : ℕ), if S n then (1 : ℚ) / n else 0 := by
    rw [Finset.sum_filter]
  rw [hfilter, dyadic_sum_Ico_Q (fun n => if S n then (1 : ℚ) / n else 0) K]
  apply Finset.sum_le_sum
  intro j hj
  calc
    (∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ), if S n then (1 : ℚ) / n else 0)
        ≤ ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)).filter S,
            (1 : ℚ) / (2 ^ j : ℚ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum
          intro n hn
          by_cases hs : S n
          · simp only [hs, ↓reduceIte]
            simp only [Finset.mem_Ico] at hn
            have hpos : (0 : ℚ) < (2 ^ j : ℚ) := by positivity
            have hnq : (2 ^ j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn.1
            exact one_div_le_one_div_of_le hpos hnq
          · simp [hs]
    _ = ((@Finset.filter ℕ S (fun _ => Classical.propDecidable _)
          (Finset.Ico (2 ^ j) (2 ^ (j + 1)))).card : ℚ) / (2 ^ j : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma harmonic_dyadic_block (k : ℕ) :
    (1 : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℚ) / (n : ℚ) := by
  classical
  have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
      (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (n : ℚ) := by
    intro n hn
    have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
    have hhi : n < 2 ^ (k + 1) := (Finset.mem_Ico.mp hn).2
    have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo)
    have hnle : (n : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by exact_mod_cast hhi.le
    exact one_div_le_one_div_of_le hnpos hnle
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
  rw [hsub] at hsum
  have hval : ((2 ^ k : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ)) = (1 : ℚ) / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
  linarith

private lemma cauchy_condensation_strict {K : ℕ} (hK : 1 ≤ K) :
    (K : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / (n : ℚ) := by
  classical
  induction K, hK using Nat.le_induction with
  | base =>
      change (1 : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) 2, (1 : ℚ) / (n : ℚ)
      have hs : Finset.Ico (1 : ℕ) 2 = {1} := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hs, Finset.sum_singleton]
      norm_num
  | succ K hK ih =>
    have hle1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
    have hle2 : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ K)
    rw [← Finset.sum_Ico_consecutive (f := fun n : ℕ => (1 : ℚ) / (n : ℚ)) hle1 hle2]
    have hb := harmonic_dyadic_block K
    push_cast
    linarith

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2.H1 := by
  classical
  intro S d K hd hK hbound
  have hshell := shell_harmonic_bound S K
  have hstrict := cauchy_condensation_strict hK
  have hscale : (d : ℚ) *
      (∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K : ℕ)).filter S, (1 : ℚ) / n) ≤
      (K : ℚ) / 2 := by
    have hnonneg : 0 ≤ (d : ℚ) := by positivity
    calc
      (d : ℚ) * (∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K : ℕ)).filter S, (1 : ℚ) / n)
          ≤ (d : ℚ) * (∑ j ∈ Finset.range K,
              (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ)) :=
              mul_le_mul_of_nonneg_left hshell hnonneg
      _ ≤ (K : ℚ) / 2 := by nlinarith [hbound]
  exact lt_of_le_of_lt hscale hstrict
