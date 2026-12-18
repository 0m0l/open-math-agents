import OMAReductions.R_oeis_a179256_R1

-- Step oeis-a179256.R1.H1
-- Credit: @Deldor14
-- Central primes from V. Shevelev's OEIS A179256, https://oeis.org/A179256.
-- The two short counts exclude every prime strictly between successive endpoints.

private theorem gapCount {p q : ℕ} (hp : p.Prime) (hlt : p < q)
    (hempty : Nat.count (fun t => Nat.Prime (p + 1 + t)) (q - (p + 1)) = 0) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  calc
    Nat.count Nat.Prime q =
        Nat.count Nat.Prime (p + 1 + (q - (p + 1))) := by
          rw [Nat.add_sub_of_le hlt]
    _ = Nat.count Nat.Prime p + 1 := by
          rw [Nat.count_add, hempty, Nat.add_zero, Nat.count_succ, if_pos hp]

private theorem ratioAt (n p q r : ℕ)
    (cert : p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      Nat.count (fun t => Nat.Prime (p + 1 + t)) (q - (p + 1)) = 0 ∧
      Nat.count (fun t => Nat.Prime (q + 1 + t)) (r - (q + 1)) = 0 ∧
      q - p = n * (r - q)) :
    ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) =
      n * (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) := by
  obtain ⟨hp, hq, hr, hpq, hqr, h₁, h₂, he⟩ := cert
  have e₁ := gapCount hp hpq h₁
  have e₂ := gapCount hq hqr h₂
  have ep : Nat.count Nat.Prime q - 1 = Nat.count Nat.Prime p := by omega
  refine ⟨Nat.count Nat.Prime q, by omega, ?_⟩
  rw [ep, ← e₂, Nat.nth_count hp, Nat.nth_count hq, Nat.nth_count hr]
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a179256_R1.H1 := by
  intro n hn hle
  interval_cases n
  · apply ratioAt 1 3 5 7
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 2 7 11 13
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 3 23 29 31
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 4 6397 6421 6427
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 5 139 149 151
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 6 509 521 523
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 7 84871 84913 84919
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 8 1933 1949 1951
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 9 1259 1277 1279
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 10 43331 43391 43397
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 11 1129 1151 1153
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 12 4523 4547 4549
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 13 933073 933151 933157
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 14 2971 2999 3001
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
  · apply ratioAt 15 6917 6947 6949
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    all_goals
      apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      first | subst t; norm_num | interval_cases t <;> norm_num
