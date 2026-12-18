import OMAReductions.R_oeis_a179210_R1

-- Step oeis-a179210.R1.H1
-- Credit: @Deldor14
-- Central primes from V. Shevelev's OEIS A179210, https://oeis.org/A179210.
-- Counting lemma adapted from Deldor14, https://github.com/lefttosolve2/open-math-agents/pull/300442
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
      r - q = n * (q - p)) :
    ∃ i : ℕ, Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime (i + 1) =
      n * (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) := by
  obtain ⟨hp, hq, hr, hpq, hqr, h₁, h₂, he⟩ := cert
  have e₁ := gapCount hp hpq h₁
  have e₂ := gapCount hq hqr h₂
  have e₃ : Nat.count Nat.Prime p + 2 = Nat.count Nat.Prime r := by omega
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  rw [e₃, ← e₁, Nat.nth_count hp, Nat.nth_count hq, Nat.nth_count hr]
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a179210_R1.H1 := by
  intro n hn hle
  interval_cases n
  · apply ratioAt 1 3 5 7
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
  · apply ratioAt 2 2 3 5
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · exact Nat.count_zero _
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
  · apply ratioAt 3 29 31 37
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 4 8117 8123 8147
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 5 137 139 149
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 6 197 199 211
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 7 45433 45439 45481
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 8 1931 1933 1949
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 9 521 523 541
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 10 156151 156157 156217
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 11 1949 1951 1973
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 12 1667 1669 1693
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 13 480203 480209 480287
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 14 2969 2971 2999
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
  · apply ratioAt 15 7757 7759 7789
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      subst t
      norm_num
    · apply Nat.count_of_forall_not
      intro t ht
      norm_num at ht
      interval_cases t <;> norm_num
