import OMAStatements.S_oeis_a073504

-- Following the rounded - gap invariant in the earlier proof.
-- The base -2 digit recursion also gives the induction needed for termination.
open OMA.S_oeis_a073504

private abbrev half (n k : ℕ) := term n k / 2

private theorem constantTail (n k : ℕ) (h : half n k = half n (k + 1)) :
    ∀ j ≥ k + 2, term n j = 2 * half n k := by
  have stay (i : ℕ) : half n (k + i) = half n k ∧ half n (k + i + 1) = half n k := by
    induction i with
    | zero => exact ⟨rfl, h.symm⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      change (half n (k + i) + half n (k + i + 1)) / 2 = half n k
      rw [ih.1, ih.2]
      omega
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = (k + i) + 2 := ⟨j - (k + 2), by omega⟩
  change half n (k + i) + half n (k + i + 1) = _
  rw [(stay i).1, (stay i).2]
  omega

private theorem settle (n : ℕ) (d : ℤ) : ∀ k, half n k - half n (k + 1) = d →
    ∃ v : ℤ, 3 * v = 2 * (half n k + 2 * half n (k + 1) - digitSum d) ∧
      ∃ K : ℕ, ∀ j ≥ K, term n j = v := by
  induction d using digitSum.induct with
  | case1 =>
    intro k hd
    refine ⟨2 * half n k, ?_, k + 2, constantTail n k (by omega)⟩
    rw [digitSum, if_pos rfl]
    omega
  | case2 d hd ih =>
    intro k h
    have e : half n (k+1+1) = (half n k + half n (k+1)) / 2 := rfl
    obtain ⟨v, hv, ht⟩ := ih (k+1) (by rw [e]; omega)
    refine ⟨v, ?_, ht⟩
    rw [digitSum, if_neg hd]
    rw [e] at hv
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a073504.main := by
  intro n hn
  obtain ⟨v, hv, ht⟩ := settle n ((n : ℤ) / (-2)) 0 (by change 1 / 2 - (n : ℤ) / 2 = _; omega)
  refine ⟨v, ?_, ht⟩
  change 3 * v = 2 * (1 / 2 + 2 * ((n : ℤ) / 2) - digitSum ((n : ℤ) / (-2))) at hv
  rw [digitSum, if_neg (by omega)]
  omega
