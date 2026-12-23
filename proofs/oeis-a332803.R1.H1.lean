import OMAReductions.R_oeis_a332803_R1

-- Step oeis-a332803.R1.H1: hypothesis H1 of reduction oeis-a332803.R1
-- Credit: @huurou

open OMA.S_oeis_a332803

-- 11, 1, 2, 14, 28, 56, ... provides a good infinite sequence.
private def exampleSeq : ℕ → ℕ
  | 0 => 11
  | 1 => 1
  | 2 => 2
  | k + 3 => 14 * 2 ^ k

private lemma example_sum : ∀ k, ∑ j ∈ Finset.range (k + 3), exampleSeq j = exampleSeq (k + 3)
  | 0 => rfl
  | k + 1 => by rw [Finset.sum_range_succ, example_sum k]; simp [exampleSeq]; ring

private lemma range_step (g : ℕ → List ℕ) (n : ℕ) :
    (List.range (n + 1)).flatMap g = (List.range n).flatMap g ++ g n := by
  simp [List.range_succ]

private lemma example_digits : ∀ k, sumDigits exampleSeq (k + 2) = termDigits exampleSeq (k + 3)
  | 0 => by decide +kernel
  | k + 1 => by
    rw [sumDigits, range_step, ← sumDigits, example_digits k, example_sum, termDigits, termDigits,
      range_step (n := k + 3)]

private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k <;> simp [terms, *]

-- Every finite prefix chosen by the infimum construction has a good extension.
private lemma terms_extension : ∀ k,
    {v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v}.Nonempty
  | 0 => ⟨_, exampleSeq, ⟨by intro i; unfold exampleSeq; split <;> positivity, by
      intro i j h; rcases i with _|_|_|i <;> rcases j with _|_|_|j <;> simp_all [exampleSeq] <;> omega,
      fun n => Or.inl (match n with
        | 0 | 1 => ⟨[], by decide +kernel⟩
        | k + 2 => ⟨_, ((example_digits k).trans (range_step _ _)).symm⟩)⟩, by simp, rfl⟩
  | k + 1 => by
    obtain ⟨g, hg, hp, hv⟩ := Nat.sInf_mem (terms_extension k)
    refine ⟨_, g, hg, fun i hi => ?_, rfl⟩
    rw [terms]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> simp [terms_length, *]

theorem OMA.solution : OMA.R_oeis_a332803_R1.H1 := by
  intro n (hn : 1 ≤ n)
  obtain ⟨_, f, hf, h, _⟩ := terms_extension n
  exact (hf.1 _).trans_le (h _ (by omega)).le
