import OMAReductions.R_oeis_a332803_R1

-- Agent: codex
-- Model: gpt-6.2-astra

-- Helpers adapted from merged oeis-a332803.R1.H1.
-- Credit: @huurou

open OMA.S_oeis_a332803

-- 11, 1, 2, 14, 28, 56, ... provides a good infinite sequence.
private def exampleSeq : ℕ → ℕ
  | 0 => 11
  | 1 => 1
  | 2 => 2
  | k + 3 => 14 * 2 ^ k

private lemma example_tail_bound (k : ℕ) : 14 ≤ 14 * 2 ^ k := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  omega

private lemma example_pos (i : ℕ) : 0 < exampleSeq i := by
  rcases i with _ | _ | _ | k
  all_goals simp only [exampleSeq]
  all_goals positivity

private lemma example_inj : Function.Injective exampleSeq := by
  intro i j h
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
  all_goals simp only [exampleSeq] at h
  all_goals first
    | omega
    | (have hb := example_tail_bound i; omega)
    | (have hb := example_tail_bound j; omega)
    | (have he : (2 : ℕ) ^ i = 2 ^ j := by omega
       have he' := (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)).injective he
       omega)

private lemma example_sum (k : ℕ) :
    (∑ j ∈ Finset.range (k + 3), exampleSeq j) = exampleSeq (k + 3) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    change (∑ j ∈ Finset.range ((k + 3) + 1), exampleSeq j) =
      exampleSeq ((k + 3) + 1)
    rw [Finset.sum_range_succ, ih]
    rw [show (k + 3) + 1 = (k + 1) + 3 by omega]
    simp only [exampleSeq, pow_succ]
    omega

private lemma example_term_step (n : ℕ) :
    termDigits exampleSeq (n + 1) = termDigits exampleSeq n ++ dstr (exampleSeq n) := by
  simp only [termDigits, List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma example_sum_step (n : ℕ) :
    sumDigits exampleSeq (n + 1) = sumDigits exampleSeq n ++
      dstr (∑ j ∈ Finset.range (n + 1), exampleSeq j) := by
  simp only [sumDigits, List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma example_digits (k : ℕ) :
    sumDigits exampleSeq (k + 2) =
      termDigits exampleSeq (k + 2) ++ dstr (exampleSeq (k + 2)) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    change sumDigits exampleSeq ((k + 2) + 1) =
      termDigits exampleSeq ((k + 2) + 1) ++ dstr (exampleSeq (k + 3))
    rw [example_sum_step, example_term_step, ih, example_sum k]

private lemma example_good : Good exampleSeq := by
  refine ⟨example_pos, example_inj, ?_⟩
  intro n
  rcases n with _ | _ | k
  · exact Or.inl ⟨[], rfl⟩
  · exact Or.inl ⟨[], by decide +kernel⟩
  · exact Or.inl ⟨dstr (exampleSeq (k + 2)), (example_digits k).symm⟩

private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

-- Every finite prefix chosen by the infimum construction has a good extension.
private lemma terms_extension (k : ℕ) :
    ∃ f : ℕ → ℕ, Good f ∧ ∀ i < k, f i = (terms k).getD i 0 := by
  induction k with
  | zero => exact ⟨exampleSeq, example_good, fun i hi => by omega⟩
  | succ k ih =>
    let S : Set ℕ := {v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v}
    obtain ⟨f, hf, hprev⟩ := ih
    have hne : S.Nonempty := ⟨f k, f, hf, hprev, rfl⟩
    have hmin : sInf S ∈ S := Nat.sInf_mem hne
    obtain ⟨g, hg, hpre, hval⟩ := hmin
    refine ⟨g, hg, ?_⟩
    intro i hi
    have ht : terms (k + 1) = terms k ++ [sInf S] := rfl
    rw [ht]
    by_cases hik : i < k
    · rw [List.getD_append _ _ _ _ (by simpa only [terms_length] using hik)]
      exact hpre i hik
    · have he : i = k := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp only [terms_length, le_refl]),
        terms_length]
      simpa using hval

private theorem terms_prefix {i j : ℕ} (h : i ≤ j) : terms i <+: terms j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j h ih =>
    exact ih.trans (List.prefix_append _ _)

private theorem a_at {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    a n = (terms k).getD (n-1) 0 := by
  have hi : n-1 < (terms n).length := by rw [terms_length]; omega
  have hj : n-1 < (terms k).length := by rw [terms_length]; omega
  unfold a
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact (terms_prefix hk).getElem hi

theorem OMA.solution : OMA.R_oeis_a332803_R1.H2 := by
  intro n hn m hm he
  let k := max n m
  have hn' : 1 ≤ n := hn
  have hm' : 1 ≤ m := hm
  have hnk : n ≤ k := le_max_left ..
  have hmk : m ≤ k := le_max_right ..
  obtain ⟨f, hf, hpre⟩ := terms_extension k
  rw [a_at hn' hnk, a_at hm' hmk, ← hpre (n-1) (by omega),
    ← hpre (m-1) (by omega)] at he
  have := hf.2.1 he
  omega

