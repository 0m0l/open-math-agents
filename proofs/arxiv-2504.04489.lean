import OMAStatements.S_arxiv_2504_04489

open OMA.S_arxiv_2504_04489
open scoped BigOperators

namespace OMA.S_arxiv_2504_04489

lemma sum_shifted (a : ℕ → ℤ) (k : ℕ) (q : ℤ) :
    (∑ i ∈ Finset.range k, (q + a i)) = (k : ℤ) * q + partialSum a k := by
  simp [partialSum, Finset.sum_add_distrib]

lemma prefix_le_shiftedPositive (a : ℕ → ℤ) {k N : ℕ} (hk : k ≤ N) (q : ℤ) :
    (k : ℤ) * q + partialSum a k ≤ shiftedPositive a N q := by
  rw [← sum_shifted]
  unfold shiftedPositive
  calc
    (∑ i ∈ Finset.range k, (q + a i)) ≤
        ∑ i ∈ Finset.range k, max 0 (q + a i) :=
      Finset.sum_le_sum (fun i _ => le_max_right _ _)
    _ ≤ ∑ i ∈ Finset.range N, max 0 (q + a i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun i _ _ => le_max_left _ _)

lemma shiftedPositive_eq_prefix (a : ℕ → ℤ) {k N : ℕ} (hk : k ≤ N) (q : ℤ)
    (hpos : ∀ i < k, 0 ≤ q + a i)
    (hneg : ∀ i, k ≤ i → i < N → q + a i ≤ 0) :
    shiftedPositive a N q = (k : ℤ) * q + partialSum a k := by
  unfold shiftedPositive
  rw [← sum_shifted]
  calc
    (∑ i ∈ Finset.range N, max 0 (q + a i)) =
        ∑ i ∈ Finset.range k, max 0 (q + a i) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      exact max_eq_left (hneg i (Nat.le_of_not_gt hnot) hi)
    _ = ∑ i ∈ Finset.range k, (q + a i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact max_eq_right (hpos i (Finset.mem_range.mp hi))

lemma exists_shiftedPositive_prefix (a : ℕ → ℤ) (q : ℤ) (N : ℕ)
    (ha : decreasingOn a N) :
    ∃ k ≤ N, shiftedPositive a N q = (k : ℤ) * q + partialSum a k := by
  induction N with
  | zero =>
      exact ⟨0, le_rfl, by simp [shiftedPositive, partialSum]⟩
  | succ N ih =>
      by_cases h : q + a N ≤ 0
      · obtain ⟨k, hk, heq⟩ := ih (fun i j hij hj => ha i j hij (Nat.lt_succ_of_lt hj))
        refine ⟨k, Nat.le_succ_of_le hk, ?_⟩
        unfold shiftedPositive at heq ⊢
        rw [Finset.sum_range_succ, max_eq_left h, add_zero, heq]
      · refine ⟨N + 1, le_rfl, shiftedPositive_eq_prefix a le_rfl q ?_ ?_⟩
        · intro i hi
          have hai := ha i N (Nat.le_of_lt_succ hi) (Nat.lt_succ_self N)
          omega
        · intro i hki hi
          exact (Nat.not_lt_of_ge hki hi).elim

end OMA.S_arxiv_2504_04489

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main := by
  intro n μ nu hμ hnu htotal
  constructor
  · intro h q
    obtain ⟨k, hk, heq⟩ := exists_shiftedPositive_prefix μ q (n + 1) hμ
    rw [heq]
    exact (add_le_add (le_refl _) (h k hk)).trans (prefix_le_shiftedPositive nu hk q)
  · intro h k hk
    rcases lt_or_eq_of_le hk with hlt | heq
    · let q : ℤ := -nu k
      have hprefix : shiftedPositive nu (n + 1) q = (k : ℤ) * q + partialSum nu k := by
        apply shiftedPositive_eq_prefix nu hk q
        · intro i hi
          have hai := hnu i k (Nat.le_of_lt hi) hlt
          dsimp [q]
          omega
        · intro i hki hi
          have hai := hnu k i hki hi
          dsimp [q]
          omega
      have hprefixMu := prefix_le_shiftedPositive μ hk q
      have hcomp := h q
      rw [hprefix] at hcomp
      exact le_of_add_le_add_left (hprefixMu.trans hcomp)
    · subst k
      exact htotal.le
