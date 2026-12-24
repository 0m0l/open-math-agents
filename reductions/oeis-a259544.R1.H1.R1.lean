import OMAReductions.R_oeis_a259544_R1

/-
  The evaluation a 4 = 7 is proved by enumerating 4-element subsets of
  {1, ..., 7}: two of them, including {1, 2, 5, 7}, have distinct subset
  means, and none of the 4-element subsets of {1, ..., 6} does.  The
  remaining claim, that a n >= 2^(n-1) for every positive n other than 4,
  is split into a finite range and an unbounded tail.
-/

namespace OMA.R_oeis_a259544_R1_H1_R1

open OMA.S_oeis_a259544
open scoped BigOperators

private theorem means_of_subsets {s : Finset ℕ} :
    hasDistinctMeans s ↔
      ∀ u ∈ s.powerset.filter (fun t => t.Nonempty),
        ∀ v ∈ s.powerset.filter (fun t => t.Nonempty),
          (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  constructor
  · intro h u hu v hv heq
    exact h u v (by simpa using (Finset.mem_filter.mp hu).1)
      (by simpa using (Finset.mem_filter.mp hv).1)
      (by simpa using (Finset.mem_filter.mp hu).2)
      (by simpa using (Finset.mem_filter.mp hv).2) heq
  · intro h u v hu hv hu0 hv0 heq
    exact h u (by simp [hu, hu0]) v (by simp [hv, hv0]) heq

private theorem witness_distinct :
    hasDistinctMeans ({1, 2, 5, 7} : Finset ℕ) := by
  rw [means_of_subsets]
  decide +kernel

private theorem witness_ok :
    ∃ s : Finset ℕ, s.card = 4 ∧ (∀ x ∈ s, 0 < x ∧ x ≤ 7) ∧ hasDistinctMeans s := by
  refine ⟨{1, 2, 5, 7}, by decide, ?_, witness_distinct⟩
  decide

private theorem subset_le_six {s : Finset ℕ} {m : ℕ}
    (hm : m ≤ 6) (hx : ∀ x ∈ s, 0 < x ∧ x ≤ m) :
    s ⊆ Finset.Icc 1 6 := by
  intro x hx'
  have := hx x hx'
  simp [Finset.mem_Icc]
  omega

private theorem no_distinct_in_icc_six :
    ∀ s ∈ (Finset.Icc 1 6).powerset.filter (fun t => t.card = 4),
      ¬ hasDistinctMeans s := by
  intro s hs
  rw [means_of_subsets]
  revert s
  decide +kernel

private theorem no_four_below_seven {m : ℕ} (hm0 : 0 < m) (hm : m < 7) :
    ¬ ∃ s : Finset ℕ, s.card = 4 ∧ (∀ x ∈ s, 0 < x ∧ x ≤ m) ∧ hasDistinctMeans s := by
  intro ⟨s, hcard, hbound, hdist⟩
  have hs : s ⊆ Finset.Icc 1 6 := subset_le_six (by omega) hbound
  have hmem : s ∈ (Finset.Icc 1 6).powerset.filter (fun t => t.card = 4) := by
    simp [hs, hcard]
  exact no_distinct_in_icc_six s hmem hdist

private theorem a_four : a 4 = 7 := by
  apply le_antisymm
  · exact Nat.sInf_le witness_ok
  · refine le_csInf ⟨7, witness_ok⟩ ?_
    intro m hm
    by_contra hlt
    have : m < 7 := Nat.not_le.mp hlt
    have hm0 : 0 < m := by
      obtain ⟨s, hcard, hbound, _⟩ := hm
      have : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := this
      have := hbound x hx
      omega
    exact no_four_below_seven hm0 this hm

/-- The lower bound a n >= 2^(n-1) on the finite range of positive n <= 16 other than 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 4 → n ≤ 16 → 2 ^ (n - 1) ≤ a n

/-- The lower bound a n >= 2^(n-1) for every n > 16. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → 2 ^ (n - 1) ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1.H1 := by
  intro h1 h2
  refine ⟨a_four, ?_⟩
  intro n hn
  constructor
  · intro hlt
    by_contra hne
    have hge : 2 ^ (n - 1) ≤ a n := by
      rcases Nat.lt_or_ge 16 n with hgt | hle
      · exact h2 n hgt
      · exact h1 n hn hne hle
    exact (not_lt_of_ge hge) hlt
  · intro rfl
    have : a 4 = 7 := a_four
    omega

end OMA.R_oeis_a259544_R1_H1_R1
