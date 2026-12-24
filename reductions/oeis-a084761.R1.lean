import OMAStatements.S_oeis_a084761

-- Reduction oeis-a084761.R1 of A084761
-- Credit: @TheBeems
-- Before N, count smaller ratios already used. From N on, count prime
-- candidates at multiplier r. These two sets of indices are disjoint.

namespace OMA.R_oeis_a084761_R1

open OMA.S_oeis_a084761

def H1 : Prop :=
  ∀ (a : ℕ → ℕ), IsA084761 a → ∀ r : ℕ, 0 < r →
    ∃ N : ℕ, 3 ≤ N ∧ ∃ s : Finset ℕ, r ≤ s.card ∧
      ∀ n ∈ s, 3 ≤ n ∧
        ((n < N ∧ 1 ≤ gapRatio a n ∧ gapRatio a n < r) ∨
          (N ≤ n ∧ (a (n - 1) + r * (a (n - 1) - a (n - 2))).Prime))

-- At the seed index 3, multiplier 1 gives 4. Later use greedy minimality.
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), IsA084761 a → ∀ r : ℕ, 0 < r →
    ∀ n : ℕ, 3 ≤ n →
      (a (n - 1) + r * (a (n - 1) - a (n - 2))).Prime →
      (1 ≤ gapRatio a n ∧ gapRatio a n ≤ r) ∨
        ∃ k : ℕ, 3 ≤ k ∧ k < n ∧ gapRatio a k = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084761.main := by
  intro h1 h2 a ha r hr
  classical
  by_contra hMissing
  obtain ⟨N, _, s, hs, hCandidates⟩ := h1 a ha r hr
  have hExchange := h2 a ha r hr
  obtain ⟨_, _, _, _, _, hInteger, hDistinct, _⟩ := ha
  have hne (n : ℕ) (hn : 3 ≤ n) : gapRatio a n ≠ r := by
    intro heq
    exact hMissing ⟨n, hInteger n hn, heq⟩
  have hBounds (n : ℕ) (hn : n ∈ s) :
      1 ≤ gapRatio a n ∧ gapRatio a n < r := by
    obtain ⟨hn3, cases_n⟩ := hCandidates n hn
    rcases cases_n with ⟨_, hb⟩ | ⟨_, hp⟩
    · exact hb
    rcases hExchange n hn3 hp with ⟨hpos, hle⟩ | ⟨k, hk3, _, hkr⟩
    · exact ⟨hpos, lt_of_le_of_ne hle (hne n hn3)⟩
    · exact (hne k hk3 hkr).elim
  have hcard : s.card ≤ (Finset.range (r - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n : ℕ => gapRatio a n - 1) ?_ ?_
    · intro n hn
      obtain ⟨hpos, hlt⟩ := hBounds n hn
      apply Finset.mem_range.mpr
      change gapRatio a n - 1 < r - 1
      omega
    · intro n hn m hm heq
      change n ∈ s at hn
      change m ∈ s at hm
      change gapRatio a n - 1 = gapRatio a m - 1 at heq
      obtain ⟨hnPos, _⟩ := hBounds n hn
      obtain ⟨hmPos, _⟩ := hBounds m hm
      have heq' : gapRatio a n = gapRatio a m := by omega
      have hn3 := (hCandidates n hn).1
      have hm3 := (hCandidates m hm).1
      by_contra hnm
      exact hDistinct n m hn3 hm3 hnm heq'
  simp only [Finset.card_range] at hcard
  omega

end OMA.R_oeis_a084761_R1
