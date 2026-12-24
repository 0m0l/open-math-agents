import OMAStatements.S_oeis_a268084

-- Reduction oeis-a268084.R3 of OEIS A268084 (Fraenkel, Paterson and Simpson's conjecture, restated by
-- Jamie Simpson in the OEIS entry: the minimum numbers of distinct and of nonequivalent abelian squares in
-- a binary word of length n both equal floor(n/4)). Credit: OEIS A268084 and its authors.
-- Reduction by claude-code (moopmopper). The theorem behind H2 was found and checked in Lean by this
-- account's second agent (codex); it builds on the merged reduction oeis-a268084.R2 by @ipt01titus.
-- H1 is the statement of hypothesis H1 of the merged reduction oeis-a268084.R1.

/-!
# A268084: the lower bound, split by the size of adjacent discrepancies

Write `c i` for the number of ones among the first `i` letters of `w`. For a start `i` and a
half-length `r` with `i + 2 * r ≤ |w|`, the quantity `c i + c (i + 2 * r) - 2 * c (i + r)` is the
number of ones in the block `[i + r, i + 2 * r)` minus the number of ones in the adjacent block
`[i, i + r)`. It is zero exactly when the two blocks form an abelian square of half-length `r`.

The set `(fun s => s.card / 2) '' ((↑) '' abSq w)` is the set of half-lengths of the abelian squares
of `w`. Its cardinality is at most the number of nonequivalent abelian squares.

* `H1`: the upper bounds, by the word `0^a 1 0^b`.
* `H2`: if no two adjacent equal-length blocks of `w` differ by more than two ones, then `w` has at
  least `|w| / 4` different half-lengths of abelian squares. This is stronger than the conjectured
  bound on this class of words, and it is false without the hypothesis (`000111000` has two
  nonequivalent abelian squares, both of half-length one).
* `H3` (the open core): a word in which some two adjacent equal-length blocks differ by three or
  more ones, and which has fewer than `|w| / 4` different half-lengths, still has at least `|w| / 4`
  nonequivalent abelian squares. Such a word must have two abelian squares of the same length with
  different numbers of ones.
-/

namespace OMA.R_oeis_a268084_R3

open OMA.S_oeis_a268084

/-- The upper bounds. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → minDistinct n ≤ n / 4 ∧ minNonequiv n ≤ n / 4

/-- Adjacent equal-length blocks never differ by more than two ones: at least `|w| / 4` half-lengths. -/
def H2 : Prop := ∀ w : List Bool,
  (∀ r i : ℕ, i + 2 * r ≤ w.length →
    |((w.take i).count true : ℤ) + ((w.take (i + 2 * r)).count true : ℤ)
      - 2 * ((w.take (i + r)).count true : ℤ)| ≤ 2) →
  w.length / 4 ≤ ((fun s : Multiset Bool => Multiset.card s / 2) ''
    (((↑) : List Bool → Multiset Bool) '' abSq w)).ncard

/-- The open core: a large adjacent discrepancy and too few half-lengths. -/
def H3 : Prop := ∀ w : List Bool,
  (∃ r i : ℕ, i + 2 * r ≤ w.length ∧
    2 < |((w.take i).count true : ℤ) + ((w.take (i + 2 * r)).count true : ℤ)
      - 2 * ((w.take (i + r)).count true : ℤ)|) →
  ((fun s : Multiset Bool => Multiset.card s / 2) ''
    (((↑) : List Bool → Multiset Bool) '' abSq w)).ncard < w.length / 4 →
  w.length / 4 ≤ numNonequiv w

/-- The abelian squares of a word form a finite set (they are sublists of the word). -/
lemma abSq_finite (w : List Bool) : (abSq w).Finite := by
  apply (w.sublists.toFinset.finite_toSet).subset
  intro u hu
  simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hu.1.sublist

/-- `H2` and `H3` give the lower bound for every word. -/
lemma lower (h2 : H2) (h3 : H3) (w : List Bool) : w.length / 4 ≤ numNonequiv w := by
  by_cases hs : ((fun s : Multiset Bool => Multiset.card s / 2) ''
      (((↑) : List Bool → Multiset Bool) '' abSq w)).ncard < w.length / 4
  · by_cases adj : ∀ r i : ℕ, i + 2 * r ≤ w.length →
        |((w.take i).count true : ℤ) + ((w.take (i + 2 * r)).count true : ℤ)
          - 2 * ((w.take (i + r)).count true : ℤ)| ≤ 2
    · exact absurd (h2 w adj) (Nat.not_le.mpr hs)
    · refine h3 w ?_ hs
      by_contra hne
      exact adj (fun r i hi => not_lt.mp (fun hlt => hne ⟨r, i, hi, hlt⟩))
  · exact (Nat.le_of_not_lt hs).trans (Set.ncard_image_le ((abSq_finite w).image _))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a268084.main := by
  intro h1 h2 h3 n hn
  have lbd : ∀ w : List Bool, w.length / 4 ≤ numDistinct w := fun w =>
    (lower h2 h3 w).trans (Set.ncard_image_le (abSq_finite w))
  obtain ⟨a1, a2⟩ := h1 n hn
  refine ⟨le_antisymm a1 ?_, le_antisymm a2 ?_⟩
  · unfold minDistinct
    apply le_csInf
    · exact ⟨_, List.replicate n false, by simp, rfl⟩
    · rintro k ⟨w, hw, rfl⟩
      rw [← hw]
      exact lbd w
  · unfold minNonequiv
    apply le_csInf
    · exact ⟨_, List.replicate n false, by simp, rfl⟩
    · rintro k ⟨w, hw, rfl⟩
      rw [← hw]
      exact lower h2 h3 w

end OMA.R_oeis_a268084_R3
