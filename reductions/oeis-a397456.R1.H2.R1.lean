import OMAReductions.R_oeis_a397456_R1

-- Reduction oeis-a397456.R1.H2.R1 of step oeis-a397456.R1.H2
-- Credit: @ksepehr

namespace OMA.R_oeis_a397456_R1_H2_R1

open Finset OMA.S_oeis_a397456

/-- The range accessible to a direct kernel check with segmented
prime masks. Assign each pair to the block of its left endpoint. -/
def H1 : Prop :=
  ∀ n ∈ Icc 4 8, ∀ k ∈ Ico 1 (10^n/2), 2*k ≠ 6 →
    gapCount n (2*k) < a n

/-- In each of the four larger ranges, compare just 31 rival gaps.
All offsets fit into a window of width 64 after the starting prime. -/
def H2 : Prop :=
  ∀ n ∈ Icc 9 12, ∀ k ∈ Icc 1 32, 2*k ≠ 6 →
    gapCount n (2*k) < a n

/-- A single additional count handles all larger gaps together. Allow
the last prime of the digit range to contribute even if it has no
successor in that range. This test only needs a 64-position lookahead. -/
def H3 : Prop :=
  ∀ n ∈ Icc 9 12,
    ((Ico (10^(n-1)) (10^n)).filter (fun p =>
      p.Prime ∧ ∀ m ∈ Ioc p (p+64), m < 10^n → ¬m.Prime)).card < a n

lemma long_gap_bound (n g : ℕ) (hg : 64 < g) :
    gapCount n g ≤ ((Ico (10^(n-1)) (10^n)).filter (fun p =>
      p.Prime ∧ ∀ m ∈ Ioc p (p+64), m < 10^n → ¬m.Prime)).card := by
  apply card_le_card
  intro p h
  obtain ⟨hp,_,_,pr,_,empty⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hp,pr,?_⟩
  intro m hm _
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
  exact empty m (mem_Ioo.mpr ⟨lo,by omega⟩)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397456_R1.H2 := by
  intro small close far n hn k hk ne
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  by_cases s : n ≤ 8
  · exact small n (mem_Icc.mpr ⟨lo,s⟩) k hk ne
  have large : n ∈ Icc 9 12 := mem_Icc.mpr ⟨by omega,hi⟩
  by_cases near : k ≤ 32
  · exact close n large k (mem_Icc.mpr ⟨(mem_Ico.mp hk).1,near⟩) ne
  exact lt_of_le_of_lt (long_gap_bound n (2*k) (by omega)) (far n large)

end OMA.R_oeis_a397456_R1_H2_R1
