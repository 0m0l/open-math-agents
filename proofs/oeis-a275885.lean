import OMAStatements.S_oeis_a275885
import Mathlib

-- Problem: oeis-a275885
-- Credit: @bdolan02

/-!
# Run lengths in the greedy queens sequence

Boon Suan Ho proved that no four consecutive lower queens occur in
*Greedy queens and the golden ratio*, section 6.5, Corollary 19 in v1
and Corollary 20 in v2 (https://arxiv.org/abs/2609.31336). The finite transition
calculation and the induction connecting it with the board are Ho's work.
This file reconstructs his state index from one copy of the data and
transfers his zero-based board to the registered one-based run sequence.
N. J. A. Sloane introduced A275885 (https://oeis.org/A275885).
The registered Lean statement was contributed by max-otc.
-/
/-
Adapted from Greedy Queens and the Golden Ratio by Boon Suan Ho.
https://github.com/boonsuan/queens/tree/3dba0e4a01bd20d108f8db4e7cb2a181507d73b2
MIT License

Copyright (c) 2026 Boon Suan Ho

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

-- Queens.Greedy
/-!
# Greedy queens: the defining rule and upper diagonals

This file defines the sequence from the introduction by choosing the least row
unattacked by earlier queens. It establishes the elementary nonattacking facts
and the upper-diagonal identity of Section 2, Lemma 2.
-/

namespace Queens

/-- A row is available in column `n` against the finite list of earlier queens.
The three inequalities exclude attacks along rows, diagonals, and antidiagonals.
This is the greedy placement rule in the introduction. -/
def Available (n r : ℕ) (previous : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, r ≠ previous i ∧ r + i.val ≠ previous i + n ∧
    r + n ≠ previous i + i.val

instance (n r : ℕ) (previous : Fin n → ℕ) : Decidable (Available n r previous) :=
  inferInstanceAs (Decidable (∀ i : Fin n, r ≠ previous i ∧
    r + i.val ≠ previous i + n ∧ r + n ≠ previous i + i.val))

/-- There is an available row: any row above the sum of the preceding rows
plus the column index is high enough. Thus the greedy rule is defined at every
column (introduction). -/
theorem exists_available (n : ℕ) (previous : Fin n → ℕ) :
    ∃ r, Available n r previous := by
  refine ⟨n + ∑ i, previous i + 1, ?_⟩
  intro i
  have hrow : previous i ≤ ∑ j, previous j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (previous j)) (Finset.mem_univ i)
  have hi := i.isLt
  constructor
  · omega
  constructor <;> omega

/-- The greedy queens sequence `q₀, q₁, …` of the introduction: choose the
least row not attacked by a queen in an earlier column. -/
noncomputable def q (n : ℕ) : ℕ :=
  Nat.find (exists_available n (fun i => q i.val))
termination_by n

/-- The queen chosen by the greedy rule is unattacked by all earlier queens. -/
theorem q_available (n : ℕ) : Available n (q n) (fun i => q i.val) := by
  conv => arg 2; rw [q]
  exact Nat.find_spec (exists_available n (fun i => q i.val))

/-- Every available row is at least the row chosen by the greedy rule. -/
theorem q_le_of_available {n r : ℕ}
    (hr : Available n r (fun i => q i.val)) : q n ≤ r := by
  rw [q]
  exact Nat.find_min' _ hr

/-- The three nonattacking conditions, stated for ordinary natural indices. -/
theorem q_safe {i n : ℕ} (hi : i < n) :
    q n ≠ q i ∧ q n + i ≠ q i + n ∧ q n + n ≠ q i + i :=
  q_available n ⟨i, hi⟩

/-- Distinct columns have distinct queen rows; the injectivity part of
Section 2, Lemma 3. -/
theorem q_injective : Function.Injective q := by
  intro m n h
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim ((q_safe hlt).1 h.symm)
  · exact heq
  · exact False.elim ((q_safe hgt).1 h)

/-- The first queen occupies the origin (introduction). -/
@[simp] theorem q_zero : q 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply q_le_of_available
  intro i
  exact Fin.elim0 i

/-- The second queen is in row two (introduction). -/
@[simp] theorem q_one : q 1 = 2 := by
  have hle : q 1 ≤ 2 := by
    apply q_le_of_available
    intro i
    have hi : i.val = 0 := by omega
    simp
  have hs := q_safe (show 0 < 1 by omega)
  simp only [q_zero] at hs
  omega

/-- The queen at the origin excludes the main diagonal in every later
column, so every positive-column queen is upper or lower (Section 2). -/
theorem q_ne_self {n : ℕ} (hn : 0 < n) : q n ≠ n := by
  have hs := (q_safe hn).2.1
  simpa using hs

/-- Number of upper queens through column `n`, including column `n`.
This is `U(n)` in the counting equation of Section 2; the origin contributes zero. -/
noncomputable def upperCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun i => i < q i)).card

/-- There are no upper queens through column zero. -/
@[simp] theorem upperCount_zero : upperCount 0 = 0 := by
  simp [upperCount]

/-- Passing one column increases the upper count precisely when its queen
is above the main diagonal. -/
theorem upperCount_succ (n : ℕ) :
    upperCount (n + 1) = upperCount n + if n + 1 < q (n + 1) then 1 else 0 := by
  classical
  unfold upperCount
  rw [Finset.range_add_one (n := n + 1)]
  by_cases h : n + 1 < q (n + 1)
  · simp [Finset.filter_insert, h]
  · simp [Finset.filter_insert, h]

/-- Upper counts are monotone in the last column counted. -/
theorem upperCount_mono : Monotone upperCount := by
  intro m n hmn
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))

/-- Every positive rank up to the upper count is attained by an upper
queen. This turns the count formulation of Lemma 2 into the paper's
`k`th-upper-queen formulation. -/
theorem upperCount_rank_exists {n k : ℕ} (hk : 0 < k)
    (hkn : k ≤ upperCount n) :
    ∃ i ≤ n, i < q i ∧ upperCount i = k := by
  induction n with
  | zero => simp at hkn; omega
  | succ n ih =>
    by_cases hprev : k ≤ upperCount n
    · obtain ⟨i, hin, hi, hcount⟩ := ih hprev
      exact ⟨i, by omega, hi, hcount⟩
    · have hupper : n + 1 < q (n + 1) := by
        by_contra h
        rw [upperCount_succ, if_neg h, Nat.add_zero] at hkn
        exact hprev hkn
      have hcount := upperCount_succ n
      rw [if_pos hupper] at hcount
      exact ⟨n + 1, le_rfl, hupper, by omega⟩

/-- **Lemma 2 (upper queens).** An upper queen in column `n` lies on
upper diagonal `U(n)`: its row is `n + U(n)`. Equivalently, the `k`th
upper queen lies on the `k`th upper diagonal. -/
theorem q_eq_add_upperCount {n : ℕ} (hn : n < q n) :
    q n = n + upperCount n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hcount : upperCount (n + 1) = upperCount n + 1 := by
        rw [upperCount_succ, if_pos hn]
      have hle : q (n + 1) ≤ n + 1 + (upperCount n + 1) := by
        apply q_le_of_available
        intro i
        dsimp only
        have hi : i.val ≤ n := by omega
        by_cases hu : i.val < q i.val
        · have hrow := ih i.val i.isLt hu
          have hmono := upperCount_mono hi
          constructor
          · omega
          constructor <;> omega
        · have hrow : q i.val ≤ i.val := by omega
          constructor
          · omega
          constructor <;> omega
      have hge : n + 1 + (upperCount n + 1) ≤ q (n + 1) := by
        by_contra h
        have hkpos : 0 < q (n + 1) - (n + 1) := by omega
        have hkle : q (n + 1) - (n + 1) ≤ upperCount n := by omega
        obtain ⟨i, hin, hi, hki⟩ := upperCount_rank_exists hkpos hkle
        have hil : i < n + 1 := by omega
        have hrow := ih i hil hi
        have hdiag := (q_safe hil).2.1
        omega
      omega

/-- At most one upper queen is added in each positive column. -/
theorem upperCount_le (n : ℕ) : upperCount n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [upperCount_succ]
    split_ifs <;> omega

/-- Every positive prefix contains the upper queen in column one. -/
theorem upperCount_pos {n : ℕ} (hn : 0 < n) : 0 < upperCount n := by
  have hone : upperCount 1 = 1 := by
    rw [show 1 = 0 + 1 from rfl, upperCount_succ]
    simp
  have hmono := upperCount_mono (show 1 ≤ n by omega)
  omega

/-- Distinct queens occupy distinct signed diagonals, as required for the
lower-diagonal sequence of Section 2. -/
theorem q_diagonal_injective : Function.Injective (fun n => (q n : ℤ) - (n : ℤ)) := by
  intro m n h
  change (q m : ℤ) - (m : ℤ) = (q n : ℤ) - (n : ℤ) at h
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have hs := (q_safe hlt).2.1
    omega
  · exact heq
  · have hs := (q_safe hgt).2.1
    omega

/-- Distinct queens occupy distinct antidiagonals. -/
theorem q_antidiagonal_injective : Function.Injective (fun n => q n + n) := by
  intro m n h
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim ((q_safe hlt).2.2 h.symm)
  · exact heq
  · exact False.elim ((q_safe hgt).2.2 h)

/-- An upper queen has a larger upper rank than every earlier column. -/
theorem upperCount_lt_of_upper {m n : ℕ} (hmn : m < n) (hn : n < q n) :
    upperCount m < upperCount n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmono := upperCount_mono (show m ≤ k by omega)
  rw [upperCount_succ, if_pos hn]
  omega

/-- Successive upper rows differ by at least two, the observation following
Section 2, Lemma 2. -/
theorem upper_rows_gap {m n : ℕ} (hm : m < q m) (hn : n < q n) (hmn : m < n) :
    q m + 2 ≤ q n := by
  have hcount := upperCount_lt_of_upper hmn hn
  rw [q_eq_add_upperCount hm, q_eq_add_upperCount hn]
  omega

end Queens

-- Queens.LocalBoard
/-!
# Local records of the actual greedy board

Section 4.1 defines a least unused row and positive lower diagonal, together
with offset records. These definitions use the actual sequence `Queens.q`.
The local rank identity and the extraction of diagonal discrepancy from
Condition 15 are proved here. Preservation of Condition 15 by Algorithm 1
is a separate obligation.
-/

namespace Queens

/-- A finite set of natural numbers leaves some natural number unused. -/
theorem exists_not_mem_finset (s : Finset ℕ) : ∃ r, r ∉ s := by
  refine ⟨s.sup id + 1, ?_⟩
  intro h
  have hle := Finset.le_sup (f := id) h
  dsimp only [id_eq] at hle
  omega

/-- Least natural number outside a finite set; used for the two reference
positions of the actual local state in Section 4.1. -/
noncomputable def leastUnused (s : Finset ℕ) : ℕ := Nat.find (exists_not_mem_finset s)

/-- The least unused position is not already occupied. -/
theorem leastUnused_not_mem (s : Finset ℕ) : leastUnused s ∉ s :=
  Nat.find_spec (exists_not_mem_finset s)

/-- Every smaller position than the reference is occupied. -/
theorem mem_of_lt_leastUnused {s : Finset ℕ} {r : ℕ} (hr : r < leastUnused s) : r ∈ s := by
  have h := Nat.find_min (exists_not_mem_finset s) hr
  simpa only [not_not] using h

/-- Any unused position lies at or after the reference. -/
theorem leastUnused_le_of_not_mem {s : Finset ℕ} {r : ℕ} (hr : r ∉ s) :
    leastUnused s ≤ r := Nat.find_min' _ hr

/-- Rows occupied strictly before column `n`. -/
noncomputable def occupiedRows (n : ℕ) : Finset ℕ := (Finset.range n).image q

/-- The least unused row `m` before column `n`, from Section 4.1. -/
noncomputable def rowReference (n : ℕ) : ℕ := leastUnused (occupiedRows n)

/-- Columns containing a lower queen strictly before column `n`. -/
noncomputable def earlierLowerColumns (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => q i < i)

/-- Positive lower-diagonal magnitudes already occupied before column `n`. -/
noncomputable def lowerDiagonals (n : ℕ) : Finset ℕ :=
  (earlierLowerColumns n).image (fun i => i - q i)

/-- The least unused positive lower-diagonal magnitude `d` in Section 4.1.
Inserting zero makes ordinary least-excluded-value search positive. -/
noncomputable def diagonalReference (n : ℕ) : ℕ :=
  leastUnused (insert 0 (lowerDiagonals n))

/-- Signed width `w = n - m - d` of the candidate window, equation (window). -/
noncomputable def window (n : ℕ) : ℤ :=
  (n : ℤ) - (rowReference n : ℤ) - (diagonalReference n : ℤ)

/-- Upper-count reference `κ = U(m-1)` for the actual board, Section 4.2. -/
noncomputable def countReference (n : ℕ) : ℕ := upperCount (rowReference n - 1)

/-- Signed upper-record displacement `z = n - m - κ`, Definition 10. -/
noncomputable def upperDisplacement (n : ℕ) : ℤ :=
  (n : ℤ) - (rowReference n : ℤ) - (countReference n : ℤ)

/-- The actual row-offset record `R` from equation (sets). -/
noncomputable def rowOffsets (n : ℕ) : Finset ℕ :=
  ((earlierLowerColumns n).filter (fun i => rowReference n ≤ q i)).image
    (fun i => q i - rowReference n)

/-- The actual lower-diagonal-offset record `D` from equation (sets). -/
noncomputable def diagonalOffsets (n : ℕ) : Finset ℕ :=
  ((lowerDiagonals n).filter (fun k => diagonalReference n ≤ k)).image
    (fun k => k - diagonalReference n)

/-- The actual antidiagonal-offset record `A` from equation (sets). -/
noncomputable def antidiagonalOffsets (n : ℕ) : Finset ℕ :=
  ((earlierLowerColumns n).filter (fun i => n + rowReference n ≤ i + q i)).image
    (fun i => i + q i - (n + rowReference n))

/-- The positive chronological rank the next lower queen would have:
one more than the number of preceding lower queens. -/
noncomputable def nextLowerRank (n : ℕ) : ℕ := (earlierLowerColumns n).card + 1

/-- The row selected by the greedy rule has not appeared earlier. -/
theorem q_not_mem_occupiedRows (n : ℕ) : q n ∉ occupiedRows n := by
  intro h
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
  have hil : i < n := Finset.mem_range.mp hi
  exact (q_safe hil).1 heq.symm

/-- Every chosen row is at or above the least unused row. -/
theorem rowReference_le_q (n : ℕ) : rowReference n ≤ q n :=
  leastUnused_le_of_not_mem (q_not_mem_occupiedRows n)

/-- After the origin has been placed, the row reference is positive. -/
theorem rowReference_pos {n : ℕ} (hn : 0 < n) : 0 < rowReference n := by
  have hzero : 0 ∈ occupiedRows n := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, q_zero⟩
  have h := leastUnused_not_mem (occupiedRows n)
  change rowReference n ∉ occupiedRows n at h
  by_contra hpos
  have heq : rowReference n = 0 := by omega
  exact h (heq ▸ hzero)

/-- Every used lower-diagonal magnitude is positive. -/
theorem lowerDiagonal_pos {n k : ℕ} (hk : k ∈ lowerDiagonals n) : 0 < k := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  have hlower := (Finset.mem_filter.mp hi).2
  omega

/-- The main diagonal is not one of the positive lower diagonals. -/
theorem zero_not_mem_lowerDiagonals (n : ℕ) : 0 ∉ lowerDiagonals n := by
  intro h
  have := lowerDiagonal_pos h
  omega

/-- The lower-diagonal reference is always positive. -/
theorem diagonalReference_pos (n : ℕ) : 0 < diagonalReference n := by
  have h := leastUnused_not_mem (insert 0 (lowerDiagonals n))
  change diagonalReference n ∉ insert 0 (lowerDiagonals n) at h
  by_contra hpos
  have heq : diagonalReference n = 0 := by omega
  exact h (by simp [heq])

/-- The reference lower diagonal is unused. -/
theorem diagonalReference_not_mem (n : ℕ) : diagonalReference n ∉ lowerDiagonals n := by
  exact fun h => leastUnused_not_mem _ (Finset.mem_insert_of_mem h)

/-- Every positive lower diagonal below the reference is occupied. -/
theorem mem_lowerDiagonals_of_lt_reference {n k : ℕ}
    (hk : 0 < k) (hkd : k < diagonalReference n) : k ∈ lowerDiagonals n := by
  have h := mem_of_lt_leastUnused hkd
  rcases Finset.mem_insert.mp h with heq | hmem
  · omega
  · exact hmem

/-- Earlier lower queens have distinct lower-diagonal magnitudes. -/
theorem lowerDiagonal_injOn (n : ℕ) :
    Set.InjOn (fun i => i - q i) (earlierLowerColumns n) := by
  intro i hi j hj h
  change i - q i = j - q j at h
  have hiq := (Finset.mem_filter.mp hi).2
  have hjq := (Finset.mem_filter.mp hj).2
  apply q_diagonal_injective
  change (q i : ℤ) - (i : ℤ) = (q j : ℤ) - (j : ℤ)
  omega

/-- Counting occupied lower diagonals counts exactly the earlier lower queens. -/
theorem lowerDiagonals_card (n : ℕ) :
    (lowerDiagonals n).card = (earlierLowerColumns n).card := by
  exact Finset.card_image_iff.mpr (lowerDiagonal_injOn n)

/-- The occupied lower magnitudes below `d` are exactly `1, …, d-1`. -/
theorem lowerDiagonals_below_reference (n : ℕ) :
    (lowerDiagonals n).filter (fun k => k < diagonalReference n) =
      Finset.Ico 1 (diagonalReference n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hmem, hlt⟩
    exact ⟨lowerDiagonal_pos hmem, hlt⟩
  · rintro ⟨hpos, hlt⟩
    exact ⟨mem_lowerDiagonals_of_lt_reference hpos hlt, hlt⟩

/-- Offsetting the retained diagonal magnitudes preserves their cardinality. -/
theorem diagonalOffsets_card (n : ℕ) :
    (diagonalOffsets n).card =
      ((lowerDiagonals n).filter (fun k => diagonalReference n ≤ k)).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  change a - diagonalReference n = b - diagonalReference n at hab
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  omega

/-- The first identity in equation (local-rank): the next lower rank is
`j = d + |D|`, because precisely `d-1` smaller magnitudes have been used. -/
theorem nextLowerRank_eq_reference_add_offsets (n : ℕ) :
    nextLowerRank n = diagonalReference n + (diagonalOffsets n).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := lowerDiagonals n) (p := fun k => k < diagonalReference n)
  rw [lowerDiagonals_below_reference, Nat.card_Ico] at hsplit
  simp only [not_lt] at hsplit
  rw [← diagonalOffsets_card, lowerDiagonals_card] at hsplit
  have hpos := diagonalReference_pos n
  unfold nextLowerRank
  omega

/-- A newly placed lower queen uses a previously unused lower diagonal. -/
theorem q_lowerDiagonal_not_mem {n : ℕ} (hn : q n < n) :
    n - q n ∉ lowerDiagonals n := by
  intro hmem
  obtain ⟨i, hi, hdiag⟩ := Finset.mem_image.mp hmem
  have hil : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hiq := (Finset.mem_filter.mp hi).2
  have hsafe := (q_safe hil).2.1
  omega

/-- The diagonal of a lower placement lies at or beyond the current
least unused lower-diagonal reference. -/
theorem diagonalReference_le_lowerDiagonal {n : ℕ} (hn : q n < n) :
    diagonalReference n ≤ n - q n := by
  apply leastUnused_le_of_not_mem
  intro hmem
  rcases Finset.mem_insert.mp hmem with hzero | hused
  · omega
  · exact q_lowerDiagonal_not_mem hn hused

/-- The actual offset of a new queen from the least unused row. For a
lower queen it is one of the candidate offsets in Section 4.1. -/
noncomputable def rowOffset (n : ℕ) : ℕ := q n - rowReference n

/-- A lower placement's offset lies in the candidate window `0 ≤ r ≤ w`. -/
theorem rowOffset_le_window {n : ℕ} (hn : q n < n) : (rowOffset n : ℤ) ≤ window n := by
  have hm := rowReference_le_q n
  have hd := diagonalReference_le_lowerDiagonal hn
  unfold rowOffset window
  omega

/-- Equation (local-rank): the lower-diagonal discrepancy is exactly
`w - r - |D|`, with all records defined from the actual greedy board. -/
theorem local_rank_identity {n : ℕ} (_hn : q n < n) :
    (n : ℤ) - (q n : ℤ) - (nextLowerRank n : ℤ) =
      window n - (rowOffset n : ℤ) - ((diagonalOffsets n).card : ℤ) := by
  have hm := rowReference_le_q n
  have hrank := nextLowerRank_eq_reference_add_offsets n
  unfold window rowOffset
  omega

/-- The portion of Condition 15 used for diagonal discrepancy:
`w ≤ 4` and `D ⊆ {1,2,3,4}`. The remaining bounds ensure sufficiency
of the local step but are not needed for this arithmetic consequence. -/
def DiagonalRecordBounds (n : ℕ) : Prop :=
  window n ≤ 4 ∧ diagonalOffsets n ⊆ Finset.Icc 1 4

/-- Extraction of Lemma 5 from the actual-record bounds, as in Section 6.4.
This theorem does not assume that an abstract finite state is the actual board. -/
theorem discrepancy_of_record_bounds {n : ℕ} (hn : q n < n)
    (hbounds : DiagonalRecordBounds n) :
    |(n : ℤ) - (q n : ℤ) - (nextLowerRank n : ℤ)| ≤ 4 := by
  rw [local_rank_identity hn, abs_le]
  have hwindow := rowOffset_le_window hn
  have hcard : (diagonalOffsets n).card ≤ 4 := by
    have h := Finset.card_le_card hbounds.2
    simpa using h
  have hw := hbounds.1
  constructor <;> omega

end Queens

-- Queens.Word
/-!
# The actual queen word

Definition 9 in Section 4.2 of *Greedy Queens and the Golden Ratio* encodes
upper columns and upper rows as symbols `2u + b`. These definitions refer to
the actual greedy sequence, independently of the finite-state calculation.
-/

namespace Queens

/-- Definition 9: `uₙ`, the indicator of an upper queen in column `n`. -/
noncomputable def columnBit (n : ℕ) : ℕ := if n < q n then 1 else 0

/-- Definition 9: `bₙ`, the indicator of an upper queen in row `n`.
An upper queen in row `n` must occur before column `n`, so the test is finite. -/
noncomputable def upperRowBit (n : ℕ) : ℕ :=
  if ∃ i : Fin n, i.val < q i.val ∧ q i.val = n then 1 else 0

/-- Definition 9: the actual symbol `σₙ = 2uₙ + bₙ`.
The paper uses positive indices; the harmless extension at zero is also defined. -/
noncomputable def queenSymbol (n : ℕ) : ℕ := 2 * columnBit n + upperRowBit n

/-- Definition 9: the column indicator is a bit. -/
theorem columnBit_le_one (n : ℕ) : columnBit n ≤ 1 := by
  unfold columnBit
  split <;> omega

/-- Definition 9: the row indicator is a bit. -/
theorem upperRowBit_le_one (n : ℕ) : upperRowBit n ≤ 1 := by
  unfold upperRowBit
  split <;> omega

/-- Definition 9: the queen word takes values in the four-symbol alphabet. -/
theorem queenSymbol_lt_four (n : ℕ) : queenSymbol n < 4 := by
  have hu := columnBit_le_one n
  have hb := upperRowBit_le_one n
  unfold queenSymbol
  omega

/-- Definition 9: a row bit is one exactly when an upper queen occupies that row. -/
theorem upperRowBit_eq_one_iff (n : ℕ) :
    upperRowBit n = 1 ↔ ∃ i : ℕ, i < q i ∧ q i = n := by
  simp only [upperRowBit, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  constructor
  · rintro ⟨i, hi, hn⟩
    exact ⟨i.val, hi, hn⟩
  · rintro ⟨i, hi, hn⟩
    exact ⟨⟨i, by omega⟩, hi, hn⟩

end Queens

-- Queens.Finite.IndexedTree
/-!
# Checked natural-number lookup in finite trees

The finite certificates in Section 6 use balanced layouts for efficient kernel
reduction. These generic operations never assume the supplied layout is sorted:
a successful lookup is proved to identify an actual entry. Ordering is needed
only to make all requested lookups succeed, which the certificate checks.
-/

namespace Queens.Finite

/-- Section 6 certificate support: the mathematical in-order view of a tree. -/
def indexedEntries {α : Type} : BinaryTree (ℕ × α) → List (ℕ × α)
  | .nil => []
  | .node entry left right => indexedEntries left ++ entry :: indexedEntries right

/-- Section 6 certificate support: lookup checks equality before returning a
value; an unsuitable search layout produces failure rather than a false match. -/
def indexedLookup {α : Type} (i : ℕ) : BinaryTree (ℕ × α) → Option α
  | .nil => none
  | .node entry left right =>
      if i = entry.1 then some entry.2
      else if i < entry.1 then indexedLookup i left else indexedLookup i right

/-- Every successful natural-number lookup identifies a listed entry. -/
theorem indexedLookup_mem {α : Type} {tree : BinaryTree (ℕ × α)} {a : α} {i : ℕ}
    (h : indexedLookup i tree = some a) : (i, a) ∈ indexedEntries tree := by
  induction tree with
  | nil => simp [indexedLookup] at h
  | node entry left right ihl ihr =>
    by_cases heq : i = entry.1
    · have ha : entry.2 = a := by simpa [indexedLookup, heq] using h
      simp only [indexedEntries, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inl (Prod.ext heq ha.symm))
    · by_cases hlt : i < entry.1
      · have hm := ihl (by simpa [indexedLookup, heq, hlt] using h)
        exact List.mem_append.mpr (Or.inl hm)
      · have hm := ihr (by simpa [indexedLookup, heq, hlt] using h)
        exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hm)))

/-- Section 6 certificate support: test each entry without constructing its
flattened list, so reductions follow the bounded-depth tree directly. -/
def indexedAll {α : Type} (p : ℕ × α → Bool) : BinaryTree (ℕ × α) → Bool
  | .nil => true
  | .node entry left right => p entry && indexedAll p left && indexedAll p right

/-- Direct traversal verifies the predicate at every mathematical entry. -/
theorem indexedAll_eq_true {α : Type} {tree : BinaryTree (ℕ × α)} {p : ℕ × α → Bool} :
    indexedAll p tree = true ↔ ∀ entry ∈ indexedEntries tree, p entry = true := by
  induction tree with
  | nil => simp [indexedAll, indexedEntries]
  | node entry left right ihl ihr =>
    simp only [indexedAll, Bool.and_eq_true, ihl, ihr, indexedEntries,
      List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨⟨he, hl⟩, hr⟩ entry (h | rfl | h)
      · exact hl entry h
      · exact he
      · exact hr entry h
    · intro h
      exact ⟨⟨h entry (Or.inr (Or.inl rfl)), fun entry he => h entry (Or.inl he)⟩,
        fun entry he => h entry (Or.inr (Or.inr he))⟩

/-- A linear comparison with an indexed list, together with successful
self-lookups at tree entries, identifies every requested list position. This
avoids rechecking a large array separately at every index during kernel evaluation. -/
theorem indexedLookup_of_list_alignment {α β : Type} {tree : BinaryTree (ℕ × α)}
    {values : List β} {field : α → β}
    (hself : ∀ entry ∈ indexedEntries tree, indexedLookup entry.1 tree = some entry.2)
    (halign : (indexedEntries tree).map (fun entry => (entry.1, field entry.2)) =
      values.zipIdx.map Prod.swap) {i : ℕ} (hi : i < values.length) :
    ∃ a, indexedLookup i tree = some a ∧ field a = values[i] := by
  have hz : (values[i], i) ∈ values.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have hm : (i, values[i]) ∈ (indexedEntries tree).map (fun entry => (entry.1, field entry.2)) := by
    rw [halign]
    exact List.mem_map.mpr ⟨(values[i], i), hz, rfl⟩
  obtain ⟨⟨j, a⟩, ha, heq⟩ := List.mem_map.mp hm
  have hji : j = i := congrArg Prod.fst heq
  have hfield : field a = values[i] := congrArg Prod.snd heq
  subst j
  exact ⟨a, hself (i, a) ha, hfield⟩

/-- A successful lookup has the field stored at its list index whenever the
in-order field list agrees with the indexed mathematical list. This direction
does not require a separate self-lookup check. -/
theorem indexedLookup_field_eq_getElem? {α β : Type} {tree : BinaryTree (ℕ × α)}
    {values : List β} {field : α → β}
    (halign : (indexedEntries tree).map (fun entry => (entry.1, field entry.2)) =
      values.zipIdx.map Prod.swap) {i : ℕ} {a : α}
    (hlookup : indexedLookup i tree = some a) : values[i]? = some (field a) := by
  have hm := indexedLookup_mem hlookup
  have hf : (i, field a) ∈ values.zipIdx.map Prod.swap := by
    rw [← halign]
    exact List.mem_map.mpr ⟨(i, a), hm, rfl⟩
  obtain ⟨⟨value, j⟩, hj, heq⟩ := List.mem_map.mp hf
  have hji : j = i := congrArg Prod.fst heq
  have hva : value = field a := congrArg Prod.snd heq
  subst j
  subst value
  exact List.mk_mem_zipIdx_iff_getElem?.mp hj

end Queens.Finite

-- Queens.Finite.HistoryTable
/-!
# Kernel-efficient history tables

Definition 11's finite graph is stored as a binary tree so that individual
lookups reduce along a short branch in the Lean kernel. The supplied data
use balanced trees. Correctness does not assume balance or ordering: a
successful lookup is proved to return a listed entry, and an unsuccessful
request rejects the entire calculation. Graph closure is checked separately.
-/

namespace Queens.Finite

/-- Definition 11: the finite vertex-mask table, stored in a binary tree.
The tree shape affects evaluation cost but is not a trusted invariant. -/
structure HistoryGraph where
  /-- The untrusted binary search layout of the vertex-mask pairs. -/
  tree : BinaryTree (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- In-order traversal supplies the mathematical list of history entries.
This view is used for graph closure and finite cardinality assertions. -/
abbrev historyEntries : BinaryTree (ℕ × ℕ) → List (ℕ × ℕ) := indexedEntries

/-- Definition 11: the entries of the finite history graph. -/
def HistoryGraph.entries (graph : HistoryGraph) : List (ℕ × ℕ) :=
  historyEntries graph.tree

/-- Membership in a history graph means membership in its entry list. -/
instance : Membership (ℕ × ℕ) HistoryGraph where
  mem graph entry := entry ∈ graph.entries

/-- A universal property of the finite history entries is decidable. -/
instance (graph : HistoryGraph) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Decidable (∀ entry ∈ graph, P entry) :=
  inferInstanceAs (Decidable (∀ entry ∈ graph.entries, P entry))

/-- Map the entry list, for the vertex and edge counts in Proposition 17. -/
def HistoryGraph.map {α : Type*} (graph : HistoryGraph) (f : ℕ × ℕ → α) : List α :=
  graph.entries.map f

/-- Number of listed history vertices, as in Proposition 17. -/
def HistoryGraph.length (graph : HistoryGraph) : ℕ := graph.entries.length

/-- Search a proposed binary layout. Equality is checked before returning a
mask, so malformed layouts cannot fabricate a vertex-mask pair. -/
abbrev historyLookup (vertex : ℕ) : BinaryTree (ℕ × ℕ) → Option ℕ :=
  indexedLookup vertex

/-- Definition 11: find the allowed-symbol mask, failing when the proposed
search layout does not supply that vertex. -/
def HistoryGraph.lookup (graph : HistoryGraph) (vertex : ℕ) : Option ℕ :=
  historyLookup vertex graph.tree

/-- A successful lookup returns an actual entry, for every proposed tree.
This is the soundness fact used when extending the actual word's graph path. -/
theorem historyLookup_mem {tree : BinaryTree (ℕ × ℕ)} {vertex mask : ℕ}
    (hlookup : historyLookup vertex tree = some mask) :
    (vertex, mask) ∈ historyEntries tree :=
  indexedLookup_mem hlookup

/-- Every successful history lookup comes from a listed vertex-mask pair,
independently of balance or ordering of the generated tree. -/
theorem HistoryGraph.lookup_mem {graph : HistoryGraph} {vertex mask : ℕ}
    (hlookup : graph.lookup vertex = some mask) : (vertex, mask) ∈ graph :=
  historyLookup_mem hlookup

end Queens.Finite

-- Queens.Finite.Local
/-!
# The local calculation

This file implements Definitions 9–11 and Algorithm 1 in Sections 4–5 of
*Greedy Queens and the Golden Ratio*. Histories are fixed-length base-four
numbers (twelve symbols by default, forty for Corollary 19); finite sets of
nonnegative offsets are bit masks. These representation
choices follow the independent bit-mask verifier supplied with the paper.

`calculate` is a total, branching computation. An absent history vertex, an
empty request, a failed output check, or exhausted row-search fuel produces an
explicit error. Thus successful verification cannot silently discard a branch.
The separate certificate file checks that none of these failures occurs on its
finite invariant. Relating these records to the infinite greedy board is the
separate mathematical content of Lemma 16.
-/

namespace Queens.Finite

/-- Section 4.3: the default number of retained symbols. The calculation also
accepts an explicit history length, as needed for Corollary 19. -/
def historyLength : ℕ := 12

/-- Definition 9: the upper-column bit of the symbol `2u + b`. -/
def upperBit (symbol : ℕ) : ℕ := symbol / 2

/-- Definition 9: the upper-row bit of the symbol `2u + b`. -/
def rowBit (symbol : ℕ) : ℕ := symbol % 2

/-- Definition 11: encode a word in base four, with its newest symbol last. -/
def encode (word : List ℕ) : ℕ := word.foldl (fun h s => 4 * h + s) 0

/-- Definition 11: decode a fixed-length base-four history, oldest symbol first. -/
def decode (code : ℕ) : ℕ → List ℕ
  | 0 => []
  | length + 1 => decode (code / 4) length ++ [code % 4]

/-- Definition 11: dropping the oldest symbol and appending a new symbol. -/
def destination (history symbol : ℕ) (memory : ℕ := historyLength) : ℕ :=
  (4 * history + symbol) % 4 ^ memory

/-- Section 4.2: test membership in a finite set represented by a bit mask. -/
def hasOffset (mask offset : ℕ) : Bool := (mask >>> offset) % 2 == 1

/-- Section 4.2: the finite set represented by an offset bit mask. Every set
bit has index below the mask itself; `mem_offsets` proves this representation exact. -/
def offsets (mask : ℕ) : Finset ℕ :=
  (Finset.range mask).filter (fun offset => hasOffset mask offset = true)

/-- Section 4.2: decoding a record preserves membership exactly. -/
@[simp] theorem mem_offsets {mask offset : ℕ} :
    offset ∈ offsets mask ↔ hasOffset mask offset = true := by
  simp only [offsets, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have hpow : 2 ^ offset ≤ mask := by
      by_contra hn
      have hlt : mask < 2 ^ offset := by omega
      simp [hasOffset, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at h
    exact lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) hpow

/-- Condition 15: a mask below 32 with zero low bit represents only offsets 1–4. -/
theorem offsets_subset_Icc {mask : ℕ} (hbound : mask < 32) (heven : mask % 2 = 0) :
    offsets mask ⊆ Finset.Icc 1 4 := by
  have hfinite : ∀ m : Fin 32, m.val % 2 = 0 → offsets m.val ⊆ Finset.Icc 1 4 := by
    decide
  exact hfinite ⟨mask, hbound⟩ heven

/-- Condition 15: each bounded row or diagonal record contains at most four offsets. -/
theorem offsets_card_le_four {mask : ℕ} (hbound : mask < 32) (heven : mask % 2 = 0) :
    (offsets mask).card ≤ 4 := by
  have h := Finset.card_le_card (offsets_subset_Icc hbound heven)
  norm_num at h ⊢
  exact h

/-- Section 4.5: insert an offset into a bit-mask record. -/
def insertOffset (mask offset : ℕ) : ℕ := mask ||| (1 <<< offset)

/-- Definition 10: the eight local records; `R`, `D`, and `A` are bit masks.
`input` and `output` encode the two histories and `queue` stores symbols oldest first. -/
structure State where
  /-- Definition 10: the lower-candidate width `n - m - d`. -/
  w : ℤ
  /-- Definition 10: displacement `n - m - U(m - 1)`. -/
  z : ℤ
  /-- Definition 10: retained lower-queen row offsets, measured from `m`. -/
  R : ℕ
  /-- Definition 10: retained lower-diagonal offsets, measured from `d`. -/
  D : ℕ
  /-- Definition 10: retained lower-antidiagonal offsets, measured from `n + m`. -/
  A : ℕ
  /-- Definition 10: the retained symbols immediately before `m`, encoded in base four. -/
  input : ℕ
  /-- Definition 10: already read symbols beginning at `m`, oldest first. -/
  queue : List ℕ
  /-- Definition 10: the retained symbols immediately before `n`, encoded in base four. -/
  output : ℕ
  deriving DecidableEq, BEq, Ord, Repr

/-- Definition 11: the labels allowed after an encoded input history. -/
def HistoryGraph.answers (graph : HistoryGraph) (vertex : ℕ) : Option (List ℕ) := do
  let mask ← graph.lookup vertex
  pure ((List.range 4).filter (hasOffset mask))

/-- Condition 15, in the bit-mask representation: the only permitted offsets
of `R` and `D` are 1, 2, 3, and 4. There is no lower bound on `w`. -/
def Condition (s : State) : Prop :=
  s.w ≤ 4 ∧ -4 ≤ s.z ∧ s.z ≤ 5 ∧
  s.R < 32 ∧ s.R % 2 = 0 ∧ s.D < 32 ∧ s.D % 2 = 0

/-- Condition 15 is decidable from its five numerical records. -/
instance (s : State) : Decidable (Condition s) := inferInstanceAs (Decidable (_ ∧ _))

/-- Condition 15, translated from the executable masks to ordinary finite sets. -/
theorem Condition.offsets_subset {s : State} (h : Condition s) :
    offsets s.R ⊆ Finset.Icc 1 4 ∧ offsets s.D ⊆ Finset.Icc 1 4 :=
  ⟨offsets_subset_Icc h.2.2.2.1 h.2.2.2.2.1,
    offsets_subset_Icc h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩

/-- Section 6.4: Condition 15 bounds the local lower-diagonal discrepancy.
Identifying this expression with `dⱼ - j` is the board rank identity of Section 4.1. -/
theorem Condition.discrepancy_bound {s : State} (h : Condition s)
    {r : ℕ} (hr : (r : ℤ) ≤ s.w) : |s.w - r - (offsets s.D).card| ≤ (4 : ℤ) := by
  have hw := h.1
  have hcard := offsets_card_le_four h.2.2.2.2.2.1 h.2.2.2.2.2.2
  rw [abs_le]
  constructor <;> omega

/-- Section 4.5: errors which invalidate the entire finite certificate. -/
inductive Failure where
  | missingInputVertex
  | emptyRequest
  | missingOutputEdge
  | invalidOutputBit
  | rowSearchExhausted
  deriving DecidableEq, Repr

/-- Algorithm 1: combine all branches, propagating any branch failure to the
whole calculation. The recursive definition exposes both branch obligations. -/
def allBranches {α β : Type} : List α →
    (α → Except Failure (List β)) → Except Failure (List β)
  | [], _ => .ok []
  | x :: xs, f => do
      let first ← f x
      let rest ← allBranches xs f
      return first ++ rest

/-- Algorithm 1, `Extend`: read exactly `extra` additional symbols, branching
over every allowed answer. No failure is converted into an empty successor list. -/
def extendBy (graph : HistoryGraph) (input extra : ℕ) (queue : List ℕ)
    (memory : ℕ := historyLength) : Except Failure (List (List ℕ)) :=
  match extra with
  | 0 => .ok [queue]
  | extra + 1 => do
      let vertex := queue.foldl (destination (memory := memory)) input
      let symbols ← match graph.answers vertex with
        | none => .error .missingInputVertex
        | some [] => .error .emptyRequest
        | some (s :: ss) => .ok (s :: ss)
      allBranches symbols fun symbol => extendBy graph input extra (queue ++ [symbol]) memory

/-- Algorithm 1, `Extend(k)`: a negative requested length requires no extension. -/
def extendQueue (graph : HistoryGraph) (input : ℕ) (queue : List ℕ)
    (length : ℤ) (memory : ℕ := historyLength) : Except Failure (List (List ℕ)) :=
  extendBy graph input (length.toNat - queue.length) queue memory

/-- Section 4.4: the retained upper sources before `m`, as `(h, Γ(h))`.
The count at position `i` is minus the upper-column bits strictly after it.
Writing this directly with a suffix sum makes the connection to `U` explicit. -/
def historyColumns (history : List ℕ) : List (ℤ × ℤ) :=
  history.zipIdx.filterMap fun (symbol, i) =>
    if upperBit symbol = 1 then
      some ((i : ℤ) - history.length,
        -(((history.drop (i + 1)).map upperBit).sum : ℤ))
    else none

/-- Section 4.4: the retained upper sources at or after `m`, as `(h, Γ(h))`.
The count includes the upper-column bit at `h`, hence the prefix of length `h+1`. -/
def queueColumns (queue : List ℕ) : List (ℤ × ℤ) :=
  queue.zipIdx.filterMap fun (symbol, i) =>
    if upperBit symbol = 1 then
      some ((i : ℤ), (((queue.take (i + 1)).map upperBit).sum : ℤ))
    else none

/-- Section 4.4: all retained upper sources, as the pairs `(h, Γ(h))` used in
Propositions 12–13. History sources precede queue sources, oldest first. -/
def upperColumns (s : State) (queue : List ℕ) (memory : ℕ := historyLength) :
    List (ℤ × ℤ) :=
  historyColumns (decode s.input memory) ++ queueColumns queue

/-- Proposition 12: the stored upper-antidiagonal attack test. -/
def antidiagonalAttack (s : State) (queue : List ℕ) (r : ℕ)
    (memory : ℕ := historyLength) : Bool :=
  (upperColumns s queue memory).any (fun (h, gamma) => 2 * h + gamma == s.z + r)

/-- Section 4.4 and Proposition 13: the row-count adjustment `J(x)`. -/
def adjustment (s : State) (queue : List ℕ) (x : ℤ)
    (memory : ℕ := historyLength) : ℤ :=
  (((upperColumns s queue memory).filter
    (fun (h, gamma) => decide (0 ≤ h ∧ h + gamma ≤ x))).length : ℤ) -
    (((upperColumns s queue memory).filter
      (fun (h, gamma) => decide (h < 0 ∧ x < h + gamma))).length : ℤ)

/-- Algorithm 1: a queen choice, where `none` denotes an upper queen. -/
abbrev Choice := Option ℕ × List ℕ

/-- Algorithm 1, the candidate loop: `remaining` is the number of candidates
still to test. All failures from queue extension invalidate the calculation. -/
def chooseFrom (graph : HistoryGraph) (s : State) (remaining r : ℕ) (queue : List ℕ)
    (memory : ℕ := historyLength) : Except Failure (List Choice) :=
  match remaining with
  | 0 => .ok [(none, queue)]
  | remaining + 1 => do
      if hasOffset s.R r || hasOffset s.D (s.w - r).toNat || hasOffset s.A r then
        chooseFrom graph s remaining (r + 1) queue memory
      else
        let queues ← extendQueue graph s.input queue (1 + max (r : ℤ) ((s.z + r) / 2)) memory
        allBranches queues fun q =>
          if rowBit (q[r]?.getD 0) = 0 ∧ !antidiagonalAttack s q r memory then
            .ok [(some r, q)]
          else chooseFrom graph s remaining (r + 1) q memory

/-- Algorithm 1, the row search. Fuel exhaustion is an error, so the finite
check certifies termination within this explicit bound rather than assuming it. -/
def findFreeRow (graph : HistoryGraph) (input rows fuel h : ℕ) (queue : List ℕ)
    (memory : ℕ := historyLength) : Except Failure (List (ℕ × List ℕ)) :=
  match fuel with
  | 0 => .error .rowSearchExhausted
  | fuel + 1 => do
      let queues ← extendQueue graph input queue (h + 1) memory
      allBranches queues fun q =>
        if !hasOffset rows h ∧ rowBit (q[h]?.getD 0) = 0 then
          .ok [(h, q)]
        else findFreeRow graph input rows fuel (h + 1) q memory

/-- Section 4.5: the least absent offset in a bit-mask diagonal record.
Searching through `mask + 1` is always enough, including for the empty record. -/
def diagonalAdvance (mask : ℕ) : ℕ :=
  ((List.range (mask + 1)).find? (fun h => !hasOffset mask h)).getD (mask + 1)

/-- Equation (update), Section 4.5: construct the successor after inserting a
choice and finding the reference advances. `queue` includes all symbols read by
the row search; `mu` of them are consumed by the new input reference. -/
def updateState (s : State) (rows diagonals antidiagonals nu mu : ℕ)
    (queue : List ℕ) (symbol : ℕ) (memory : ℕ := historyLength) : State :=
  let consumed := queue.take mu
  { w := s.w + 1 - mu - nu
    z := s.z + 1 - mu - (consumed.map upperBit).sum
    R := rows >>> mu
    D := diagonals >>> nu
    A := antidiagonals >>> (1 + mu)
    input := consumed.foldl (destination (memory := memory)) s.input
    queue := queue.drop mu
    output := destination s.output symbol memory }

/-- Algorithm 1: finish one queen choice, check its output, and perform every
branch of the row search and record update. -/
def finishChoice (graph : HistoryGraph) (s : State) (choice : Choice)
    (memory : ℕ := historyLength) :
    Except Failure (List State) := do
  let (r, queue) := choice
  let bit := adjustment s queue s.z memory - adjustment s queue (s.z - 1) memory
  if bit < 0 ∨ 1 < bit then throw .invalidOutputBit
  let symbol := (if r.isSome then 0 else 2) + bit.toNat
  match graph.lookup s.output with
  | none => throw .missingOutputEdge
  | some mask => if !hasOffset mask symbol then throw .missingOutputEdge
  let rows := r.elim s.R (insertOffset s.R)
  let diagonals := r.elim s.D (fun h => insertOffset s.D (s.w - h).toNat)
  let antidiagonals := r.elim s.A (insertOffset s.A)
  let nu := diagonalAdvance diagonals
  let advances ← findFreeRow graph s.input rows 8 0 queue memory
  return advances.map fun (mu, q) =>
    updateState s rows diagonals antidiagonals nu mu q symbol memory

/-- Algorithm 1 of Section 4.5: the complete set of branches, with multiplicity.
An error in any branch is an error for the entire calculation. The row-search
bound of eight is checked computationally, and never used to drop a branch. -/
def calculate (graph : HistoryGraph) (s : State) (memory : ℕ := historyLength) :
    Except Failure (List State) := do
  let queues ← extendQueue graph s.input s.queue s.z memory
  let choices ← allBranches queues fun q => chooseFrom graph s (s.w + 1).toNat 0 q memory
  allBranches choices (finishChoice graph s (memory := memory))

/-- Section 6.1: the local state before column 30, transcribed from the table.
Its identification with the greedy board is proved by `initialState_represented`
in `Queens.Finite.Seed`. -/
def initialState : State :=
  { w := 0, z := -1, R := 0, D := 2, A := 0
    input := encode [2, 3, 0, 1, 2, 1, 2, 1, 2, 2, 2, 3]
    queue := [0, 0, 3, 2, 2, 3, 0, 1, 2, 1, 2]
    output := encode [3, 0, 0, 3, 2, 2, 3, 0, 1, 2, 1, 2] }

/-- Section 6.1: the displayed starting record satisfies Condition 15. -/
theorem initialState_condition : Condition initialState := by decide

end Queens.Finite

-- Queens.LocalRepresentation
/-!
# Relating actual records to finite-state records

The finite calculation stores `R`, `D`, and `A` as bit masks, whereas the
actual board records are finite sets. `RecordsRepresented` states precisely
the agreement of these five numerical/set records. It intentionally makes
no assertion about the three word fields; those need additional semantics
in the exactness theorem (Section 5, Lemma 16).
-/

namespace Queens

/-- Agreement of the five numerical and set records of Definition 10 with
the actual board before column `n`. Word histories and the queue are separate
parts of the full local-state interpretation. -/
structure RecordsRepresented (n : ℕ) (s : Finite.State) : Prop where
  /-- The signed candidate-window width agrees. -/
  window_eq : window n = s.w
  /-- The signed upper-count displacement agrees. -/
  upperDisplacement_eq : upperDisplacement n = s.z
  /-- The row bit mask represents precisely the actual retained row offsets. -/
  rowOffsets_eq : rowOffsets n = Finite.offsets s.R
  /-- The diagonal bit mask represents precisely the actual retained diagonal offsets. -/
  diagonalOffsets_eq : diagonalOffsets n = Finite.offsets s.D
  /-- The antidiagonal bit mask represents precisely the actual retained offsets. -/
  antidiagonalOffsets_eq : antidiagonalOffsets n = Finite.offsets s.A

/-- Condition 15 on a faithfully represented finite state gives the actual
record bounds needed to extract the diagonal discrepancy. -/
theorem RecordsRepresented.diagonalRecordBounds {n : ℕ} {s : Finite.State}
    (hrep : RecordsRepresented n s) (hcondition : Finite.Condition s) :
    DiagonalRecordBounds n := by
  constructor
  · rw [hrep.window_eq]
    exact hcondition.1
  · rw [hrep.diagonalOffsets_eq]
    exact hcondition.offsets_subset.2

/-- A represented finite state satisfying Condition 15 proves the discrepancy
bound for the actual lower queen in that column (Section 6.4). -/
theorem discrepancy_of_represented_condition {n : ℕ} {s : Finite.State}
    (hrep : RecordsRepresented n s) (hcondition : Finite.Condition s)
    (hn : q n < n) :
    |(n : ℤ) - (q n : ℤ) - (nextLowerRank n : ℤ)| ≤ 4 :=
  discrepancy_of_record_bounds hn (hrep.diagonalRecordBounds hcondition)

/-- A consecutive finite segment of the actual queen word, with its starting
index retained explicitly. History and queue lengths are explicit parameters. -/
noncomputable def wordSegment (start length : ℕ) : List ℕ :=
  (List.range length).map (fun k => queenSymbol (start + k))

/-- An actual word segment has exactly the requested number of symbols. -/
@[simp] theorem wordSegment_length (start length : ℕ) :
    (wordSegment start length).length = length := by simp [wordSegment]

/-- Reading within a word segment returns the symbol at its absolute index. -/
@[simp] theorem wordSegment_getElem (start length k : ℕ) (hk : k < length) :
    (wordSegment start length)[k]'(by simpa using hk) = queenSymbol (start + k) := by
  simp [wordSegment]

/-- Adjacent actual word segments concatenate to the segment of combined length. -/
theorem wordSegment_add (start a b : ℕ) :
    wordSegment start (a + b) = wordSegment start a ++ wordSegment (start + a) b := by
  simp [wordSegment, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

/-- Taking an initial segment preserves its absolute starting index. -/
theorem wordSegment_take (start length k : ℕ) (hk : k ≤ length) :
    (wordSegment start length).take k = wordSegment start k := by
  unfold wordSegment
  rw [← List.map_take, List.take_range, Nat.min_eq_left hk]

/-- Consuming symbols advances a segment's starting index by the number consumed. -/
theorem wordSegment_drop (start length k : ℕ) (hk : k ≤ length) :
    (wordSegment start length).drop k = wordSegment (start + k) (length - k) := by
  have hsplit := wordSegment_add start k (length - k)
  rw [Nat.add_sub_of_le hk] at hsplit
  rw [hsplit, List.drop_append_of_le_length (by simp)]
  simp

/-- Decoding the column bit of an actual symbol recovers the upper-column indicator. -/
theorem upperBit_queenSymbol (n : ℕ) : Finite.upperBit (queenSymbol n) = columnBit n := by
  have hu := columnBit_le_one n
  have hb := upperRowBit_le_one n
  unfold Finite.upperBit queenSymbol
  omega

/-- Decoding the row bit of an actual symbol recovers the upper-row indicator. -/
theorem rowBit_queenSymbol (n : ℕ) : Finite.rowBit (queenSymbol n) = upperRowBit n := by
  have hu := columnBit_le_one n
  have hb := upperRowBit_le_one n
  unfold Finite.rowBit queenSymbol
  omega

/-- Full interpretation of a local state before column `n`: five actual
records, two actual histories of the specified length, and a nonempty actual queue.
The queue ends before the next column, as required in Lemma 16. -/
structure StateRepresented (n : ℕ) (s : Finite.State)
    (memory : ℕ := Finite.historyLength) : Prop extends RecordsRepresented n s where
  /-- The input history starts at a nonnegative absolute index. -/
  history_start : memory ≤ rowReference n
  /-- The input history contains precisely the stored symbols preceding `m`. -/
  input_eq : Finite.encode (wordSegment (rowReference n - memory)
    memory) = s.input
  /-- The queue contains consecutive actual symbols starting at `m`. -/
  queue_eq : wordSegment (rowReference n) s.queue.length = s.queue
  /-- The output history contains precisely the stored symbols preceding `n`. -/
  output_eq : Finite.encode (wordSegment (n - memory)
    memory) = s.output
  /-- A local queue is nonempty (Definition 10). -/
  queue_nonempty : 0 < s.queue.length
  /-- Every queued symbol is determined by the already placed queens. -/
  queue_before_column : rowReference n + s.queue.length ≤ n

/-- Every queued symbol in a represented state is the actual symbol at the
corresponding absolute index. -/
theorem StateRepresented.queue_getElem {n memory : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) {k : ℕ} (hk : k < s.queue.length) :
    s.queue[k] = queenSymbol (rowReference n + k) := by
  have h := congrArg (fun l : List ℕ => l[k]?) hrep.queue_eq
  have hseg : k < (wordSegment (rowReference n) s.queue.length).length := by simpa using hk
  rw [List.getElem?_eq_getElem hseg, List.getElem?_eq_getElem hk, wordSegment_getElem _ _ _ hk] at h
  exact (Option.some.inj h).symm

end Queens

-- Queens.LocalCandidates
/-!
# The actual lower candidates and their attack records

Sections 4.1 and 5 restrict available lower squares to the interval between
the least unused row and the least unused lower diagonal. This file proves
that restriction directly from the greedy board, and verifies that the
actual records `R`, `D`, and `A` detect precisely the attacks from earlier
lower queens. These facts are independent of the finite-state verifier.
-/

namespace Queens

/-- An available square cannot use any previously occupied row. -/
theorem available_not_mem_occupiedRows {n y : ℕ}
    (havailable : Available n y (fun i => q i.val)) : y ∉ occupiedRows n := by
  intro hmem
  obtain ⟨i, hi, hy⟩ := Finset.mem_image.mp hmem
  exact (havailable ⟨i, Finset.mem_range.mp hi⟩).1 hy.symm

/-- The least unused row is a lower bound for every available square,
as used in Section 4.1 to restrict the candidate window. -/
theorem rowReference_le_of_available {n y : ℕ}
    (havailable : Available n y (fun i => q i.val)) : rowReference n ≤ y :=
  leastUnused_le_of_not_mem (available_not_mem_occupiedRows havailable)

/-- An available lower square lies on an unused positive lower diagonal. -/
theorem available_lowerDiagonal_not_mem {n y : ℕ} (hlower : y < n)
    (havailable : Available n y (fun i => q i.val)) :
    n - y ∉ lowerDiagonals n := by
  intro hmem
  obtain ⟨i, hi, hdiag⟩ := Finset.mem_image.mp hmem
  have hin : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hiq := (Finset.mem_filter.mp hi).2
  have hsafe := (havailable ⟨i, hin⟩).2.1
  change y + i ≠ q i + n at hsafe
  omega

/-- The least unused positive lower diagonal bounds every available lower
square, giving the right endpoint `n - d` in Section 4.1. -/
theorem diagonalReference_le_of_available {n y : ℕ} (hlower : y < n)
    (havailable : Available n y (fun i => q i.val)) :
    diagonalReference n ≤ n - y := by
  apply leastUnused_le_of_not_mem
  intro hmem
  rcases Finset.mem_insert.mp hmem with hzero | hused
  · omega
  · exact available_lowerDiagonal_not_mem hlower havailable hused

/-- Every available lower row belongs to the candidate interval `[m, n-d]`
of Section 4.1. This statement concerns all available rows, not just `q n`. -/
theorem available_lower_in_window {n y : ℕ} (hlower : y < n)
    (havailable : Available n y (fun i => q i.val)) :
    rowReference n ≤ y ∧ y ≤ n - diagonalReference n ∧
      ((y - rowReference n : ℕ) : ℤ) ≤ window n := by
  have hm := rowReference_le_of_available havailable
  have hd := diagonalReference_le_of_available hlower havailable
  refine ⟨hm, ?_, ?_⟩
  · omega
  · unfold window
    omega

/-- Every offset in the candidate window gives a square strictly below the
main diagonal; positivity of the least unused diagonal is essential here. -/
theorem candidate_row_lt {n r : ℕ} (hr : (r : ℤ) ≤ window n) :
    rowReference n + r < n := by
  have hd := diagonalReference_pos n
  unfold window at hr
  omega

/-- A negative candidate width forces an upper queen in every positive
column, as stated in Section 4.1. -/
theorem upper_of_window_neg {n : ℕ} (hn : 0 < n) (hw : window n < 0) : n < q n := by
  have hne := q_ne_self hn
  by_contra hnot
  have hlower : q n < n := by omega
  have hoffset := rowOffset_le_window hlower
  omega

/-- The row record `R` detects exactly the earlier lower queens sharing a
candidate's row, the first attack test in Section 4.1. -/
theorem mem_rowOffsets_iff (n r : ℕ) :
    r ∈ rowOffsets n ↔ ∃ i < n, q i < i ∧ q i = rowReference n + r := by
  constructor
  · intro h
    obtain ⟨i, hi, hr⟩ := Finset.mem_image.mp h
    obtain ⟨hicol, hreference⟩ := Finset.mem_filter.mp hi
    obtain ⟨hin, hlower⟩ := Finset.mem_filter.mp hicol
    exact ⟨i, Finset.mem_range.mp hin, hlower, by omega⟩
  · rintro ⟨i, hin, hlower, hrow⟩
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨?_, by omega⟩, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hlower⟩

/-- The antidiagonal record `A` detects exactly the earlier lower queens
sharing a candidate's antidiagonal, the third attack test in Section 4.1. -/
theorem mem_antidiagonalOffsets_iff (n r : ℕ) :
    r ∈ antidiagonalOffsets n ↔
      ∃ i < n, q i < i ∧ i + q i = n + (rowReference n + r) := by
  constructor
  · intro h
    obtain ⟨i, hi, hr⟩ := Finset.mem_image.mp h
    obtain ⟨hicol, hreference⟩ := Finset.mem_filter.mp hi
    obtain ⟨hin, hlower⟩ := Finset.mem_filter.mp hicol
    exact ⟨i, Finset.mem_range.mp hin, hlower, by omega⟩
  · rintro ⟨i, hin, hlower, hanti⟩
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨?_, by omega⟩, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hlower⟩

/-- The diagonal record `D` detects exactly the earlier lower queens
sharing a candidate's diagonal, the second attack test in Section 4.1.
The conversion to a natural offset is valid because `r ≤ w`. -/
theorem mem_diagonalOffsets_iff {n r : ℕ} (hr : (r : ℤ) ≤ window n) :
    (window n - (r : ℤ)).toNat ∈ diagonalOffsets n ↔
      ∃ i < n, q i < i ∧ (rowReference n + r) + i = q i + n := by
  have hd := diagonalReference_pos n
  have hrow := candidate_row_lt hr
  constructor
  · intro h
    obtain ⟨k, hk, hoffset⟩ := Finset.mem_image.mp h
    obtain ⟨hkused, hreference⟩ := Finset.mem_filter.mp hk
    obtain ⟨i, hi, hdiag⟩ := Finset.mem_image.mp hkused
    obtain ⟨hin, hlower⟩ := Finset.mem_filter.mp hi
    refine ⟨i, Finset.mem_range.mp hin, hlower, ?_⟩
    unfold window at hr hoffset
    omega
  · rintro ⟨i, hin, hlower, hdiag⟩
    apply Finset.mem_image.mpr
    refine ⟨i - q i, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hlower⟩, rfl⟩
    · unfold window at hr
      omega
    · unfold window at hr ⊢
      omega

/-- Offset zero never occurs in `R`: its reference is the least unused row. -/
theorem zero_not_mem_rowOffsets (n : ℕ) : 0 ∉ rowOffsets n := by
  rw [mem_rowOffsets_iff]
  rintro ⟨i, hin, _, hrow⟩
  apply leastUnused_not_mem (occupiedRows n)
  change rowReference n ∈ occupiedRows n
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hin, by simpa using hrow⟩

/-- Offset zero never occurs in `D`: its reference is an unused lower diagonal. -/
theorem zero_not_mem_diagonalOffsets (n : ℕ) : 0 ∉ diagonalOffsets n := by
  intro h
  obtain ⟨k, hk, hoffset⟩ := Finset.mem_image.mp h
  obtain ⟨hused, hreference⟩ := Finset.mem_filter.mp hk
  have heq : k = diagonalReference n := by omega
  exact diagonalReference_not_mem n (heq ▸ hused)

/-- The five attack tests for a lower candidate in Sections 4.1–4.4.
The last test still ranges over actual upper queens; restricting it to the
retained history and queue is a separate sufficiency argument in Lemma 16. -/
def LowerCandidateClear (n r : ℕ) : Prop :=
  r ∉ rowOffsets n ∧
  (window n - (r : ℤ)).toNat ∉ diagonalOffsets n ∧
  r ∉ antidiagonalOffsets n ∧
  upperRowBit (rowReference n + r) = 0 ∧
  ¬ ∃ i < n, i < q i ∧ i + q i = n + (rowReference n + r)

/-- A lower candidate is available exactly when all five local attack tests
pass. This includes the origin and the impossibility of an upper queen
attacking a lower square along a diagonal, as required by Lemma 16. -/
theorem available_candidate_iff {n r : ℕ} (hn : 0 < n) (hr : (r : ℤ) ≤ window n) :
    Available n (rowReference n + r) (fun i => q i.val) ↔ LowerCandidateClear n r := by
  have hrow := candidate_row_lt hr
  have hm := rowReference_pos hn
  constructor
  · intro havailable
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨i, hin, _, hattack⟩ := (mem_rowOffsets_iff n r).mp hmem
      exact (havailable ⟨i, hin⟩).1 hattack.symm
    · intro hmem
      obtain ⟨i, hin, _, hattack⟩ := (mem_diagonalOffsets_iff hr).mp hmem
      exact (havailable ⟨i, hin⟩).2.1 hattack
    · intro hmem
      obtain ⟨i, hin, _, hattack⟩ := (mem_antidiagonalOffsets_iff n r).mp hmem
      have hsafe := (havailable ⟨i, hin⟩).2.2
      change rowReference n + r + n ≠ q i + i at hsafe
      omega
    · have hbit := upperRowBit_le_one (rowReference n + r)
      by_contra hzero
      have hone : upperRowBit (rowReference n + r) = 1 := by omega
      obtain ⟨i, hi, hirow⟩ := (upperRowBit_eq_one_iff _).mp hone
      have hin : i < n := by omega
      exact (havailable ⟨i, hin⟩).1 hirow.symm
    · rintro ⟨i, hin, _, hattack⟩
      have hsafe := (havailable ⟨i, hin⟩).2.2
      change rowReference n + r + n ≠ q i + i at hsafe
      omega
  · rintro ⟨hR, hD, hA, hbit, hupperAnti⟩ i
    change rowReference n + r ≠ q i.val ∧
      (rowReference n + r) + i.val ≠ q i.val + n ∧
      (rowReference n + r) + n ≠ q i.val + i.val
    have hin := i.isLt
    by_cases hi0 : i.val = 0
    · simp only [hi0, q_zero]
      omega
    · have hne := q_ne_self (show 0 < i.val by omega)
      by_cases hlower : q i.val < i.val
      · refine ⟨?_, ?_, ?_⟩
        · intro hattack
          exact hR ((mem_rowOffsets_iff n r).mpr ⟨i.val, hin, hlower, hattack.symm⟩)
        · intro hattack
          exact hD ((mem_diagonalOffsets_iff hr).mpr ⟨i.val, hin, hlower, hattack⟩)
        · intro hattack
          apply hA
          exact (mem_antidiagonalOffsets_iff n r).mpr ⟨i.val, hin, hlower, by omega⟩
      · have hupper : i.val < q i.val := by omega
        refine ⟨?_, ?_, ?_⟩
        · intro hattack
          have hone := (upperRowBit_eq_one_iff (rowReference n + r)).mpr
            ⟨i.val, hupper, hattack.symm⟩
          omega
        · omega
        · intro hattack
          exact hupperAnti ⟨i.val, hin, hupper, by omega⟩

/-- The actual lower choice is precisely the first candidate passing the
five tests. This proves the candidate-selection part of Lemma 16 without
assuming that the finite calculation already represents the greedy board. -/
theorem q_eq_candidate_iff {n r : ℕ} (hn : 0 < n) (hr : (r : ℤ) ≤ window n) :
    q n = rowReference n + r ↔
      LowerCandidateClear n r ∧ ∀ s < r, ¬ LowerCandidateClear n s := by
  constructor
  · intro hq
    constructor
    · apply (available_candidate_iff hn hr).mp
      simpa only [← hq] using q_available n
    · intro s hs hclear
      have hswindow : (s : ℤ) ≤ window n := by omega
      have hle := q_le_of_available ((available_candidate_iff hn hswindow).mpr hclear)
      omega
  · rintro ⟨hclear, hfirst⟩
    have hle := q_le_of_available ((available_candidate_iff hn hr).mpr hclear)
    have hm := rowReference_le_q n
    by_contra hne
    have hoffset : q n - rowReference n < r := by omega
    have hoffsetWindow : ((q n - rowReference n : ℕ) : ℤ) ≤ window n := by omega
    apply hfirst (q n - rowReference n) hoffset
    apply (available_candidate_iff hn hoffsetWindow).mp
    simpa only [Nat.add_sub_of_le hm] using q_available n

/-- The actual queen is upper exactly when no offset in the lower-candidate
window passes the five tests, including when the window has negative width. -/
theorem q_upper_iff_no_clear_candidate {n : ℕ} (hn : 0 < n) :
    n < q n ↔ ∀ r : ℕ, (r : ℤ) ≤ window n → ¬ LowerCandidateClear n r := by
  constructor
  · intro hupper r hr hclear
    have hle := q_le_of_available ((available_candidate_iff hn hr).mpr hclear)
    have hrow := candidate_row_lt hr
    omega
  · intro hnone
    have hne := q_ne_self hn
    by_contra hnot
    have hlower : q n < n := by omega
    apply hnone (rowOffset n) (rowOffset_le_window hlower)
    apply (available_candidate_iff hn (rowOffset_le_window hlower)).mp
    have hrow : rowReference n + rowOffset n = q n :=
      Nat.add_sub_of_le (rowReference_le_q n)
    rw [hrow]
    exact q_available n

end Queens

-- Queens.LocalGeometry
/-!
# Geometry behind the stored upper-queen tests

These are the coordinate identities in Section 4.4 and the estimates in the proof
of Lemma 16 (Section 5). They concern the actual greedy board, independently of
the representation used by the finite calculation.

In the paper, `m` is the least unused row, `κ = U(m - 1)`, and an upper queen in
column `i = m + h` has relative count `Γ(h) = U(i) - κ`. We retain `i` and `m` as
natural coordinates and take their difference in `ℤ`, avoiding truncated subtraction.
-/

namespace Queens

/-- The signed upper-count difference `Γ` from Section 4.4, evaluated at an
absolute column `i` relative to the reference row `m`. -/
noncomputable def relativeUpperCount (m i : ℕ) : ℤ :=
  (upperCount i : ℤ) - (upperCount (m - 1) : ℤ)

/-- The relative-row identity in equation (source-offsets), Section 4.4. -/
theorem upper_row_relative {i : ℕ} (hi : i < q i) (m : ℕ) :
    (q i : ℤ) - m - (upperCount (m - 1) : ℤ) =
      ((i : ℤ) - m) + relativeUpperCount m i := by
  rw [q_eq_add_upperCount hi]
  simp only [Nat.cast_add, relativeUpperCount]
  ring

/-- The relative-antidiagonal identity in equation (source-offsets), Section 4.4. -/
theorem upper_antidiagonal_relative {i : ℕ} (hi : i < q i) (m : ℕ) :
    (i : ℤ) + q i - 2 * m - (upperCount (m - 1) : ℤ) =
      2 * ((i : ℤ) - m) + relativeUpperCount m i := by
  rw [q_eq_add_upperCount hi]
  simp only [Nat.cast_add, relativeUpperCount]
  ring

/-- The upper-antidiagonal test of **Proposition 12**, before restricting to
retained source columns. An upper queen attacks `(n, m + r)` exactly when
`2h + Γ(h) = z + r`. -/
theorem upper_antidiagonal_test {i : ℕ} (hi : i < q i) (m n r : ℕ) :
    i + q i = n + (m + r) ↔
      2 * ((i : ℤ) - m) + relativeUpperCount m i =
        ((n : ℤ) - m - (upperCount (m - 1) : ℤ)) + r := by
  have hsource := upper_antidiagonal_relative hi m
  omega

/-- Upper-count differences are nonpositive to the left of the row reference.
This is the observation about `Γ(h)` for negative offsets in Sections 4–5. -/
theorem relativeUpperCount_nonpos {m i : ℕ} (hi : i < m) :
    relativeUpperCount m i ≤ 0 := by
  have hcount := upperCount_mono (show i ≤ m - 1 by omega)
  dsimp [relativeUpperCount]
  omega

/-- An upper source at or after the row reference contributes its own upper
column, so `Γ(h) ≥ 1`; used to exclude sources beyond the queue in Lemma 16. -/
theorem relativeUpperCount_pos {m i : ℕ} (hm : 0 < m) (hmi : m ≤ i)
    (hi : i < q i) : 1 ≤ relativeUpperCount m i := by
  have hcount := upperCount_lt_of_upper (show m - 1 < i by omega) hi
  dsimp [relativeUpperCount]
  omega

/-- An upper source before the twelve-symbol input history is below both row
thresholds and cannot attack a lower candidate's antidiagonal. These are the
old-source exclusions in **Lemma 16**. -/
theorem old_upper_source_irrelevant {i m n r : ℕ}
    (hi : i < q i) (hold : i + 13 ≤ m)
    (hz : -4 ≤ (n : ℤ) - m - (upperCount (m - 1) : ℤ)) :
    (q i : ℤ) < (n : ℤ) - 1 ∧ i + q i < n + (m + r) := by
  have hgamma := relativeUpperCount_nonpos (show i < m by omega)
  have hrow := upper_row_relative hi m
  have hanti := upper_antidiagonal_relative hi m
  constructor <;> omega

/-- An upper source beyond a queue of length at least `z` lies above the row
threshold `n`. This justifies omitting future sources from Proposition 13's
row-count adjustment in the proof of Lemma 16. -/
theorem future_upper_row_above {i m n length : ℕ}
    (hi : i < q i) (hm : 0 < m) (hfuture : m + length ≤ i)
    (hlength : (n : ℤ) - m - (upperCount (m - 1) : ℤ) ≤ length) :
    n < q i := by
  have hgamma := relativeUpperCount_pos hm (by omega : m ≤ i) hi
  have hrow := upper_row_relative hi m
  omega

/-- The candidate extension length excludes every upper source after the
queue from its antidiagonal attack test, as proved in Lemma 16. -/
theorem future_upper_antidiagonal_above {i m n r length : ℕ}
    (hi : i < q i) (hm : 0 < m) (hfuture : m + length ≤ i)
    (hlength : ((n : ℤ) - m - (upperCount (m - 1) : ℤ) + r) / 2 < length) :
    n + (m + r) < i + q i := by
  have hgamma := relativeUpperCount_pos hm (by omega : m ≤ i) hi
  have hanti := upper_antidiagonal_relative hi m
  omega

/-- No two consecutive rows are upper rows, the observation after Lemma 2
used to terminate the row search in Lemma 16. -/
theorem not_consecutive_upper_rows (r : ℕ) :
    ¬ ((∃ i, i < q i ∧ q i = r) ∧ (∃ j, j < q j ∧ q j = r + 1)) := by
  rintro ⟨⟨i, hi, hri⟩, ⟨j, hj, hrj⟩⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · have hgap := upper_rows_gap hi hj hij
    omega
  · subst j
    omega
  · have hgap := upper_rows_gap hj hi hij
    omega

/-- The candidate loop only requests offsets through four under Condition 15.
This is the candidate-request estimate in Lemma 16. -/
theorem candidate_request_le_four {w z r : ℤ}
    (hw : w ≤ 4) (hz : z ≤ 5) (hr : r ≤ w) :
    max r ((z + r) / 2) ≤ 4 := by
  omega

/-- The causality estimate in Lemma 16: with `κ ≥ 12` and `z ≥ -4`, every
request at most six places beyond `m` concerns a column already determined. -/
theorem request_before_current_column {m n κ : ℕ}
    (hκ : 12 ≤ κ) (hz : -4 ≤ (n : ℤ) - m - κ) : m + 6 < n := by
  omega

/-- The row search has an available offset by six: a lower-row record and the
newly chosen lower queen occupy offsets at most four, and at least one of rows
`m + 5`, `m + 6` is not upper. This is the existence argument for part (iii)
of Lemma 16. -/
theorem exists_free_offset_le_six (m r : ℕ) (R : Finset ℕ)
    (hR : ∀ a ∈ R, a ≤ 4) (hr : r ≤ 4) :
    ∃ μ ≤ 6, μ ∉ insert r R ∧ ¬ ∃ i, i < q i ∧ q i = m + μ := by
  have hfive : 5 ∉ insert r R := by simp only [Finset.mem_insert]; grind
  have hsix : 6 ∉ insert r R := by simp only [Finset.mem_insert]; grind
  by_cases hupper : ∃ i, i < q i ∧ q i = m + 5
  · refine ⟨6, le_rfl, hsix, ?_⟩
    intro hnext
    apply not_consecutive_upper_rows (m + 5)
    exact ⟨hupper, by simpa [Nat.add_assoc] using hnext⟩
  · exact ⟨5, by omega, hfive, hupper⟩

end Queens

-- Queens.RowCounts
/-!
# Counting upper rows from a retained window

Proposition 13 (Section 4.4) computes the number of upper rows below a threshold
by adjusting the upper-column count at a reference column. This file proves the
finite-set identity on the actual board. The hypotheses say precisely that
omitted old sources lie below the threshold and omitted future sources lie above it.
`LocalGeometry` supplies those exclusions under the hypotheses of Lemma 16.
-/

namespace Queens

/-- The source columns of upper queens whose rows are at most `T`.
Their cardinality is the upper-row count `B(T)` in Section 4.4. -/
noncomputable def upperRowSources (T : ℕ) : Finset ℕ :=
  (Finset.range (T + 1)).filter (fun i => i < q i ∧ q i ≤ T)

/-- The upper-row count `B(T)` in Proposition 13. Distinct sources occupy
distinct rows by the nonattacking condition. -/
noncomputable def upperRowCount (T : ℕ) : ℕ := (upperRowSources T).card

/-- Membership in the upper-row source set, without the redundant column bound.
This is the finite counting interpretation of `B(T)` in Proposition 13. -/
theorem mem_upperRowSources {i T : ℕ} :
    i ∈ upperRowSources T ↔ i < q i ∧ q i ≤ T := by
  simp only [upperRowSources, Finset.mem_filter, Finset.mem_range]
  omega

/-- Upper-row source sets increase with the threshold, as used when taking
the difference `B(n) - B(n - 1)` in Section 4.4. -/
theorem upperRowSources_mono {S T : ℕ} (hST : S ≤ T) :
    upperRowSources S ⊆ upperRowSources T := by
  intro i hi
  rw [mem_upperRowSources] at hi ⊢
  exact ⟨hi.1, hi.2.trans hST⟩

private lemma card_sub_card_eq_differences (S T : Finset ℕ) :
    (S.card : ℤ) - T.card = ((S \ T).card : ℤ) - (T \ S).card := by
  have hS := Finset.card_sdiff_add_card_inter S T
  have hT := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at hT
  omega

/-- **Proposition 13 (upper-row count)**, expressed using absolute retained
columns `[a,b)`. Relative offsets turn the two cardinalities into `J(T-m-κ)`.
The old- and future-source hypotheses are exactly the two exclusions required
by the paper's proposition. -/
theorem upperRowCount_eq_adjustment (a m b T : ℕ)
    (hm : 0 < m)
    (hold : ∀ i < a, i < q i → q i ≤ T)
    (hfuture : ∀ i, b ≤ i → i < q i → T < q i) :
    (upperRowCount T : ℤ) = (upperCount (m - 1) : ℤ) +
      (((Finset.Ico m b).filter (fun i => i < q i ∧ q i ≤ T)).card : ℤ) -
      (((Finset.Ico a m).filter (fun i => i < q i ∧ T < q i)).card : ℤ) := by
  classical
  let baseline := (Finset.range m).filter (fun i => i < q i)
  have hbase : baseline.card = upperCount (m - 1) := by
    simp only [baseline, upperCount, Nat.sub_add_cancel hm]
  have hadded : upperRowSources T \ baseline =
      (Finset.Ico m b).filter (fun i => i < q i ∧ q i ≤ T) := by
    ext i
    simp only [Finset.mem_sdiff, mem_upperRowSources, baseline,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hi, hiT⟩, hnot⟩
      have hib : i < b := by
        by_contra h
        have := hfuture i (by omega) hi
        omega
      exact ⟨⟨by omega, hib⟩, hi, hiT⟩
    · rintro ⟨⟨hmi, _⟩, hi, hiT⟩
      exact ⟨⟨hi, hiT⟩, by omega⟩
  have hremoved : baseline \ upperRowSources T =
      (Finset.Ico a m).filter (fun i => i < q i ∧ T < q i) := by
    ext i
    simp only [Finset.mem_sdiff, mem_upperRowSources, baseline,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨him, hi⟩, hnot⟩
      have hai : a ≤ i := by
        by_contra h
        exact hnot ⟨hi, hold i (by omega) hi⟩
      exact ⟨⟨hai, him⟩, hi, by omega⟩
    · rintro ⟨⟨_, him⟩, hi, hiT⟩
      exact ⟨⟨him, hi⟩, by omega⟩
  have hcard := card_sub_card_eq_differences (upperRowSources T) baseline
  rw [hadded, hremoved, hbase] at hcard
  unfold upperRowCount
  omega

/-- Increasing a positive row threshold adds precisely the upper queen in
that row, if there is one. This is `bₙ = B(n) - B(n - 1)` in Section 4.4. -/
theorem upperRowCount_eq_previous_add_bit {n : ℕ} (hn : 0 < n) :
    upperRowCount n = upperRowCount (n - 1) + upperRowBit n := by
  classical
  by_cases hex : ∃ i, i < q i ∧ q i = n
  · obtain ⟨i, hi, hrow⟩ := hex
    have hbit : upperRowBit n = 1 := (upperRowBit_eq_one_iff n).mpr ⟨i, hi, hrow⟩
    have heq : upperRowSources n = insert i (upperRowSources (n - 1)) := by
      ext j
      simp only [mem_upperRowSources, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hjn⟩
        by_cases heq : q j = n
        · exact Or.inl (q_injective (heq.trans hrow.symm))
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (rfl | ⟨hj, hjn⟩)
        · exact ⟨hi, hrow.le⟩
        · exact ⟨hj, by omega⟩
    have hnot : i ∉ upperRowSources (n - 1) := by
      rw [mem_upperRowSources]
      omega
    simp [upperRowCount, heq, Finset.card_insert_of_notMem hnot, hbit]
  · have hbit : upperRowBit n = 0 := by
      have hnot := (upperRowBit_eq_one_iff n).not.mpr hex
      have hle := upperRowBit_le_one n
      omega
    have heq : upperRowSources n = upperRowSources (n - 1) := by
      apply Finset.Subset.antisymm ?_ (upperRowSources_mono (Nat.sub_le _ _))
      intro i hi
      rw [mem_upperRowSources] at hi ⊢
      have hne : q i ≠ n := fun h => hex ⟨i, hi.1, h⟩
      exact ⟨hi.1, by omega⟩
    simp [upperRowCount, heq, hbit]

/-- The output row bit is the signed difference between consecutive upper-row
counts, the final identity in Proposition 13. -/
theorem upperRowBit_eq_count_difference {n : ℕ} (hn : 0 < n) :
    (upperRowBit n : ℤ) = (upperRowCount n : ℤ) - (upperRowCount (n - 1) : ℤ) := by
  have h := upperRowCount_eq_previous_add_bit hn
  omega

end Queens

-- Queens.Finite.Encoding
/-!
# Exactness of history encodings

Definition 11 uses fixed-length words in base four. These kernel-checked lemmas
connect the executable history representation to ordinary lists of symbols;
they do not depend on the computational certificate.
-/

namespace Queens.Finite

/-- Definition 11: decoding always produces the specified number of symbols. -/
@[simp] theorem decode_length (code length : ℕ) : (decode code length).length = length := by
  induction length generalizing code with
  | zero => rfl
  | succ length ih => simp [decode, ih]

/-- Definition 11: appending one symbol is one base-four accumulation step. -/
theorem encode_append_singleton (word : List ℕ) (symbol : ℕ) :
    encode (word ++ [symbol]) = 4 * encode word + symbol := by
  simp [encode, List.foldl_append]

/-- Definition 11: the base-four encoding and fixed-length decoding are inverse
on words over the paper's alphabet `{0,1,2,3}`. -/
theorem decode_encode {word : List ℕ} (hword : ∀ symbol ∈ word, symbol < 4) :
    decode (encode word) word.length = word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word symbol ih =>
      have hs : symbol < 4 := hword symbol (by simp)
      have hw : ∀ s ∈ word, s < 4 := fun s h => hword s (by simp [h])
      rw [List.length_append, List.length_singleton, encode_append_singleton, decode]
      have hdiv : (4 * encode word + symbol) / 4 = encode word := by omega
      have hmod : (4 * encode word + symbol) % 4 = symbol := by omega
      rw [hdiv, hmod, ih hw]

/-- Definition 11: accumulator form of the base-four encoding. -/
theorem encode_foldl (word : List ℕ) (start : ℕ) :
    word.foldl (fun h s => 4 * h + s) start = start * 4 ^ word.length + encode word := by
  induction word generalizing start with
  | nil => simp [encode]
  | cons symbol word ih =>
      simp only [List.foldl_cons, List.length_cons, encode, Nat.mul_zero, Nat.zero_add]
      rw [ih (4 * start + symbol), ih symbol]
      ring

/-- Definition 11: concatenating words concatenates their base-four digits. -/
theorem encode_append (left right : List ℕ) :
    encode (left ++ right) = encode left * 4 ^ right.length + encode right := by
  simp only [encode, List.foldl_append]
  exact encode_foldl right _

/-- Definition 11: a valid word fits within its fixed-length encoding range. -/
theorem encode_lt_pow {word : List ℕ} (hword : ∀ symbol ∈ word, symbol < 4) :
    encode word < 4 ^ word.length := by
  induction word using List.reverseRecOn with
  | nil => simp [encode]
  | append_singleton word symbol ih =>
      have hs : symbol < 4 := hword symbol (by simp)
      have hw : ∀ s ∈ word, s < 4 := fun s h => hword s (by simp [h])
      have hprev := ih hw
      rw [encode_append_singleton, List.length_append, List.length_singleton, pow_succ]
      omega

/-- Definition 11: reducing an input history modulo its storage range does
not change the next shifted history. -/
theorem destination_mod_input (history symbol : ℕ) {memory : ℕ} :
    destination (history % 4 ^ memory) symbol memory = destination history symbol memory := by
  simp [destination, Nat.add_mod, Nat.mul_mod]

/-- Definition 11: repeated shift-and-append is base-four accumulation modulo
the history range. This identity has no alphabet assumptions. -/
theorem foldl_destination_mod (word : List ℕ) (history : ℕ) {memory : ℕ} :
    word.foldl (destination (memory := memory)) (history % 4 ^ memory) =
      (word.foldl (fun h s => 4 * h + s) history) % 4 ^ memory := by
  induction word generalizing history with
  | nil => rfl
  | cons symbol word ih =>
      rw [List.foldl_cons, destination_mod_input]
      exact ih (4 * history + symbol)

/-- Definition 11: appending symbols to a valid-length encoded history is
encoding the concatenated word and retaining the prescribed number of symbols. -/
theorem foldl_destination (word : List ℕ) {history memory : ℕ}
    (hbound : history < 4 ^ memory) :
    word.foldl (destination (memory := memory)) history =
      (history * 4 ^ word.length + encode word) % 4 ^ memory := by
  have h := foldl_destination_mod word history (memory := memory)
  rw [Nat.mod_eq_of_lt hbound, encode_foldl] at h
  exact h

/-- Definition 11: reduction modulo a base-four power keeps exactly that
many final symbols. The length hypothesis excludes any zero-padding issue. -/
theorem encode_suffix {word : List ℕ} {length : ℕ}
    (hlength : length ≤ word.length) (hword : ∀ s ∈ word, s < 4) :
    encode word % 4 ^ length = encode (word.drop (word.length - length)) := by
  let skipped := word.length - length
  have hdrop : (word.drop skipped).length = length := by
    simp only [List.length_drop, skipped]
    omega
  have hsmall : encode (word.drop skipped) < 4 ^ length := by
    rw [← hdrop]
    exact encode_lt_pow (fun s hs => hword s (List.mem_of_mem_drop hs))
  change encode word % 4 ^ length = encode (word.drop skipped)
  conv_lhs => rw [← List.take_append_drop skipped word, encode_append]
  rw [hdrop]
  simpa [Nat.add_mod, Nat.mul_mod] using Nat.mod_eq_of_lt hsmall

/-- Section 4.5, word update: a fold of `destination` consumes symbols and
keeps exactly the trailing history of the prescribed length. -/
theorem foldl_destination_encode {history word : List ℕ} {memory : ℕ}
    (hlength : history.length = memory)
    (hhistory : ∀ s ∈ history, s < 4) (hword : ∀ s ∈ word, s < 4) :
    word.foldl (destination (memory := memory)) (encode history) =
      encode ((history ++ word).drop word.length) := by
  have hbound : encode history < 4 ^ memory := by
    rw [← hlength]
    exact encode_lt_pow hhistory
  rw [foldl_destination word hbound, ← encode_append]
  have hvalid : ∀ s ∈ history ++ word, s < 4 := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hhistory s hs
    · exact hword s hs
  have hlen : memory ≤ (history ++ word).length := by simp [hlength]
  have h := encode_suffix hlen hvalid
  simpa [List.length_append, hlength] using h

/-- Section 4.3, an output edge: for any positive history length, append one
symbol and remove the oldest retained symbol. Corollary 19 uses length forty. -/
theorem destination_encode_of_pos {history : List ℕ} {symbol memory : ℕ}
    (hmemory : 0 < memory) (hlength : history.length = memory)
    (hhistory : ∀ s ∈ history, s < 4) (hsymbol : symbol < 4) :
    destination (encode history) symbol memory = encode (history.drop 1 ++ [symbol]) := by
  have h := foldl_destination_encode hlength hhistory
    (show ∀ s ∈ [symbol], s < 4 by simpa using hsymbol)
  simpa [List.drop_append_of_le_length (by omega : 1 ≤ history.length)] using h

/-- Section 4.3: the twelve-symbol specialization of `destination_encode_of_pos`,
used by the original verification of Proposition 17. -/
theorem destination_encode {history : List ℕ} {symbol : ℕ}
    (hlength : history.length = historyLength)
    (hhistory : ∀ s ∈ history, s < 4) (hsymbol : symbol < 4) :
    destination (encode history) symbol = encode (history.drop 1 ++ [symbol]) :=
  destination_encode_of_pos (by decide) hlength hhistory hsymbol

end Queens.Finite

-- Queens.Finite.Sources
/-!
# Structural properties of retained upper sources

Section 4.4 and Propositions 12–13 use one record per retained upper column.
These lemmas show that the executable source list has no duplicate source
offsets, and expose the two ordinary counts defining the adjustment `J`.
-/

namespace Queens.Finite

private theorem zipIdx_pairwise_snd (word : List ℕ) :
    word.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
  apply List.pairwise_map.mp
  change (word.zipIdx.map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- Section 4.4: no history source is counted twice. -/
theorem historyColumns_offsets_nodup (history : List ℕ) :
    ((historyColumns history).map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  unfold historyColumns
  apply (zipIdx_pairwise_snd history).filterMap
  rintro ⟨a, i⟩ ⟨b, j⟩ hij c hc d hd
  dsimp only at hc hd hij
  split at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc
  split at hd <;> simp only [Option.some.injEq, reduceCtorEq] at hd
  subst c d
  dsimp only
  omega

/-- Section 4.4: no queue source is counted twice. -/
theorem queueColumns_offsets_nodup (queue : List ℕ) :
    ((queueColumns queue).map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  unfold queueColumns
  apply (zipIdx_pairwise_snd queue).filterMap
  rintro ⟨a, i⟩ ⟨b, j⟩ hij c hc d hd
  dsimp only at hc hd hij
  split at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc
  split at hd <;> simp only [Option.some.injEq, reduceCtorEq] at hd
  subst c d
  dsimp only
  omega

/-- Section 4.4: every source retained in the input history is before `m`. -/
theorem historyColumns_offset_neg {history : List ℕ} {column : ℤ × ℤ}
    (h : column ∈ historyColumns history) : column.1 < 0 := by
  obtain ⟨⟨symbol, i⟩, hi, heq⟩ := List.mem_filterMap.mp h
  have hbound := (List.mem_zipIdx hi).2.1
  dsimp only at heq
  split at heq <;> simp only [Option.some.injEq, reduceCtorEq] at heq
  subst column
  dsimp only
  omega

/-- Section 4.4: every source retained in the queue is at or after `m`. -/
theorem queueColumns_offset_nonneg {queue : List ℕ} {column : ℤ × ℤ}
    (h : column ∈ queueColumns queue) : 0 ≤ column.1 := by
  obtain ⟨⟨symbol, i⟩, hi, heq⟩ := List.mem_filterMap.mp h
  dsimp only at heq
  split at heq <;> simp only [Option.some.injEq, reduceCtorEq] at heq
  subst column
  dsimp only
  omega

/-- Section 4.4: each retained upper-column offset occurs exactly once in
`upperColumns`; history and queue source ranges are disjoint. -/
theorem upperColumns_offsets_nodup (s : State) (queue : List ℕ)
    (memory : ℕ := historyLength) :
    ((upperColumns s queue (memory := memory)).map Prod.fst).Nodup := by
  rw [upperColumns, List.map_append, List.nodup_append]
  refine ⟨historyColumns_offsets_nodup _, queueColumns_offsets_nodup _, ?_⟩
  intro a ha b hb
  obtain ⟨ca, hca, rfl⟩ := List.mem_map.mp ha
  obtain ⟨cb, hcb, rfl⟩ := List.mem_map.mp hb
  have hneg := historyColumns_offset_neg hca
  have hnonneg := queueColumns_offset_nonneg hcb
  omega

/-- Section 4.4: in particular, the complete retained source pairs have no duplicates. -/
theorem upperColumns_nodup (s : State) (queue : List ℕ)
    (memory : ℕ := historyLength) :
    (upperColumns s queue (memory := memory)).Nodup :=
  List.Nodup.of_map Prod.fst (upperColumns_offsets_nodup s queue (memory := memory))

/-- Proposition 13: the executable adjustment is precisely the count of queue
sources below the row threshold minus history sources above that threshold. -/
theorem adjustment_eq_counts (s : State) (queue : List ℕ) (x : ℤ)
    (memory : ℕ := historyLength) :
    adjustment s queue x (memory := memory) =
      (((upperColumns s queue (memory := memory)).filter
        (fun (h, gamma) => decide (0 ≤ h ∧ h + gamma ≤ x))).length : ℤ) -
      (((upperColumns s queue (memory := memory)).filter
        (fun (h, gamma) => decide (h < 0 ∧ x < h + gamma))).length : ℤ) := rfl

end Queens.Finite

-- Queens.LocalSources
/-!
# Upper sources represented by the stored words

The upper-column bits in a retained actual word segment recover differences
of the actual upper count. This file connects the `(h, Γ(h))` source list of
Section 4.4 to the greedy board and establishes the retained-source exclusions
used in Lemma 16.
-/

namespace Queens

/-- A single-symbol segment contains exactly the symbol at its start. -/
@[simp] theorem wordSegment_one (start : ℕ) :
    wordSegment start 1 = [queenSymbol start] := by
  simp [wordSegment]

/-- Summing upper-column bits over a positive-index actual segment gives
the change in the upper count. This is the prefix/suffix interpretation of
`Γ` in equation (C), Section 4.4. -/
theorem sum_upperBits_wordSegment (start length : ℕ) (hstart : 0 < start) :
    upperCount (start - 1) + ((wordSegment start length).map Finite.upperBit).sum =
      upperCount (start + length - 1) := by
  induction length with
  | zero => simp [wordSegment]
  | succ length ih =>
    rw [wordSegment_add, wordSegment_one, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      upperBit_queenSymbol]
    have hstep := upperCount_succ (start + length - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ start + length by omega)] at hstep
    change upperCount (start + length) =
      upperCount (start + length - 1) + columnBit (start + length) at hstep
    have hend : start + (length + 1) - 1 = start + length := by omega
    rw [hend]
    omega

/-- Prefix bits through a retained queue column give its relative upper
count. This is the nonnegative-offset part of equation (C). -/
theorem queue_prefix_upperCount {m length k : ℕ} (hm : 0 < m) (hk : k < length) :
    ((((wordSegment m length).take (k + 1)).map Finite.upperBit).sum : ℤ) =
      relativeUpperCount m (m + k) := by
  rw [wordSegment_take m length (k + 1) (by omega)]
  have hsum := sum_upperBits_wordSegment m (k + 1) hm
  have hend : m + (k + 1) - 1 = m + k := by omega
  rw [hend] at hsum
  unfold relativeUpperCount
  omega

/-- Suffix bits strictly after a retained history column give the negative
of its relative count. This is the negative-offset part of equation (C). -/
theorem history_suffix_upperCount {m length k : ℕ} (hm : length ≤ m) (hk : k < length) :
    -((((wordSegment (m - length) length).drop (k + 1)).map Finite.upperBit).sum : ℤ) =
      relativeUpperCount m (m - length + k) := by
  rw [wordSegment_drop (m - length) length (k + 1) (by omega)]
  have hstart : 0 < m - length + (k + 1) := by omega
  have hsum := sum_upperBits_wordSegment (m - length + (k + 1)) (length - (k + 1)) hstart
  have hleft : m - length + (k + 1) - 1 = m - length + k := by omega
  have hright : m - length + (k + 1) + (length - (k + 1)) - 1 = m - 1 := by omega
  rw [hleft, hright] at hsum
  unfold relativeUpperCount
  omega

private theorem mem_wordSegment_zipIdx {start length symbol k : ℕ} :
    (symbol, k) ∈ (wordSegment start length).zipIdx ↔
      k < length ∧ symbol = queenSymbol (start + k) := by
  rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨hk, hsymbol⟩
    have hk' : k < length := by simpa using hk
    exact ⟨hk', by simpa only [wordSegment_getElem start length k hk'] using hsymbol.symm⟩
  · rintro ⟨hk, rfl⟩
    exact ⟨by simpa using hk, wordSegment_getElem start length k hk⟩

/-- The executable queue-source list contains exactly the actual upper
columns in the queue, with their correct relative counts. -/
theorem mem_queueColumns_wordSegment {m length : ℕ} (hm : 0 < m) (p : ℤ × ℤ) :
    p ∈ Finite.queueColumns (wordSegment m length) ↔
      ∃ k < length, m + k < q (m + k) ∧ p = ((k : ℤ), relativeUpperCount m (m + k)) := by
  simp only [Finite.queueColumns, List.mem_filterMap, Prod.exists, mem_wordSegment_zipIdx]
  constructor
  · rintro ⟨symbol, k, ⟨hk, rfl⟩, hpair⟩
    by_cases hu : m + k < q (m + k)
    · refine ⟨k, hk, hu, ?_⟩
      simpa only [upperBit_queenSymbol, columnBit, if_pos hu, ↓reduceIte,
        Option.some.injEq, queue_prefix_upperCount hm hk] using hpair.symm
    · simp [upperBit_queenSymbol, columnBit, hu] at hpair
  · rintro ⟨k, hk, hu, rfl⟩
    refine ⟨queenSymbol (m + k), k, ⟨hk, rfl⟩, ?_⟩
    simp only [upperBit_queenSymbol, columnBit, if_pos hu, ↓reduceIte, Option.some.injEq]
    rw [queue_prefix_upperCount hm hk]

/-- The executable history-source list contains exactly the actual upper
columns in the input history, with their correct negative relative counts. -/
theorem mem_historyColumns_wordSegment {m length : ℕ} (hm : length ≤ m) (p : ℤ × ℤ) :
    p ∈ Finite.historyColumns (wordSegment (m - length) length) ↔
      ∃ k < length, m - length + k < q (m - length + k) ∧
        p = ((k : ℤ) - length, relativeUpperCount m (m - length + k)) := by
  simp only [Finite.historyColumns, List.mem_filterMap, Prod.exists, mem_wordSegment_zipIdx]
  constructor
  · rintro ⟨symbol, k, ⟨hk, rfl⟩, hpair⟩
    by_cases hu : m - length + k < q (m - length + k)
    · refine ⟨k, hk, hu, ?_⟩
      simpa only [upperBit_queenSymbol, columnBit, if_pos hu, ↓reduceIte,
        Option.some.injEq, wordSegment_length, history_suffix_upperCount hm hk] using hpair.symm
    · simp [upperBit_queenSymbol, columnBit, hu] at hpair
  · rintro ⟨k, hk, hu, rfl⟩
    refine ⟨queenSymbol (m - length + k), k, ⟨hk, rfl⟩, ?_⟩
    simp only [upperBit_queenSymbol, columnBit, if_pos hu, ↓reduceIte, Option.some.injEq,
      wordSegment_length]
    rw [history_suffix_upperCount hm hk]

/-- Decoding a represented input history recovers the actual stored
segment. The base-four representation is justified by the four-symbol bound. -/
theorem StateRepresented.decode_input {memory : ℕ}
    {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) :
    Finite.decode s.input memory =
      wordSegment (rowReference n - memory) memory := by
  rw [← hrep.input_eq]
  have hvalid : ∀ symbol ∈ wordSegment (rowReference n - memory)
      memory, symbol < 4 := by
    intro symbol hsymbol
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hsymbol
    exact queenSymbol_lt_four _
  simpa only [wordSegment_length] using Finite.decode_encode hvalid

/-- The stored source list represents exactly the actual upper queens in
the retained interval. This is the semantic link from the finite source
computation to the coordinates of Propositions 12–13. -/
theorem StateRepresented.mem_upperColumns {memory : ℕ}
    {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (length : ℕ) (p : ℤ × ℤ) :
    p ∈ Finite.upperColumns (memory := memory) s (wordSegment (rowReference n) length) ↔
      ∃ i, rowReference n - memory ≤ i ∧
        i < rowReference n + length ∧ i < q i ∧
        p = ((i : ℤ) - rowReference n, relativeUpperCount (rowReference n) i) := by
  have hhistory := hrep.history_start
  have hm : 0 < rowReference n := by
    apply rowReference_pos
    have := hrep.queue_before_column
    have := hrep.queue_nonempty
    omega
  rw [Finite.upperColumns, hrep.decode_input, List.mem_append,
    mem_historyColumns_wordSegment hrep.history_start, mem_queueColumns_wordSegment hm]
  constructor
  · rintro (⟨k, hk, hu, rfl⟩ | ⟨k, hk, hu, rfl⟩)
    · refine ⟨rowReference n - memory + k, by omega, by omega, hu, ?_⟩
      congr 1
      have := hrep.history_start
      omega
    · refine ⟨rowReference n + k, by omega, by omega, hu, ?_⟩
      congr 1
      omega
  · rintro ⟨i, histart, hiend, hu, rfl⟩
    by_cases him : i < rowReference n
    · left
      let k := i - (rowReference n - memory)
      have hk : k < memory := by dsimp [k]; omega
      have hi : rowReference n - memory + k = i := by dsimp [k]; omega
      refine ⟨k, hk, by simpa only [hi] using hu, ?_⟩
      rw [hi]
      congr 1
      have := hrep.history_start
      dsimp [k]
      omega
    · right
      let k := i - rowReference n
      have hk : k < length := by dsimp [k]; omega
      have hi : rowReference n + k = i := by dsimp [k]; omega
      refine ⟨k, hk, by simpa only [hi] using hu, ?_⟩
      rw [hi]
      congr 1
      dsimp [k]
      omega

/-- Under Lemma 16's lower bound on `z` and the candidate queue-extension
bound, all attacking upper queens lie in the retained history and queue.
The right side is exactly Proposition 12's relative-coordinate test. -/
theorem upper_antidiagonal_retained_iff {memory : ℕ} {n r length : ℕ} (hn : 0 < n)
    (hz : -4 ≤ upperDisplacement n)
    (hqueue : rowReference n + length ≤ n)
    (hlength : (upperDisplacement n + (r : ℤ)) / 2 < length)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    (∃ i < n, i < q i ∧ i + q i = n + (rowReference n + r)) ↔
      ∃ i, rowReference n - memory ≤ i ∧ i < rowReference n + length ∧ i < q i ∧
        2 * ((i : ℤ) - rowReference n) + relativeUpperCount (rowReference n) i =
          upperDisplacement n + r := by
  have hm := rowReference_pos hn
  have hz' : -4 ≤ (n : ℤ) - rowReference n - (upperCount (rowReference n - 1) : ℤ) := hz
  have hlength' :
      ((n : ℤ) - rowReference n - (upperCount (rowReference n - 1) : ℤ) + r) / 2 < length :=
    hlength
  constructor
  · rintro ⟨i, hin, hi, hattack⟩
    have hold : rowReference n - memory ≤ i := by
      by_contra h
      have hearly := old_upper_source_irrelevant (r := r) hi (by omega) hz'
      omega
    have hfuture : i < rowReference n + length := by
      by_contra h
      have hlate := future_upper_antidiagonal_above hi hm (by omega) hlength'
      omega
    refine ⟨i, hold, hfuture, hi, ?_⟩
    exact (upper_antidiagonal_test hi (rowReference n) n r).mp hattack
  · rintro ⟨i, _, hiend, hi, hattack⟩
    refine ⟨i, by omega, hi, ?_⟩
    exact (upper_antidiagonal_test hi (rowReference n) n r).mpr hattack

/-- **Proposition 12 for the finite calculation.** When the input history
and queue are actual word segments and the request bound is met, the
executable upper-antidiagonal test detects exactly actual earlier attacks. -/
theorem StateRepresented.antidiagonalAttack_iff {memory : ℕ}
    {n r length : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (hn : 0 < n)
    (hz : -4 ≤ upperDisplacement n)
    (hqueue : rowReference n + length ≤ n)
    (hlength : (upperDisplacement n + (r : ℤ)) / 2 < length)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    Finite.antidiagonalAttack (memory := memory) s (wordSegment (rowReference n) length) r = true ↔
      ∃ i < n, i < q i ∧ i + q i = n + (rowReference n + r) := by
  rw [Finite.antidiagonalAttack, List.any_eq_true]
  constructor
  · rintro ⟨⟨h, gamma⟩, hmem, hattack⟩
    obtain ⟨i, histart, hiend, hi, hpair⟩ := (hrep.mem_upperColumns length (h, gamma)).mp hmem
    cases hpair
    apply (upper_antidiagonal_retained_iff (memory := memory) hn hz hqueue hlength).mpr
    refine ⟨i, histart, hiend, hi, ?_⟩
    simpa only [beq_iff_eq, hrep.upperDisplacement_eq] using hattack
  · intro hattack
    obtain ⟨i, histart, hiend, hi, hrelative⟩ :=
      (upper_antidiagonal_retained_iff (memory := memory) hn hz hqueue hlength).mp hattack
    refine ⟨((i : ℤ) - rowReference n, relativeUpperCount (rowReference n) i), ?_, ?_⟩
    · exact (hrep.mem_upperColumns length _).mpr ⟨i, histart, hiend, hi, rfl⟩
    · simpa only [beq_iff_eq, ← hrep.upperDisplacement_eq] using hrelative

/-- As a finite set, the retained source list is the injective image of the
actual retained upper columns under their relative-coordinate map. -/
theorem StateRepresented.upperColumns_toFinset {memory : ℕ}
    {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (length : ℕ) :
    (Finite.upperColumns (memory := memory) s (wordSegment (rowReference n) length)).toFinset =
      ((Finset.Ico (rowReference n - memory) (rowReference n + length)).filter
        (fun i => i < q i)).image
          (fun i : ℕ => ((i : ℤ) - rowReference n, relativeUpperCount (rowReference n) i)) := by
  ext p
  rw [List.mem_toFinset, hrep.mem_upperColumns]
  constructor
  · rintro ⟨i, histart, hiend, hi, hpair⟩
    exact Finset.mem_image.mpr ⟨i,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨histart, hiend⟩, hi⟩, hpair.symm⟩
  · intro h
    obtain ⟨i, hi, hpair⟩ := Finset.mem_image.mp h
    obtain ⟨hinterval, hupper⟩ := Finset.mem_filter.mp hi
    obtain ⟨histart, hiend⟩ := Finset.mem_Ico.mp hinterval
    exact ⟨i, histart, hiend, hupper, hpair.symm⟩

/-- Counting retained source pairs satisfying a test is the same as counting
the corresponding actual upper columns. This injective-image fact supplies
the two finite cardinalities in Proposition 13. -/
theorem StateRepresented.upperColumns_filter_card {memory : ℕ}
    {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (length : ℕ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    (((Finite.upperColumns (memory := memory) s
      (wordSegment (rowReference n) length)).toFinset).filter P).card =
      ((Finset.Ico (rowReference n - memory) (rowReference n + length)).filter
        (fun i => i < q i ∧
          P ((i : ℤ) - rowReference n, relativeUpperCount (rowReference n) i))).card := by
  rw [hrep.upperColumns_toFinset, Finset.filter_image,
    Finset.card_image_of_injective _ (by
      intro i j hij
      have hfst := congrArg Prod.fst hij
      dsimp only at hfst
      omega)]
  rw [Finset.filter_filter]

/-- The nonnegative-offset part of `J(T-m-κ)` counts exactly the upper rows
at or below `T` coming from queue columns, as in Proposition 13. -/
theorem StateRepresented.upperColumns_addition_card {memory : ℕ}
    {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (length T : ℕ) :
    (((Finite.upperColumns (memory := memory) s
      (wordSegment (rowReference n) length)).toFinset).filter
      (fun p => 0 ≤ p.1 ∧ p.1 + p.2 ≤
        (T : ℤ) - rowReference n - (countReference n : ℤ))).card =
      ((Finset.Ico (rowReference n) (rowReference n + length)).filter
        (fun i => i < q i ∧ q i ≤ T)).card := by
  rw [hrep.upperColumns_filter_card]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨histart, hiend⟩, hi, hnonneg, hrelative⟩
    have hrow := upper_row_relative hi (rowReference n)
    unfold countReference at hrelative
    exact ⟨⟨by omega, hiend⟩, hi, by omega⟩
  · rintro ⟨⟨histart, hiend⟩, hi, hiT⟩
    have hrow := upper_row_relative hi (rowReference n)
    refine ⟨⟨by omega, hiend⟩, hi, by omega, ?_⟩
    unfold countReference
    omega

/-- The negative-offset part of `J(T-m-κ)` counts exactly the upper rows
above `T` whose columns lie in the input history, as in Proposition 13. -/
theorem StateRepresented.upperColumns_removal_card {memory : ℕ}
    {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (length T : ℕ) :
    (((Finite.upperColumns (memory := memory) s
      (wordSegment (rowReference n) length)).toFinset).filter
      (fun p => p.1 < 0 ∧
        (T : ℤ) - rowReference n - (countReference n : ℤ) < p.1 + p.2)).card =
      ((Finset.Ico (rowReference n - memory) (rowReference n)).filter
        (fun i => i < q i ∧ T < q i)).card := by
  rw [hrep.upperColumns_filter_card]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨histart, hiend⟩, hi, hnegative, hrelative⟩
    have hrow := upper_row_relative hi (rowReference n)
    unfold countReference at hrelative
    exact ⟨⟨histart, by omega⟩, hi, by omega⟩
  · rintro ⟨⟨histart, hiend⟩, hi, hiT⟩
    have hrow := upper_row_relative hi (rowReference n)
    refine ⟨⟨histart, by omega⟩, hi, by omega, ?_⟩
    unfold countReference
    omega

private theorem length_filter_eq_card_filter_toFinset {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (P : α → Prop) [DecidablePred P] :
    (l.filter (fun x => decide (P x))).length = (l.toFinset.filter P).card := by
  rw [← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]

/-- **Proposition 13 for the executable source list.** Assuming the omitted
old and future sources lie on the stated sides of the row threshold, the
finite adjustment computes the actual upper-row count minus `κ`. -/
theorem StateRepresented.adjustment_eq_upperRowCount {memory : ℕ}
    {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (length T : ℕ)
    (hold : ∀ i < rowReference n - memory, i < q i → q i ≤ T)
    (hfuture : ∀ i, rowReference n + length ≤ i → i < q i → T < q i) :
    Finite.adjustment (memory := memory) s (wordSegment (rowReference n) length)
      ((T : ℤ) - rowReference n - (countReference n : ℤ)) =
      (upperRowCount T : ℤ) - (countReference n : ℤ) := by
  have hnodup :=
    Finite.upperColumns_nodup (memory := memory) s (wordSegment (rowReference n) length)
  rw [Finite.adjustment_eq_counts (memory := memory),
    length_filter_eq_card_filter_toFinset _ hnodup,
    length_filter_eq_card_filter_toFinset _ hnodup,
    hrep.upperColumns_addition_card, hrep.upperColumns_removal_card]
  have hm : 0 < rowReference n := by
    apply rowReference_pos
    have := hrep.queue_before_column
    have := hrep.queue_nonempty
    omega
  have hcount := upperRowCount_eq_adjustment (rowReference n - memory)
    (rowReference n) (rowReference n + length) T hm hold hfuture
  unfold countReference
  omega

/-- Under Lemma 16's bounds, the finite adjustment gives the actual row
count at either output threshold, `n - 1` or `n`. -/
theorem StateRepresented.adjustment_eq_upperRowCount_near_column {memory : ℕ}
    {n length T : ℕ} {s : Finite.State} (hrep : StateRepresented n s memory)
    (hz : -4 ≤ upperDisplacement n) (hlength : upperDisplacement n ≤ length)
    (hTlower : n - 1 ≤ T) (hTupper : T ≤ n)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    Finite.adjustment (memory := memory) s (wordSegment (rowReference n) length)
      ((T : ℤ) - rowReference n - (countReference n : ℤ)) =
      (upperRowCount T : ℤ) - (countReference n : ℤ) := by
  apply hrep.adjustment_eq_upperRowCount
  · intro i hi hupper
    have hold : i + 13 ≤ rowReference n := by omega
    have hrow := (old_upper_source_irrelevant (n := n) (r := 0) hupper hold hz).1
    omega
  · intro i hi hupper
    have hm : 0 < rowReference n := by
      apply rowReference_pos
      have := hrep.queue_before_column
      have := hrep.queue_nonempty
      omega
    have hrow := future_upper_row_above hupper hm hi hlength
    omega

/-- The output bit computed by Algorithm 1 agrees with the actual row bit.
This is the output-symbol part of Lemma 16, combining Proposition 13 at
the two adjacent thresholds. -/
theorem StateRepresented.adjustment_difference_eq_upperRowBit {memory : ℕ}
    {n length : ℕ} {s : Finite.State} (hrep : StateRepresented n s memory) (hn : 0 < n)
    (hz : -4 ≤ upperDisplacement n) (hlength : upperDisplacement n ≤ length)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    Finite.adjustment (memory := memory) s (wordSegment (rowReference n) length) s.z -
      Finite.adjustment (memory := memory) s (wordSegment (rowReference n) length) (s.z - 1) =
        (upperRowBit n : ℤ) := by
  have hcurrent := hrep.adjustment_eq_upperRowCount_near_column hz hlength
    (Nat.sub_le n 1) (le_refl n)
  have hprevious := hrep.adjustment_eq_upperRowCount_near_column hz hlength
    (le_refl (n - 1)) (Nat.sub_le n 1)
  have hcurrentThreshold : (n : ℤ) - rowReference n - (countReference n : ℤ) = s.z :=
    hrep.upperDisplacement_eq
  have hpreviousThreshold :
      ((n - 1 : ℕ) : ℤ) - rowReference n - (countReference n : ℤ) = s.z - 1 := by
    omega
  rw [hcurrentThreshold] at hcurrent
  rw [hpreviousThreshold] at hprevious
  have hbit := upperRowBit_eq_count_difference hn
  omega

/-- All executable candidate tests agree with actual availability when the
extended queue is an actual segment long enough for the requested candidate.
This combines the set-mask representation, queue row bit, and Proposition 12
into the exact test used in Algorithm 1's candidate loop. -/
theorem StateRepresented.candidate_tests_iff {memory : ℕ}
    {n r length : ℕ} {s : Finite.State} (hrep : StateRepresented n s memory) (hn : 0 < n)
    (hr : (r : ℤ) ≤ window n) (hrlength : r < length)
    (hz : -4 ≤ upperDisplacement n) (hqueue : rowReference n + length ≤ n)
    (hantiLength : (upperDisplacement n + (r : ℤ)) / 2 < length)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    Available n (rowReference n + r) (fun i => q i.val) ↔
      Finite.hasOffset s.R r = false ∧
      Finite.hasOffset s.D (s.w - (r : ℤ)).toNat = false ∧
      Finite.hasOffset s.A r = false ∧
      Finite.rowBit (((wordSegment (rowReference n) length)[r]?).getD 0) = 0 ∧
      Finite.antidiagonalAttack (memory := memory) s
        (wordSegment (rowReference n) length) r = false := by
  have hrow : Finite.rowBit (((wordSegment (rowReference n) length)[r]?).getD 0) =
      upperRowBit (rowReference n + r) := by
    rw [List.getElem?_eq_getElem (by simpa using hrlength)]
    simp only [Option.getD_some, wordSegment_getElem _ _ _ hrlength, rowBit_queenSymbol]
  rw [available_candidate_iff hn hr, hrow]
  unfold LowerCandidateClear
  rw [hrep.rowOffsets_eq, hrep.diagonalOffsets_eq, hrep.antidiagonalOffsets_eq,
    hrep.window_eq]
  simp only [Finite.mem_offsets, Bool.not_eq_true]
  rw [← hrep.antidiagonalAttack_iff hn hz hqueue hantiLength]
  simp only [Bool.not_eq_true]

end Queens

-- Queens.LocalAdvances
/-!
# Advances of the actual reference positions

These lemmas formalize the row-search bound in Section 5, Lemma 16. Under
the bounds on `w` and `R`, the two rows at offsets five and six cannot both
be occupied, because only upper queens could occupy them and upper rows
are never adjacent.
-/

namespace Queens

/-- Enlarging a set of occupied positions can only increase its first gap. -/
theorem leastUnused_mono {s t : Finset ℕ} (hst : s ⊆ t) : leastUnused s ≤ leastUnused t := by
  by_contra h
  have hmem := mem_of_lt_leastUnused (s := s) (r := leastUnused t) (by omega)
  exact leastUnused_not_mem t (hst hmem)

/-- The row reference never moves backwards as new queens are placed. -/
theorem rowReference_mono : Monotone rowReference := by
  intro m n hmn
  apply leastUnused_mono
  exact Finset.image_subset_image (Finset.range_mono hmn)

/-- The lower-diagonal reference never moves backwards. -/
theorem diagonalReference_mono : Monotone diagonalReference := by
  intro m n hmn
  apply leastUnused_mono
  apply Finset.insert_subset_insert
  apply Finset.image_subset_image
  exact Finset.filter_subset_filter _ (Finset.range_mono hmn)

/-- A row occupied before the next column and at least five positions beyond
`m` can contain only an upper queen when the actual row/window bounds hold. -/
theorem far_occupied_row_is_upper {n t i : ℕ}
    (hw : window n ≤ 4) (hR : rowOffsets n ⊆ Finset.Icc 1 4)
    (ht : 5 ≤ t) (hi : i < n + 1) (hrow : q i = rowReference n + t) : i < q i := by
  by_contra hupper
  have hle : q i ≤ i := by omega
  have hipos : 0 < i := by
    by_contra h
    have hiz : i = 0 := by omega
    simp [hiz] at hrow
    omega
  have hlower : q i < i := by
    have hne := q_ne_self hipos
    omega
  by_cases hin : i < n
  · have hiLower : i ∈ earlierLowerColumns n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hlower⟩
    have htR : t ∈ rowOffsets n := by
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨hiLower, by omega⟩, ?_⟩
      omega
    have hbound := Finset.mem_Icc.mp (hR htR)
    omega
  · have heq : i = n := by omega
    subst i
    have hoff := rowOffset_le_window hlower
    unfold rowOffset at hoff
    omega

/-- The rows at offsets five and six cannot both be occupied after the next
queen is placed. This is the upper-row spacing argument in Lemma 16. -/
theorem one_far_row_unused {n : ℕ} (hw : window n ≤ 4)
    (hR : rowOffsets n ⊆ Finset.Icc 1 4) :
    rowReference n + 5 ∉ occupiedRows (n + 1) ∨
      rowReference n + 6 ∉ occupiedRows (n + 1) := by
  by_contra h
  push Not at h
  obtain ⟨i, hi, hrowi⟩ := Finset.mem_image.mp h.1
  obtain ⟨j, hj, hrowj⟩ := Finset.mem_image.mp h.2
  have hupperi := far_occupied_row_is_upper hw hR (by omega : 5 ≤ 5)
    (Finset.mem_range.mp hi) hrowi
  have hupperj := far_occupied_row_is_upper hw hR (by omega : 5 ≤ 6)
    (Finset.mem_range.mp hj) hrowj
  rcases lt_trichotomy i j with hij | hij | hij
  · have hgap := upper_rows_gap hupperi hupperj hij
    omega
  · subst j
    omega
  · have hgap := upper_rows_gap hupperj hupperi hij
    omega

/-- **Lemma 16(iii), actual reference bound.** With the row and window parts
of Condition 15, the actual least-unused-row reference advances by at most six. -/
theorem rowReference_succ_le_add_six {n : ℕ} (hw : window n ≤ 4)
    (hR : rowOffsets n ⊆ Finset.Icc 1 4) :
    rowReference (n + 1) ≤ rowReference n + 6 := by
  rcases one_far_row_unused hw hR with hfive | hsix
  · have h := leastUnused_le_of_not_mem hfive
    change rowReference (n + 1) ≤ rowReference n + 5 at h
    omega
  · exact leastUnused_le_of_not_mem hsix

end Queens

-- Queens.LocalUpdates
/-!
# Updating the actual offset records

Equation (update), Section 4.5, follows by inserting the new lower queen (when
there is one) and translating the three reference positions. The set-level
identities here are independent of the bit-mask implementation.
-/

namespace Queens

/-- Retain only values at or beyond a reference and subtract that reference.
This is the common operation defining all three local offset records. -/
def retainedOffsets (reference : ℕ) (values : Finset ℕ) : Finset ℕ :=
  (values.filter (fun v => reference ≤ v)).image (fun v => v - reference)

/-- Membership in a translated, truncated set of offsets. -/
theorem mem_retainedOffsets {reference r : ℕ} {values : Finset ℕ} :
    r ∈ retainedOffsets reference values ↔
      ∃ v ∈ values, reference ≤ v ∧ v - reference = r := by
  simp [retainedOffsets, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Advancing a reference twice is the same as advancing it by the sum.
This is the set-level meaning of successive bit-mask shifts. -/
theorem retainedOffsets_add (a b : ℕ) (values : Finset ℕ) :
    retainedOffsets (a + b) values = retainedOffsets b (retainedOffsets a values) := by
  ext r
  simp only [mem_retainedOffsets]
  constructor
  · rintro ⟨v, hv, hbound, heq⟩
    refine ⟨v - a, ⟨v, hv, by omega, rfl⟩, by omega, ?_⟩
    omega
  · rintro ⟨u, ⟨v, hv, ha, hequ⟩, hb, heqr⟩
    exact ⟨v, hv, by omega, by omega⟩

/-- Inserting a value at or above the reference inserts precisely its offset. -/
theorem retainedOffsets_insert {a v : ℕ} (hv : a ≤ v) (values : Finset ℕ) :
    retainedOffsets a (insert v values) = insert (v - a) (retainedOffsets a values) := by
  simp [retainedOffsets, Finset.filter_insert, hv]

/-- Positive-lower rows already occupied before column `n`. -/
noncomputable def lowerRowsBefore (n : ℕ) : Finset ℕ := (earlierLowerColumns n).image q

/-- Antidiagonal indices of the earlier lower queens. -/
noncomputable def lowerAntidiagonalsBefore (n : ℕ) : Finset ℕ :=
  (earlierLowerColumns n).image (fun i => i + q i)

/-- Normalize `R` as reference subtraction on the set of earlier lower rows. -/
theorem rowOffsets_eq_retained (n : ℕ) :
    rowOffsets n = retainedOffsets (rowReference n) (lowerRowsBefore n) := by
  ext r
  simp only [rowOffsets, mem_retainedOffsets, lowerRowsBefore, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hbound⟩, heq⟩
    exact ⟨q i, ⟨i, hi, rfl⟩, hbound, heq⟩
  · rintro ⟨v, ⟨i, hi, rfl⟩, hbound, heq⟩
    exact ⟨i, ⟨hi, hbound⟩, heq⟩

/-- Normalize `D` as reference subtraction on the earlier lower diagonals. -/
theorem diagonalOffsets_eq_retained (n : ℕ) :
    diagonalOffsets n = retainedOffsets (diagonalReference n) (lowerDiagonals n) := rfl

/-- Normalize `A` as reference subtraction on the earlier lower antidiagonals. -/
theorem antidiagonalOffsets_eq_retained (n : ℕ) :
    antidiagonalOffsets n = retainedOffsets (n + rowReference n) (lowerAntidiagonalsBefore n) := by
  ext r
  simp only [antidiagonalOffsets, mem_retainedOffsets, lowerAntidiagonalsBefore,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hbound⟩, heq⟩
    exact ⟨i + q i, ⟨i, hi, rfl⟩, hbound, heq⟩
  · rintro ⟨v, ⟨i, hi, rfl⟩, hbound, heq⟩
    exact ⟨i, ⟨hi, hbound⟩, heq⟩

/-- The next column adds to the lower-column set exactly for a lower queen. -/
theorem earlierLowerColumns_succ (n : ℕ) :
    earlierLowerColumns (n + 1) =
      if q n < n then insert n (earlierLowerColumns n) else earlierLowerColumns n := by
  unfold earlierLowerColumns
  rw [Finset.range_add_one]
  simp only [Finset.filter_insert]

/-- The temporary row record after inserting the current lower choice. -/
noncomputable def insertedRowOffsets (n : ℕ) : Finset ℕ :=
  if q n < n then insert (rowOffset n) (rowOffsets n) else rowOffsets n

/-- The temporary diagonal record after inserting the current lower choice. -/
noncomputable def insertedDiagonalOffsets (n : ℕ) : Finset ℕ :=
  if q n < n then insert (n - q n - diagonalReference n) (diagonalOffsets n)
    else diagonalOffsets n

/-- The temporary antidiagonal record after inserting the current lower choice. -/
noncomputable def insertedAntidiagonalOffsets (n : ℕ) : Finset ℕ :=
  if q n < n then insert (rowOffset n) (antidiagonalOffsets n) else antidiagonalOffsets n

/-- Insertion into `R` is precisely the new row set measured at the old reference. -/
theorem insertedRowOffsets_eq (n : ℕ) :
    insertedRowOffsets n = retainedOffsets (rowReference n) (lowerRowsBefore (n + 1)) := by
  unfold lowerRowsBefore
  rw [earlierLowerColumns_succ]
  by_cases hn : q n < n
  · rw [if_pos hn, Finset.image_insert, retainedOffsets_insert (rowReference_le_q n)]
    simp only [insertedRowOffsets, if_pos hn, rowOffset, rowOffsets_eq_retained, lowerRowsBefore]
  · simp only [if_neg hn, insertedRowOffsets, rowOffsets_eq_retained, lowerRowsBefore]

/-- Insertion into `D` is precisely the new diagonal set measured at the old reference. -/
theorem insertedDiagonalOffsets_eq (n : ℕ) :
    insertedDiagonalOffsets n = retainedOffsets (diagonalReference n) (lowerDiagonals (n + 1)) := by
  unfold lowerDiagonals
  rw [earlierLowerColumns_succ]
  by_cases hn : q n < n
  · rw [if_pos hn, Finset.image_insert,
      retainedOffsets_insert (diagonalReference_le_lowerDiagonal hn)]
    simp only [insertedDiagonalOffsets, if_pos hn, diagonalOffsets_eq_retained, lowerDiagonals]
  · simp only [if_neg hn, insertedDiagonalOffsets, diagonalOffsets_eq_retained, lowerDiagonals]

/-- Insertion into `A` is precisely the new antidiagonal set measured at the old reference. -/
theorem insertedAntidiagonalOffsets_eq (n : ℕ) :
    insertedAntidiagonalOffsets n =
      retainedOffsets (n + rowReference n) (lowerAntidiagonalsBefore (n + 1)) := by
  unfold lowerAntidiagonalsBefore
  rw [earlierLowerColumns_succ]
  by_cases hn : q n < n
  · have hbound : n + rowReference n ≤ n + q n := Nat.add_le_add_left (rowReference_le_q n) n
    rw [if_pos hn, Finset.image_insert, retainedOffsets_insert hbound]
    simp only [insertedAntidiagonalOffsets, if_pos hn, rowOffset,
      antidiagonalOffsets_eq_retained, lowerAntidiagonalsBefore, Nat.add_sub_add_left]
  · simp only [if_neg hn, insertedAntidiagonalOffsets,
      antidiagonalOffsets_eq_retained, lowerAntidiagonalsBefore]

/-- The actual row-reference advance `μ`, Section 4.5. -/
noncomputable def rowAdvance (n : ℕ) : ℕ := rowReference (n + 1) - rowReference n

/-- The actual lower-diagonal-reference advance `ν`, Section 4.5. -/
noncomputable def lowerDiagonalAdvance (n : ℕ) : ℕ :=
  diagonalReference (n + 1) - diagonalReference n

/-- Advancing by `μ` reaches the next actual row reference. -/
theorem rowReference_add_advance (n : ℕ) :
    rowReference n + rowAdvance n = rowReference (n + 1) := by
  have h := rowReference_mono (show n ≤ n + 1 by omega)
  unfold rowAdvance
  omega

/-- Advancing by `ν` reaches the next actual diagonal reference. -/
theorem diagonalReference_add_advance (n : ℕ) :
    diagonalReference n + lowerDiagonalAdvance n = diagonalReference (n + 1) := by
  have h := diagonalReference_mono (show n ≤ n + 1 by omega)
  unfold lowerDiagonalAdvance
  omega

/-- Equation (update), the actual row record: insert the new lower choice,
then discard and translate offsets by `μ`. -/
theorem rowOffsets_succ (n : ℕ) :
    rowOffsets (n + 1) = retainedOffsets (rowAdvance n) (insertedRowOffsets n) := by
  rw [rowOffsets_eq_retained, insertedRowOffsets_eq, ← retainedOffsets_add,
    rowReference_add_advance]

/-- Equation (update), the actual diagonal record: insert the new lower choice,
then discard and translate offsets by `ν`. -/
theorem diagonalOffsets_succ (n : ℕ) :
    diagonalOffsets (n + 1) =
      retainedOffsets (lowerDiagonalAdvance n) (insertedDiagonalOffsets n) := by
  rw [diagonalOffsets_eq_retained, insertedDiagonalOffsets_eq, ← retainedOffsets_add,
    diagonalReference_add_advance]

/-- Equation (update), the actual antidiagonal record: its reference advances
by `1 + μ`, because both the column and row reference move. -/
theorem antidiagonalOffsets_succ (n : ℕ) :
    antidiagonalOffsets (n + 1) =
      retainedOffsets (1 + rowAdvance n) (insertedAntidiagonalOffsets n) := by
  rw [antidiagonalOffsets_eq_retained, insertedAntidiagonalOffsets_eq, ← retainedOffsets_add]
  have hm := rowReference_add_advance n
  congr 1
  omega

/-- Equation (update), the signed candidate-window width. -/
theorem window_succ (n : ℕ) :
    window (n + 1) = window n + 1 - (rowAdvance n : ℤ) - (lowerDiagonalAdvance n : ℤ) := by
  have hm := rowReference_add_advance n
  have hd := diagonalReference_add_advance n
  unfold window
  omega

/-- Equation (update), the signed upper-count displacement, before rewriting
the count increment as the sum of the consumed column bits. -/
theorem upperDisplacement_succ (n : ℕ) :
    upperDisplacement (n + 1) = upperDisplacement n + 1 - (rowAdvance n : ℤ) -
      ((countReference (n + 1) : ℤ) - (countReference n : ℤ)) := by
  have hm := rowReference_add_advance n
  unfold upperDisplacement
  omega

/-- The upper count increases by the column bit at each positive column. -/
theorem upperCount_eq_pred_add_columnBit {n : ℕ} (hn : 0 < n) :
    upperCount n = upperCount (n - 1) + columnBit n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [columnBit] using upperCount_succ k

/-- The column bits in a consumed actual word segment record precisely the
increase in the upper count. This supplies `Δu` in equation (update). -/
theorem upperCount_add_segment_sum {m : ℕ} (hm : 0 < m) (length : ℕ) :
    upperCount (m - 1) + ((wordSegment m length).map Finite.upperBit).sum =
      upperCount (m + length - 1) := by
  induction length with
  | zero => simp [wordSegment]
  | succ k ih =>
    rw [wordSegment_add m k 1]
    simp only [List.map_append, List.sum_append]
    have hone : ((wordSegment (m + k) 1).map Finite.upperBit).sum = columnBit (m + k) := by
      simp [wordSegment, upperBit_queenSymbol]
    rw [hone, ← Nat.add_assoc, ih]
    have hstep := upperCount_eq_pred_add_columnBit (show 0 < m + k by omega)
    have hindex : m + (k + 1) - 1 = m + k := by omega
    rw [hindex]
    exact hstep.symm

/-- The upper-count reference changes by the sum of the `μ` consumed
column bits, exactly as Algorithm 1 computes it. -/
theorem countReference_succ {n : ℕ} (hn : 0 < n) :
    countReference (n + 1) = countReference n +
      ((wordSegment (rowReference n) (rowAdvance n)).map Finite.upperBit).sum := by
  have h := upperCount_add_segment_sum (rowReference_pos hn) (rowAdvance n)
  rw [rowReference_add_advance] at h
  exact h.symm

/-- Equation (update), including the word-based computation of `Δu`. -/
theorem upperDisplacement_succ_word {n : ℕ} (hn : 0 < n) :
    upperDisplacement (n + 1) = upperDisplacement n + 1 - (rowAdvance n : ℤ) -
      (((wordSegment (rowReference n) (rowAdvance n)).map Finite.upperBit).sum : ℤ) := by
  have h := countReference_succ hn
  rw [upperDisplacement_succ]
  omega

/-- The temporary row offsets exactly describe lower queens through the
current column, still measured relative to the old row reference. -/
theorem mem_insertedRowOffsets {n r : ℕ} :
    r ∈ insertedRowOffsets n ↔
      ∃ i < n + 1, q i < i ∧ q i = rowReference n + r := by
  rw [insertedRowOffsets_eq, mem_retainedOffsets]
  simp only [lowerRowsBefore, Finset.mem_image, earlierLowerColumns,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨v, ⟨i, ⟨hi, hlower⟩, rfl⟩, hbound, heq⟩
    exact ⟨i, hi, hlower, by omega⟩
  · rintro ⟨i, hi, hlower, hrow⟩
    exact ⟨q i, ⟨i, ⟨hi, hlower⟩, rfl⟩, by omega, by omega⟩

/-- Within the already determined part of the word, a positive row is
occupied precisely when its lower-record bit or upper-row bit is set. -/
theorem occupied_row_iff_inserted_or_upper {n r : ℕ}
    (hpos : 0 < rowReference n + r) (hbound : rowReference n + r ≤ n) :
    rowReference n + r ∈ occupiedRows (n + 1) ↔
      r ∈ insertedRowOffsets n ∨ upperRowBit (rowReference n + r) = 1 := by
  constructor
  · intro hmem
    obtain ⟨i, hi, hrow⟩ := Finset.mem_image.mp hmem
    by_cases hu : i < q i
    · exact Or.inr ((upperRowBit_eq_one_iff _).mpr ⟨i, hu, hrow⟩)
    · have hipos : 0 < i := by
        by_contra h
        have hi0 : i = 0 := by omega
        subst i
        simp only [q_zero] at hrow
        omega
      have hlower : q i < i := by have hne := q_ne_self hipos; omega
      exact Or.inl (mem_insertedRowOffsets.mpr
        ⟨i, Finset.mem_range.mp hi, hlower, hrow⟩)
  · rintro (hlower | hupper)
    · obtain ⟨i, hi, _, hrow⟩ := mem_insertedRowOffsets.mp hlower
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hrow⟩
    · obtain ⟨i, hu, hrow⟩ := (upperRowBit_eq_one_iff _).mp hupper
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hrow⟩

/-- The actual advance `μ` is at most six under the bounds used by Lemma 16. -/
theorem rowAdvance_le_six {n : ℕ} (hw : window n ≤ 4)
    (hR : rowOffsets n ⊆ Finset.Icc 1 4) : rowAdvance n ≤ 6 := by
  have h := rowReference_succ_le_add_six hw hR
  unfold rowAdvance
  omega

/-- The actual row search stops at `μ`: its temporary lower-row record and
actual upper-row bit are both zero there (Lemma 16). -/
theorem rowAdvance_free {n : ℕ} (hn : 0 < n) (hw : window n ≤ 4)
    (hR : rowOffsets n ⊆ Finset.Icc 1 4) (hcausal : rowReference n + 6 < n) :
    rowAdvance n ∉ insertedRowOffsets n ∧
      upperRowBit (rowReference n + rowAdvance n) = 0 := by
  have hmu := rowAdvance_le_six hw hR
  have hm := rowReference_pos hn
  have href := rowReference_add_advance n
  have hfree := leastUnused_not_mem (occupiedRows (n + 1))
  change rowReference (n + 1) ∉ occupiedRows (n + 1) at hfree
  rw [← href, occupied_row_iff_inserted_or_upper (by omega) (by omega)] at hfree
  have hbit := upperRowBit_le_one (rowReference n + rowAdvance n)
  constructor
  · exact fun h => hfree (Or.inl h)
  · by_contra h
    have hone : upperRowBit (rowReference n + rowAdvance n) = 1 := by omega
    exact hfree (Or.inr hone)

/-- Every smaller row offset fails the temporary-record/upper-bit search.
Together with `rowAdvance_free`, this identifies its least successful offset. -/
theorem rowAdvance_minimal {n r : ℕ} (hn : 0 < n) (hw : window n ≤ 4)
    (hR : rowOffsets n ⊆ Finset.Icc 1 4) (hcausal : rowReference n + 6 < n)
    (hr : r < rowAdvance n) :
    r ∈ insertedRowOffsets n ∨ upperRowBit (rowReference n + r) = 1 := by
  have hmu := rowAdvance_le_six hw hR
  have hm := rowReference_pos hn
  have href := rowReference_add_advance n
  have hmem : rowReference n + r ∈ occupiedRows (n + 1) :=
    mem_of_lt_leastUnused (by change rowReference n + r < rowReference (n + 1); omega)
  exact (occupied_row_iff_inserted_or_upper (by omega) (by omega)).mp hmem

/-- The actual diagonal advance `ν` is the first unused temporary diagonal
offset. This is the mathematical specification of `diagonalAdvance`. -/
theorem lowerDiagonalAdvance_free (n : ℕ) :
    lowerDiagonalAdvance n ∉ insertedDiagonalOffsets n := by
  rw [insertedDiagonalOffsets_eq, mem_retainedOffsets]
  rintro ⟨v, hv, hbound, heq⟩
  have href := diagonalReference_add_advance n
  have heqv : v = diagonalReference (n + 1) := by omega
  exact diagonalReference_not_mem (n + 1) (heqv ▸ hv)

/-- Every diagonal offset below `ν` is occupied in the temporary record. -/
theorem lowerDiagonalAdvance_minimal {n r : ℕ} (hr : r < lowerDiagonalAdvance n) :
    r ∈ insertedDiagonalOffsets n := by
  rw [insertedDiagonalOffsets_eq, mem_retainedOffsets]
  have href := diagonalReference_add_advance n
  have hdpos := diagonalReference_pos n
  refine ⟨diagonalReference n + r, ?_, by omega, by omega⟩
  apply mem_lowerDiagonals_of_lt_reference (by omega)
  omega

end Queens

-- Queens.Finite.Branching
/-!
# Completeness of branching and input extension

Algorithm 1 explores every answer permitted by the history graph. These lemmas
show that a successful calculation retains every prescribed permitted path. They
are structural properties of the total Lean implementation, independent of the
certificate and of the actual queen word. An error in an unrelated branch is
never silently ignored: successful termination remains an explicit hypothesis.
-/

namespace Queens.Finite

/-- If a branching traversal succeeds, each visited input has a successful
result, and every result of that input belongs to the combined output.
This is the no-dropped-branches property used in Lemma 16. -/
theorem allBranches_branch {α β : Type} {xs : List α}
    {f : α → Except Failure (List β)} {out : List β}
    (hok : allBranches xs f = .ok out) {x : α} (hx : x ∈ xs) :
    ∃ ys, f x = .ok ys ∧ ∀ y ∈ ys, y ∈ out := by
  induction xs generalizing out with
  | nil => simp at hx
  | cons a xs ih =>
    cases ha : f a with
    | error e => simp [allBranches, ha, Bind.bind, Except.bind] at hok
    | ok first =>
      cases hs : allBranches xs f with
      | error e => simp [allBranches, ha, hs, Bind.bind, Except.bind] at hok
      | ok rest =>
        have hout : first ++ rest = out := by
          simpa [allBranches, ha, hs, Bind.bind, Except.bind, Pure.pure, Except.pure] using hok
        subst out
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨first, ha, fun y hy => List.mem_append_left _ hy⟩
        · obtain ⟨ys, hys, hall⟩ := ih hs hx
          exact ⟨ys, hys, fun y hy => List.mem_append_right _ (hall y hy)⟩

/-- Definition 11: a finite list of permitted labels starting at a specified
encoded history. The memory parameter also covers the forty-symbol graph used
in Corollary 19. This is a local path, without an assumption about the board. -/
def PermittedPath (graph : HistoryGraph) (vertex : ℕ) (symbols : List ℕ)
    (memory : ℕ := historyLength) : Prop :=
  match symbols with
  | [] => True
  | symbol :: symbols =>
      ∃ answers, graph.answers vertex = some answers ∧ symbol ∈ answers ∧
        PermittedPath graph (destination vertex symbol (memory := memory)) symbols
          (memory := memory)

/-- A successful `Extend` retains any prescribed permitted suffix of the
requested length. This is the operational input-path part of Lemma 16. -/
theorem extendBy_contains_path {memory : ℕ} {graph : HistoryGraph} {input : ℕ}
    {suffix queue : List ℕ} {out : List (List ℕ)}
    (hpath : PermittedPath graph (queue.foldl (destination (memory := memory)) input)
      suffix (memory := memory))
    (hok : extendBy graph input suffix.length queue (memory := memory) = .ok out) :
    queue ++ suffix ∈ out := by
  induction suffix generalizing queue out with
  | nil =>
    have hout : [queue] = out := by simpa [extendBy] using hok
    simp [← hout]
  | cons symbol suffix ih =>
    obtain ⟨answers, hanswers, hsymbol, hpath⟩ := hpath
    cases answers with
    | nil => simp at hsymbol
    | cons a answers =>
      have hbranches : allBranches (a :: answers)
          (fun s => extendBy graph input suffix.length (queue ++ [s]) (memory := memory)) =
          .ok out := by
        simpa [extendBy, hanswers, Bind.bind, Except.bind] using hok
      obtain ⟨outputs, houtputs, hall⟩ := allBranches_branch hbranches hsymbol
      have hpath' : PermittedPath graph
          ((queue ++ [symbol]).foldl (destination (memory := memory)) input) suffix
          (memory := memory) := by
        simpa [List.foldl_append] using hpath
      have hmem := hall _ (ih hpath' houtputs)
      simpa [List.append_assoc] using hmem

/-- A successful complete calculation has successful preliminary extension,
candidate traversal, and finishing traversal. This exposes the three stages of
Algorithm 1 for the semantic correspondence proof. -/
theorem calculate_decompose {memory : ℕ} {graph : HistoryGraph} {s : State} {out : List State}
    (hok : calculate graph s (memory := memory) = .ok out) :
    ∃ queues choices,
      extendQueue graph s.input s.queue s.z (memory := memory) = .ok queues ∧
      allBranches queues (fun queue =>
        chooseFrom graph s (s.w + 1).toNat 0 queue (memory := memory)) = .ok choices ∧
      allBranches choices (finishChoice graph s (memory := memory)) = .ok out := by
  cases hextend : extendQueue graph s.input s.queue s.z (memory := memory) with
  | error e => simp [calculate, hextend, Bind.bind, Except.bind] at hok
  | ok queues =>
    cases hchoose : allBranches queues
        (fun queue => chooseFrom graph s (s.w + 1).toNat 0 queue (memory := memory)) with
    | error e => simp [calculate, hextend, hchoose, Bind.bind, Except.bind] at hok
    | ok choices =>
      refine ⟨queues, choices, rfl, hchoose, ?_⟩
      simpa [calculate, hextend, hchoose, Bind.bind, Except.bind] using hok

end Queens.Finite

-- Queens.Finite.RowSearch
/-!
# The actual branch of the row search

The row-search loop of Algorithm 1 finds the first row whose temporary lower
record and actual upper-row bit are both zero. Queue extension is parameterized
by its semantic guarantee, separating graph/history bookkeeping from the loop.
-/

namespace Queens.Finite

/-- Reading a present symbol from an actual word segment agrees with the
absolute queen word, including the implementation's default-zero accessor. -/
theorem wordSegment_getD (m length r : ℕ) (hr : r < length) :
    ((wordSegment m length)[r]?.getD 0) = queenSymbol (m + r) := by
  have hlength : r < (wordSegment m length).length := by simpa using hr
  rw [List.getElem?_eq_getElem hlength]
  exact wordSegment_getElem _ _ _ hr

/-- The semantic guarantee required of queue extension: an actual segment
can be extended along the actual word to cover a request, without exceeding
the range whose symbols are already known. -/
def ExtendsActualWord (graph : HistoryGraph) (input m limit : ℕ)
    (memory : ℕ := historyLength) : Prop :=
  ∀ k request out, k ≤ limit → request ≤ limit →
    extendQueue graph input (wordSegment m k) (request : ℤ) (memory := memory) = .ok out →
      ∃ k', k ≤ k' ∧ request ≤ k' ∧ k' ≤ limit ∧ wordSegment m k' ∈ out

/-- A successful row search retains the first actual free row. This is the
operational row-search component of Section 5, Lemma 16; the queue extension
hypothesis is supplied separately from the actual history-graph path. -/
theorem findFreeRow_contains_actual {memory : ℕ} {graph : HistoryGraph}
    {input rows m limit target : ℕ}
    (hextends : ExtendsActualWord graph input m limit (memory := memory))
    (hfree : hasOffset rows target = false ∧ upperRowBit (m + target) = 0)
    (hblocked : ∀ r < target, hasOffset rows r = true ∨ upperRowBit (m + r) = 1)
    (htarget : target + 1 ≤ limit) {fuel start k : ℕ} {out : List (ℕ × List ℕ)}
    (hstart : start ≤ target) (hfuel : target < start + fuel) (hk : k ≤ limit)
    (hok : findFreeRow graph input rows fuel start (wordSegment m k) (memory := memory) = .ok out) :
    ∃ k', k ≤ k' ∧ target + 1 ≤ k' ∧ k' ≤ limit ∧
      (target, wordSegment m k') ∈ out := by
  induction fuel generalizing start k out with
  | zero => omega
  | succ fuel ih =>
    cases hex : extendQueue graph input (wordSegment m k) (start + 1 : ℤ) (memory := memory) with
    | error e => simp [findFreeRow, hex, Bind.bind, Except.bind] at hok
    | ok queues =>
      have hbranches : allBranches queues (fun queue =>
          if !hasOffset rows start ∧ rowBit (queue[start]?.getD 0) = 0 then
            .ok [(start, queue)]
          else findFreeRow graph input rows fuel (start + 1) queue (memory := memory)) =
          .ok out := by
        simpa [findFreeRow, hex, Bind.bind, Except.bind] using hok
      obtain ⟨k', hkk', hrequest, hk'limit, hqueue⟩ :=
        hextends k (start + 1) queues hk (by omega) (by simpa using hex)
      obtain ⟨branch, hbranch, hsubset⟩ := allBranches_branch hbranches hqueue
      have hread : rowBit ((wordSegment m k')[start]?.getD 0) = upperRowBit (m + start) := by
        rw [wordSegment_getD _ _ _ (by omega), rowBit_queenSymbol]
      by_cases heq : start = target
      · subst start
        have houtput : [(target, wordSegment m k')] = branch := by
          simpa [hread, hfree.1, hfree.2] using hbranch
        refine ⟨k', hkk', hrequest, hk'limit, hsubset _ ?_⟩
        rw [← houtput]
        simp
      · have hlt : start < target := by omega
        have hnotfree : ¬((!hasOffset rows start) = true ∧
            rowBit ((wordSegment m k')[start]?.getD 0) = 0) := by
          rw [hread]
          rcases hblocked start hlt with hmask | hbit
          · simp [hmask]
          · simp [hbit]
        have hrec : findFreeRow graph input rows fuel (start + 1) (wordSegment m k')
            (memory := memory) = .ok branch := by
          simpa only [if_neg hnotfree] using hbranch
        obtain ⟨k'', hk'k'', htargetk, hk''limit, hmem⟩ :=
          ih (by omega) (by omega) hk'limit hrec
        exact ⟨k'', by omega, htargetk, hk''limit, hsubset _ hmem⟩

end Queens.Finite

-- Queens.LocalChoice
/-!
# The actual branch of the candidate loop

Algorithm 1 tests lower candidates in increasing row order. This file proves
that every successful complete branching calculation retains the actual
greedy choice. Queue extension is supplied through `ExtendsActualWord`,
separating history-graph bookkeeping from the candidate-loop argument.
-/

namespace Queens

/-- Agreement of an optional finite-calculation choice with the actual queen.
`none` denotes an upper queen and `some r` denotes the lower row `m + r`. -/
def ChoiceMatches (n : ℕ) : Option ℕ → Prop
  | none => n < q n
  | some r => q n < n ∧ q n = rowReference n + r

/-- A matching optional choice is exactly the actual lower offset when the
queen is lower, and `none` otherwise. This normal form feeds the record updates. -/
theorem ChoiceMatches.eq_actual {n : ℕ} {choice : Option ℕ} (hmatch : ChoiceMatches n choice) :
    choice = if q n < n then some (rowOffset n) else none := by
  cases choice with
  | none =>
    have hupper : n < q n := hmatch
    rw [if_neg (by omega)]
  | some r =>
    obtain ⟨hlower, hrow⟩ := hmatch
    rw [if_pos hlower]
    congr 1
    unfold rowOffset
    omega

private theorem mask_tests_of_available {n r memory : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (hn : 0 < n) (hr : (r : ℤ) ≤ window n)
    (havailable : Available n (rowReference n + r) (fun i => q i.val)) :
    Finite.hasOffset s.R r = false ∧
      Finite.hasOffset s.D (s.w - (r : ℤ)).toNat = false ∧
      Finite.hasOffset s.A r = false := by
  obtain ⟨hR, hD, hA, _, _⟩ := (available_candidate_iff hn hr).mp havailable
  rw [hrep.rowOffsets_eq] at hR
  rw [hrep.diagonalOffsets_eq, hrep.window_eq] at hD
  rw [hrep.antidiagonalOffsets_eq] at hA
  simpa only [Finite.mem_offsets, Bool.not_eq_true] using And.intro hR (And.intro hD hA)

/-- One successful iteration on an actual queue either retains this available
candidate, or retains a recursive continuation and this candidate is attacked.
This is the local operational step in the choice part of Lemma 16. -/
theorem chooseFrom_actual_step {memory : ℕ} {n remaining r k limit : ℕ}
    {s : Finite.State} {graph : Finite.HistoryGraph} {out : List Finite.Choice}
    (hrep : StateRepresented n s memory) (hn : 0 < n) (hcondition : Finite.Condition s)
    (hextends : Finite.ExtendsActualWord (memory := memory) graph s.input (rowReference n) limit)
    (hlimit : 5 ≤ limit) (hcausal : rowReference n + limit ≤ n)
    (hr : (r : ℤ) ≤ window n) (hk : k ≤ limit)
    (hok : Finite.chooseFrom (memory := memory) graph s (remaining + 1) r
      (wordSegment (rowReference n) k) = .ok out)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    (Available n (rowReference n + r) (fun i => q i.val) ∧
      ∃ k', k ≤ k' ∧ k' ≤ limit ∧ (some r, wordSegment (rowReference n) k') ∈ out) ∨
    (¬Available n (rowReference n + r) (fun i => q i.val) ∧
      ∃ k', k ≤ k' ∧ k' ≤ limit ∧ ∃ branch,
        Finite.chooseFrom (memory := memory) graph s remaining (r + 1)
          (wordSegment (rowReference n) k') = .ok branch ∧
        ∀ choice ∈ branch, choice ∈ out) := by
  have hmask (havailable : Available n (rowReference n + r) (fun i => q i.val)) :=
    mask_tests_of_available hrep hn hr havailable
  by_cases hblocked :
      (Finite.hasOffset s.R r || Finite.hasOffset s.D (s.w - r).toNat ||
        Finite.hasOffset s.A r) = true
  · right
    refine ⟨?_, k, le_rfl, hk, out, ?_, fun _ h => h⟩
    · intro havailable
      obtain ⟨hR, hD, hA⟩ := hmask havailable
      simp only [hR, hD, hA, Bool.or_false, Bool.false_eq_true] at hblocked
    · simpa only [Finite.chooseFrom, if_pos hblocked, Bind.bind, Except.bind] using hok
  · let request := (1 + max (r : ℤ) ((s.z + r) / 2)).toNat
    have hrequest_eq : (request : ℤ) = 1 + max (r : ℤ) ((s.z + r) / 2) := by
      dsimp [request]
      rw [Int.toNat_of_nonneg (by omega)]
    have hrw : (r : ℤ) ≤ s.w := by simpa only [hrep.window_eq] using hr
    have hmax := candidate_request_le_four hcondition.1 hcondition.2.2.1 hrw
    have hrequestLimit : request ≤ limit := by omega
    cases hex : Finite.extendQueue (memory := memory) graph s.input (wordSegment (rowReference n) k)
        (1 + max (r : ℤ) ((s.z + r) / 2)) with
    | error e =>
      simp only [Finite.chooseFrom, if_neg hblocked, hex, Bind.bind, Except.bind,
        reduceCtorEq] at hok
    | ok queues =>
      have hbranches : Finite.allBranches queues (fun queue =>
          if Finite.rowBit (queue[r]?.getD 0) = 0 ∧
              !Finite.antidiagonalAttack (memory := memory) s queue r then
            .ok [(some r, queue)]
          else Finite.chooseFrom (memory := memory) graph s remaining (r + 1) queue) = .ok out := by
        simpa only [Finite.chooseFrom, if_neg hblocked, hex, Bind.bind, Except.bind] using hok
      obtain ⟨k', hkk', hrequest, hk'limit, hqueue⟩ :=
        hextends k request queues hk hrequestLimit (by simpa only [hrequest_eq] using hex)
      obtain ⟨branch, hbranch, hsubset⟩ := Finite.allBranches_branch hbranches hqueue
      have hz : -4 ≤ upperDisplacement n := by
        rw [hrep.upperDisplacement_eq]
        exact hcondition.2.1
      have htests := hrep.candidate_tests_iff hn hr (show r < k' by omega) hz
        (show rowReference n + k' ≤ n by omega)
        (show (upperDisplacement n + (r : ℤ)) / 2 < k' by rw [hrep.upperDisplacement_eq]; omega)
      have hmasks : Finite.hasOffset s.R r = false ∧
          Finite.hasOffset s.D (s.w - (r : ℤ)).toNat = false ∧
          Finite.hasOffset s.A r = false := by
        simpa only [Bool.or_eq_true, not_or, Bool.not_eq_true, and_assoc] using hblocked
      obtain ⟨hR, hD, hA⟩ := hmasks
      by_cases hclear : Finite.rowBit (((wordSegment (rowReference n) k')[r]?).getD 0) = 0 ∧
          (!Finite.antidiagonalAttack (memory := memory) s
            (wordSegment (rowReference n) k') r) = true
      · left
        have havailable : Available n (rowReference n + r) (fun i => q i.val) := by
          apply htests.mpr
          exact ⟨hR, hD, hA, hclear.1, by simpa using hclear.2⟩
        have houtput : [(some r, wordSegment (rowReference n) k')] = branch := by
          simpa only [if_pos hclear, Except.ok.injEq] using hbranch
        refine ⟨havailable, k', hkk', hk'limit, hsubset _ ?_⟩
        rw [← houtput]
        simp
      · right
        refine ⟨?_, k', hkk', hk'limit, branch, ?_, hsubset⟩
        · intro havailable
          have h := htests.mp havailable
          exact hclear ⟨h.2.2.2.1, by simp [h.2.2.2.2]⟩
        · simpa only [if_neg hclear] using hbranch

/-- A successful candidate loop retains the actual lower queen whenever
the searched interval reaches its offset and begins at or before it. Earlier
available candidates are excluded by the defining greedy minimality. -/
theorem chooseFrom_contains_actual_lower {memory : ℕ} {n target limit : ℕ}
    {s : Finite.State} {graph : Finite.HistoryGraph}
    (hrep : StateRepresented n s memory) (hn : 0 < n) (hcondition : Finite.Condition s)
    (hextends : Finite.ExtendsActualWord (memory := memory) graph s.input (rowReference n) limit)
    (hlimit : 5 ≤ limit) (hcausal : rowReference n + limit ≤ n)
    (htarget : (target : ℤ) ≤ window n) (hqueen : q n = rowReference n + target)
    {remaining start k : ℕ} {out : List Finite.Choice}
    (hstart : start ≤ target) (hremaining : target < start + remaining) (hk : k ≤ limit)
    (hok : Finite.chooseFrom (memory := memory) graph s remaining start
      (wordSegment (rowReference n) k) = .ok out)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    ∃ k', k ≤ k' ∧ k' ≤ limit ∧ (some target, wordSegment (rowReference n) k') ∈ out := by
  induction remaining generalizing start k out with
  | zero => omega
  | succ remaining ih =>
    have hstartWindow : (start : ℤ) ≤ window n := by omega
    rcases chooseFrom_actual_step hrep hn hcondition hextends hlimit hcausal
      hstartWindow hk hok with
      ⟨havailable, k', hkk', hk'limit, hmem⟩ |
      ⟨hblocked, k', hkk', hk'limit, branch, hbranch, hsubset⟩
    · have hle := q_le_of_available havailable
      have heq : start = target := by omega
      exact ⟨k', hkk', hk'limit, by simpa only [heq] using hmem⟩
    · have hne : start ≠ target := by
        intro heq
        apply hblocked
        simpa only [heq, ← hqueen] using q_available n
      obtain ⟨k'', hk'k'', hk''limit, hmem⟩ :=
        ih (by omega) (by omega) hk'limit hbranch
      exact ⟨k'', by omega, hk''limit, hsubset _ hmem⟩

/-- If the actual queen is upper, every tested lower candidate is attacked.
A successful loop therefore retains the upper choice and its actual queue. -/
theorem chooseFrom_contains_actual_upper {memory : ℕ} {n limit : ℕ}
    {s : Finite.State} {graph : Finite.HistoryGraph}
    (hrep : StateRepresented n s memory) (hn : 0 < n) (hcondition : Finite.Condition s)
    (hextends : Finite.ExtendsActualWord (memory := memory) graph s.input (rowReference n) limit)
    (hlimit : 5 ≤ limit) (hcausal : rowReference n + limit ≤ n) (hupper : n < q n)
    {remaining start k : ℕ} {out : List Finite.Choice}
    (hwindow : ∀ r, start ≤ r → r < start + remaining → (r : ℤ) ≤ window n)
    (hk : k ≤ limit)
    (hok : Finite.chooseFrom (memory := memory) graph s remaining start
      (wordSegment (rowReference n) k) = .ok out)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    ∃ k', k ≤ k' ∧ k' ≤ limit ∧ (none, wordSegment (rowReference n) k') ∈ out := by
  induction remaining generalizing start k out with
  | zero =>
    have hout : [(none, wordSegment (rowReference n) k)] = out := by
      simpa only [Finite.chooseFrom, Except.ok.injEq] using hok
    exact ⟨k, le_rfl, hk, by simp only [← hout, List.mem_singleton]⟩
  | succ remaining ih =>
    have hstartWindow := hwindow start le_rfl (by omega)
    rcases chooseFrom_actual_step hrep hn hcondition hextends hlimit hcausal
      hstartWindow hk hok with
      ⟨havailable, _⟩ | ⟨_, k', hkk', hk'limit, branch, hbranch, hsubset⟩
    · have hle := q_le_of_available havailable
      have hrow := candidate_row_lt hstartWindow
      omega
    · obtain ⟨k'', hk'k'', hk''limit, hmem⟩ :=
        ih (fun r hrstart hrend => hwindow r (by omega) (by omega)) hk'limit hbranch
      exact ⟨k'', by omega, hk''limit, hsubset _ hmem⟩

/-- **Lemma 16, candidate choice.** Starting at offset zero and testing the
whole candidate window, the successful branching calculation contains a
choice matching the actual greedy queen and an actual extended queue. -/
theorem chooseFrom_contains_actual {memory : ℕ} {n k limit : ℕ}
    {s : Finite.State} {graph : Finite.HistoryGraph} {out : List Finite.Choice}
    (hrep : StateRepresented n s memory) (hn : 0 < n) (hcondition : Finite.Condition s)
    (hextends : Finite.ExtendsActualWord (memory := memory) graph s.input (rowReference n) limit)
    (hlimit : 5 ≤ limit) (hcausal : rowReference n + limit ≤ n) (hk : k ≤ limit)
    (hok : Finite.chooseFrom (memory := memory) graph s (s.w + 1).toNat 0
      (wordSegment (rowReference n) k) = .ok out)
    (hmemory : 12 ≤ memory := by first | assumption | decide) :
    ∃ choice k', k ≤ k' ∧ k' ≤ limit ∧ ChoiceMatches n choice ∧
      (choice, wordSegment (rowReference n) k') ∈ out := by
  by_cases hlower : q n < n
  · have htarget := rowOffset_le_window hlower
    have hqueen : q n = rowReference n + rowOffset n :=
      (Nat.add_sub_of_le (rowReference_le_q n)).symm
    have hremaining : rowOffset n < 0 + (s.w + 1).toNat := by
      rw [hrep.window_eq] at htarget
      omega
    obtain ⟨k', hkk', hk'limit, hmem⟩ := chooseFrom_contains_actual_lower hrep hn hcondition
      hextends hlimit hcausal htarget hqueen (Nat.zero_le _) hremaining hk hok
    exact ⟨some (rowOffset n), k', hkk', hk'limit, ⟨hlower, hqueen⟩, hmem⟩
  · have hupper : n < q n := by have := q_ne_self hn; omega
    have hwindow : ∀ r : ℕ, 0 ≤ r → r < 0 + (s.w + 1).toNat → (r : ℤ) ≤ window n := by
      intro r _ hr
      rw [hrep.window_eq]
      omega
    obtain ⟨k', hkk', hk'limit, hmem⟩ := chooseFrom_contains_actual_upper hrep hn hcondition
      hextends hlimit hcausal hupper hwindow hk hok
    exact ⟨none, k', hkk', hk'limit, hupper, hmem⟩

end Queens

-- Queens.Finite.HistoryChecking
/-!
# Kernel-efficient checking of history graphs

Definition 11 requires unique, bounded vertices and closure under every allowed
symbol. Strict subtree bounds establish uniqueness in one tree traversal. Each
edge destination is found by the checked lookup operation, avoiding quadratic
list-membership checks. These optimizations change only evaluation cost: the
result remains the original mathematical well-formedness predicate.
-/

namespace Queens.Finite

/-- Definition 11: a well-formed finite presentation has unique vertices,
valid base-four and edge-mask encodings, and contains every edge destination. -/
def HistoryGraph.WellFormed (graph : HistoryGraph) (memory : ℕ := historyLength) : Prop :=
  (graph.map Prod.fst).Nodup ∧ ∀ entry ∈ graph,
    entry.1 < 4 ^ memory ∧ entry.2 < 16 ∧
      ∀ symbol : Fin 4, hasOffset entry.2 symbol.val = true →
        destination entry.1 symbol.val memory ∈ graph.map Prod.fst

/-- Definition 11: the mathematical well-formedness predicate is decidable.
Large certificates use the verified sufficient check below for efficiency. -/
instance (graph : HistoryGraph) (memory : ℕ) : Decidable (graph.WellFormed memory) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Check strict binary-search ordering and bounded vertex encodings by passing
an inclusive lower bound and exclusive upper bound down the tree. -/
def checkHistoryBounds (lo hi : ℕ) : BinaryTree (ℕ × ℕ) → Bool
  | .nil => true
  | .node entry left right =>
      decide (lo ≤ entry.1 ∧ entry.1 < hi) &&
        checkHistoryBounds lo entry.1 left && checkHistoryBounds (entry.1 + 1) hi right

/-- Strict subtree bounds imply both uniqueness of vertex keys and the stated
bounds on every entry. This justifies the linear uniqueness check. -/
theorem checkHistoryBounds_sound {tree : BinaryTree (ℕ × ℕ)} {lo hi : ℕ}
    (h : checkHistoryBounds lo hi tree = true) :
    ((historyEntries tree).map Prod.fst).Nodup ∧
      ∀ entry ∈ historyEntries tree, lo ≤ entry.1 ∧ entry.1 < hi := by
  induction tree generalizing lo hi with
  | nil => simp [historyEntries, indexedEntries]
  | node entry left right ihl ihr =>
    simp only [checkHistoryBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbound, hl⟩, hr⟩ := h
    obtain ⟨hln, hlb⟩ := ihl hl
    obtain ⟨hrn, hrb⟩ := ihr hr
    constructor
    · simp only [historyEntries, indexedEntries, List.map_append, List.map_cons, List.nodup_append,
        List.nodup_cons]
      refine ⟨hln, ⟨?_, hrn⟩, ?_⟩
      · intro hmem
        obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
        have := (hrb a ha).1
        omega
      · intro a ha b hb
        obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
        have hal := (hlb ea hea).2
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
          have hbl := (hrb eb heb).1
          omega
    · intro a ha
      simp only [historyEntries, indexedEntries, List.mem_append, List.mem_cons] at ha
      rcases ha with ha | rfl | ha
      · have hb := hlb a ha
        omega
      · exact hbound
      · have hb := hrb a ha
        omega

/-- Test a Boolean property at every history-tree entry without constructing
its in-order list. This is a traversal optimization for finite verification. -/
abbrev historyAll (p : ℕ × ℕ → Bool) : BinaryTree (ℕ × ℕ) → Bool := indexedAll p

/-- Tree traversal checks precisely the entries in the mathematical list view. -/
theorem historyAll_eq_true {p : ℕ × ℕ → Bool} {tree : BinaryTree (ℕ × ℕ)} :
    historyAll p tree = true ↔ ∀ entry ∈ historyEntries tree, p entry = true :=
  indexedAll_eq_true

/-- Check an entry's edge mask and find the destination of every allowed
four-symbol label. A failed lookup rejects the entry. -/
def checkHistoryEntry (graph : HistoryGraph) (memory : ℕ) (entry : ℕ × ℕ) : Bool :=
  decide (entry.2 < 16) && (List.range 4).all (fun symbol =>
    if hasOffset entry.2 symbol then
      (graph.lookup (destination entry.1 symbol memory)).isSome
    else true)

/-- A successful entry check gives the original edge-mask bound and closure
statement, using lookup soundness rather than trusting the search layout. -/
theorem checkHistoryEntry_sound {graph : HistoryGraph} {memory : ℕ} {entry : ℕ × ℕ}
    (h : checkHistoryEntry graph memory entry = true) :
    entry.2 < 16 ∧ ∀ symbol : Fin 4, hasOffset entry.2 symbol.val = true →
      destination entry.1 symbol.val memory ∈ graph.map Prod.fst := by
  obtain ⟨hmask, hedges⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hmask, ?_⟩
  intro symbol hallowed
  have hedge := List.all_eq_true.mp hedges symbol.val (List.mem_range.mpr symbol.isLt)
  simp only [hallowed, if_true] at hedge
  cases hlookup : graph.lookup (destination entry.1 symbol.val memory) with
  | none => simp [hlookup] at hedge
  | some mask =>
    exact List.mem_map.mpr ⟨(_, mask), graph.lookup_mem hlookup, rfl⟩

/-- Definition 11: an efficient executable sufficient check for the full
well-formedness predicate, suitable for reduction by the Lean kernel. -/
def checkHistoryGraph (graph : HistoryGraph) (memory : ℕ := historyLength) : Bool :=
  checkHistoryBounds 0 (4 ^ memory) graph.tree &&
    historyAll (checkHistoryEntry graph memory) graph.tree

/-- The optimized tree checker establishes the original Definition 11,
including unique vertices and closure under every allowed output symbol. -/
theorem checkHistoryGraph_sound {graph : HistoryGraph} {memory : ℕ}
    (h : checkHistoryGraph graph memory = true) : graph.WellFormed memory := by
  obtain ⟨hbounds, hedges⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hnodup, hbound⟩ := checkHistoryBounds_sound hbounds
  refine ⟨hnodup, ?_⟩
  intro entry hentry
  exact ⟨(hbound entry hentry).2,
    checkHistoryEntry_sound (historyAll_eq_true.mp hedges entry hentry)⟩

/-- Definition 11: finding any mask proves that a vertex is listed. Finite
prefix checks use this efficient sufficient test instead of linear membership. -/
theorem HistoryGraph.mem_of_lookup_isSome {graph : HistoryGraph} {vertex : ℕ}
    (h : (graph.lookup vertex).isSome = true) : vertex ∈ graph.map Prod.fst := by
  cases hlookup : graph.lookup vertex with
  | none => simp [hlookup] at h
  | some mask => exact List.mem_map.mpr ⟨(_, mask), graph.lookup_mem hlookup, rfl⟩

end Queens.Finite

-- Queens.Finite.HistoryCore
/-!
# History windows and paths for arbitrary finite graphs

Definition 11 describes consecutive fixed-length windows in the queen word.
These interfaces work at every history length: the main theorem uses twelve
symbols and Corollary 19 uses forty. They are independent of either generated
state table. `Queens.Finite.History` checks the concrete twelve-symbol graph.
-/

namespace Queens.Finite

/-- Definition 11: count labeled edges, not merely pairs of vertices. -/
def HistoryGraph.edgeCount (graph : HistoryGraph) : ℕ :=
  (graph.map (fun entry => ((List.range 4).filter (hasOffset entry.2)).length)).sum

/-- Definition 11: the window of a prescribed length ending at an absolute index.
The default length is twelve, and Corollary 19 also uses forty. -/
def historyWindow (symbols : ℕ → ℕ) (last : ℕ) (memory : ℕ := historyLength) : ℕ :=
  encode ((List.range memory).map
    (fun k => symbols (last + 1 - memory + k)))

/-- Definition 11 and Section 6.1: all complete positive-index windows through
`last` are vertices, and consecutive windows follow allowed labeled edges. -/
def HistoryGraph.FollowsThrough (graph : HistoryGraph) (symbols : ℕ → ℕ)
    (last : ℕ) (memory : ℕ := historyLength) : Prop :=
  ∀ t ∈ Finset.Icc memory last,
    historyWindow symbols t memory ∈ graph.map Prod.fst ∧
      (t < last → ((graph.answers (historyWindow symbols t memory)).getD []).contains
        (symbols (t + 1)) = true)

/-- Section 6.1: following the graph through a fixed endpoint is decidable. -/
instance (graph : HistoryGraph) (symbols : ℕ → ℕ) (last memory : ℕ) :
    Decidable (graph.FollowsThrough symbols last memory) :=
  inferInstanceAs (Decidable (∀ t ∈ Finset.Icc memory last, _))

end Queens.Finite

-- Queens.LocalRequests
/-!
# Requests along the actual queen word

Lemma 16 answers requests with already determined symbols. The history graph
admits these answers because the earlier actual word follows the graph. This file
connects that mathematical fact to the executable `extendBy` and `extendQueue`.
-/

namespace Queens

/-- Every symbol in an actual word segment lies in the four-symbol alphabet
(Definition 9). -/
theorem wordSegment_symbols_lt_four (start length : ℕ) :
    ∀ symbol ∈ wordSegment start length, symbol < 4 := by
  intro symbol hsymbol
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hsymbol
  exact queenSymbol_lt_four _

/-- The encoded history immediately before an absolute input position.
This is the input vertex used for requests in Section 4.3. -/
noncomputable def inputHistoryAt (start : ℕ) (memory : ℕ := Finite.historyLength) : ℕ :=
  Finite.encode (wordSegment (start - memory) memory)

/-- Appending an actual word segment advances its encoded history to the
end of that segment, keeping the last `memory` symbols (Section 4.5). -/
theorem fold_destination_wordSegment {memory : ℕ} (start length : ℕ)
    (hstart : memory ≤ start) :
    (wordSegment start length).foldl (Finite.destination (memory := memory))
        (inputHistoryAt (memory := memory) start) =
      inputHistoryAt (memory := memory) (start + length) := by
  unfold inputHistoryAt
  rw [Finite.foldl_destination_encode (wordSegment_length _ _)
    (wordSegment_symbols_lt_four _ _) (wordSegment_symbols_lt_four _ _)]
  have hconcat := wordSegment_add (start - memory) memory length
  rw [Nat.sub_add_cancel hstart] at hconcat
  rw [← hconcat, wordSegment_length,
    wordSegment_drop _ _ _ (by omega)]
  congr 2 <;> omega

/-- Advancing one actual symbol shifts the preceding history
to the next input position (Section 4.3). -/
theorem destination_inputHistoryAt {memory : ℕ} (start : ℕ) (hstart : memory ≤ start) :
    Finite.destination (memory := memory) (inputHistoryAt (memory := memory) start)
        (queenSymbol start) =
      inputHistoryAt (memory := memory) (start + 1) := by
  have h := fold_destination_wordSegment start 1 hstart
  simpa [wordSegment] using h

/-- The history-window convention in Definition 11 agrees with the input
history immediately before the next symbol. -/
theorem historyWindow_previous {memory : ℕ} {start : ℕ} (hstart : 0 < start) :
    Finite.historyWindow (memory := memory) queenSymbol (start - 1) =
      inputHistoryAt (memory := memory) start := by
  simp only [Finite.historyWindow, inputHistoryAt, wordSegment,
    Nat.sub_add_cancel hstart]

/-- The actual word supplies a permitted path for every requested segment
whose symbols are already determined. This is Lemma 16(i)'s graph-path argument. -/
theorem permittedPath_wordSegment {memory : ℕ} {graph : Finite.HistoryGraph} {start length last : ℕ}
    (hstart : memory < start) (hend : start + length ≤ last + 1)
    (hword : graph.FollowsThrough queenSymbol last (memory := memory)) :
    Finite.PermittedPath (memory := memory) graph (inputHistoryAt (memory := memory) start)
      (wordSegment start length) := by
  induction length generalizing start with
  | zero => trivial
  | succ length ih =>
    have ht : start - 1 ∈ Finset.Icc memory last := by
      simp only [Finset.mem_Icc]
      omega
    have hallowed := (hword (start - 1) ht).2 (by omega)
    rw [historyWindow_previous (by omega), Nat.sub_add_cancel (by omega : 1 ≤ start)] at hallowed
    have hcons : wordSegment start (length + 1) =
        queenSymbol start :: wordSegment (start + 1) length := by
      have h := wordSegment_add start 1 length
      simpa [wordSegment, Nat.add_comm 1 length] using h
    rw [hcons]
    cases hanswers : graph.answers (inputHistoryAt (memory := memory) start) with
    | none => simp [hanswers] at hallowed
    | some answers =>
      refine ⟨answers, hanswers, ?_, ?_⟩
      · simpa [hanswers] using hallowed
      · rw [destination_inputHistoryAt (memory := memory) start (by omega)]
        exact ih (by omega) (by omega)

/-- If `Extend` succeeds, its output includes the actual extended queue.
Every permitted answer is retained by the generic branching calculation, so
the true board branch cannot disappear (Lemma 16(i)). -/
theorem extendBy_contains_actual {memory : ℕ} {graph : Finite.HistoryGraph}
    {start length extra last : ℕ} {out : List (List ℕ)}
    (hstart : memory < start) (hend : start + (length + extra) ≤ last + 1)
    (hword : graph.FollowsThrough queenSymbol last (memory := memory))
    (hok : Finite.extendBy (memory := memory) graph (inputHistoryAt (memory := memory) start) extra
      (wordSegment start length) = .ok out) :
    wordSegment start (length + extra) ∈ out := by
  have hpath := permittedPath_wordSegment (graph := graph)
    (start := start + length) (length := extra) (by omega) (by omega) hword
  rw [← fold_destination_wordSegment start length
    (by omega)] at hpath
  have hmem := Finite.extendBy_contains_path hpath (by simpa using hok)
  rwa [← wordSegment_add] at hmem

/-- The exact actual-queue length after a successful `Extend(k)` is the maximum
of the previous length and the requested nonnegative length. Requests already
satisfied by the queue leave the actual branch unchanged (Algorithm 1). -/
theorem extendQueue_contains_actual {memory : ℕ} {graph : Finite.HistoryGraph}
    {start length last : ℕ} {request : ℤ} {out : List (List ℕ)}
    (hstart : memory < start) (hend : start + max length request.toNat ≤ last + 1)
    (hword : graph.FollowsThrough queenSymbol last (memory := memory))
    (hok : Finite.extendQueue (memory := memory) graph (inputHistoryAt (memory := memory) start)
      (wordSegment start length) request = .ok out) :
    wordSegment start (max length request.toNat) ∈ out := by
  have hlength : length + (request.toNat - length) = max length request.toNat := by omega
  unfold Finite.extendQueue at hok
  rw [wordSegment_length] at hok
  have hmem := extendBy_contains_actual hstart (by omega) hword hok
  rwa [hlength] at hmem

/-- The last digit of a represented output history is the actual previous
queen symbol. This links local-state graph labels to the sequence in
Corollary 19's path-contraction argument. -/
theorem StateRepresented.output_last {memory n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s memory) (hmemory : 0 < memory)
    (hn : memory ≤ n) : s.output % 4 = queenSymbol (n - 1) := by
  rw [← hrep.output_eq]
  have hsplit := wordSegment_add (n - memory) (memory - 1) 1
  rw [Nat.sub_add_cancel hmemory] at hsplit
  have hindex : n - memory + (memory - 1) = n - 1 := by omega
  rw [hindex] at hsplit
  have hone : wordSegment (n - 1) 1 = [queenSymbol (n - 1)] := by simp [wordSegment]
  rw [hsplit, hone, Finite.encode_append]
  have hsymbol := queenSymbol_lt_four (n - 1)
  simp [Finite.encode, Nat.mod_eq_of_lt hsymbol]

end Queens

-- Queens.Finite.PrefixTransfer
/-!
# Transferring a checked prefix to the actual board

The starting boards in Section 6.1 and Corollary 19 use different finite row
certificates. Once a certificate agrees with `q` on its prefix, the same local
identities identify its occupied rows, lower diagonals, records, and queen word.
This file contains those identities independently of either numerical table.
-/

namespace Queens

/-- Section 6.1 and Corollary 19: a proposed least unused value is characterized
by being absent while every smaller value is present. -/
theorem leastUnused_eq_of_spec {s : Finset ℕ} {m : ℕ}
    (hm : m ∉ s) (hsmaller : ∀ r < m, r ∈ s) : leastUnused s = m := by
  apply Nat.le_antisymm (leastUnused_le_of_not_mem hm)
  by_contra h
  exact leastUnused_not_mem s (hsmaller (leastUnused s) (by omega))

/-- Definition 9 on a checked prefix: the symbol in column `n` depends only on
its row and the rows in earlier columns. Used for both starting-board checks. -/
theorem queenSymbol_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i ≤ n, q i = rows i) :
    queenSymbol n = 2 * (if n < rows n then 1 else 0) +
      if ∃ i : Fin n, i.val < rows i.val ∧ rows i.val = n then 1 else 0 := by
  have heq : (∃ i : Fin n, i.val < q i.val ∧ q i.val = n) ↔
      ∃ i : Fin n, i.val < rows i.val ∧ rows i.val = n := by
    apply exists_congr
    intro i
    rw [hrows i.val i.isLt.le]
  simp only [queenSymbol, columnBit, upperRowBit, hrows n le_rfl, heq]

/-- Section 6.1 and Corollary 19: occupied rows are computed from any row
function agreeing with the actual queens strictly before the current column. -/
theorem occupiedRows_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i < n, q i = rows i) :
    occupiedRows n = (Finset.range n).image rows :=
  Finset.image_congr fun i hi => hrows i (Finset.mem_range.mp hi)

/-- Section 6.1 and Corollary 19: the lower-column set can be read from a
checked prefix, independently of how its row certificate was verified. -/
theorem earlierLowerColumns_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i < n, q i = rows i) :
    earlierLowerColumns n = (Finset.range n).filter (fun i => rows i < i) := by
  apply Finset.filter_congr
  intro i hi
  rw [hrows i (Finset.mem_range.mp hi)]

private theorem filter_image_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i < n, q i = rows i) (keep : ℕ → ℕ → Prop)
    [∀ i, DecidablePred (keep i)] (value : ℕ → ℕ → ℕ) :
    ((Finset.range n).filter (fun i => keep i (q i))).image (fun i => value i (q i)) =
      ((Finset.range n).filter (fun i => keep i (rows i))).image
        (fun i => value i (rows i)) := by
  have hfilter : (Finset.range n).filter (fun i => keep i (q i)) =
      (Finset.range n).filter (fun i => keep i (rows i)) := by
    apply Finset.filter_congr
    intro i hi
    rw [hrows i (Finset.mem_range.mp hi)]
  rw [hfilter]
  apply Finset.image_congr
  intro i hi
  exact congrArg (value i) (hrows i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))

/-- Section 6.1 and Corollary 19: occupied lower diagonals are exactly the
positive differences read from the lower queens of a checked prefix. -/
theorem lowerDiagonals_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i < n, q i = rows i) :
    lowerDiagonals n =
      ((Finset.range n).filter (fun i => rows i < i)).image (fun i => i - rows i) :=
  filter_image_eq_of_prefix hrows (fun i r => r < i) (fun i r => i - r)

/-- Definition 10 in the starting-board checks: the row-offset record is
computed from the checked prefix and the actual row reference. -/
theorem rowOffsets_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i < n, q i = rows i) :
    rowOffsets n =
      ((Finset.range n).filter (fun i => rows i < i ∧ rowReference n ≤ rows i)).image
        (fun i => rows i - rowReference n) := by
  simpa only [rowOffsets, earlierLowerColumns, Finset.filter_filter] using
    filter_image_eq_of_prefix hrows (fun i r => r < i ∧ rowReference n ≤ r)
      (fun _ r => r - rowReference n)

/-- Definition 10 in the starting-board checks: the antidiagonal-offset record
is computed from the checked prefix and the actual row reference. -/
theorem antidiagonalOffsets_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i < n, q i = rows i) :
    antidiagonalOffsets n =
      ((Finset.range n).filter (fun i => rows i < i ∧ n + rowReference n ≤ i + rows i)).image
        (fun i => i + rows i - (n + rowReference n)) := by
  simpa only [antidiagonalOffsets, earlierLowerColumns, Finset.filter_filter] using
    filter_image_eq_of_prefix hrows (fun i r => r < i ∧ n + rowReference n ≤ i + r)
      (fun i r => i + r - (n + rowReference n))

/-- Section 6.1 and Corollary 19: the upper count through a column is computed
from any prefix containing that column. -/
theorem upperCount_eq_of_prefix {rows : ℕ → ℕ} {n : ℕ}
    (hrows : ∀ i ≤ n, q i = rows i) :
    upperCount n = ((Finset.range (n + 1)).filter (fun i => i < rows i)).card := by
  unfold upperCount
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [hrows i (by have := Finset.mem_range.mp hi; omega)]

end Queens

-- Queens.Finite.StateIndex
/-!
# Kernel-efficient state lookup

Proposition 17's state table is indexed in two ways by the same proposed binary
tree: by state value for successor membership, and by natural-number position
for auxiliary witnesses. Both lookups check equality before returning a result.
Their soundness therefore requires no assumption about ordering or balance.
-/

namespace Queens.Finite

/-- Section 6.3: in-order entries of a proposed indexed state table. -/
abbrev stateIndexEntries : BinaryTree (ℕ × State) → List (ℕ × State) := indexedEntries

/-- Proposition 17: find a state's proposed index, checking equality at the
returned node. A malformed search layout can only cause lookup failure. -/
def lookupState (s : State) : BinaryTree (ℕ × State) → Option ℕ
  | .nil => none
  | .node entry left right =>
      if s = entry.2 then some entry.1
      else if compare s entry.2 = .lt then lookupState s left else lookupState s right

/-- Proposition 17: lookup by natural-number index, with a checked equality
at the returned node. -/
abbrev lookupStateIndex (i : ℕ) : BinaryTree (ℕ × State) → Option State := indexedLookup i

/-- Every successful lookup by state identifies an actual indexed tree entry. -/
theorem lookupState_mem {tree : BinaryTree (ℕ × State)} {s : State} {i : ℕ}
    (h : lookupState s tree = some i) : (i, s) ∈ stateIndexEntries tree := by
  induction tree with
  | nil => simp [lookupState] at h
  | node entry left right ihl ihr =>
    by_cases heq : s = entry.2
    · have hi : entry.1 = i := by simpa [lookupState, heq] using h
      simp only [stateIndexEntries, indexedEntries, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inl (Prod.ext hi.symm heq))
    · by_cases hlt : compare s entry.2 = .lt
      · have hm := ihl (by simpa [lookupState, heq, hlt] using h)
        exact List.mem_append.mpr (Or.inl hm)
      · have hm := ihr (by simpa [lookupState, heq, hlt] using h)
        exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hm)))

/-- Every successful lookup by index identifies an actual indexed tree entry. -/
theorem lookupStateIndex_mem {tree : BinaryTree (ℕ × State)} {s : State} {i : ℕ}
    (h : lookupStateIndex i tree = some s) : (i, s) ∈ stateIndexEntries tree :=
  indexedLookup_mem h

/-- Sections 6.3–6.6: check a property of every indexed state directly on the
tree, without materializing a large flattened array during kernel reduction. -/
abbrev stateIndexAll (p : ℕ × State → Bool) : BinaryTree (ℕ × State) → Bool := indexedAll p

/-- Direct tree checks establish the predicate at every mathematical entry. -/
theorem stateIndexAll_eq_true {tree : BinaryTree (ℕ × State)} {p : ℕ × State → Bool} :
    stateIndexAll p tree = true ↔ ∀ entry ∈ stateIndexEntries tree, p entry = true :=
  indexedAll_eq_true

end Queens.Finite

-- Queens.Finite.Data
namespace Queens.Finite

/-- The midpoint layout used by Ho's exporter, generated from one copy of the state data. -/
def intervalIndex {α : Type} (value : ℕ → α) : ℕ → ℕ → ℕ → BinaryTree (ℕ × α)
  | 0, _, _ => .nil
  | k + 1, lo, n =>
    if n = 0 then .nil else
      let m := n / 2
      .node (lo + m, value (lo + m))
        (intervalIndex value k lo m)
        (intervalIndex value k (lo + m + 1) (n - m - 1))

theorem intervalIndex_lookup {α : Type} (value : ℕ → α) (k lo n i : ℕ)
    (hsize : n < 2 ^ k) (hl : lo ≤ i) (hr : i < lo + n) :
    indexedLookup i (intervalIndex value k lo n) = some (value i) := by
  induction k generalizing lo n with
  | zero => simp only [Nat.pow_zero] at hsize; omega
  | succ k ih =>
    have bound : n < 2 ^ k * 2 := by simpa only [Nat.pow_succ] using hsize
    have hn : n ≠ 0 := by omega
    simp only [intervalIndex, if_neg hn, indexedLookup]
    by_cases heq : i = lo + n / 2
    · simp [heq]
    · by_cases hlt : i < lo + n / 2
      · simp only [if_neg heq, if_pos hlt]
        exact ih _ _ (by omega) hl hlt
      · simp only [if_neg heq, if_neg hlt]
        exact ih _ _ (by omega) (by omega) (by omega)

/-- Every entry of the generated tree has its documented index and payload. -/
theorem intervalIndex_mem {α : Type} (value : ℕ → α) (k lo n : ℕ) (e : ℕ × α)
    (he : e ∈ indexedEntries (intervalIndex value k lo n)) :
    lo ≤ e.1 ∧ e.1 < lo + n ∧ e.2 = value e.1 := by
  induction k generalizing lo n with
  | zero => simp [intervalIndex, indexedEntries] at he
  | succ k ih =>
    by_cases hn : n = 0
    · simp [intervalIndex, hn, indexedEntries] at he
    simp only [intervalIndex, if_neg hn, indexedEntries, List.mem_append, List.mem_cons] at he
    rcases he with hl | he | hr
    · obtain ⟨a, b, c⟩ := ih _ _ hl
      exact ⟨a, by omega, c⟩
    · subst e
      exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩
    · obtain ⟨a, b, c⟩ := ih _ _ hr
      exact ⟨by omega, by omega, c⟩

theorem intervalIndex_mem_iff {α : Type} (value : ℕ → α) (k lo n : ℕ)
    (hsize : n < 2 ^ k) (e : ℕ × α) :
    e ∈ indexedEntries (intervalIndex value k lo n) ↔
      lo ≤ e.1 ∧ e.1 < lo + n ∧ e.2 = value e.1 := by
  constructor
  · exact intervalIndex_mem value k lo n e
  · rcases e with ⟨i,s⟩
    change (lo ≤ i ∧ i < lo + n ∧ s = value i) → _
    rintro ⟨hl, hr, rfl⟩
    exact indexedLookup_mem (intervalIndex_lookup value k lo n i hsize hl hr)

end Queens.Finite

namespace Queens.Finite.Data

private def historyTree_0 : BinaryTree (ℕ × ℕ) :=
  (.node (766188, 15) (.node (756972, 4) (.node (733996, 4) (.node (446008, 8) (.node (445361, 4) (.node (445326, 8) .nil .nil) .nil) (.node (732396, 6) .nil .nil)) (.node (734106, 3) (.node (734092, 8) .nil .nil) (.node (735468, 6) .nil .nil))) (.node (757446, 4) (.node (757307, 1) (.node (757299, 4) .nil .nil) (.node (757443, 4) .nil .nil)) (.node (764987, 1) (.node (757449, 4) .nil .nil) (.node (766179, 4) .nil .nil)))) (.node (766569, 5) (.node (766379, 1) (.node (766361, 4) (.node (766348, 12) .nil .nil) (.node (766371, 5) .nil .nil)) (.node (766537, 4) (.node (766380, 15) .nil .nil) (.node (766564, 8) .nil .nil))) (.node (928995, 4) (.node (766768, 12) (.node (766744, 12) .nil .nil) (.node (927438, 9) .nil .nil)) (.node (930235, 1) (.node (930222, 8) .nil .nil) (.node (932634, 12) .nil .nil)))))

private def historyTree_1 : BinaryTree (ℕ × ℕ) :=
  (.node (962739, 1) (.node (953523, 5) (.node (937196, 4) (.node (936760, 8) (.node (932659, 1) (.node (932657, 4) .nil .nil) .nil) (.node (936763, 1) .nil .nil)) (.node (937578, 8) (.node (937576, 8) .nil .nil) (.node (937579, 1) .nil .nil))) (.node (954060, 10) (.node (954051, 4) (.node (953907, 4) .nil .nil) (.node (954054, 3) .nil .nil)) (.node (961689, 1) (.node (961593, 1) .nil .nil) (.node (961691, 1) .nil .nil)))) (.node (967601, 4) (.node (963131, 1) (.node (962969, 4) (.node (962956, 8) .nil .nil) (.node (963123, 4) .nil .nil)) (.node (967404, 1) (.node (963352, 12) .nil .nil) (.node (967587, 1) .nil .nil))) (.node (968334, 8) (.node (967603, 1) (.node (967602, 4) .nil .nil) (.node (968332, 8) .nil .nil)) (.node (968370, 2) (.node (968369, 4) .nil .nil) (.node (968371, 1) .nil .nil)))))

private def historyTree_2 : BinaryTree (ℕ × ℕ) :=
  (.node (1625800, 8) (.node (1280940, 1) (.node (969515, 1) (.node (969139, 1) (.node (969126, 2) (.node (969124, 8) (.node (969107, 4) .nil .nil) .nil) (.node (969136, 2) .nil .nil)) (.node (969483, 4) (.node (969275, 1) .nil .nil) (.node (969486, 5) .nil .nil))) (.node (969922, 8) (.node (969826, 8) (.node (969516, 4) .nil .nil) (.node (969827, 4) .nil .nil)) (.node (970438, 4) (.node (969923, 4) .nil .nil) (.node (978027, 1) .nil .nil)))) (.node (1620760, 8) (.node (1618865, 4) (.node (1618828, 8) (.node (1612722, 12) .nil .nil) (.node (1618830, 1) .nil .nil)) (.node (1620747, 5) (.node (1618866, 11) .nil .nil) (.node (1620750, 3) .nil .nil))) (.node (1624888, 8) (.node (1620774, 1) (.node (1620762, 13) .nil .nil) (.node (1620787, 1) .nil .nil)) (.node (1625010, 2) (.node (1625009, 4) .nil .nil) (.node (1625656, 8) .nil .nil))))) (.node (1678002, 2) (.node (1633035, 4) (.node (1631139, 1) (.node (1625803, 1) (.node (1625802, 8) .nil .nil) (.node (1631118, 8) .nil .nil)) (.node (1631153, 4) (.node (1631152, 4) .nil .nil) (.node (1632459, 1) .nil .nil))) (.node (1633387, 1) (.node (1633074, 6) (.node (1633050, 9) .nil .nil) (.node (1633384, 8) .nil .nil)) (.node (1677883, 1) (.node (1633458, 2) .nil .nil) (.node (1678000, 8) .nil .nil)))) (.node (1717169, 4) (.node (1678027, 1) (.node (1678019, 4) (.node (1678018, 8) .nil .nil) (.node (1678026, 8) .nil .nil)) (.node (1717132, 8) (.node (1715427, 5) .nil .nil) (.node (1717134, 8) .nil .nil))) (.node (1719064, 8) (.node (1719051, 5) (.node (1717170, 2) .nil .nil) (.node (1719054, 3) .nil .nil)) (.node (1719078, 3) (.node (1719066, 13) .nil .nil) (.node (1719091, 1) .nil .nil))))))

private def historyTree_3 : BinaryTree (ℕ × ℕ) :=
  (.node (1754766, 8) (.node (1753993, 4) (.node (1749784, 12) (.node (1749577, 4) (.node (1749401, 4) (.node (1749388, 12) .nil .nil) .nil) (.node (1749609, 5) .nil .nil)) (.node (1753803, 1) (.node (1749808, 12) .nil .nil) (.node (1753827, 4) .nil .nil))) (.node (1754032, 12) (.node (1754002, 8) (.node (1753995, 1) .nil .nil) (.node (1754019, 4) .nil .nil)) (.node (1754675, 4) (.node (1754034, 9) .nil .nil) (.node (1754764, 8) .nil .nil)))) (.node (1755558, 2) (.node (1754802, 14) (.node (1754800, 8) (.node (1754796, 10) .nil .nil) (.node (1754801, 4) .nil .nil)) (.node (1755539, 4) (.node (1754803, 1) .nil .nil) (.node (1755556, 8) .nil .nil))) (.node (1756258, 8) (.node (1755849, 4) (.node (1755843, 4) .nil .nil) (.node (1755939, 5) .nil .nil)) (.node (1756354, 8) (.node (1756259, 4) .nil .nil) (.node (1756355, 4) .nil .nil)))))

private def historyTree_4 : BinaryTree (ℕ × ℕ) :=
  (.node (2339000, 8) (.node (2281011, 4) (.node (1784497, 4) (.node (1781446, 4) (.node (1781307, 1) (.node (1764505, 1) .nil .nil) .nil) (.node (1784035, 4) .nil .nil)) (.node (1815238, 4) (.node (1784499, 1) .nil .nil) (.node (1815244, 8) .nil .nil))) (.node (2308890, 13) (.node (2308323, 4) (.node (2281019, 1) .nil .nil) (.node (2308332, 4) .nil .nil)) (.node (2308913, 4) (.node (2308902, 10) .nil .nil) (.node (2338995, 4) .nil .nil)))) (.node (2339244, 7) (.node (2339212, 8) (.node (2339043, 1) (.node (2339003, 1) .nil .nil) (.node (2339044, 4) .nil .nil)) (.node (2339235, 5) (.node (2339225, 4) .nil .nil) (.node (2339243, 1) .nil .nil))) (.node (2399153, 4) (.node (2339608, 12) (.node (2339424, 8) .nil .nil) (.node (2399118, 8) .nil .nil)) (.node (2412076, 8) (.node (2403507, 5) .nil .nil) (.node (2412078, 8) .nil .nil)))))

private def historyTree_5 : BinaryTree (ℕ × ℕ) :=
  (.node (2550960, 8) (.node (2538278, 10) (.node (2510512, 8) (.node (2510382, 8) (.node (2497338, 4) (.node (2494188, 2) (.node (2494158, 8) .nil .nil) .nil) (.node (2510008, 8) .nil .nil)) (.node (2510478, 8) (.node (2510476, 8) .nil .nil) (.node (2510508, 15) .nil .nil))) (.node (2528154, 3) (.node (2510514, 12) (.node (2510513, 4) .nil .nil) (.node (2528152, 8) .nil .nil)) (.node (2530067, 4) (.node (2529574, 12) .nil .nil) (.node (2538266, 4) .nil .nil)))) (.node (2542786, 8) (.node (2541958, 8) (.node (2539955, 4) (.node (2539954, 8) .nil .nil) (.node (2541875, 4) .nil .nil)) (.node (2542690, 10) (.node (2541971, 4) .nil .nil) (.node (2542691, 4) .nil .nil))) (.node (2548658, 2) (.node (2543302, 4) (.node (2543163, 1) .nil .nil) (.node (2548657, 4) .nil .nil)) (.node (2550891, 1) (.node (2550890, 8) .nil .nil) (.node (2550956, 10) .nil .nil))))) (.node (2827854, 4) (.node (2821710, 2) (.node (2701515, 4) (.node (2550962, 4) (.node (2550961, 4) .nil .nil) (.node (2681913, 1) .nil .nil)) (.node (2821681, 4) (.node (2701518, 5) .nil .nil) (.node (2821707, 1) .nil .nil))) (.node (2824398, 8) (.node (2821811, 1) (.node (2821809, 4) .nil .nil) (.node (2824395, 4) .nil .nil)) (.node (2827419, 4) (.node (2824602, 13) .nil .nil) (.node (2827852, 4) .nil .nil)))) (.node (2830731, 5) (.node (2827977, 5) (.node (2827929, 1) (.node (2827923, 4) .nil .nil) (.node (2827969, 4) .nil .nil)) (.node (2829518, 8) (.node (2827980, 10) .nil .nil) (.node (2829548, 6) .nil .nil))) (.node (2895419, 1) (.node (2831115, 4) (.node (2830734, 12) .nil .nil) (.node (2831118, 4) .nil .nil)) (.node (2898099, 4) (.node (2898075, 1) .nil .nil) (.node (2898220, 8) .nil .nil))))))

private def historyTree_6 : BinaryTree (ℕ × ℕ) :=
  (.node (2922810, 13) (.node (2911002, 8) (.node (2910414, 8) (.node (2898722, 8) (.node (2898702, 4) (.node (2898699, 4) .nil .nil) .nil) (.node (2898732, 5) .nil .nil)) (.node (2910918, 3) (.node (2910444, 3) .nil .nil) (.node (2910924, 10) .nil .nil))) (.node (2919651, 4) (.node (2911019, 1) (.node (2911014, 6) .nil .nil) (.node (2911025, 4) .nil .nil)) (.node (2920134, 2) (.node (2919660, 14) .nil .nil) (.node (2920140, 2) .nil .nil)))) (.node (2929211, 1) (.node (2927673, 1) (.node (2923108, 4) (.node (2923086, 2) .nil .nil) (.node (2927672, 8) .nil .nil)) (.node (2927771, 1) (.node (2927769, 1) .nil .nil) (.node (2929203, 4) .nil .nil))) (.node (2934318, 8) (.node (2929586, 2) (.node (2929585, 4) .nil .nil) (.node (2931482, 8) .nil .nil)) (.node (2935854, 5) (.node (2934330, 8) .nil .nil) (.node (2935866, 12) .nil .nil)))))

private def historyTree_7 : BinaryTree (ℕ × ℕ) :=
  (.node (2944172, 10) (.node (2941874, 2) (.node (2941752, 8) (.node (2936425, 4) (.node (2936424, 8) (.node (2936371, 4) .nil .nil) .nil) (.node (2936518, 4) .nil .nil)) (.node (2941838, 8) (.node (2941755, 1) .nil .nil) (.node (2941873, 4) .nil .nil))) (.node (2944140, 8) (.node (2944106, 8) (.node (2944104, 8) .nil .nil) (.node (2944107, 1) .nil .nil)) (.node (2944153, 1) (.node (2944142, 8) .nil .nil) (.node (2944154, 2) .nil .nil)))) (.node (3029228, 2) (.node (2944179, 1) (.node (2944177, 4) (.node (2944176, 8) .nil .nil) (.node (2944178, 2) .nil .nil)) (.node (3027890, 2) (.node (3027854, 8) .nil .nil) (.node (3029198, 8) .nil .nil))) (.node (3059948, 14) (.node (3029786, 12) (.node (3029774, 2) .nil .nil) (.node (3029798, 12) .nil .nil)) (.node (3064556, 1) (.node (3064526, 1) .nil .nil) (.node (3064716, 2) .nil .nil)))))

private def historyTree_8 : BinaryTree (ℕ × ℕ) :=
  (.node (3205827, 4) (.node (3066243, 4) (.node (3065484, 8) (.node (3064755, 1) (.node (3064753, 4) (.node (3064752, 8) (.node (3064722, 8) .nil .nil) .nil) (.node (3064754, 2) .nil .nil)) (.node (3065395, 4) (.node (3065394, 8) .nil .nil) (.node (3065446, 4) .nil .nil))) (.node (3065521, 4) (.node (3065516, 14) (.node (3065486, 8) .nil .nil) (.node (3065520, 8) .nil .nil)) (.node (3065523, 1) (.node (3065522, 14) .nil .nil) (.node (3066150, 8) .nil .nil)))) (.node (3067075, 4) (.node (3066290, 2) (.node (3066276, 8) (.node (3066259, 4) .nil .nil) (.node (3066278, 10) .nil .nil)) (.node (3066979, 4) (.node (3066978, 8) .nil .nil) (.node (3067074, 8) .nil .nil))) (.node (3193539, 4) (.node (3191609, 4) (.node (3191602, 8) .nil .nil) (.node (3193059, 5) .nil .nil)) (.node (3193638, 6) (.node (3193626, 13) .nil .nil) (.node (3193651, 1) .nil .nil))))) (.node (3247793, 4) (.node (3247025, 4) (.node (3246523, 1) (.node (3205899, 1) (.node (3205833, 4) .nil .nil) (.node (3205923, 5) .nil .nil)) (.node (3246907, 1) (.node (3246904, 8) .nil .nil) (.node (3247024, 12) .nil .nil))) (.node (3247674, 1) (.node (3247027, 1) (.node (3247026, 2) .nil .nil) (.node (3247672, 8) .nil .nil)) (.node (3247756, 4) (.node (3247675, 1) .nil .nil) (.node (3247792, 4) .nil .nil)))) (.node (3314572, 12) (.node (3256006, 4) (.node (3247814, 4) (.node (3247795, 1) .nil .nil) (.node (3247819, 1) .nil .nil)) (.node (3259180, 10) (.node (3256009, 4) .nil .nil) (.node (3295947, 1) .nil .nil))) (.node (3329595, 1) (.node (3329260, 2) (.node (3328945, 4) .nil .nil) (.node (3329592, 8) .nil .nil)) (.node (3329737, 4) (.node (3329734, 4) .nil .nil) (.node (3334968, 8) .nil .nil))))))

private def historyTree_9 : BinaryTree (ℕ × ℕ) :=
  (.node (3356878, 1) (.node (3345324, 1) (.node (3337414, 1) (.node (3337370, 2) (.node (3337369, 1) (.node (3337323, 1) .nil .nil) .nil) (.node (3337371, 1) .nil .nil)) (.node (3345203, 5) (.node (3337420, 1) .nil .nil) (.node (3345294, 1) .nil .nil))) (.node (3346092, 5) (.node (3345330, 2) (.node (3345329, 4) .nil .nil) (.node (3345331, 1) .nil .nil)) (.node (3346098, 1) (.node (3346096, 4) .nil .nil) (.node (3353787, 1) .nil .nil)))) (.node (3378865, 4) (.node (3378412, 2) (.node (3378097, 4) (.node (3377979, 1) .nil .nil) (.node (3378403, 4) .nil .nil)) (.node (3378747, 1) (.node (3378744, 8) .nil .nil) (.node (3378864, 4) .nil .nil))) (.node (3381816, 8) (.node (3378886, 4) (.node (3378867, 1) .nil .nil) (.node (3378889, 4) .nil .nil)) (.node (3381866, 8) (.node (3381818, 8) .nil .nil) (.node (3381867, 1) .nil .nil)))))

private def historyTree_10 : BinaryTree (ℕ × ℕ) :=
  (.node (3709752, 8) (.node (3388080, 8) (.node (3387963, 1) (.node (3387820, 5) (.node (3387819, 1) (.node (3387811, 4) .nil .nil) .nil) (.node (3387955, 4) .nil .nil)) (.node (3388009, 4) (.node (3388004, 8) .nil .nil) (.node (3388012, 4) .nil .nil))) (.node (3388099, 4) (.node (3388082, 2) (.node (3388081, 4) .nil .nil) (.node (3388083, 1) .nil .nil)) (.node (3388107, 1) (.node (3388106, 8) .nil .nil) (.node (3388184, 4) .nil .nil)))) (.node (3717939, 1) (.node (3717827, 4) (.node (3715982, 8) (.node (3709755, 1) .nil .nil) (.node (3716017, 4) .nil .nil)) (.node (3717926, 6) (.node (3717914, 13) .nil .nil) (.node (3717937, 4) .nil .nil))) (.node (3722162, 2) (.node (3720940, 4) (.node (3720891, 1) .nil .nil) (.node (3722161, 4) .nil .nil)) (.node (3722803, 4) (.node (3722163, 1) .nil .nil) (.node (3722808, 8) .nil .nil)))))

private def historyTree_11 : BinaryTree (ℕ × ℕ) :=
  (.node (3771963, 1) (.node (3730534, 2) (.node (3728305, 4) (.node (3728187, 1) (.node (3722953, 4) (.node (3722950, 4) (.node (3722929, 4) .nil .nil) .nil) (.node (3728184, 8) .nil .nil)) (.node (3728270, 8) (.node (3728268, 8) .nil .nil) (.node (3728304, 8) .nil .nil))) (.node (3730202, 9) (.node (3729612, 8) (.node (3728306, 2) .nil .nil) (.node (3730187, 4) .nil .nil)) (.node (3730478, 8) (.node (3730226, 6) .nil .nil) (.node (3730491, 1) .nil .nil)))) (.node (3730636, 1) (.node (3730585, 1) (.node (3730538, 8) (.node (3730536, 8) .nil .nil) (.node (3730539, 1) .nil .nil)) (.node (3730587, 1) (.node (3730586, 2) .nil .nil) (.node (3730630, 1) .nil .nil))) (.node (3750307, 5) (.node (3747052, 4) (.node (3747043, 4) .nil .nil) (.node (3748786, 1) .nil .nil)) (.node (3750316, 5) (.node (3750315, 1) .nil .nil) (.node (3771960, 8) .nil .nil))))) (.node (3778226, 1) (.node (3777339, 1) (.node (3772102, 4) (.node (3772081, 4) (.node (3772080, 4) .nil .nil) (.node (3772083, 1) .nil .nil)) (.node (3772107, 1) (.node (3772104, 8) .nil .nil) (.node (3777336, 8) .nil .nil))) (.node (3777457, 4) (.node (3777452, 1) (.node (3777422, 1) .nil .nil) (.node (3777456, 4) .nil .nil)) (.node (3777459, 1) (.node (3777458, 2) .nil .nil) (.node (3778220, 5) .nil .nil)))) (.node (3779643, 1) (.node (3779377, 4) (.node (3779353, 4) (.node (3779352, 8) .nil .nil) (.node (3779366, 4) .nil .nil)) (.node (3779640, 4) (.node (3779379, 1) .nil .nil) (.node (3779642, 1) .nil .nil))) (.node (3814094, 8) (.node (3779762, 1) (.node (3779756, 5) .nil .nil) (.node (3814092, 8) .nil .nil)) (.node (3814286, 8) (.node (3814200, 8) .nil .nil) (.node (3814321, 4) .nil .nil))))))

private def historyTree_12 : BinaryTree (ℕ × ℕ) :=
  (.node (3846764, 8) (.node (3816243, 1) (.node (3816217, 4) (.node (3816206, 2) (.node (3816203, 5) (.node (3815630, 8) .nil .nil) .nil) (.node (3816216, 8) .nil .nil)) (.node (3816230, 1) (.node (3816218, 9) .nil .nil) (.node (3816241, 4) .nil .nil))) (.node (3846553, 4) (.node (3846379, 1) (.node (3846372, 12) .nil .nil) (.node (3846540, 12) .nil .nil)) (.node (3846756, 8) (.node (3846729, 4) .nil .nil) (.node (3846761, 5) .nil .nil)))) (.node (3851184, 12) (.node (3850979, 1) (.node (3846960, 12) (.node (3846936, 12) .nil .nil) (.node (3850956, 8) .nil .nil)) (.node (3851145, 4) (.node (3850988, 10) .nil .nil) (.node (3851171, 4) .nil .nil))) (.node (3851827, 4) (.node (3851186, 11) (.node (3851185, 4) .nil .nil) (.node (3851187, 1) .nil .nil)) (.node (3851915, 1) (.node (3851878, 4) .nil .nil) (.node (3851952, 12) .nil .nil)))))

private def historyTree_13 : BinaryTree (ℕ × ℕ) :=
  (.node (3870286, 2) (.node (3853476, 8) (.node (3853091, 5) (.node (3852995, 4) (.node (3852524, 10) (.node (3852494, 8) .nil .nil) .nil) (.node (3853001, 4) .nil .nil)) (.node (3853411, 4) (.node (3853410, 8) .nil .nil) (.node (3853458, 4) .nil .nil))) (.node (3869618, 2) (.node (3869582, 8) (.node (3869496, 8) .nil .nil) (.node (3869616, 8) .nil .nil)) (.node (3870283, 1) (.node (3870257, 4) .nil .nil) (.node (3870284, 8) .nil .nil)))) (.node (3872974, 9) (.node (3870409, 4) (.node (3870403, 4) (.node (3870348, 4) .nil .nil) (.node (3870406, 4) .nil .nil)) (.node (3870412, 2) (.node (3870410, 1) .nil .nil) (.node (3872971, 5) .nil .nil))) (.node (3873456, 8) (.node (3873331, 4) (.node (3873178, 13) .nil .nil) (.node (3873339, 1) .nil .nil)) (.node (3873458, 2) (.node (3873457, 4) .nil .nil) (.node (3873459, 1) .nil .nil)))))

private def historyTree_14 : BinaryTree (ℕ × ℕ) :=
  (.node (3877995, 1) (.node (3876545, 4) (.node (3875643, 1) (.node (3873483, 1) (.node (3873481, 4) (.node (3873478, 5) (.node (3873475, 4) .nil .nil) .nil) (.node (3873482, 8) .nil .nil)) (.node (3875534, 1) (.node (3873484, 10) .nil .nil) (.node (3875640, 8) .nil .nil))) (.node (3876366, 8) (.node (3875761, 4) (.node (3875760, 12) .nil .nil) (.node (3875762, 2) .nil .nil)) (.node (3876499, 4) (.node (3876430, 4) .nil .nil) (.node (3876505, 1) .nil .nil)))) (.node (3877670, 4) (.node (3877646, 4) (.node (3876556, 10) (.node (3876553, 5) .nil .nil) (.node (3877100, 1) .nil .nil)) (.node (3877657, 4) (.node (3877656, 8) .nil .nil) (.node (3877668, 4) .nil .nil))) (.node (3877944, 4) (.node (3877683, 1) (.node (3877681, 4) .nil .nil) (.node (3877934, 1) .nil .nil)) (.node (3877947, 1) (.node (3877946, 1) .nil .nil) (.node (3877994, 8) .nil .nil))))) (.node (4832043, 1) (.node (3879691, 4) (.node (3878066, 1) (.node (3878042, 2) (.node (3878041, 1) .nil .nil) (.node (3878060, 5) .nil .nil)) (.node (3879307, 5) (.node (3878086, 1) .nil .nil) (.node (3879310, 13) .nil .nil))) (.node (4828870, 4) (.node (3881754, 12) (.node (3879694, 4) .nil .nil) (.node (3912108, 2) .nil .nil)) (.node (4831468, 6) (.node (4828873, 4) .nil .nil) (.node (4832026, 12) .nil .nil)))) (.node (5028046, 1) (.node (4929763, 4) (.node (4901683, 4) (.node (4832044, 1) .nil .nil) (.node (4901691, 1) .nil .nil)) (.node (4930347, 1) (.node (4929772, 6) .nil .nil) (.node (4930348, 7) .nil .nil))) (.node (5041294, 8) (.node (5038828, 2) (.node (5038798, 8) .nil .nil) (.node (5039020, 11) .nil .nil)) (.node (5123782, 4) (.node (5123760, 8) .nil .nil) (.node (5123785, 4) .nil .nil))))))

private def historyTree_15 : BinaryTree (ℕ × ℕ) :=
  (.node (5147875, 4) (.node (5138668, 15) (.node (5137324, 11) (.node (5125036, 2) (.node (5125006, 8) (.node (5124844, 14) .nil .nil) .nil) (.node (5137294, 9) .nil .nil)) (.node (5137330, 9) (.node (5137329, 4) .nil .nil) (.node (5138638, 9) .nil .nil))) (.node (5139148, 10) (.node (5139142, 3) (.node (5138859, 1) .nil .nil) (.node (5139145, 4) .nil .nil)) (.node (5139243, 1) (.node (5139214, 13) .nil .nil) (.node (5139244, 4) .nil .nil)))) (.node (5155986, 2) (.node (5148361, 4) (.node (5148354, 8) (.node (5147884, 6) .nil .nil) (.node (5148358, 4) .nil .nil)) (.node (5155939, 1) (.node (5155898, 8) .nil .nil) (.node (5155942, 2) .nil .nil))) (.node (5157090, 2) (.node (5156038, 1) (.node (5155994, 2) .nil .nil) (.node (5156044, 1) .nil .nil)) (.node (5157100, 5) (.node (5157096, 8) .nil .nil) (.node (5157292, 1) .nil .nil)))))

private def historyTree_16 : BinaryTree (ℕ × ℕ) :=
  (.node (6483001, 1) (.node (6475320, 8) (.node (6402987, 1) (.node (6352108, 2) (.node (5157576, 8) (.node (5157554, 2) .nil .nil) .nil) (.node (6352582, 4) .nil .nil)) (.node (6450891, 1) (.node (6450890, 8) .nil .nil) (.node (6475315, 4) .nil .nil))) (.node (6475467, 1) (.node (6475464, 8) (.node (6475462, 4) .nil .nil) (.node (6475465, 4) .nil .nil)) (.node (6482990, 8) (.node (6482988, 8) .nil .nil) (.node (6483000, 8) .nil .nil)))) (.node (6500038, 4) (.node (6483051, 1) (.node (6483048, 8) (.node (6483043, 1) .nil .nil) (.node (6483050, 8) .nil .nil)) (.node (6483148, 1) (.node (6483096, 1) .nil .nil) (.node (6499555, 4) .nil .nil))) (.node (6503211, 1) (.node (6502627, 4) (.node (6500041, 4) .nil .nil) (.node (6503203, 5) .nil .nil)) (.node (6524475, 1) (.node (6503212, 5) .nil .nil) (.node (6524556, 8) .nil .nil)))))

private def historyTree_17 : BinaryTree (ℕ × ℕ) :=
  (.node (6712075, 1) (.node (6593458, 12) (.node (6533547, 1) (.node (6532203, 1) (.node (6532142, 9) (.node (6529836, 8) (.node (6524614, 4) .nil .nil) .nil) (.node (6532200, 4) .nil .nil)) (.node (6532298, 2) (.node (6532297, 1) .nil .nil) (.node (6533539, 4) .nil .nil))) (.node (6533833, 4) (.node (6533691, 1) (.node (6533548, 5) .nil .nil) (.node (6533830, 4) .nil .nil)) (.node (6593260, 6) (.node (6533836, 2) .nil .nil) (.node (6593422, 8) .nil .nil)))) (.node (6613708, 10) (.node (6613228, 7) (.node (6611692, 14) (.node (6605708, 8) .nil .nil) (.node (6613198, 9) .nil .nil)) (.node (6613702, 3) (.node (6613699, 4) .nil .nil) (.node (6613705, 5) .nil .nil))) (.node (6613804, 4) (.node (6613786, 8) (.node (6613774, 13) .nil .nil) (.node (6613803, 1) .nil .nil)) (.node (6712003, 4) (.node (6711532, 9) .nil .nil) (.node (6712009, 5) .nil .nil))))) (.node (6861710, 8) (.node (6728858, 2) (.node (6721218, 8) (.node (6712107, 1) (.node (6712078, 12) .nil .nil) (.node (6712108, 4) .nil .nil)) (.node (6728762, 8) (.node (6721228, 8) .nil .nil) (.node (6728850, 2) .nil .nil))) (.node (6730416, 8) (.node (6729960, 8) (.node (6729906, 8) .nil .nil) (.node (6729964, 5) .nil .nil)) (.node (6730440, 8) (.node (6730418, 2) .nil .nil) (.node (6861708, 8) .nil .nil)))) (.node (6876204, 8) (.node (6868681, 4) (.node (6868539, 1) (.node (6868531, 4) .nil .nil) (.node (6868678, 4) .nil .nil)) (.node (6873998, 8) (.node (6873996, 8) .nil .nil) (.node (6875918, 8) .nil .nil))) (.node (6876259, 1) (.node (6876216, 8) (.node (6876206, 8) .nil .nil) (.node (6876217, 1) .nil .nil)) (.node (6876266, 8) (.node (6876264, 8) .nil .nil) (.node (6876267, 1) .nil .nil))))))

private def historyTree_18 : BinaryTree (ℕ × ℕ) :=
  (.node (6997554, 8) (.node (6925070, 2) (.node (6896035, 4) (.node (6876364, 1) (.node (6876358, 1) (.node (6876313, 1) .nil .nil) .nil) (.node (6896014, 13) .nil .nil)) (.node (6918763, 4) (.node (6896038, 4) .nil .nil) (.node (6918766, 9) .nil .nil))) (.node (6926648, 4) (.node (6925452, 8) (.node (6925094, 10) .nil .nil) (.node (6925454, 8) .nil .nil)) (.node (6996883, 4) (.node (6996882, 8) .nil .nil) (.node (6996908, 10) .nil .nil)))) (.node (6999138, 8) (.node (6998419, 5) (.node (6997606, 4) (.node (6997555, 4) .nil .nil) (.node (6998310, 8) .nil .nil)) (.node (6998438, 2) (.node (6998436, 8) .nil .nil) (.node (6998451, 1) .nil .nil))) (.node (7015212, 8) (.node (6999234, 8) (.node (6999139, 4) .nil .nil) (.node (6999235, 4) .nil .nil)) (.node (7015974, 8) (.node (7015310, 8) .nil .nil) (.node (7015980, 8) .nil .nil)))))

private def historyTree_19 : BinaryTree (ℕ × ℕ) :=
  (.node (7021371, 1) (.node (7019185, 4) (.node (7016139, 1) (.node (7016131, 4) (.node (7016130, 8) (.node (7016078, 9) .nil .nil) .nil) (.node (7016136, 4) .nil .nil)) (.node (7019059, 4) (.node (7018702, 8) .nil .nil) (.node (7019067, 1) .nil .nil))) (.node (7019209, 4) (.node (7019203, 4) (.node (7019187, 1) .nil .nil) (.node (7019206, 4) .nil .nil)) (.node (7019211, 1) (.node (7019210, 8) .nil .nil) (.node (7019212, 2) .nil .nil)))) (.node (7023756, 8) (.node (7022227, 4) (.node (7021491, 1) (.node (7021489, 4) .nil .nil) (.node (7022158, 4) .nil .nil)) (.node (7023374, 3) (.node (7022233, 1) .nil .nil) (.node (7023398, 10) .nil .nil))) (.node (7025419, 4) (.node (7025035, 4) (.node (7023758, 8) .nil .nil) (.node (7025038, 4) .nil .nil)) (.node (7057835, 1) (.node (7025422, 4) .nil .nil) (.node (7058020, 8) .nil .nil)))))

private def historyTree_20 : BinaryTree (ℕ × ℕ) :=
  (.node (9024433, 4) (.node (7138410, 8) (.node (7128614, 8) (.node (7116908, 8) (.node (7097902, 4) (.node (7084856, 8) (.node (7084846, 9) .nil .nil) .nil) (.node (7115576, 12) .nil .nil)) (.node (7125228, 6) (.node (7117112, 4) .nil .nil) (.node (7125786, 12) .nil .nil))) (.node (7136142, 1) (.node (7128632, 8) (.node (7128620, 8) .nil .nil) (.node (7130156, 8) .nil .nil)) (.node (7137990, 2) (.node (7136177, 4) .nil .nil) (.node (7137996, 2) .nil .nil)))) (.node (7260942, 14) (.node (7259824, 8) (.node (7224102, 14) (.node (7224090, 13) .nil .nil) (.node (7259820, 10) .nil .nil)) (.node (7260870, 3) (.node (7259826, 12) .nil .nil) (.node (7260876, 10) .nil .nil))) (.node (8631217, 4) (.node (7260971, 1) (.node (7260954, 13) .nil .nil) (.node (7260979, 1) .nil .nil)) (.node (8834732, 10) (.node (8633114, 8) .nil .nil) (.node (9024398, 8) .nil .nil))))) (.node (9154979, 5) (.node (9124646, 4) (.node (9124067, 4) (.node (9026348, 7) (.node (9026347, 1) .nil .nil) (.node (9124046, 9) .nil .nil)) (.node (9124634, 13) (.node (9124076, 6) .nil .nil) (.node (9124643, 5) .nil .nil))) (.node (9154747, 1) (.node (9153595, 1) (.node (9124652, 10) .nil .nil) (.node (9154739, 4) .nil .nil)) (.node (9154788, 4) (.node (9154787, 1) .nil .nil) (.node (9154956, 8) .nil .nil)))) (.node (9202609, 4) (.node (9155172, 8) (.node (9154988, 15) (.node (9154987, 1) .nil .nil) (.node (9155168, 8) .nil .nil)) (.node (9155352, 12) (.node (9155177, 5) .nil .nil) (.node (9155376, 12) .nil .nil))) (.node (9221006, 9) (.node (9203403, 1) (.node (9202610, 2) .nil .nil) (.node (9220923, 1) .nil .nil)) (.node (9221042, 2) (.node (9221041, 4) .nil .nil) (.node (9222938, 12) .nil .nil))))))

private def historyTree_21 : BinaryTree (ℕ × ℕ) :=
  (.node (9342158, 1) (.node (9235611, 1) (.node (9235225, 4) (.node (9233211, 1) (.node (9227827, 4) (.node (9222963, 1) (.node (9222961, 4) .nil .nil) .nil) (.node (9233208, 8) .nil .nil)) (.node (9233329, 4) (.node (9233294, 9) .nil .nil) (.node (9233330, 2) .nil .nil))) (.node (9235596, 8) (.node (9235562, 8) (.node (9235560, 8) .nil .nil) (.node (9235563, 1) .nil .nil)) (.node (9235609, 1) (.node (9235598, 8) .nil .nil) (.node (9235610, 2) .nil .nil)))) (.node (9320654, 9) (.node (9235654, 1) (.node (9235632, 8) (.node (9235628, 15) .nil .nil) (.node (9235634, 12) .nil .nil)) (.node (9319345, 4) (.node (9319308, 8) .nil .nil) (.node (9319346, 2) .nil .nil))) (.node (9321230, 8) (.node (9321011, 1) (.node (9320684, 6) .nil .nil) (.node (9321227, 4) .nil .nil)) (.node (9321254, 14) (.node (9321242, 13) .nil .nil) (.node (9342131, 4) .nil .nil))))) (.node (9356850, 8) (.node (9355982, 1) (.node (9351586, 8) (.node (9351355, 1) (.node (9351352, 8) .nil .nil) (.node (9351404, 14) .nil .nil)) (.node (9351972, 4) (.node (9351596, 5) .nil .nil) (.node (9351977, 1) .nil .nil))) (.node (9356178, 8) (.node (9356012, 5) (.node (9356003, 4) .nil .nil) (.node (9356172, 2) .nil .nil)) (.node (9356208, 8) (.node (9356179, 5) .nil .nil) (.node (9356210, 2) .nil .nil)))) (.node (9356978, 14) (.node (9356942, 8) (.node (9356902, 4) (.node (9356851, 4) .nil .nil) (.node (9356940, 8) .nil .nil)) (.node (9356976, 12) (.node (9356972, 15) .nil .nil) (.node (9356977, 4) .nil .nil))) (.node (9357715, 4) (.node (9357548, 3) (.node (9356979, 1) .nil .nil) (.node (9357699, 4) .nil .nil)) (.node (9357734, 2) (.node (9357732, 8) .nil .nil) (.node (9357744, 2) .nil .nil))))))

private def historyTree_22 : BinaryTree (ℕ × ℕ) :=
  (.node (9672939, 1) (.node (9621048, 8) (.node (9595825, 4) (.node (9358434, 8) (.node (9358118, 6) (.node (9358106, 8) (.node (9357747, 1) .nil .nil) .nil) (.node (9358129, 4) .nil .nil)) (.node (9358530, 8) (.node (9358435, 4) .nil .nil) (.node (9358531, 4) .nil .nil))) (.node (9596618, 8) (.node (9596475, 1) (.node (9595826, 2) .nil .nil) (.node (9596614, 4) .nil .nil)) (.node (9614028, 8) (.node (9596619, 1) .nil .nil) (.node (9614030, 8) .nil .nil)))) (.node (9648931, 4) (.node (9645619, 4) (.node (9621194, 8) (.node (9621051, 1) .nil .nil) (.node (9621195, 1) .nil .nil)) (.node (9648315, 1) (.node (9648307, 4) .nil .nil) (.node (9648363, 1) .nil .nil))) (.node (9669819, 1) (.node (9669554, 2) (.node (9669553, 4) .nil .nil) (.node (9669555, 1) .nil .nil)) (.node (9669867, 1) (.node (9669859, 4) .nil .nil) (.node (9672931, 4) .nil .nil))))) (.node (9677582, 4) (.node (9673411, 4) (.node (9673322, 8) (.node (9673267, 4) (.node (9672940, 6) .nil .nil) (.node (9673275, 1) .nil .nil)) (.node (9673394, 2) (.node (9673393, 4) .nil .nil) (.node (9673395, 1) .nil .nil))) (.node (9675579, 1) (.node (9673419, 1) (.node (9673418, 8) .nil .nil) (.node (9675576, 8) .nil .nil)) (.node (9675697, 4) (.node (9675696, 4) .nil .nil) (.node (9675698, 2) .nil .nil)))) (.node (9677882, 1) (.node (9677606, 4) (.node (9677593, 4) (.node (9677592, 8) .nil .nil) (.node (9677604, 4) .nil .nil)) (.node (9677619, 1) (.node (9677617, 4) .nil .nil) (.node (9677880, 4) .nil .nil))) (.node (9678002, 1) (.node (9677931, 1) (.node (9677883, 1) .nil .nil) (.node (9677996, 5) .nil .nil)) (.node (9976753, 4) (.node (9976635, 1) .nil .nil) (.node (9989354, 8) .nil .nil))))))

private def historyTree_23 : BinaryTree (ℕ × ℕ) :=
  (.node (10041915, 1) (.node (10022065, 4) (.node (10021992, 8) (.node (10021658, 8) (.node (10021643, 4) (.node (10019761, 4) .nil .nil) .nil) (.node (10021682, 2) .nil .nil)) (.node (10021995, 1) (.node (10021994, 8) .nil .nil) (.node (10022030, 8) .nil .nil))) (.node (10036972, 4) (.node (10036923, 1) (.node (10022067, 1) .nil .nil) (.node (10036963, 4) .nil .nil)) (.node (10041531, 1) (.node (10040035, 1) .nil .nil) (.node (10041907, 4) .nil .nil)))) (.node (10042059, 1) (.node (10042035, 1) (.node (10042033, 4) (.node (10042032, 8) .nil .nil) (.node (10042034, 2) .nil .nil)) (.node (10042054, 4) (.node (10042051, 4) .nil .nil) (.node (10042058, 8) .nil .nil))) (.node (10070820, 4) (.node (10068915, 1) (.node (10068912, 4) .nil .nil) (.node (10070798, 4) .nil .nil)) (.node (10071084, 4) (.node (10070822, 4) .nil .nil) (.node (10071098, 1) .nil .nil)))))

private def historyTree_24 : BinaryTree (ℕ × ℕ) :=
  (.node (10119875, 4) (.node (10107686, 3) (.node (10107107, 5) (.node (10105742, 8) (.node (10071218, 1) (.node (10071212, 5) .nil .nil) .nil) (.node (10105777, 4) .nil .nil)) (.node (10107659, 5) (.node (10107587, 4) .nil .nil) (.node (10107674, 9) .nil .nil))) (.node (10112616, 8) (.node (10107699, 1) (.node (10107697, 4) .nil .nil) (.node (10112611, 4) .nil .nil)) (.node (10118298, 8) (.node (10112617, 4) .nil .nil) (.node (10118299, 4) .nil .nil)))) (.node (10138185, 4) (.node (10137828, 12) (.node (10119971, 5) (.node (10119881, 4) .nil .nil) (.node (10120270, 1) .nil .nil)) (.node (10137996, 12) (.node (10137835, 1) .nil .nil) (.node (10138009, 4) .nil .nil))) (.node (10138392, 12) (.node (10138217, 5) (.node (10138212, 8) .nil .nil) (.node (10138220, 8) .nil .nil)) (.node (10142411, 1) (.node (10138416, 12) .nil .nil) (.node (10142601, 4) .nil .nil)))))

private def historyTree_25 : BinaryTree (ℕ × ℕ) :=
  (.node (10669627, 1) (.node (10170761, 4) (.node (10153113, 1) (.node (10144451, 4) (.node (10143950, 8) (.node (10142642, 8) (.node (10142640, 12) .nil .nil) .nil) (.node (10143980, 10) .nil .nil)) (.node (10144547, 5) (.node (10144457, 4) .nil .nil) (.node (10153066, 8) .nil .nil))) (.node (10163083, 4) (.node (10159819, 4) (.node (10153115, 1) .nil .nil) (.node (10159822, 1) .nil .nil)) (.node (10167835, 1) (.node (10167502, 1) .nil .nil) (.node (10167886, 1) .nil .nil)))) (.node (10203563, 1) (.node (10172652, 2) (.node (10170766, 1) (.node (10170763, 1) .nil .nil) (.node (10171147, 1) .nil .nil)) (.node (10194630, 4) (.node (10173210, 4) .nil .nil) (.node (10194633, 4) .nil .nil))) (.node (10203843, 4) (.node (10203825, 4) (.node (10203564, 5) .nil .nil) (.node (10203827, 1) .nil .nil)) (.node (10203850, 8) (.node (10203846, 4) .nil .nil) (.node (10669619, 4) .nil .nil))))) (.node (10727652, 12) (.node (10718444, 4) (.node (10696910, 1) (.node (10693868, 6) (.node (10693838, 8) .nil .nil) (.node (10695564, 8) .nil .nil)) (.node (10697498, 9) (.node (10696940, 4) .nil .nil) (.node (10697510, 2) .nil .nil))) (.node (10727603, 4) (.node (10718779, 1) (.node (10718771, 4) .nil .nil) (.node (10726459, 1) .nil .nil)) (.node (10727611, 1) (.node (10727608, 8) .nil .nil) (.node (10727651, 1) .nil .nil)))) (.node (10728216, 12) (.node (10727851, 1) (.node (10727833, 4) (.node (10727820, 12) .nil .nil) (.node (10727843, 5) .nil .nil)) (.node (10728032, 8) (.node (10727852, 15) .nil .nil) (.node (10728036, 8) .nil .nil))) (.node (10806074, 8) (.node (10806062, 8) (.node (10728240, 12) .nil .nil) (.node (10806072, 8) .nil .nil)) (.node (10806842, 8) (.node (10806840, 8) .nil .nil) (.node (10806843, 1) .nil .nil))))))

private def historyTree_26 : BinaryTree (ℕ × ℕ) :=
  (.node (11213210, 13) (.node (10924603, 1) (.node (10923065, 1) (.node (10897848, 8) (.node (10897838, 8) (.node (10806938, 4) .nil .nil) .nil) (.node (10897851, 1) .nil .nil)) (.node (10923163, 1) (.node (10923161, 1) .nil .nil) (.node (10924595, 4) .nil .nil))) (.node (11210417, 4) (.node (11210315, 1) (.node (10929378, 8) .nil .nil) (.node (11210318, 2) .nil .nil)) (.node (11213003, 4) (.node (11210419, 1) .nil .nil) (.node (11213006, 8) .nil .nil)))) (.node (11219342, 12) (.node (11216531, 4) (.node (11216460, 4) (.node (11216027, 4) .nil .nil) (.node (11216462, 4) .nil .nil)) (.node (11216588, 10) (.node (11216537, 1) .nil .nil) (.node (11219339, 5) .nil .nil))) (.node (11283662, 1) (.node (11219726, 4) (.node (11219723, 4) .nil .nil) (.node (11283635, 4) .nil .nil)) (.node (11284027, 1) (.node (11284019, 4) .nil .nil) (.node (11284166, 3) .nil .nil)))))

private def historyTree_27 : BinaryTree (ℕ × ℕ) :=
  (.node (11297582, 8) (.node (11287244, 2) (.node (11286841, 4) (.node (11286726, 8) (.node (11286707, 4) (.node (11286683, 1) .nil .nil) .nil) (.node (11286828, 8) .nil .nil)) (.node (11287099, 1) (.node (11287096, 8) .nil .nil) (.node (11287238, 3) .nil .nil))) (.node (11287330, 8) (.node (11287310, 12) (.node (11287307, 4) .nil .nil) (.node (11287322, 9) .nil .nil)) (.node (11287340, 5) (.node (11287334, 2) .nil .nil) (.node (11287345, 4) .nil .nil)))) (.node (11299526, 3) (.node (11298411, 1) (.node (11298408, 8) (.node (11297595, 1) .nil .nil) (.node (11298410, 8) .nil .nil)) (.node (11299022, 8) (.node (11298995, 4) .nil .nil) (.node (11299052, 3) .nil .nil))) (.node (11299610, 8) (.node (11299595, 4) (.node (11299532, 10) .nil .nil) (.node (11299598, 13) .nil .nil)) (.node (11299627, 1) (.node (11299622, 6) .nil .nil) (.node (11299628, 4) .nil .nil)))))

private def historyTree_28 : BinaryTree (ℕ × ℕ) :=
  (.node (11454896, 2) (.node (11316379, 1) (.node (11311878, 8) (.node (11311410, 8) (.node (11308748, 2) (.node (11308742, 2) (.node (11308268, 14) .nil .nil) .nil) (.node (11309678, 9) .nil .nil)) (.node (11311694, 2) (.node (11311418, 13) .nil .nil) (.node (11311716, 4) .nil .nil))) (.node (11311923, 1) (.node (11311910, 2) (.node (11311908, 8) .nil .nil) (.node (11311921, 4) .nil .nil)) (.node (11316281, 1) (.node (11316280, 8) .nil .nil) (.node (11316377, 1) .nil .nil)))) (.node (11322938, 9) (.node (11318193, 4) (.node (11317819, 1) (.node (11317811, 4) .nil .nil) (.node (11318075, 1) .nil .nil)) (.node (11322924, 8) (.node (11318194, 2) .nil .nil) (.node (11322926, 8) .nil .nil))) (.node (11324462, 13) (.node (11323691, 1) (.node (11322939, 1) .nil .nil) (.node (11323982, 1) .nil .nil)) (.node (11454124, 10) (.node (11324474, 12) .nil .nil) (.node (11454867, 4) .nil .nil))))) (.node (11582259, 1) (.node (11581646, 8) (.node (11562211, 4) (.node (11562168, 8) (.node (11454898, 2) .nil .nil) (.node (11562171, 1) .nil .nil)) (.node (11580216, 8) (.node (11580110, 8) .nil .nil) (.node (11580302, 8) .nil .nil))) (.node (11582233, 4) (.node (11582222, 9) (.node (11581676, 7) .nil .nil) (.node (11582232, 8) .nil .nil)) (.node (11582246, 4) (.node (11582244, 4) .nil .nil) (.node (11582257, 4) .nil .nil)))) (.node (11592883, 4) (.node (11592475, 4) (.node (11592398, 1) (.node (11592300, 8) .nil .nil) (.node (11592474, 8) .nil .nil)) (.node (11592626, 2) (.node (11592625, 4) .nil .nil) (.node (11592627, 1) .nil .nil))) (.node (11593955, 1) (.node (11592934, 4) (.node (11592910, 8) .nil .nil) (.node (11593931, 1) .nil .nil)) (.node (11594520, 8) (.node (11593964, 11) .nil .nil) (.node (11594521, 4) .nil .nil))))))

private def historyTree_29 : BinaryTree (ℕ × ℕ) :=
  (.node (11635899, 1) (.node (11594907, 1) (.node (11594859, 1) (.node (11594811, 1) (.node (11594810, 1) (.node (11594798, 8) .nil .nil) .nil) (.node (11594856, 8) .nil .nil)) (.node (11594905, 1) (.node (11594891, 1) .nil .nil) (.node (11594906, 2) .nil .nil))) (.node (11594950, 1) (.node (11594928, 12) (.node (11594915, 4) .nil .nil) (.node (11594930, 12) .nil .nil)) (.node (11614394, 8) (.node (11594956, 1) .nil .nil) (.node (11635891, 4) .nil .nil)))) (.node (11641659, 1) (.node (11639211, 1) (.node (11635948, 4) (.node (11635939, 4) .nil .nil) (.node (11639203, 4) .nil .nil)) (.node (11641550, 1) (.node (11639212, 5) .nil .nil) (.node (11641656, 8) .nil .nil))) (.node (11641779, 1) (.node (11641777, 4) (.node (11641776, 12) .nil .nil) (.node (11641778, 2) .nil .nil)) (.node (11643672, 8) (.node (11643662, 4) .nil .nil) (.node (11643673, 4) .nil .nil)))))

private def historyTree_30 : BinaryTree (ℕ × ℕ) :=
  (.node (11644082, 1) (.node (11643963, 1) (.node (11643950, 1) (.node (11643699, 1) (.node (11643697, 4) (.node (11643686, 4) .nil .nil) .nil) (.node (11643948, 4) .nil .nil)) (.node (11643961, 1) (.node (11643960, 4) .nil .nil) (.node (11643962, 1) .nil .nil))) (.node (11644011, 1) (.node (11644008, 8) (.node (11644003, 1) .nil .nil) (.node (11644010, 8) .nil .nil)) (.node (11644058, 2) (.node (11644057, 1) .nil .nil) (.node (11644076, 5) .nil .nil)))) (.node (11680523, 5) (.node (11678606, 9) (.node (11644108, 1) (.node (11644102, 1) .nil .nil) (.node (11676899, 5) .nil .nil)) (.node (11678642, 2) (.node (11678641, 4) .nil .nil) (.node (11678643, 1) .nil .nil))) (.node (11680538, 13) (.node (11680536, 8) (.node (11680526, 3) .nil .nil) (.node (11680537, 4) .nil .nil)) (.node (11680561, 4) (.node (11680550, 1) .nil .nil) (.node (11684280, 8) .nil .nil)))))

private def historyTree_31 : BinaryTree (ℕ × ℕ) :=
  (.node (11715465, 4) (.node (11693209, 1) (.node (11691242, 8) (.node (11690419, 4) (.node (11690220, 8) (.node (11685091, 4) (.node (11685090, 8) .nil .nil) .nil) (.node (11690222, 8) .nil .nil)) (.node (11691234, 8) (.node (11691211, 4) .nil .nil) (.node (11691240, 8) .nil .nil))) (.node (11692465, 1) (.node (11692345, 4) (.node (11691243, 1) .nil .nil) (.node (11692434, 2) .nil .nil)) (.node (11693203, 1) (.node (11693083, 1) .nil .nil) (.node (11693208, 2) .nil .nil)))) (.node (11710873, 4) (.node (11710691, 1) (.node (11693260, 1) (.node (11693254, 1) .nil .nil) (.node (11701955, 4) .nil .nil)) (.node (11710699, 1) (.node (11710692, 12) .nil .nil) (.node (11710860, 12) .nil .nil))) (.node (11711084, 13) (.node (11711076, 8) (.node (11711049, 4) .nil .nil) (.node (11711081, 5) .nil .nil)) (.node (11711280, 12) (.node (11711256, 12) .nil .nil) (.node (11715299, 4) .nil .nil))))) (.node (11717030, 2) (.node (11716268, 10) (.node (11715504, 12) (.node (11715474, 8) (.node (11715467, 1) .nil .nil) (.node (11715491, 4) .nil .nil)) (.node (11716236, 8) (.node (11715506, 9) .nil .nil) (.node (11716238, 8) .nil .nil))) (.node (11716814, 9) (.node (11716274, 6) (.node (11716273, 4) .nil .nil) (.node (11716275, 1) .nil .nil)) (.node (11717011, 4) (.node (11716844, 10) .nil .nil) (.node (11717028, 8) .nil .nil)))) (.node (11717868, 2) (.node (11717730, 8) (.node (11717321, 4) (.node (11717315, 4) .nil .nil) (.node (11717411, 5) .nil .nil)) (.node (11717826, 8) (.node (11717731, 4) .nil .nil) (.node (11717827, 4) .nil .nil))) (.node (11723698, 2) (.node (11718345, 4) (.node (11718342, 4) .nil .nil) (.node (11723697, 4) .nil .nil)) (.node (11725931, 1) (.node (11725930, 8) .nil .nil) (.node (11737243, 4) .nil .nil))))))

private def historyTree_32 : BinaryTree (ℕ × ℕ) :=
  (.node (11776617, 1) (.node (11745702, 4) (.node (11743416, 8) (.node (11737324, 6) (.node (11737320, 8) (.node (11737315, 4) (.node (11737275, 1) .nil .nil) .nil) (.node (11737323, 1) .nil .nil)) (.node (11741496, 8) (.node (11740332, 4) .nil .nil) (.node (11743411, 1) .nil .nil))) (.node (11743467, 1) (.node (11743419, 1) (.node (11743418, 8) .nil .nil) (.node (11743466, 8) .nil .nil)) (.node (11745486, 1) (.node (11743947, 4) .nil .nil) (.node (11745699, 4) .nil .nil)))) (.node (11774745, 4) (.node (11767352, 8) (.node (11767011, 4) (.node (11746074, 12) .nil .nil) (.node (11767020, 6) .nil .nil)) (.node (11767494, 6) (.node (11767355, 1) .nil .nil) (.node (11767497, 4) .nil .nil))) (.node (11776428, 15) (.node (11776419, 4) (.node (11774769, 4) .nil .nil) (.node (11776427, 1) .nil .nil)) (.node (11776571, 1) (.node (11776563, 4) .nil .nil) (.node (11776612, 8) .nil .nil))))) (.node (12119194, 2) (.node (12111561, 4) (.node (11776710, 4) (.node (11776691, 1) (.node (11776689, 4) .nil .nil) (.node (11776707, 4) .nil .nil)) (.node (11776716, 2) (.node (11776713, 4) .nil .nil) (.node (12111419, 1) .nil .nil))) (.node (12119144, 8) (.node (12116913, 4) (.node (12116795, 1) .nil .nil) (.node (12119097, 1) .nil .nil)) (.node (12119147, 1) (.node (12119146, 8) .nil .nil) (.node (12119193, 1) .nil .nil)))) (.node (12258875, 1) (.node (12239795, 1) (.node (12239793, 4) (.node (12119195, 1) .nil .nil) (.node (12239794, 2) .nil .nil)) (.node (12258224, 8) (.node (12258104, 8) .nil .nil) (.node (12258865, 4) .nil .nil))) (.node (12259017, 4) (.node (12259011, 4) (.node (12258891, 1) .nil .nil) (.node (12259014, 4) .nil .nil)) (.node (12261579, 4) (.node (12259020, 10) .nil .nil) (.node (12261582, 9) .nil .nil))))))

private def historyTree_33 : BinaryTree (ℕ × ℕ) :=
  (.node (12267918, 12) (.node (12265115, 1) (.node (12262090, 8) (.node (12262067, 1) (.node (12262065, 4) (.node (12261947, 1) (.node (12261939, 4) .nil .nil) .nil) (.node (12262066, 2) .nil .nil)) (.node (12262086, 4) (.node (12262083, 4) .nil .nil) (.node (12262089, 4) .nil .nil))) (.node (12264974, 8) (.node (12262092, 2) (.node (12262091, 1) .nil .nil) (.node (12264603, 4) .nil .nil)) (.node (12265107, 4) (.node (12265038, 4) .nil .nil) (.node (12265113, 1) .nil .nil)))) (.node (12266554, 1) (.node (12266265, 4) (.node (12265161, 5) (.node (12265153, 4) .nil .nil) (.node (12266264, 8) .nil .nil)) (.node (12266291, 1) (.node (12266289, 4) .nil .nil) (.node (12266553, 1) .nil .nil))) (.node (12266603, 1) (.node (12266600, 8) (.node (12266555, 1) .nil .nil) (.node (12266602, 8) .nil .nil)) (.node (12266700, 1) (.node (12266668, 5) .nil .nil) (.node (12267915, 5) .nil .nil))))) (.node (12772274, 2) (.node (12766435, 1) (.node (12694252, 2) (.node (12268302, 4) (.node (12268299, 4) .nil .nil) (.node (12694243, 4) .nil .nil)) (.node (12766011, 1) (.node (12694414, 1) .nil .nil) (.node (12766411, 1) .nil .nil))) (.node (12772236, 8) (.node (12766779, 1) (.node (12766438, 4) .nil .nil) (.node (12772155, 1) .nil .nil)) (.node (12772272, 8) (.node (12772238, 8) .nil .nil) (.node (12772273, 4) .nil .nil)))) (.node (12774507, 1) (.node (12774499, 1) (.node (12774456, 8) (.node (12774158, 8) .nil .nil) (.node (12774459, 1) .nil .nil)) (.node (12774504, 8) (.node (12774502, 2) .nil .nil) (.node (12774506, 8) .nil .nil))) (.node (12774598, 1) (.node (12774553, 1) (.node (12774546, 2) .nil .nil) (.node (12774554, 2) .nil .nil)) (.node (12814771, 4) (.node (12774604, 1) .nil .nil) (.node (12815160, 8) .nil .nil))))))

private def historyTree_34 : BinaryTree (ℕ × ℕ) :=
  (.node (12823654, 2) (.node (12821388, 8) (.node (12817102, 9) (.node (12816073, 4) (.node (12816070, 4) (.node (12815470, 8) .nil .nil) .nil) (.node (12816076, 10) .nil .nil)) (.node (12817306, 13) (.node (12817211, 1) .nil .nil) (.node (12821292, 8) .nil .nil))) (.node (12823310, 2) (.node (12821425, 4) (.node (12821424, 8) .nil .nil) (.node (12821427, 1) .nil .nil)) (.node (12823596, 8) (.node (12823334, 10) .nil .nil) (.node (12823651, 1) .nil .nil)))) (.node (12825004, 14) (.node (12824763, 1) (.node (12823694, 8) (.node (12823692, 8) .nil .nil) (.node (12823750, 1) .nil .nil)) (.node (12824812, 14) (.node (12824808, 8) .nil .nil) (.node (12824995, 5) .nil .nil))) (.node (12825196, 9) (.node (12825188, 8) (.node (12825132, 8) .nil .nil) (.node (12825193, 5) .nil .nil)) (.node (12825282, 8) (.node (12825230, 8) .nil .nil) (.node (12825283, 4) .nil .nil)))))

private def historyTree_35 : BinaryTree (ℕ × ℕ) :=
  (.node (12990691, 4) (.node (12988099, 4) (.node (12986092, 4) (.node (12825392, 12) (.node (12825368, 12) (.node (12825291, 1) .nil .nil) .nil) (.node (12903147, 1) .nil .nil)) (.node (12987628, 6) (.node (12987619, 5) .nil .nil) (.node (12988098, 8) .nil .nil))) (.node (12989134, 1) (.node (12988105, 4) (.node (12988102, 5) .nil .nil) (.node (12988108, 8) .nil .nil)) (.node (12989326, 1) (.node (12989164, 6) .nil .nil) (.node (12989362, 13) .nil .nil)))) (.node (12991276, 4) (.node (12991170, 8) (.node (12990700, 3) (.node (12990696, 8) .nil .nil) (.node (12991026, 8) .nil .nil)) (.node (12991180, 4) (.node (12991174, 4) .nil .nil) (.node (12991258, 9) .nil .nil))) (.node (13002418, 12) (.node (13002412, 5) (.node (13002382, 8) .nil .nil) (.node (13002416, 12) .nil .nil)) (.node (13012195, 5) (.node (13011768, 8) .nil .nil) (.node (13012204, 6) .nil .nil)))))

private def historyTree_36 : BinaryTree (ℕ × ℕ) :=
  (.node (13153164, 8) (.node (13021420, 5) (.node (13020314, 2) (.node (13020218, 8) (.node (13012681, 4) (.node (13012678, 5) (.node (13012675, 4) .nil .nil) .nil) (.node (13012684, 8) .nil .nil)) (.node (13020262, 2) (.node (13020259, 1) .nil .nil) (.node (13020306, 2) .nil .nil))) (.node (13021368, 8) (.node (13020364, 1) (.node (13020358, 1) .nil .nil) (.node (13021362, 8) .nil .nil)) (.node (13021412, 4) (.node (13021410, 10) .nil .nil) (.node (13021416, 8) .nil .nil)))) (.node (13021874, 2) (.node (13021612, 15) (.node (13021603, 5) (.node (13021580, 8) .nil .nil) (.node (13021611, 1) .nil .nil)) (.node (13021801, 5) (.node (13021796, 8) .nil .nil) (.node (13021872, 8) .nil .nil))) (.node (13024026, 4) (.node (13021976, 12) (.node (13021896, 8) .nil .nil) (.node (13022000, 12) .nil .nil)) (.node (13036721, 4) (.node (13024038, 2) .nil .nil) (.node (13036723, 1) .nil .nil))))) (.node (13167768, 1) (.node (13167662, 9) (.node (13160134, 4) (.node (13159992, 8) (.node (13153166, 8) .nil .nil) (.node (13159995, 1) .nil .nil)) (.node (13160140, 2) (.node (13160137, 4) .nil .nil) (.node (13167660, 8) .nil .nil))) (.node (13167718, 2) (.node (13167673, 1) (.node (13167672, 8) .nil .nil) (.node (13167715, 1) .nil .nil)) (.node (13167722, 8) (.node (13167720, 8) .nil .nil) (.node (13167723, 1) .nil .nil)))) (.node (13206459, 1) (.node (13183788, 8) (.node (13182691, 4) (.node (13167814, 1) .nil .nil) (.node (13182700, 2) .nil .nil)) (.node (13185934, 4) (.node (13185931, 5) .nil .nil) (.node (13206451, 4) .nil .nil))) (.node (13210531, 5) (.node (13210414, 1) (.node (13207246, 4) .nil .nil) (.node (13210507, 4) .nil .nil)) (.node (13210540, 7) (.node (13210539, 1) .nil .nil) (.node (13214950, 5) .nil .nil))))))

private def historyTree_37 : BinaryTree (ℕ × ℕ) :=
  (.node (13289062, 4) (.node (13258290, 8) (.node (13218404, 8) (.node (13218380, 8) (.node (13217900, 12) (.node (13215428, 8) .nil .nil) .nil) (.node (13218401, 4) .nil .nil)) (.node (13218608, 4) (.node (13218584, 12) .nil .nil) (.node (13253390, 2) .nil .nil))) (.node (13288339, 4) (.node (13288332, 2) (.node (13258291, 4) .nil .nil) (.node (13288338, 8) .nil .nil)) (.node (13289010, 8) (.node (13288364, 10) .nil .nil) (.node (13289011, 4) .nil .nil)))) (.node (13290594, 8) (.node (13289894, 2) (.node (13289875, 5) (.node (13289766, 8) .nil .nil) (.node (13289892, 8) .nil .nil)) (.node (13289906, 2) (.node (13289904, 2) .nil .nil) (.node (13289907, 1) .nil .nil))) (.node (13306766, 8) (.node (13290690, 8) (.node (13290595, 4) .nil .nil) (.node (13290691, 4) .nil .nil)) (.node (13307436, 8) (.node (13307430, 8) .nil .nil) (.node (13307467, 1) .nil .nil)))))

private def historyTree_38 : BinaryTree (ℕ × ℕ) :=
  (.node (13313614, 4) (.node (13310662, 4) (.node (13310515, 4) (.node (13307592, 4) (.node (13307587, 4) (.node (13307586, 8) .nil .nil) .nil) (.node (13307595, 1) .nil .nil)) (.node (13310641, 4) (.node (13310523, 1) .nil .nil) (.node (13310643, 1) .nil .nil))) (.node (13312824, 8) (.node (13310666, 8) (.node (13310665, 4) .nil .nil) (.node (13310668, 2) .nil .nil)) (.node (13312945, 4) (.node (13312827, 1) .nil .nil) (.node (13312947, 1) .nil .nil)))) (.node (13316491, 4) (.node (13314854, 10) (.node (13313689, 1) (.node (13313683, 4) .nil .nil) (.node (13314830, 3) .nil .nil)) (.node (13315214, 8) (.node (13315212, 8) .nil .nil) (.node (13315782, 4) .nil .nil))) (.node (13317041, 4) (.node (13316875, 4) (.node (13316494, 4) .nil .nil) (.node (13316878, 4) .nil .nil)) (.node (13318380, 2) (.node (13318371, 4) .nil .nil) (.node (13318938, 12) .nil .nil)))))

private def historyTree_39 : BinaryTree (ℕ × ℕ) :=
  (.node (13419212, 8) (.node (13381324, 8) (.node (13349656, 4) (.node (13349292, 7) (.node (13340361, 4) (.node (13340358, 4) (.node (13339875, 4) .nil .nil) .nil) (.node (13349291, 1) .nil .nil)) (.node (13349481, 4) (.node (13349476, 8) .nil .nil) (.node (13349484, 4) .nil .nil))) (.node (13381176, 8) (.node (13380812, 4) (.node (13349680, 12) .nil .nil) (.node (13380814, 2) .nil .nil)) (.node (13381318, 4) (.node (13381296, 8) .nil .nil) (.node (13381321, 4) .nil .nil)))) (.node (13394830, 13) (.node (13384392, 8) (.node (13384370, 2) (.node (13384368, 8) .nil .nil) (.node (13384386, 8) .nil .nil)) (.node (13394638, 9) (.node (13394542, 8) .nil .nil) (.node (13394668, 15) .nil .nil))) (.node (13394866, 8) (.node (13394860, 11) (.node (13394851, 1) .nil .nil) (.node (13394865, 4) .nil .nil)) (.node (13411555, 1) (.node (13406898, 8) .nil .nil) (.node (13415148, 2) .nil .nil))))) (.node (13513650, 2) (.node (13428366, 5) (.node (13419435, 1) (.node (13419243, 1) (.node (13419235, 4) .nil .nil) (.node (13419244, 14) .nil .nil)) (.node (13421358, 8) (.node (13419436, 5) .nil .nil) (.node (13427512, 8) .nil .nil))) (.node (13511916, 2) (.node (13429866, 8) (.node (13428378, 12) .nil .nil) (.node (13429867, 1) .nil .nil)) (.node (13513614, 9) (.node (13512390, 4) .nil .nil) (.node (13513649, 4) .nil .nil)))) (.node (13515558, 14) (.node (13515462, 4) (.node (13514988, 7) (.node (13514979, 5) .nil .nil) (.node (13515458, 8) .nil .nil)) (.node (13515545, 4) (.node (13515468, 4) .nil .nil) (.node (13515546, 13) .nil .nil))) (.node (13527468, 4) (.node (13527275, 1) (.node (13527267, 4) .nil .nil) (.node (13527467, 1) .nil .nil)) (.node (13544646, 1) (.node (13544550, 2) .nil .nil) (.node (13545881, 4) .nil .nil))))))

private def historyTree_40 : BinaryTree (ℕ × ℕ) :=
  (.node (13552410, 12) (.node (13552036, 8) (.node (13551283, 1) (.node (13551281, 4) (.node (13551280, 12) (.node (13551276, 15) .nil .nil) .nil) (.node (13551282, 12) .nil .nil)) (.node (13551852, 7) (.node (13551822, 9) .nil .nil) (.node (13552019, 4) .nil .nil))) (.node (13552326, 3) (.node (13552050, 2) (.node (13552038, 2) .nil .nil) (.node (13552323, 4) .nil .nil)) (.node (13552332, 10) (.node (13552329, 5) .nil .nil) (.node (13552398, 13) .nil .nil)))) (.node (14863931, 1) (.node (13552433, 4) (.node (13552427, 1) (.node (13552422, 6) .nil .nil) (.node (13552428, 4) .nil .nil)) (.node (14839011, 4) (.node (13552738, 8) .nil .nil) (.node (14839020, 2) .nil .nil))) (.node (14871658, 8) (.node (14871310, 8) (.node (14864070, 4) .nil .nil) (.node (14871656, 8) .nil .nil)) (.node (14871705, 1) (.node (14871659, 1) .nil .nil) (.node (14871706, 2) .nil .nil)))))

private def historyTree_41 : BinaryTree (ℕ × ℕ) :=
  (.node (14913219, 4) (.node (14891244, 6) (.node (14888649, 4) (.node (14883762, 8) (.node (14883564, 6) (.node (14871756, 1) .nil .nil) .nil) (.node (14888646, 4) .nil .nil)) (.node (14891214, 8) (.node (14888652, 10) .nil .nil) (.node (14891235, 4) .nil .nil))) (.node (14912739, 1) (.node (14891802, 12) (.node (14891718, 2) .nil .nil) (.node (14891814, 6) .nil .nil)) (.node (14913075, 4) (.node (14912748, 2) .nil .nil) (.node (14913083, 1) .nil .nil)))) (.node (14920906, 2) (.node (14920750, 8) (.node (14913225, 4) (.node (14913222, 4) .nil .nil) (.node (14918451, 4) .nil .nil)) (.node (14920811, 1) (.node (14920808, 4) .nil .nil) (.node (14920905, 1) .nil .nil))) (.node (14922137, 4) (.node (14921956, 12) (.node (14921915, 1) .nil .nil) (.node (14921964, 5) .nil .nil)) (.node (14922155, 1) (.node (14922147, 5) .nil .nil) (.node (14922156, 15) .nil .nil)))))

private def historyTree_42 : BinaryTree (ℕ × ℕ) :=
  (.node (15117414, 2) (.node (15088332, 4) (.node (15001230, 8) (.node (14988174, 9) (.node (14922520, 4) (.node (14922348, 13) (.node (14922345, 5) .nil .nil) .nil) (.node (14922544, 12) .nil .nil)) (.node (14995144, 8) (.node (14988210, 12) .nil .nil) (.node (15001228, 8) .nil .nil))) (.node (15087843, 4) (.node (15001264, 8) (.node (15001260, 14) .nil .nil) (.node (15001266, 12) .nil .nil)) (.node (15088322, 8) (.node (15087852, 2) .nil .nil) (.node (15088326, 4) .nil .nil)))) (.node (15109826, 8) (.node (15109347, 4) (.node (15088419, 4) (.node (15088410, 13) .nil .nil) (.node (15088428, 10) .nil .nil)) (.node (15109688, 8) (.node (15109356, 2) .nil .nil) (.node (15109808, 8) .nil .nil))) (.node (15112880, 8) (.node (15109833, 4) (.node (15109830, 4) .nil .nil) (.node (15109836, 10) .nil .nil)) (.node (15112904, 8) (.node (15112882, 2) .nil .nil) (.node (15117411, 1) .nil .nil))))) (.node (15262523, 1) (.node (15119026, 2) (.node (15118562, 2) (.node (15117510, 1) (.node (15117466, 2) .nil .nil) (.node (15117516, 1) .nil .nil)) (.node (15118572, 1) (.node (15118568, 8) .nil .nil) (.node (15119024, 8) .nil .nil))) (.node (15256803, 1) (.node (15256371, 4) (.node (15119048, 8) .nil .nil) (.node (15256379, 1) .nil .nil)) (.node (15257286, 4) (.node (15257147, 1) .nil .nil) (.node (15257289, 4) .nil .nil)))) (.node (15264920, 1) (.node (15264867, 1) (.node (15264814, 9) (.node (15264812, 8) .nil .nil) (.node (15264825, 1) .nil .nil)) (.node (15264872, 8) (.node (15264870, 2) .nil .nil) (.node (15264875, 1) .nil .nil))) (.node (15385491, 4) (.node (15264972, 1) (.node (15264966, 1) .nil .nil) (.node (15385490, 8) .nil .nil)) (.node (15386162, 8) (.node (15385516, 10) .nil .nil) (.node (15386163, 4) .nil .nil))))))

private def historyTree_43 : BinaryTree (ℕ × ℕ) :=
  (.node (15411982, 2) (.node (15404739, 4) (.node (15387843, 4) (.node (15387059, 1) (.node (15387044, 8) (.node (15387027, 5) (.node (15386918, 8) .nil .nil) .nil) (.node (15387046, 2) .nil .nil)) (.node (15387747, 4) (.node (15387746, 8) .nil .nil) (.node (15387842, 8) .nil .nil))) (.node (15403955, 1) (.node (15403916, 8) (.node (15403827, 4) .nil .nil) (.node (15403953, 4) .nil .nil)) (.node (15404686, 8) (.node (15404582, 8) .nil .nil) (.node (15404738, 8) .nil .nil)))) (.node (15407660, 8) (.node (15404747, 1) (.node (15404744, 4) (.node (15404742, 4) .nil .nil) (.node (15404745, 4) .nil .nil)) (.node (15407310, 8) (.node (15404748, 2) .nil .nil) (.node (15407514, 9) .nil .nil))) (.node (15407819, 1) (.node (15407811, 4) (.node (15407810, 8) .nil .nil) (.node (15407818, 8) .nil .nil)) (.node (15410097, 4) (.node (15409979, 1) .nil .nil) (.node (15410099, 1) .nil .nil))))) (.node (15481145, 4) (.node (15477987, 4) (.node (15413643, 5) (.node (15412364, 8) (.node (15412006, 10) .nil .nil) (.node (15412366, 8) .nil .nil)) (.node (15413834, 8) (.node (15413646, 8) .nil .nil) (.node (15413907, 4) .nil .nil))) (.node (15481030, 4) (.node (15478467, 4) (.node (15478331, 1) .nil .nil) (.node (15478473, 5) .nil .nil)) (.node (15481132, 8) (.node (15481068, 14) .nil .nil) (.node (15481139, 4) .nil .nil)))) (.node (15491884, 8) (.node (15481638, 14) (.node (15481614, 8) (.node (15481394, 8) .nil .nil) (.node (15481626, 9) .nil .nil)) (.node (15481649, 4) (.node (15481640, 8) .nil .nil) (.node (15481651, 1) .nil .nil))) (.node (15492712, 8) (.node (15491896, 8) (.node (15491886, 8) .nil .nil) (.node (15491899, 1) .nil .nil)) (.node (15492715, 1) (.node (15492714, 8) .nil .nil) (.node (15493326, 9) .nil .nil))))))

private def historyTree_44 : BinaryTree (ℕ × ℕ) :=
  (.node (15510586, 8) (.node (15503042, 8) (.node (15493926, 6) (.node (15493899, 1) (.node (15493833, 5) (.node (15493830, 3) (.node (15493827, 4) .nil .nil) .nil) (.node (15493836, 10) .nil .nil)) (.node (15493912, 8) (.node (15493902, 15) .nil .nil) (.node (15493914, 13) .nil .nil))) (.node (15493939, 1) (.node (15493932, 4) (.node (15493931, 1) .nil .nil) (.node (15493937, 4) .nil .nil)) (.node (15502563, 4) (.node (15502136, 8) .nil .nil) (.node (15502572, 6) .nil .nil)))) (.node (15506020, 4) (.node (15503982, 8) (.node (15503046, 5) (.node (15503043, 4) .nil .nil) (.node (15503049, 4) .nil .nil)) (.node (15505722, 13) (.node (15505467, 5) .nil .nil) (.node (15505998, 2) .nil .nil))) (.node (15506214, 3) (.node (15506182, 8) (.node (15506028, 2) .nil .nil) (.node (15506212, 8) .nil .nil)) (.node (15506227, 1) (.node (15506225, 4) .nil .nil) (.node (15508400, 8) .nil .nil))))) (.node (15512169, 5) (.node (15511778, 10) (.node (15510682, 2) (.node (15510630, 2) (.node (15510627, 1) .nil .nil) (.node (15510674, 2) .nil .nil)) (.node (15510732, 1) (.node (15510726, 1) .nil .nil) (.node (15511736, 8) .nil .nil))) (.node (15511971, 5) (.node (15511784, 8) (.node (15511780, 4) .nil .nil) (.node (15511788, 5) .nil .nil)) (.node (15511980, 14) (.node (15511979, 1) .nil .nil) (.node (15512164, 8) .nil .nil)))) (.node (15517240, 8) (.node (15512344, 12) (.node (15512242, 2) (.node (15512240, 8) .nil .nil) (.node (15512264, 8) .nil .nil)) (.node (15517228, 8) (.node (15512368, 12) .nil .nil) (.node (15517230, 8) .nil .nil))) (.node (15518778, 12) (.node (15517243, 1) (.node (15517242, 9) .nil .nil) (.node (15518766, 13) .nil .nil)) (.node (15527019, 1) (.node (15527018, 8) .nil .nil) (.node (15648433, 4) .nil .nil))))))

/-- Definition 11 and Section 6.2: the supplied twelve-symbol history graph, stored in a balanced tree for kernel evaluation. -/
def historyGraph : HistoryGraph :=
  ⟨(.node (10019726, 8) (.node (3814322, 2) (.node (2898491, 1) (.node (1749227, 1) (.node (968883, 4) (.node (932646, 10) historyTree_0 historyTree_1) historyTree_2) (.node (2412090, 8) (.node (1764458, 8) historyTree_3 historyTree_4) historyTree_5)) (.node (3337322, 8) (.node (3064718, 8) (.node (2935986, 8) historyTree_6 historyTree_7) historyTree_8) (.node (3722811, 1) (.node (3386470, 2) historyTree_9 historyTree_10) historyTree_11))) (.node (6876312, 1) (.node (5123788, 10) (.node (3873474, 8) (.node (3851954, 12) historyTree_12 historyTree_13) historyTree_14) (.node (6524610, 8) (.node (5157552, 8) historyTree_15 historyTree_16) historyTree_17)) (.node (9222950, 14) (.node (7058028, 5) (.node (7016011, 1) historyTree_18 historyTree_19) historyTree_20) (.node (9357746, 2) historyTree_21 historyTree_22)))) (.node (12815467, 4) (.node (11594545, 4) (.node (10806926, 8) (.node (10142627, 4) (.node (10071099, 1) historyTree_23 historyTree_24) historyTree_25) (.node (11299633, 4) (.node (11284172, 10) historyTree_26 historyTree_27) historyTree_28)) (.node (11737267, 4) (.node (11684283, 1) (.node (11643684, 4) historyTree_29 historyTree_30) historyTree_31) (.node (12261786, 13) historyTree_32 historyTree_33))) (.node (13551246, 8) (.node (13215305, 4) (.node (13012674, 8) (.node (12825290, 8) historyTree_34 historyTree_35) historyTree_36) (.node (13318950, 2) (.node (13307534, 8) historyTree_37 historyTree_38) historyTree_39)) (.node (15386214, 4) (.node (14922340, 8) (.node (14871750, 1) historyTree_40 historyTree_41) historyTree_42) (.node (15493356, 15) historyTree_43 historyTree_44)))))⟩


private def stateWordsPart0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0x11ff645011fd645011f763c011d3769011c86a40112e76901111088010e05bf007f857d007f821e007f8088006d581b006d5679006876a4005f7821005f767f005c76a4005404920054038b0054001a005394900053938800513490004844690043163c00345679003036a40026867f00200645001f963c001ca6a40016c0eb else 0x15f567f0159a1af0153f4920153f38b0153f01a0153c4920153c38b0153c01a0153749001537388015370170151c4920151c38b0151b4920151b38b015114900151048f01510387014db08801417769014176ec013ab3580139d31e0139b7690139b3520136135201344679013026a40126767f0126467f0125881b01258679) else (if i < 3 then 0x218c7290218c368021724bf0216e4be0216c4bd0214c5370213b1390210548a021050b8020a9765020981920207603602070032020640d0020476750203b5370203065e017f757d017f7455017f721e017f708801702579017024510170221a016d481b016d46790161f5d70161f23a016101af015f6821015f667f015f5821 else 0x23d61a1023ce3ef023a53cb02345099023410870233c0840233a08302329178023030d2022d535d022680a20225257c0225221d022520870224c5770224c2180224c0840224857602248217022480830220004f021f939b021f9042021e13cb021e1153021e10e5021e10cd021ca0d2021c70c0021b52940219a7d902194553)) else (if i < 6 then (if i < 5 then 0x25e244e025e2083025d4258025d4170025d10cd025c70d2025551d3025403dd02540160025393d102539159025253cb02525153025133d10250c129024ec3cb024c148a024c1383024c10b8024a065e0248435c02462729024310420242f4910242f0190242b48b0242b0120242748a02427011024203cc02420154023f17db else 0x40840710407a05f040740360405f3ab0405f0c0040395370302f65e040122490400776904001716027f87b3027f86c0027f832d027ca068027b70560275f35d026d558d026d5099026cd084026cb083026bc178026870d20268382b0264623c025f7596025f70a2025f1459025f108f025ea454025ea087025e544f025e5084) else (if i < 7 then 0x318a36804181716041704bf041641b90414a537041393cc04139139031353cb0412e3d10412e12e0411f39b0411132d030f708f040f608f040f0085040e9016040e6682040e072f040c0391040c011f040b9428040b9249040b2445040af769040a8765030a47290409d8200409d67e0409c8200409c67e0409917704096192 else 0x424e21d0424e0870424a5770424a2180424a08404247576042472170424708304244578042442190324457803244219042180710420a05f041ff04f041fd04e041f739b041f7042031df3cb031df153031df0e5031df0cd041d33d1041d30e0041d3001041cd0d0041c80d2041c50c0041b32940419b7db041925530318a729)))

private def stateWordsPart1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then (if i < 9 then 0x42d13590429a644032996450429763c0329763c04294511042941c5042837690427c5bf0326f22b0326f095042670a2042640a10325d5830325d2240325d08f0425c5830425c2240425c08f0425858d04258417042580990425057c0425021d042500870424f57d0424f21e0424f0880324f57d0324f21e0324f0880424e57c else 0x439139b0439112e0438c370043797690437438c043703610336a8210336a67f043614fb0435a1af0334808f0434708f043440990433f0870433e0880433d0870433b084043390830432617703326177043204300432016f033123cb033123a7033120cd043050d0043020d2042f0644032f0644042ef644032ee63c032d635e) else (if i < 11 then 0x443c6a60343c6a60442d4920442d01a0442c4910442c0190442948b044290120442648a044260110441f3cc0441f154044173d10441715904414374043ef7db043de6e2043d11a0033cf679043cc3ef043c2403043c2257033c2403033c2257043ae769043ab59a043ab563033a33cb033a31530439d4a30439b4fb0439b3d1 else 0x451c3dd0451c1600451b3dc0451b15f045113d1045103d0045101580450b12904508128045051af035051af044f039b034eb3cb044db32d034d301a034d2017034c2492034c238b044b7004034af459044ae459044a84500349f65e0448b1b20447e6ec034617290445e67e0445d67e04449644044486440444518004443180)) else (if i < 14 then (if i < 13 then 0x45e144e045e1083045de085045d2258045d2170035cf0cd045c80d0045a4579045a4451045a421a0459a72f045918200459167e045908200459067e045772490356f5270356f22b0356d5270356d22b045531d3035526a40354b1530453f3dd0453f1600453c3dc0453c15f045373d104537159035233cb03523153035230e5 else 0x46d4099046cf087046ce088046cc084046ca083046b7177036b7177046b1536046b116f046890d00468282b046536a6036516a40461f7d70361b7290461072f045f6596045f60a2045f5595045f50a1035f0459035f008f045ef459045ef08f045e8454045e8087045e7455045e7088045e6454045e6087045e344f045e3084) else (if i < 15 then 0x376035e0475b3570475a359047593570475176904751352037467740473567e0373567e0373467f0473367e0472f1ec0472e81b0472e6790372e81b0372e6790471976903719769047186a6037186a6047163de047161d3037156a4047027ac047026b704702326037004ac037000f4046e21d3036d808f046d708f046d458d else 0x6425489063ec763058043bb057d748f057d70bd054e33bb047f77b3047f76c0047f732d047ee491047ee38a037ee491037ee38a037ed492037ed38b047ec491047ec38a047eb490047eb388037eb490037eb388047d8490047d2067047c9068047b6056047a64300477a76d0477a6f00477976d047796f00476542804765249)))

private def stateWordsPart2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 0x81c21e9081b51ef0819a514081946880818c5e60818c24e081725160816e5140816c510081671ac0814c6650813b5c4081053c6080a93c7080986f5080816a2080812cd0807623308070228080644430805d1e908047091080466740803b66508030074080226a2073b7707067b7162065a0574065a044c065a021506555569 else 0x83964720836f678083453460834132b0833c3240833a32308329658083292fc08303447082d559f08268350082682da082527b1082526be0825232b0824c7aa0824c6b50824c324082487a9082486b40824832308227647082142cd08200277081f925b081f91a3081e15e6081e1475081e142c081e124e081ca447081c73e1) else (if i < 19 then 0x851325b0850c5bc0850c5b0084ec24e084e84c9084e83ba084c13c6084c114e084a00740848459e0846224e08442768084426a2084422cd0843152f0843125b0842f3db0842f15e0842b3c70842b14f084273c60842714e084205e70842024f0840c532083f1516083d6817083d671b083d6674083d62ad083ce28c083a524e else 0x87b72b9087af2fc0875f59f086d56d6086d5346086cd324086cb323086bc674086bc65808687447086835e7086467da0862d52f085f76e1085f7350085f1335085ea32b085e5324085e2323085d47fe085d464c085d142c085c74470855575a085406030854053208540277085395ee0853952f0853925b085255e60852524e)) else (if i < 22 then (if i < 21 then 0xb0105370c00b5660c0081810c0073d10c00339b0c0011cc0a7b61620a7165690a59f5740a59f44c0a59f2150a5535690a4bc4890a4bc3820a4bc0b70a43b5690a3eb7630a3ab569092206f10a1034890a1030b70a07a5690a0418150a0416720880a4c90880a3ba0880a109087f84b4087f8386087f8100087e248e087ca2d1 else 0xc0742320c06c35e0b06b35d0b0692e20b0663550c05f3e10c05f1cc0b05c7740c0587710b0587710c0561e50c04f67d0c04b5880c04b0960c0485850c0480920c0428160c0426730c0396650b03707a0c0341730b03116d0b02f0740c02b0620c02a0610c02905e0b02905e0c0256100c0216a20c01c0230c0127ec0c010537) else (if i < 23 then 0xc0b35340c0b34010c0b27680c0b23170c0af3d10c0ae49c0c0ac3e60c0a83c70b0a424e0c0a26fb0c0a267d0c09d5940c09d0a00c09c5930c09c09f0c09c06d0c0996730c0996570c0970870c0966f50c0916f30b0890780b0890540c0842ef0b0803a70b0800cd0c07c3a10c07c0ca0b07c3a10b07c0ca0c07a2c80c074520 else 0xc0fc39b0b0f73350c0f63340c0f332e0c0f32d20c0f060d0c0f03250b0ec3090b0ec2bd0c0e91570c0e60aa0c0e025b0c0da8160c0da6730c0d88130c0d86700c0d77f90c0d76600c0d37e00b0d11800c0cf4910c0cf0190c0cc48b0c0cc0120b0cc48b0b0cc0120c0c170e0b0c170e0c0c05980c0c01850c0b97ec0c0b92e6)))

private def stateWordsPart3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 0xb16a8220c1687e70c1667290c16473d0c1607930c1607880c16067d0c15978f0c1596730c1554540c1550870c15244f0c1520840c14f7810c14e7800c14a6650b14543b0c1432580c1431700c1420cd0c1395c40c13924f0b13524e0c12e5b60c12e25b0c11f1a30c1114b40c1093cc0b1093cc0c1063c80c0ff6330c0ff34b else 0xc1cd4430c1cc4440c1c84460c1c53e10c1c44140c1c11e90c1c07740c1be7700c1bd1e50c1b65480c1b61f00c1b31ef0c1b11ed0c1ad1ea0c1ac1f70b1ac1f70c19b5160b1970be0c1950b90b1950b90c1926880c18f6860b18f6860b18a5e60b18a24e0c1811cc0b17f47c0b17f0050b1746a60c1705160c16b8240b16b824) else (if i < 27 then 0xb23b68b0b23b3090c22f06d0b22a0540c2296f40c22928b0c2286f30c2256470c2182ef0c2132cd0b2123a70c20d3a10b20d3a10c20a2c80c1ff2770c1fd2760c1fa7260b1fa7260c1f725b0c1f71a30c1e914a0b1e914a0c1e512e0b1df5e60b1df4750b1df42c0b1df24e0c1d835e0b1d735d0c1d346f0c1d325b0c1d30a6 else 0xc2583460c2582d10b2544be0b2541040c2507b10c2506be0c25032b0c24f7b20c24f6bf0c24f32c0b24f7b20b24f6bf0b24f32c0c24e7b00c24e7430c24e6bd0c24e32a0c24e30e0c24a7aa0c24a6b50c24a3240c2477a80c2476b30c2473220c2447ab0c2446b60b2447ab0b2446b60c23f7a00c23f7430c23f30e0b23b79b)) else (if i < 30 then (if i < 29 then 0xc29e03e0c29a04d0b29904e0c29739b0c2970420b29739b0b2970420c29474c0c2946230c28f0c00c2853cc0b2853cc0c2833d10c2801c90b27f72a0c27c72f0c2767cd0c2766db0c27634b0b26f7c50b26f33d0c2673500c2672da0c2663cb0c26434f0b25d7bb0b25d6c70b25d3350c25c7ba0c25c6c60c25c3340c2586d6 else 0xb3121b60c3054430c3044440c3024460c2fc5370c2fc1700b2fc5370b2fc1700c2f403e0b2f14f20b2f103c0c2f004d0b2f004d0d2ef4cd0c2ef4cd0c2ef04c0b2ee0420c2e67e70c2e37db0c2df6e20b2d65a10c2d15650c2cd3cc0b2cd3cc0c2cb4960b2cb4960c2ca49c0c2b73e60b2ae1920c2ad1700b2ad1700c2a005f) else (if i < 31 then 0xc3473340c3443460c33f32b0c33e32c0c33d6170c33d32a0c33b3240c3393220c3356910c33530e0c3352c20b33348a0b3333830b3330b80b3323090b3322bd0c32d6fb0c32d2ff0c3266570c3262fb0b3266570b3262fb0c3246f40c3236f30c32064a0c3202f50c3183e40c3182060c3171490c3164940b31242c0b31224e else 0xc3ab69d0c3a62940b3a62940b3a35e60b3a324e0c39d4650c39b5ee0c39b4230c39b25b0c3954720c3947290c3943680c3915b60c3911a30c38c0500c37f1f20c37c1380c3793d10c37912e0c3766820b3766820c37417c0c3705b60b36a5950b36a0a10c3690870c3660cd0c3615ee0c35a72f0c34f6330c34f34b0b348335)))

private def stateWordsPart4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 0xc3cd21d0c3cd0870c3cc28c0c3ca5770c3ca2180c3ca0840b3ca5770b3ca2180b3ca0840c3c27fc0c3c22a10b3c27fc0b3c22a10c3bf5530c3bf20a0c3bf1bd0c3bf07a0b3bf5530b3bf20a0b3bf1bd0b3bf07a0c3ba1920b3ba1920c3b41870c3b33cb0c3b31530c3b30cd0c3b00c20b3af0020c3ae3d10c3ae0010c3ab6e8 else 0xc42914f0c4263c50c42614d0c4234f00c4233910c41f5e70c41f24f0c4188220c4175ee0c41725b0c4140df0c4117020b4117020c40b5320c40a65e0c40452f0c3fe5200c3f75110c3f71c50c3ef5160c3de12a0c3dd81f0c3dd67d0c3dd2b10c3d96780c3d822b0c3d18160c3d171a0c3d16730c3d12ac0b3cf0990c3cd57c) else (if i < 35 then 0xc45d09f0c45d06d0b4560780b4560540c44904d0c4484cd0c44804c0c4476980c4476290c4456ae0c4436ad0c4436130c4417680c4416a20b4403cb0b4400cd0c43e3c80c43e3a10c43e0ca0b43e3c80b43e3a10b43e0ca0c43c0d60b43c0d60c4387020b4387020c43465e0c42d3dc0c42d15f0c42c3da0c42c15d0c4293c7 else 0xc4b53980c4b512b0c4b36330c4b334b0b4af3350c4ae3340c4ab32e0c4ab2d20c4a860d0c4a83250b4a43090b4a42bd0b49f0740c48b7330c4855340c4854010c4852550c4824fe0c4811d30c47e1590c47b39b0c47b12e0c4755fb0c4755480b46c6db0b46c34b0b4676c30b4673310c4636840c4633000b46124e0c45e0a0)) else (if i < 38 then (if i < 37 then 0xb4f621f0b4f61d50c4f01a30b4eb24e0c4e74c90c4e73ba0c4dc1d30c4db4b40c4db0150c4da1540c4da1390c4d81530c4d51500c4d51330b4d315f0b4d21590c4d012b0c4ca3860c4ca3760c4ca0bc0c4c93cc0c4c91540c4c90e60b4c93cc0b4c91540b4c90e60c4c43c80c4c41500b4c23dc0b4c215f0b4b91280c4b7126 else 0xc53725b0c5325d20c5322250b5325d20b5322250c52f5ca0c52f1d30c52c55d0b5235e60b5234750b52324e0c51c6030c51c2770c51b6020c51b2760b5187e50b5177e30c5165d60c5162380c5145d50c5142360c51125b0c5105ed0c51025a0b50e7d90c50b5bc0c50b5b00c50a7290c5085af0c50572f0b50572f0c4fb673) else (if i < 39 then 0xb56d7c40b56d6400b56c7c30b56c63b0b56b6380c5647b50c56462a0c5636200c55c7680c55c6a20b55b3cb0b55b0cd0c5563c80c5560ca0b5563c80b5560ca0c55375a0b5520d20c5510230b5510230c54d7020b54d7020b54b5e60b5475a80c53f6030c53f5320c53f2770c53e65e0c53c6020c53c2760c5375ee0c53752f else 0xc5e13220c5de3250c5de3060c5da30e0b5d93090c5d27fe0c5d264c0b5cf42c0c5c84430c5c35480c5b95320c5b31d30c5b03c30c5ad3aa0b5a76d20c5a47ac0c5a46b70c5a43260c59a25b0c59667d0c5915940c5910a00c5905930c59009f0c58d6730c5890870c57b1780b57b1780c5777ec0c5720620b56f7c50b56f641)))

private def stateWordsPart5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 0xb6520d00b6510d20c6503ab0c6500c00c64b0260c6480230b6480230c6415fb0c6415480c6385370b6315a80c62c52f0c6215610c61f50f0b61b24e0b6151a50c61025b0c60a1d20b6081d00c60234b0c60231c0c5f66e10c5f63500c5f56e00c5f534f0b5f03350c5ef3340c5ec32e0c5e832b0c5e732c0c5e632a0c5e3324 else 0xc6b76570b6b76730b6b76570c6b56f40c6b46f30c6b16630c6b164a0c6a32380b6a32380c69b1ba0c6894430c6884440c6825e70c6781920b6781920c6745370c6742580c6741700b6745370b6742580b6741700b6695a80c6645660c6640620c66205f0c65f0360c65d0330e65d0330b65d0330c65b0ce0c6530d60c6520d0) else (if i < 43 then 0xc7193d10c7190e00b7193d10b7190e00c7180d60b7180d60c71675a0c71627a0b7150d20c70a5530c7024ad0c7020f50b7004e00c6fe4bf0b6fe4bf0b6fd4be0c6e275a0c6e034b0b6d83350c6d73340c6d46d60c6d43460c6cf32b0c6ce32c0c6cc3240c6ca3220c6c76910c6c730e0b6c43090c6c06fb0c6c067d0c6b7673 else 0xc74a3700b7463fe0c73c81a0c73b41f0c73b0960c7390950c7350a00b7350a00b7340a10c73341b0c73309f0c72f7780c72f6730c72e58d0c72e4170c72e0990b72e58d0b72e4170b72e0990c72b57c0c72b21d0c72b0870c7285770c7282180c7280840b7285770b7282180b7280840c7230390c71f3cb0c71f0e50c71f0cd)) else (if i < 46 then (if i < 45 then 0xc7941830b7905370b7895a80c77a3dd0c77a1600c7793dc0c77915f0c76b1a10b76b1a10c7683ef0b7683ef0c7657ec0c7652e60c7645370c7644040c76419b0b7645370b7644040b76419b0b7605a10c75c5b40c75b5600c75a5650c7595cc0c7595660c75955f0c7574fe0c7543cb0c7541530c7514fb0c7513d10c75049c else 0xc7ee3db0c7ee15e0b7ee3db0b7ee15e0b7ed3dc0b7ed15f0c7ec4cd0c7ec3da0c7ec15d0c7eb3d10c7eb1590b7eb3d10b7eb1590c7e148e0c7df3cb0c7df1530c7da4860c7da0b40c7d83d10c7d539e0c7d51300c7d22d00c7c92d10c7c56170c7c52ba0c7bb2c20c7b62b90c7b42b80c7b32ff0c7ac2fb0b7ac2fb0c7a62f5) else (if i < 47 then 0x105b56a70f5b56a7102ce6a7101a26aa1019f6a70f19f6a7101796aa0f1756a70c8175370c8172580b8175370b8172580b80d5a80c8094c90c8093ba0c8091090b8085270b80822b0c80150d0b80150d0c7fd5660c7fd1dc0c7fb1d30c7f74b40c7f73860c7f71000c7f63cc0c7f61540c7f41530b7f04f20b7f03c80b7f0150 else 0x123d008b123cb57c123cb21d123cb087123bb196123821f6122653cb1225e7bd1225e75e1225e6c81225e3361223e48a1221943512215430121ec76c121ec6ef121960be12158457120f8336120f82d4120b7536120b740312085435120851761206735712016541115b56a9113f46a5112ce6a91119f6a9111756a91100a6a9)))

private def stateWordsPart6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 0x1281553612804234127d73d0127634031272957c1272921d12729087126a8543126a826a126a45a5126a423e126725361267216f1265e036125f23361257854112578176125745361257416f1253d65e12509729124e3234124894031248925712450435124501761244c4301244c16f1243365e1240965e123d057f123d0222 else 0x165bb264165a07a6165a06b1165a0320165556a31653151b1648d4081648d2641647153c164253c2163ec3c2163851fd1635153c162d953c162b471d1629839d161ab5b8161ab53c160bb53c160bb4081601453c150096a8137505f21375025e1372025e145a10f8135a10f8132ca25e141a16aa141786aa130ae25e130a725e) else (if i < 51 then 0x181726281816e6261816c6221816772b1814c07f1813b73818105245180a924618098165180813a8180810cf180767d0180707c1180643151805d77518047338180460901803b07f180302f2180220cf173b718f1681953c167b760a167675f51676753c167674081670b559166ea53c166a1508166a12101667753c165bb53c else 0x1836f097183454e1183414b21833c4aa1833a4a91832945a1832906b18303319182d56fd182684f9182683cd182524b2182520fe1824c4aa1824c0f2182484a9182480f118227053182143a818200828181f9802181f971e181e17f1181e136c181e12ea181ca319181c727d181c2775181b577b1819a626181940b01818c7f1)) else (if i < 54 then (if i < 53 then 0x185138021850c72b1850c710184ec7f1184e8528184e822c184c15df184c1245184a02f2184846fc184627f1184423cd184423a8184420cf18431802184316521842f6011842f2751842b5e01842b246184275df18427245184207f31840c65f183f1628183d6584183d6226183d61d7183d6090183ce1bf183a57f118396369 else 0x187f8155187e23cd187ca3b2187b737a187af45a1875f6fd186d54e1186d5116186cd4aa186cb4a9186bc090186bc06b18687319186837f3186465151862d652185f74f9185f7125185f14c5185ea4b2185e54aa185e24a9185d455a185d405b185d12ea185c7319185553b2185408281854065f1853980218539652185257f1) else (if i < 55 then 0x1a45807e1a45805a1a43b6a31a3eb3c11a3ab6a31a3841fc193841fc1a3564891a2d853b1a2d84071a22305a192201611a1aa53b1a1135691a1033c11a0ba53b1a0ba407190ba53b190ba4071a08e5581a08e07e1a08e05a1a07a6a31a0415811a04108d1903807e1a01353b1901353b1a0085691880a5281880a22c187f84f9 else 0x196a35a61a6a05071a6a020f196a0507196a020f1a67653b1967653b1a6625691a6395f41a63953b196395f41963953b1a5ba2631a5b35691a59f7a51a59f6b01a59f31f1a5825581a58207e1a5536a31a53051a1a52f5691a5267f21a4dc5691a4bc3c11a4bc1481a48c53b1a48c4071a48c2631948c53b1948c4071948c263)))

private def stateWordsPart7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 0x1c0373041d0346531c0316481c02f2f21d02b2cb1d02a2ca1d0292c71c0292c71d02500c1d0210cf1d01c1e41d01253a1d0106651c0106651d00b6a01d0086dd1d00725b1d0031a31d0017531b2d37071a81853b1981853b1a7fb5691a7b660a1a7665f41a76653b1a766407197665f41976653b197664071a7166a31a6a35a6 else 0x1d0911631c0893021c0892b71d0844321c08042c1c0801b61d07c4261d07c1ad1c07c4261c07c1ad1d07a3931d0747cf1d0746391d06c5a11c06b59f1c0693ea1c0665001d05f7531d05f27d1c05c3fe1d0583f81c0583f81d05676f1c0520251d04f09e1d04b6ce1d04b33e1d0486ca1d0483391d0425821d04208e1d03907f) else (if i < 59 then 0x1d0cf3db1d0cf15e1d0cc3c71d0cc14f1c0cc3c71c0cc14f1d0c119c1c0c119c1d0c06e51d0b953a1d0b94061d0b36611d0b329f1d0b249a1d0b23cd1d0af4231d0af25b1d0ae4221d0ac2821d0a82461c0a47f11d0a216b1d0a209e1d09d6df1d09d34e1d09c6de1d09c34d1d09c2d81d09908e1d09906a1d09732b1d096165 else 0x1d1397381c1357f11d12e8021d12e71e1d11f71e1d1114f91c10b52f1d10924f1c10924f1d1062471d0ff4ed1d0ff0341d0fc1a31c0f74c51d0f64c41d0f34b51d0f33b41d0f04ab1d0f00091c0ec4851c0ec37f1d0e95ec1d0e636d1d0e08021d0da5821d0da08e1d0d857e1d0d808a1d0d75511d0d70771d0d35261c0d16ae)) else (if i < 62 then (if i < 61 then 0x1c1953c71d1920b01d18f0ae1c18f0ae1c18e7f61c18a7f11d1817531c17f3971c17f1271c1740d71d1706281d16b5a11c16b5a11c16a59f1d1685301d16624e1d1642741d16045f1d16044a1d16009e1d1594581d15908e1d15532b1d1523241d14f43d1d14e43c1d14a07f1c1453041d1437fe1d14364c1d14242c1d1397f3 else 0x1d1e95db1c1e95db1d1e55b61c1e32ed1c1df7f11c1df36c1c1df2ea1d1d85a11c1d759f1d1d38021d1d33651d1d335b1d1cd3151d1cc3161d1c83181d1c527d1d1c42b31d1c17751d1c03fe1d1be3ee1d1bd76f1d1b677c1d1b66761d1b377b1d1b17791d1b16741d1ad7761d1ac7831c1ac7831d19b6281c1973db1d1953c7) else (if i < 63 then 0x1d24e3841d24e0fd1d24a4aa1d24a0f21d2474a81d2470f01d2444ab1d2440f31c2444ab1c2440f31d23f48c1d23f3841c23b4851c23b0b31d22f2d81c22a2b71d2291be1d2291641d2281631d2250531d2184321d2133a81c2121b61d20d1ad1c20d1ad1d20a3931d1ff8281d1fd8271d1fa2291c1fa2291d1f78021d1f771e else 0x1d29401f1d28f3e11d28524f1c28524f1d28325b1d2807501c27f24f1d27c25b1d2764ed1d27611d1c26f4d61d2674f91d2673cd1d26624e1d2644f81c26152f1c25d4c51c25d1071d25c4c41d25c1061d2584e11d2583b21d2581161c2545141d2504b21d2500fe1d24f4b31d24f0ff1c24f4b31c24f0ff1d24e4b11d24e48c)))

private def stateWordsPart8 (i : ℕ) : ℕ :=
  (if i < 68 then (if i < 66 then (if i < 65 then 0x1c2ee52f1c2ee25b1d2ed5a41d2e65301d2e552f1c2e552f1d2e35161d2df12a1c2d66ff1d2d169f1d2cd3f71d2cd24f1c2cd3f71c2cd24f1d2cb3f51c2cb3f51d2ca4221c2c629e1d2b72821c2ae6f51d2ad64c1c2ad64c1c2aa2f41d2a02c81d29e24f1d29a2751c2992761d29725b1d2971a31c29725b1c2971a31d294393 else 0x1c3264581c32606a1d3241641d3231631d32043e1d3200581d3187941d3182801d3175da1d3163f31c3147f61c31473b1c3142ed1c3127f11c3127371c3122ea1d3053151d3043161d3023181d2fc6651d2fc64c1c2fc6651c2fc64c1d2f45a41d2f424f1c2f159f1c2f12471d2f02751c2f02751e2ef5301d2ef5301d2ef274) else (if i < 67 then 0x1d3746801d37071e1c36a6e01c36a34f1d36932b1d36642c1d3618021d35a25b1d3536741c3536741d34f4ed1d34f0341c3484c51d3474c41d3444e11d33f4b21d33e4b31d33d4b11d33d0131d33b4aa1d3394a81d33548c1d3353841d3350ba1c3333c61c33314e1c3324851c33237f1d32d45f1d32d16b1d3264581d32606a else 0x1d3ba6f51d3ba6491c3ba6f51c3ba6491d3b86471d3b46e71d3b35e61d3b342c1d3b324e1d3b03eb1c3af0a71d3ae25b1d3ae0a61d3ab1411d3ab0c71d3a61ef1c3a61ef1c3a37f11d39d3561d39b8021d39b2e11d3953691d3945e61d39424e1d39171e1d38c2781d37f77e1d37c5c31d3795b61d37925b1d3760aa1c3760aa)) else (if i < 70 then (if i < 69 then 0x1d3dd5921d3dd2311d3dd09e1d3d90971d3d87c51d3d15821d3d12231d3d11d61d3d108e1c3cf3461d3cd7b11d3cd6be1d3cd32b1d3cc1bf1d3ca7aa1d3ca6b51d3ca3241c3ca7aa1c3ca6b51c3ca3241d3c25561d3c220d1c3c25561c3c220d1d3bf7981d3bf7411d3bf6881d3bf3041c3bf7981c3bf7411c3bf6881c3bf304 else 0x1c43e4261c43e2471c43e1ad1d43c4631c43c4631d43817a1c43817a1d4340741d42d6021d42d2761d42c6001d42c2741d4295e01d4292461d4265de1d4262441d4235981d4231851d41f7f31d41859f1d4178021d41446e1d41117a1c41117a1d40b65f1d40a0741d4046521d3fe6391d3f774c1d3f76231d3ef6281d3de5b1) else (if i < 71 then 0x1d47e4231d47b5b61d47b1a31d4758181d4756761c46c4ed1c46c11d1c4674bc1c4671031d4634781d4630ac1c4617f11d45e34e1d45d34d1d45d2d81c4563021c4562b71d4492751d4485301d4482741d4470c11d4470291d4450ea1d4430e91d44300f1d4413cd1d4410cf1c44042c1c44024e1d43e4261d43e2471d43e1ad else 0x1d4c95e71d4c94761d4c924f1c4c95e71c4c94761c4c924f1d4c45e11d4c42471c4c26021c4c22761c4b95af1d4b75ad1d4b55b21d4b519c1d4b34ed1d4b30341c4af4c51d4ae4c41d4ab4b51d4ab3b41d4a84ab1d4a80091c4a44851c4a437f1c49f2f21d48b2621d4857fa1d4856611d48529f1d4826041d48175a1d47e5ee)))

private def stateWordsPart9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then (if i < 73 then 0x1d5118021d5108011c50e5141d50b72b1d50b7101d50a24e1d50870f1d50525b1c50525b1d4fb08e1c4f67b41c4f675c1d4f071e1c4eb7f11d4e75281d4e722c1d4dc75a1d4db4f91d4db1551d4da5e71d4da5c41d4da5a41d4d85e61d4d55e11d4d55bd1c4d36021c4d25ee1c4d252f1d4d05b21d4ca3cd1d4ca1551d4ca0e7 else 0x1c5564261c5562471d5533b21c5524471d5511e41c5511e41c5507f61c55070c1d54d17a1c54d17a1c54b7f11c5477081d53f8281d53f65f1d53e0741d53c8271d5378021d5376521d5327bc1c5327bc1d52f75a1d52c6961c52a7f61c5237f11c52336c1d51c8281d51b8271c51952f1c51852e1c51752c1d5167d51d5147d3) else (if i < 75 then 0x1d59a8021d59609e1d5916df1d59134e1d5906de1d59034d1d58d08e1d58932b1d57b6741d57b6581c57b6741c57b6581d57753a1d5722cb1c5714da1c57104b1c56f4d61c56f0491c56d4d51c56d0481c56c4d01c56c0411c56b03a1d5644b71d56402a1d56301c1d55c3cd1d55c0cf1c55b42c1c55b24e1d5564261d556247 else 0x1c6087571d6024ed1d6024a11c5ff4da1d5f64f91d5f61251d5f54f81d5f51241c5f04c51d5ef4c41d5ec4b51d5e84b21d5e74b31d5e64b11d5e34aa1d5e14a81d5de4ab1d5de4821d5da48c1c5d94851d5d255a1d5d205b1c5cf2ea1d5c83151d5c36761d5b965f1d5b375a1d5b023f1d5ad1c81c5a71121d5a44ad1d5a40f5)) else (if i < 78 then (if i < 77 then 0x1d6642cb1d6622c81d65f2331d65d2291f65d2291c65d2291d65b42d1d6534631d6524431c6524431c6514471d6503e11d6501cc1d64b1e71d6491e51d6481e41c6481e41d6471c41d6418181d6416761c63e6741d6386651c6317081d62c6521d62169b1d61f6211c61e7f61c61e7231c61b7f11c6157201d6108021d60a759 else 0x1d6ca4a81d6c748c1d6c70ba1c6c44851d6c016b1d6c009e1d6b708e1d6b706a1c6b708e1c6b706a1d6b51641d6b41631d6b107c1d6b10581d6a37d51c6a37d51d69b73e1d6893151d6883161d6827f31d6786f51c6786f51d6747fe1d6746651d67464c1c6747fe1c6746651c67464c1c66e70c1c66e2f41c6697081d6646a0) else (if i < 79 then 0x1c7287aa1c7286b51c7283241d7232401d71f4751d71f42c1d71f24e1d71946f1d71925b1c71946f1c71925b1d7184631c7184631d7163b21d7160d41c7154471d70a6881d7024e11c7005641d6fe5161c6fe5161c6fd5141d6ee6741d6e23b21d6e04ed1c6d84c51d6d74c41d6d44e11d6d41161d6cf4b21d6ce4b31d6cc4aa else 0x1d7545e61d75424e1d7515ee1d7514231d75125b1d7504221d74a0501c74929e1c74629c1d73c5891d73b33e1d73b2dc1d73933d1d73534e1c73534e1c73434f1d73334d1d7332d81d72f4181d72f08e1d72e6d61d72e3461d72e2d11c72e6d61c72e3461c72e2d11d72b7b11d72b6be1d72b32b1d7287aa1d7286b51d728324)))

private def stateWordsPart10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 0x1c78d70c1c7897081d77a6031d77a2771d7796021d7792761d76b8171d76b71b1d76b6741d76b2ad1c76b8171c76b71b1c76b6741c76b2ad1d76828c1c76828c1d76553a1d7654061d7647141d7646651d7642a21c7647141c7646651c7642a21c7606ff1d75c7181d75b69a1d75a69f1d7597661d7596a01d7596991d757604 else 0x1c7ed6021c7ed2761d7ec6001d7ec5301d7ec2741d7eb5ee1d7eb52f1d7eb25b1c7eb5ee1c7eb52f1c7eb25b1d7e13cd1d7df5e61d7df24e1d7da3be1d7d825b1d7d55ba1d7d51aa1d7d23b01d7c93b21d7c537b1d7c50131d7bb3841d7b637a1d7b43781d7b345f1d7ac4581c7ac4581d7a643e1c7a473b1d7946e31c790665) else (if i < 83 then 0x2019f0d8211790dc201750d81d8177fe1d8176651c8177fe1c8176651c8127f61c81270c1c80d7081d8095281d80922c1c8087c51c8086411d80161f1c80161f1d7fd7661d7fd6a01d7fb75a1d7f74f91d7f71551d7f65e71d7f65a41d7f624f1d7f45e61c7f05e11c7f059f1c7f02471d7ee6011d7ee2751c7ee6011c7ee275 else 0x2229d7f7232987e1222987e12326e53f231e87e1231de5f6231de53f231de40b221de5f6221de53f221de40b231ab441221ab4412318953f2218953f2313253f231322672213253f22132267230e353f220e353f2306e40b2206e40b2304a4db2304a1112204a4db2204a111215b50d8205b50d8212ce0d8211a20dc2119f0d8)) else (if i < 86 then (if i < 85 then 0x225314ca235215f62352153f234d97f7234d973c224d97f7224d973c234cf51c224cf51c2341d53f2241d53f223f6395223f6021233a05b9233a053f223a05b9223a053f2336e1112236e1112331053f2331040b233102672231053f2231040b22310267232f37f7222f37f7232cc7f7222cc7f7232c41ff222c41ff2329d7f7 else 0x227671c1237451ff227451ff2373a4db2373a3d92273a4db2273a3d9237227e1227227e12371253f2271253f227090b22369353f2369340b2269353f2269340b2361953f2261953f235fd53f235ce40b225ce40b235ac55c225ac55c2359d53f2259d53f2356850b235682132256850b225682132354a53f2254a53f235314ca) else (if i < 87 then 0x2908f2c2290886fb290882ff29085656290852fa290836f32906755f2901a7882901a67d2901666f29011780290041ce25721809275a34e7265a34e7273ed809263ed809245b50da243f40d3242ce0da2419f0da241750da2400a0da2382a53f2282a53f237f57f7227f57f7237e951c227e951c237a1267227a1267237671c1 else 0x2925e3b92925e10829257566292571dc2923e3c529234630292342cf2922b6172922b2ba292242c22921e2ff292192fa292152f5291f6566291f61dc291ec3da291ec15d291963da291760c82916f0262915833029118637290f84c7290f83b9290f44c0290f43b6290d2698290d2629290b7663290b72a12908f6912908f30e)))

private def stateWordsPart11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then (if i < 89 then 0x29450656294502fa2944e6f32944c64a2944c2f5294355342943516d294335a22943307329430566294300622940907329403062293d07b8293d06c2293d0330293cb7b0293cb743293cb6bd293cb32a293bb6fa293bb6542938b79329382782283115432831140d2831126a292d416d282c5201292655a22926524d2925e4c7 else 0x295a5502295a5208295836912958330e2957d6fb2957d67d2957866f29578656295766f3295746632957464a295415342954116d2953d5a22953d0732953656629536062295275fb295275482950924d294e37d1294e3637294ac4c0294ac3b62949281f2949267d294922b1294897fc294892a12945930e294592c2294556fb) else (if i < 91 then 0x29815663298047d129804637297d725a287a226a2976d2b1297632a12975e16d297297b0297296bd2972932a2972930e296f119e296f067d296ab81f296ab67d296a8814296a8671296a67f9296a6660296a47dc296a4704286945432869440d2967f6fb2967f67d296726632967264a2965e5202965e2322964567d295f24c7 else 0x302454e330199804300ea8042d1f56aa2e0090d92c80d53d2c79e2652c7055092c6694332c61553d2c30d4092c30d2652c2a54332a7508062a7208062a6015792a6014512b5a14e42a5a14e42a4b25792a4b221a2a34e5792a34e21a2a2ca8062a2755792b1a10db2b1780db2a0fe5792a0fe21a2a0ae8062a0a78062982167d)) else (if i < 94 then (if i < 93 then 0x324b7730314ae235324a109a324783d2323f8043323c67ad323c66b8323c6327313472353233915a323233273125c2353224715a321c83d2321ad09a3214e3273211d09a310f623532091327307ea8042f7ea8043072d4e33072d118305df4e3305ae8043058b4e33058b1183047d8042f3ad804303778043029680430286804 else 0x360bb2a6360b5662360b52a0360ad2833607663a360647683603565536028010360240073601e0c63601466a3600e6fe357768073575080734750807356e3807346e3807345a14e5352ca807342ca8073528280734282807350ae807340ae807337016ab332896ab327a9327327573d2326b4327325bd58e324ed58e324ed09a) else (if i < 95 then 0x362b41db362981a9362817513626c4d23626c3cf362563ae3625248e36252386362037eb361f1768361f16eb361e1289361de2e3361da7eb361da2e5361da288361cf35a361c32b2361bb74a361b877d361b8678361ae777361ab724361ab66a361a86383619f27c3619819d3617b6a23612c7193611c701361105a4360bb66a else 0x3641346d3641070a3640f6fe364026503640063a363f9751363f2697363ec23d363e9768363e35bc363b7649363a5293363a0297363992df3638f7193638e2793638578a3638077f3637e72e3635166a363410153633748e36337386363370bc362f35a4362ec5a4362d966a362d570a362ce605362cc3f7362bc285362b617e)))

private def stateWordsPart12 (i : ℕ) : ℕ :=
  (if i < 100 then (if i < 98 then (if i < 97 then 0x365467eb3654672e365466fe3653565037531632365316323652d7563652d6973651f7eb364ff5b3364ef719364ec701364d95a4364cf143364cc13f364a07013649d47b3649d0fc364987d83649828f3648d80e3648d2a6364877fb36487662364872a0364836053647166a364377eb364376fe3642523d3642159736421182 else 0x3676766a367672a63676271336758605367402833670b690366ea66a366c948e366c90bc366a179f366a16163669c73f3667766a3664381a366436783663666236627505366147eb3660c70636607751365fa4d2365fa10b365bb80e365bb66a365aa4dc365aa113365a04a5365a00ed3655e47b3655e003365550d13654a70a) else (if i < 99 then 0x3b0a97e93b0986193b08142f3b0811b83b0764f53b0704cc3b0644983b05d4003b0474cc3b0463373b03b3103b0304373b02242f3a59e6af394bb3c0394bb146391023c0383b76f23681966a367f55a4367e93b8367e63ae367c83ae367c737d367c7015367bf386367bf376367b70063679a71936795751367956e43676780e else 0x3b33a4cc3b3293373b3292d53b30349d3b2d516e3b2685ac3b2682523b2524f53b24c4cf3b2484cc3b2272b63b2141b83b2005ac3b1f95683b1f91de3b1e15fa3b1e15463b1e140f3b1ca49d3b1c70e33b1c24003b1b541d3b19a0243b1943a03b18c5463b1720283b16e0243b16c01e3b1672523b14c3103b13b26e3b1057e6)) else (if i < 102 then (if i < 101 then 0x3b5135683b50c2523b50c1a83b4ec5463b4e87c73b4e86433b4c17e63b4a04373b48416c3b4625463b44242f3b4422523b4421b83b4315683b4310643b42f8263b42b7e93b4277e63b42054a3b40c0763b3f10283b3d67bf3b3d675f3b3d66c93b3d63373b3ce7453b3a55463b3965ea3b36f3413b3455683b3414f53b33c4cf else 0x3b80a6433b7f85ea3b7f85ac3b7e22523b7ca1de3b7b71323b7af3373b75f16e3b6d55683b6cd4cf3b6cb4cc3b6bc3373b6bc2d53b68749d3b68354a3b6466273b62d0643b5f75ac3b5f151f3b5ea4f53b5e54cf3b5e24cc3b5d46933b5d42c43b5d140f3b5c749d3b5551de3b5405ac3b5400763b5395683b5390643b525546) else (if i < 103 then 0x3d1136a33d10323b3d0f94c93d0f93ba3c0f94c93c0f93ba3c0e872e3d0ba6693d0ba2a53c0ba6693c0ba2a53d09d2da3d08e68f3d08e30d3d08e2c13d0862fc3c0862fc3d0841913d07a0d13d0416c43d0413323c03830d3d0331913c02e2ee3d0186743c0186743d0136693c0136693d0121f53d00d6a23d0086a33b80a7c7 else 0x3d2a32cd3d28d1e93d27b1ac3d2643ca3d25f4c93d25f3ba3d25f1093c25f4c93c25f3ba3c25f1093d2503863d24148e3d2413863d2302da3d2232c13c2206083d21b2fc3c21b2fc3d2103a63c1df2893d1cd7683d1b06743d1aa6693d1a46a23d1a427f3d1867683d17d5bc3d1695323d1627193d1297643c11b7013c11a6fe)))

private def stateWordsPart13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then (if i < 105 then 0x3d4522fc3c4522fc3d44f1913d4495323d4450103d43b0d13d40865d3d3eb23b3c3bc6553d3ab0d13c3a32933d3897903c3897903d3847893c3847893d3563c23d33f0153c30c72e3c30c2e53d3056eb3d2f05323c2f05323d2e85323c2e85323d2dd2ae3d2d86693d2d82a53c2d670c3d2c94723d2c91ac3c2c02973d2bb285 else 0x3d5593ca3d5590cc3d5530d13c54b7013c5447eb3c5446fe3d53c65d3d5306313d52f6a33d5265473d5087283c4eb7013c4ea7eb3c4ea6fe3d4dc6a33d4bf3bf3d4bf1453d4bc5d93d4bc23b3c49f7013c49e6fe3c49e2ee3d48c80d3d48c6693d48c2a53c48c80d3c48c6693c48c2a53d4706a23d45e2da3d45830d3d4582c1) else (if i < 107 then 0x3d6626a33d64d1e93d63d6743c63d6743d63980d3d6396693c63980d3c6396693d6246a23c5f84d23c5f810b3d5f34c93c5f34c93d5dc48e3c5cb2e53d5c86eb3d5c56783c5c08173d5ba80d3d5b865d3d5b77683d5b76a23d5b36a33d59f4a43d59f0ec3d5997683d58268f3d58230d3d57a6743c57a6743d5771913d569037 else 0x3d7662a53c76680d3c7666693c7662a53d75b7683d75b6eb3d75b6a23d74d4723d7352da3c7352da3d7260523d71d3ca3d71d0cc3d7160d13d6f61ac3d6ed6743d6e96a23d6a37053c6a37053d6a079e3d6a06153c6a079e3c6a06153c68e7eb3c68e2e53d6897683d67a6743c67a6743d6766693c6766693d6666a23d6662cd)) else (if i < 110 then (if i < 109 then 0x3e08c30c3e08c2c03d81c6743c81c6743d8186693c8186693d7ff7683d7ff6a23d7fb6a33d7ee5323c7ee5323d7db3bf3d7d65bc3d7d61ac3c7d65bc3c7d61ac3d7be3863d7be3763d7be0bc3d7b60063c79d72e3d7996eb3d7847683d7846a23d76a8173d76a6743d76a2ad3c76a8173c76a6743c76a2ad3d76680d3d766669 else 0x3f69f79d3f6995cb3e6995cb3f6004ea3f60049e3e6004ea3e60049e3e58068e3e58030c3e5225f83e5225443f4b14ea3f4b102e3e4b14ea3e4b102e3e46a4ea3e46a11a3f4650e83f34d4ea3f34d02e3e2d318f3f2744ea3f27449e3f27411a3e2744ea3e27449e3e27411a3f0fd4ea3f0fd02e3e0fd4ea3e0fd02e3e08c68e) else (if i < 111 then 0x410563e8400521e64104f34c4104b4d74104b10e410484d14104810a410426c5410423334103930f4003747f41034065400310554002f4364102b3a24102a39a4102939040029390410251414102142e4101c76e410126684101007f4001007f4100b0cb41008121410078024100371e4100139f3f7cf02e3e7cf02e3f6de4ea else 0x410a234c4109d4f44109d1234109c4f34109c3c94109c12241099333410992d3410974b2410966184109160e4008947d40089377410842f740080737400802ea4107c72d4107c2e44007c72d4007c2e44107a188410744f34107403d4106c6ff4006b6fd40069286400666064105f39f4105f0e24005c29c4105829640058296)))

private def stateWordsPart14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then (if i < 113 then 0x410e65fc410e0567410da6c5410da333410d86c1410d832f410d7685410d7301410d363f400d10ea410cf601410cf275410cc5e0410cc246400cc5e0400cc246410c1715400c1715410c0131410b9668410b92a4410b3209410b3079410b23fa410b2251410af802410af2e1410ae2e0410ac12d410a87e8400a4545410a2634 else 0x411554b2411524aa4114f3084114e3074114a30f4014547f4114355a4114305b411422ea411395494113926d401355454112e5674112e1dd4111f1dd411115ab4010b652411097f3401097f3411067ea410ff58b410ff22d410fc71e400f751e410f651d410f3501410f3207410f04df410f013e400ec3bd400ec144410e9800) else (if i < 115 then 0x411bd3e8411b641e411b6093411b341c411b1419411b1090411ad416411ac43f401ac43f4119b0274019727541195246401952464119239f4118f39a4018f39a4018e54e4018a5454118139f4017f5ae4017f19940174464411700274116b6ff4016b6ff4016a6fd4116865c411667f1411648234116034c4116031d41159333 else 0x412182f7412131b7402127374120d72d4020d72d4120a188411ff5ab411fd5a9411fa7c2401fa7c2411f7567411f71dd411e97de401e97de411e571e401e3412401df5f9401df545401df40e411d86ff401d76fd411d35cd411d359c411d3567411cd497411cc499411c849b411c50e2411c4371411c13ff411c029c411be28a)) else (if i < 118 then (if i < 117 then 0x4127c8024127658b4026f545412675ab41267251412667f1412645a9402616524025d51e4125c51d41258567412581dd40254626412504f44124f4f84024f4f84124e4f34124e3c94124e1514124a4ce412474cb412444df402444df4123f3c94123f1514023b3bd4122f3c94022a37741229742412296124122860e412252b5 else 0x412df5b1402d6174412d10c9412cd7f3412cd295402cd7f3402cd295412cb292402cb292412ca2e0402c6205412b712d402ae165412ad05b402ad05b402aa439412a03934129e7f34129a82540299827412978024129771e402978024029771e412941dd412941884128f27d412857f3402857f3412838024128039a4027f7f3) else (if i < 119 then 0x413180fb413177dd413162904031454e4031441240314272403125454031240e4031226b41305497413044994130249b412fc07f412fc05b402fc07f402fc05b412f47f3412f4703402f17ea402f16fd412f0825402f0825422ef65c412ef823412ef65c402ee802402ee652412ed703412e665c412e5652402e5652412e3628 else 0x413615674135a80241353090403530904134f58b4134f22d4034851e4134751d413445674133f4f44133e4f84133d4f34133d1514133b4ce413394cb413353c941335151403335df40333245403323bd403321444132d6344132d34c41326333413262d340326333403262d3413246124132360e4132030a413202be4131847a)))

private def stateWordsPart15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 0x413b8053413b413c413b37f1413b32ea413b0287403af360413ae802413ae35b413ab5cd413ab415413a677b403a677b403a35454139d52b4139b5674139b3e2413955e9413947f1413911dd4138c8294137f43a4137c737413798024137971e4137636d4037636d413740a3413701dd4036a4f84036a124413694b2413662ea else 0x413de711413dd7ce413dd6dc413dd34c413d9340413d84d6413d17b9413d175d413d16c5413d1333403cf4e1413cd4b2413cd0fe413cc744413ca4aa413ca0f2403ca4aa403ca0f2413c279c413c268c403c279c403c268c413bf47f413bf37a413bf0b0403bf47f403bf37a403bf0b0413ba165413ba057403ba165403ba057) else (if i < 123 then 0x41441251404407f1404402ea4143e7ea4143e72d4143e2e44043e7ea4043e72d4043e2e44143c3544043c3544143865a4043865a414342f24142d8274142c823414297e8414267e4414236e54141f549414186fd41417567414143644141165a4041165a4140b0754140a2f241404063413fe03d413f7393413f701f413ef027 else 0x404a43bd404a41444049f4364148b80c41485552414852094148507941482000414813b24147e8024147e2e14147b71e41475586414750934046c58b4046750e41463377404615454145e4f44145d4f34145d3c94045647d4045637741449825414488234144865c414473e5414472074144549541443493414431474144142e)) else (if i < 126 then (if i < 125 then 0x414db5e9414db5ab414da7f3414da738414da703414d87f1414d57ea414d572d404d3827404d2802404d2652414d0715414ca5e9414ca477414ca251414c97f3414c936d404c97f3404c936d414c47ea404c2827404b970f414b770d414b5715414b358b414b322d404af51e414ae51d414ab501414ab207414a84df414a813e else 0x41537063415324c6405324c64152f3b24152c0bf4052a54e405235f9405235454151c5ab4151b5a940519652405186514051764f415165064151450341511567415105624050e6264150b2514150b1a74150a7f1415081a64150580240505802414fb333404f64b6404f63b5414f01dd404eb545414e77c6414e7642414dc3b2) else (if i < 127 then 0x4056f26b4056d5424056d2694056c5334056c2544056b242415645044156420c415631bc4155c42e4155c2514055b7f14055b2ea415567ea415562e4405567ea405562e4415531dd405523194155176e4055176e4055054e405501974154d65a4054d65a4054b545405471904153f5ab4153f0754153e2f24153c5a941537567 else 0x415de4df415de3ad415da3c9405d93bd415d2692415d22c3405cf40e415c8497415c3093415b9075415b33b2415b07dd415ad74f405a7552415a44e14159a5674159634c415914f441591123415904f3415901224158d333415894b24157b0904157b06b4057b0904057b06b41577668415723a24057154e405712724056f545)))

private def stateWordsPart16 (i : ℕ) : ℕ :=
  (if i < 132 then (if i < 130 then (if i < 129 then 0x4164976f4164876e4064876e4164774b41641586416410934063e0904163807f406311904162c063416210c54161f01d4061e54e4061e1fb4061b545406151f4416105674160a3b1406083ad4160258b4160245b405ff54e415f65ab415f55a9405f051e415ef51d415ec501415e84f4415e74f8415e64f3415e34ce415e14cb else 0x416a3506406a35064169b37341689497416884994168254941678165406781654167455a4167407f4167405b4067455a4067407f4067405b4066e4394066e19740669190416643a2416640cb416623934165f7d04165d7c24365d7c24065d7c24165b2eb41653354416523154065231540651319416507534165027d4164b772) else (if i < 131 then 0x4071835441716460417161dd407153194170a0b0417025674070069e416fe628406fe628406fd626416ee090416e21dd416e058b406d851e416d751d416d4567416cf4f4416ce4f8416cc4ce416ca4cb416c73c9406c43bd416c0634416c034c416b7333416b72d3406b7333406b72d3416b5612416b460e416b130a416b12be else 0x4173c6d04173b4d74173b3d7417394d6417354f4407354f4407344f8417334f3417333c94172f3334172f2d34172e4e14172e3b24172e1164072e4e14072e3b24072e1164172b4b24172b0fe417284aa417280f2407284aa407280f2417237de4171f7f14171f36c4171f2ea4171980241719365407198024071936541718354)) else (if i < 134 then (if i < 133 then 0x4176b2264176b1d74176b0904076b5844076b2264076b1d74076b090417681bf407681bf41765668417652a441764211417641bf4176407f40764211407641bf4076407f407601744175c1d14175b0c44175a0c9417593c9417590cb417590c341757000417547f141751802417512e1417502e04174a2784074920540746202 else 0x407ee825407ed827417ec823417ec65c417eb802417eb652407eb802407eb652417e1251417df7f1417da237417d8802417d5727417d21d9417c91dd417c5151417c5134417bb151417b6131417b412d417b334c417ac333407ac333417a630a407a42724179412d4079007f4078d197407891904177a828417798274176b584) else (if i < 135 then 0x4457f30b444694e9444691194445730b442222bf4408b68d4408b30b4408b2bf4181755a4181707f4081755a4081707f4081254e408121974080d190418097c641809642408084d6408080494180101b4080101b417fd3c9417fd0cb417fb3b2417f75e9417f75ab417f67f3417f6703417f47f1407f07ea407f06fd417ee825 else 0x4629d54f4529d54f46298529452985294626e66d461e8529461de811461de66d461de2a9451de811451de66d451de2a9461ab313451ab313461a246b4619f4664519f4664618966d4518966d4617946b45175466461328114613266d451328114513266d460e366d450e366d4606e2a94506e2a94604a54f4504a54f4457f68d)))

private def stateWordsPart17 (i : ℕ) : ℕ :=
  (if i < 140 then (if i < 138 then (if i < 137 then 0x45531529465218114652166d464d954f464d9273454d954f454d9273464cf635454cf6354641d66d4541d66d453f61e2453f618d463a0725463a066d453a0725453a066d4636e54f4536e54f463108114631066d463102a9453108114531066d453102a9462f354f452f354f462ce466462cc54f452cc54f462c478c452c478c else 0x4574578c4673a54f4673a2734573a54f4573a27346722529457225294671266d4571266d457093a94669366d466932a94569366d456932a94661966d4561966d465fd66d465ce2a9455ce2a9465b5466455b5466465ac695455ac6954659d66d4559d66d465687a34656861d455687a34556861d4654a66d4554a66d46531529) else (if i < 139 then 0x481de812481de66e481de2aa491ab314481ab3144818966e491328124913266e481328124813266e49082314490822c648082314480822c64805166e475b5468473f444b472ce4684719f468471754684700a4684682a66d4582a66d467f554f457f554f467e9635457e9635467a1811457a181146767748457677484674578c else 0x4a44d3144844d3144844d2c6493f61e3493f618e483f61e3483f618e493755ff483755ff493108124931066e493102aa483108124831066e483102aa492cc550482cc550492c478d482c478d49284550482845504927e5504827e5504926e66e4826e66e4921631448216314491e852a481e852a491de812491de66e491de2aa)) else (if i < 142 then (if i < 141 then 0x4882a66e497a1812487a181249767749487677494974578d4874578d4869366e486932aa4967761e4867761e4961966e4861966e495fd66e485fd66e495ce2aa485ce2aa4859d66e49575314495752c648575314485752c6485687a44856861e4954a66e4854a66e495218124952166e485218124852166e4944d3144944d2c6 else 0x501584bb50118038500f8522500f822a500f4518500f4220500d20c1500d2029500b720d500b707c5008f48c5008f3845008f0ba5008845f5008816b500854565008506950083163500676995001a44a5001a09e500160895001143c500047554e5a35714e3ed5714b7215704d5a35704c5a35704d3ed5704c3ed5704982a66e) else (if i < 143 then 0x503cb0fd503bb16a503bb0665038b45f5038243e4f3118144f3116714f3112ab502d46484f2c578e502657f0502657005025e5225025e22a50257766502576a05023e244502343af502340315022b37b5022b013502243845021e45f502194565021543e501f6766501f66a0501ec600501ec27450196274501764245016f1e7 else 0x5052781850527676505097f0504e34f6504e3038504ac518504ac22050492592504922315049209e504895565048920d5045948c504593845045516b50450456504500695044e1635044c43e5044c058504356615043564850433700504332f1504306a0504302cb504092f1504032cb503d04bb503d0102503cb4b1503cb384)))

private def stateWordsPart18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then (if i < 145 then 0x506a808c506a6551506a6077506a4517506a417f4f6946714f6942ab5067f16b5067f09e5067207c506720585065e7cf5065e6395064509e505f2522505a5796505a56095058348c505830ba5057d16b5057d09e5057808950578069505761635057407c5057405850541661505416485053d7005053d2f1505366a0505362cb else 0x524b27ac524b26b75234e7ac5234e6b75130d80f5130d2a7522ca56c512a52f8522756b7531a146a5317846a520fe7ac520fe6b7520ae56c520a756c5082109e5081507c508044f650804038507d78014f7a28145076d2315076320d5075e648507294b15072948c507290fd506f1718506f009e506ab592506ab09e506a8580) else (if i < 147 then 0x5614f4a65514f4a65612a24a55107537561007c9561006d4560f57b6560f562c550f57b6550f562c560df5e3560aa33b550aa33b560a624a540903cb540901535605024a55049537540495365503a3cc5600c4295180d66b5179e80f5275056c5272056c5170561a516692f85161566b526016b752601326535a156c525a156c else 0x5529c5375429c5365628c3fb5528c3fb5627a24a562776d45427367b5625b7b65625b62c5525b7b65525b62c5624f5e35524f5e35524024a54226153542260e5561ef5e3561ef24a551ef5e3551ef24a541e22af561cc5e3561cc24a561cc0a8561a3473561a3429551a3473551a34295418d67b5618524a5617c24a5517a429)) else (if i < 150 then (if i < 149 then 0x563e124a563c74a6563c70ee553c74a6553c70ee543a9786543a967b5536c537563507c9563506d4563467b65634662c553467b65534662c563244a6553244a6563171cb5431367b543132af553045e3552f2537552f2170552ea170542ea16f562d1429552d1429562c85e3562c824a562b95c1552b95c1542a92fd552a21b3 else 0x565b6429565b624a555b6429555b624a5659824a545843cb5457081d5457067b5454f6f85454f67b5452981d5452967b554d6537554d6258554d6170544d6536544d6257544d616f554c5537564b47c9564b46d4564ad7b6564ad62c554ad7b6554ad62c564766cc554766cc5646f4295546f4295446862b5446660f5444b80b) else (if i < 151 then 0x566f524a556f524a566e8429566e16d4566d662c556d662c566b54a6556b54a65669d12e5469567b546952af5668824a5568824a5466d6f85466d2fd56665429566651b355665429556651b35664c3fb5564c3fb546356f8566234295461d7865461d67b566036d456603344565ee62c555ee62c555db24a565c46cc565c433b else 0x557fe24a557f1537557f1170547f1536547f116f557bc5e3557bc473557bc24a567aa4a6557aa4a6547a381d557985e35478c6f8557834295578324a5675a5e35675a4295675a24a5575a5e35575a4295575a24a5674c5e354748791567415c1557415c155737537557372585473753654737257547252fd567143fb557143fb)))

private def stateWordsPart19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 0x5a3477d25b3395ef5b3234ae5a25c7d25b2475ef5b1c825c5b1ad3475b14e4ae5b11d3475a0f67d25b0914ae587ea56a577ea56a5872d56a585df56a585ae56a5858b56a5847d56a573ad56a5837756a5829656a5828656a5824556a581f50db5819956a580ea56a59009467548116f85481167b567fe429567fe24a557fe429 else 0x5f19c4615f15e4eb5f15e49f5e15e4eb5e15e49f5c0b67a25c0b63115e0a04eb5e0a002f5f09e54b5f09e26f5f08a3a35d0862d65f0771df5f04d4eb5f04d11b5e04d4eb5e04d11b5f00f3125b7a94ae5b75725c5b6b44ae5b5bd6d75b4ed6d75b4ed3475b4b725c5a4ae7d25b4a13475b47825c5b3f825c5b3c64ae5b3c60f6) else (if i < 155 then 0x5c4887a25c4886945f45f54b5f45f26f5d4522d65f44a54b5f4221355f3f51df5f3f518a5f3ee54b5f3db4eb5f3db11b5e3db4eb5e3db11b5f3be3a35c3813115f37b26f5f3781df5f32b4eb5f32b02f5e32b4eb5e32b02f5f3165235f2cb54b5f2c75cf5f29f18a5f23302f5f23126f5f1e75235f1e41df5d1b02d65f1aa312 else 0x612ca56d6228256d6128256d620ae56d610ae56d607010dd602890dd5f7fa1df5f7d31df5f7b14eb5e7b14eb5f77c54b5d76a7605f7667465f73e0a45f7185cf5f6be4eb5f6be02f5e6be4eb5e6be02f5f6961355d67a2d65f67661b5f66118a5f6043a35f5b21df5f59254b5f57e3a35d57a2d65c5733115c5732c55f530523)) else (if i < 158 then (if i < 157 then 0x6370f045666ae5f0636513d4636063d4665bd6d8635523d4664ed6d8664ed3486647825d6446b6ba6346b6ba663f825d663ea25d663c64af663c60f76639725d663025f0642756ba632756ba662475f0652475f0661ad3486614e4af6612725d6611d3486277656d6275056d6175056d626e356d616e356d615a156d622ca56d else 0x6927e2536926e4d46926e10d692162f6691e85dd691de7ef691de36b691de2e9691ab785691897ef691327ef69132736690e37ef6908264e690822f66906e2e9690517ef6904a6d16904a3426877656f6875056f686e356f685a156f682ca56f6828256f6816356f6716356e680ea56b680ae56f6575725d637154fc637153d4) else (if i < 159 then 0x695ac1156959d7ef695756676957564e695684ba6956802d6954a7ef695317c0695217ef6952136b694d95eb694d95c6694cf4c36a44d2f66944d64e6944d2f66941d7ef693f674e693f6625693a07ef693a0363693750ab6936e6d1693107ef69310736693102e9692f3253692cc253692c429b6929d2536929824369284253 else 0x6b09e6cf6b09e33f6b09e2dd6c08a6896c08a3056c0866596b0866596c0771a46b0771a46c04d5916c04d09d6c00f6666982a7ef697f55eb697f5253697e94c3697a17366976728e6974529b6973a3426973a2de69722243697127ef6970968a696937ef696932e9696776f7696197ef695fd4d4695fd10d695ce2e9695ac4de)))

private def stateWordsPart20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then (if i < 161 then 0x6c32b1696c3165dc6b30d7356b30d2e86c2cb2506b2cb2506c2c74706b2c129a6b2a52f06c29f2c96c2331696c2312dd6b2312dd6b2202bb6c1e75dc6b1e75dc6c1e45b76c1b077a6c1aa7846c19c27b6c15e45e6c15e4496c15e09d6c0dc5916c0dc09d6b0b66666b0b62a36c0a01696c0a009d6c09e6cf6c09e33f6c09e2dd else 0x6b5477ee6c5307be6c52e75b6c5005b76b4887ff6b4882a36c45f33f6c45f2dd6b45f33f6b45f2dd6c4526596b4526596c44a2506b44a2506b4245c86b4241cd6c4225996c4221866c3f574d6c3f56246c3ee2506c3db5916c3db2306c3db09d6c3be7996c3be6896c3be3056b3817846c37b5c56b37b5c56c3785b76c32b45e) else (if i < 163 then 0x6b7184706c7086896b7057d66c6be1696c6be09d6c6965996c6961866b68f7ee6b68f2e86c67a6596b67a6596c6766f66b6766f66b6692f06c6612c96b6612c96b6157ee6b60975b6c6041cd6c5b275b6c5af2416c59409d6c5926cf6c59233f6b5926cf6b59233f6c57e3056c57a6596b57a6596b5736666b57364d6c56000d else 0x6d0900bc6d07d72e6d07d2e56d0592976d0572856d0552836e05317e6e0503ca6e0494d26e04910b6d0494d26d04910b6e03a48e6d02c3a66d01b74a6e00c0cc6d0067646b80d7ee6c7fa75b6c7d31a46c7b145e6b79e7356b79675b6c77c5e86c77c2506c76a71c6b76a71c6c76628d6b76628d6b7556e96c73e17d6c718470)) else (if i < 166 then (if i < 165 then 0x6e1cc3ca6e1cc3726e1a30e46e1a30cc6d18d54d6e1853ca6e17c7286e17a0cc6e14f3216d14447e6e12a3ca6e1241136d1241136e10f7016d10c65d6e1077eb6e10058c6e10022e6e0f55196e0f52216e0f21436d0f21436e0e781a6e0df4fa6d0d10106e0b02976d0b02976e0aa0946e0a67286e0970156d09048e6d090386 else 0x6e2a23a66e29c7eb6d29c7eb6d2957686d2956eb6e28c7736e27a7286e27758c6d27354d6d27281a6d2726786d2696626e2667016e2627eb6e2626fe6e25b5196e25b2216e24f1526d24f1526e2403ca6e22c37d6e22c0156d2263866d2263766d2056786e1fe7016d1fb63a6e1ef3ca6e1ef1526d1e67686d1e24116e1cc4fa) else (if i < 167 then 0x6e35022e6d3497eb6d3496fe6e3465196e3462216e33e1526e3243216d31947b6d3190fc6e3172916e3157d86e31528f6d3157d86d31528f6d31354d6d3134116e3041526e2f27eb6e2f26fe6e2ea6fe6d2ea6fe6d2e765d6d2e46506e2e15bc6e2dc0946d2d36496e2d10cc6e2c87286e2c83676e2b91376e2b37286d2a9438 else 0x6d4643796d44b2616d4396786d43965b6e4347016f4322ee6e4326fe6e4322ee6d41265b6e4062ee6e3e17286e3cd3866e3c77a76e3c76b26e3c73216d3bd47e6d3bd0af6d3b53ae6e3b32896e3b22e36d3b22e36d3ad35a6d3a954d6d3a91fa6e3a877d6e3a86786d39a27c6d3777196e36c4d26e36c10b6d3545b36e35058c)))

private def stateWordsPart21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 0x6d5067eb6e4f84dc6e4f81136d4f84dc6d4f81136d4f73bf6d4df47b6d4df0036e4d87016e4d67eb6e4d672e6e4d66fe6d4d67eb6d4d672e6d4d66fe6d4d365d6e4c57eb6d4b97286d4b67196e4b458c6e4b422e6e4ad5196e4ad2216e4aa1436d4aa1436e49a6386d47f2976d47d2df6e4765876e46f0cc6d4685196d466505 else 0x6e60345c6e5ee5196e5e03b86d5e03b86d5df3ae6e5db3ca6e5c45876e5c40946e5b63ca6e5b60cc6e5983ca6d58448e6d5840bc6d57054d6d5702716d5577eb6d5572e56d54f54d6d54f1956d54e81a6d54e6786d54e65b6d5427fb6d5426626e53e7016e53a6fe6e53a2ee6d5337516d5295fe6d52954d6e52881a6e528678) else (if i < 171 then 0x6e6dd7286d6d96fe6e6d65196e6b53216d69e4816d69e0086e69d3796d69554d6d6954116d68c6626d68c2a06e6883ca6d66d4386d66d1956e6653a66e6650cc6d6653a66d6650cc6e65f63a6e6527686d6527686d64f27c6e64c7736d64c7736d6351956e6280106d6280106d6260076e6230cc6d61d54d6d61d1fa6e60358c else 0x6e7bc1526e7bc0e46e7aa3216d7a32716d79c7fb6e7981526d78c1956e7833ca6e7830cc6e77563a6e76f7686e75a3ca6e75a1526e75a0cc6e7542936e7532976e74c3676d7482046e7411376e7374d26e7373cf6d7374d26d7373cf6d7343ca6d72d3ae6e72b48e6d7254386e7147736e7106386e6f57286e6e80cc6e6e158c)) else (if i < 174 then (if i < 173 then 0x70029184700255ce700212ec7001c3e770012082700103107000b4277000859d70007568700031de700011ab6e8274dc6e8271136d8274dc6d8271136d81154d6d8111956e7fe3ca6e7fe0cc6d7fe3ca6d7fe0cc6e7f47016e7f370a6d7f370a6e7f17eb6e7f16fe6d7f17eb6d7f16fe6d7ed65d6d7ea6506d7c21436e7bc3ca else 0x700ac5b5700a8531700a24ee700a20357009d5a37009c5a07009c248700994c1700993b7700974f5700960147009100a7008444d7007c4027007c2567007a6ea700745a0700742487006c1757005f4717005f1ab700581f3700562847004f4ee7004b54a70048535700424c1700421057003948d700342ce7002b1ae7002a19f) else (if i < 175 then 0x70106535700ff7c8700ff6d3700fc1de700f6636700f3795700f3607700f05c9700f055e700e955e700e6819700e06a1700da4c1700da105700d84b8700d8101700d7479700d70ad700d3047700cf826700cc7e9700c11ca700c05bb700b9216700b9082700b3797700b3303700b27f5700b2298700af568700af3e3700ae3e0 else 0x701b1337701b12d5701ad2ce701ac3107019b1e8701957e9701921ab7018f19f701811ab701701e87016b1757016807070166546701645a0701604ee701604a2701594c1701554f5701524cf7014f4847014e4837014a48d70143693701432c47014240f70139819701396777012e7677012e6a17011f7677011170b7010954a)))

private def stateWordsPart22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then (if i < 177 then 0x7022f2487022937e7022900e7022800a702253757021844d7021373a7020d2567020a6ea701ff70b701fd709701fa4cf701f7767701f76a1701e9521701e51de701d8175701d3767701d36ea701d36a1701cd3f6701cc3f9701c8421701c5471701c4051701c129d701c0203701be1ae701bd284701b633a701b62db701b32d9 else 0x702b75b5702ad2c4702a01897029e54a7029a5a370297568702971de70294767702946ea7028f0e37028554a702835687028019f7027c568702766d3702677f57026770b70266546702647097025c63670258767702586a1702505a37024f5aa7024e5e27024e5a07024e2487024a5317024752d7024455e7023f5e27023f248) else (if i < 179 then 0x7032d035703264c1703263b77032400e7032300a7032048770320380703184ef7031838f7031751f703161ca703053f6703043f970302421702fc310702fc2c4702f454a702f417b702f05a3712ef070702ef5a0702ef070702ed17b702e6070702e5064702e3028702df712702d1425702cd54a702cd1f1702cb1eb702ca3e0 else 0x7039d6467039b6a17039b27e703957f570394546703917677038c5bb7037f3037037c26c70379568703791de703765fd7037435170370767703694f57036640f703616a17035a568703533377034f7c87034f6d370347636703446a17033f5a37033e5aa7033d5e27033d5a07033b5317033952d703355e2703352487032d4ee)) else (if i < 182 then (if i < 181 then 0x704042cc703fe248703f71de703f7189703ef1e8703de1ab703dd4ee703dd11e703d94d9703d8546703d14c1703d13b7703d1105703cd4f5703cc385703ca4cf703c2487703c20b5703bf3a0703bf132703ba619703ba2bc703b82b6703b45c7703b3546703b340f703b019a703ae59d703ae568703ab767703ab2b4703a641d else 0x7046312c7045e5a37045d5a07045d248704495a3704485a0704480707044779570447281704453f4704435d8704433f2704417f5704412ec7043e5357043e4027043e2567043c4ff7043806e704344377042d5aa7042c5a0704295317042652d704231327041f6777041816e704176a1704145bb7041106e7040b2f37040a437) else (if i < 183 then 0x704da54a704da26e704da17b704d8546704d5535704d5256704d01ca704ca7f5704ca36e704c95fd704c954a704c4535704b7198704b51ca704b37c8704b36d3704ae636704ab795704ab607704a85c9704a855e7048b575704857977048568770485303704820a5704811de7047e5687047e3e37047b1de704756cb7047533a else 0x705565357055640270553767705513e77054d06e7053f70b7053f2f37053e4377053c709705376a1705372cc705325217052f1de7052c3e07051c70b7051b709705166147051460b705116a17051069c7050b7f57050b7227050a5467050872170505568704fb4c1704f0767704e74d9704e704a704dc1de704db7f5704db70b)))

private def stateWordsPart23 (i : ℕ) : ℕ :=
  (if i < 188 then (if i < 186 then (if i < 185 then 0x705e85a3705e75aa705e65a0705e3531705e152d705de55e705de1cf705da248705d2385705d20bb705c83f6705c333a705b92f3705b31de705b051f705ad399705a45687059a6a1705964ee705915a3705905a07058d4c1705894f57057b3377057b2d570577082705721ae7056479a7056460c705637407055c7f57055c2ec else 0x706786197067469370674310706742c470664427706641ae706621897065f4f57065d4cf7065b410706534ff70652498706503a0706500e37064b3f9706493e9706483e77064738e706416cb7064133a706383107062c2cc706214137061f1c3706106a17060a1da706026d370602343705f670b705f5709705ef636705ec607) else (if i < 187 then 0x7071f40f707195ce70719568707184ff70716767707163517070a3a0707026a1706fe028706ee337706e2767706e06d3706d7636706d46a1706cf5a3706ce5aa706cc531706ca52d706c7248706c04ee706c0035706b74c1706b73b7706b500e706b400a706b1487706b1380706a36147069b0de706893f6706883f970682677 else 0x70765082707647a170764745707643107075c7587075b3ed7075a42570759427707593ec70759248707570a57075454670751568707513e3707503e07074a82a7073c1107073b54a7073b26e70739546707355a3707335a0707332487072f4c17072f3b77072e5687072e1de7072b4f5707284cf707235217071f5fa7071f546)) else (if i < 190 then (if i < 189 then 0x707f654a707f617b707f4546707ee5a3707ec5a0707ec070707eb568707eb064707e17f5707df546707da7d4707d8568707d5248707d2762707c9767707c55e2707c55be707bb5e2707b65bb707b45b5707b34ee707ac4c1707a6487707945b57077a5ac707795aa7076b7bf7076b75f7076b6c97076b3377076874570765216 else 0x750f502c740f54b9740f502c750df7ed750aa4d3740aa4d3750a67ed730905e67309024e750507ed74049665730496647403a24f7500c2e77257f4887257f0b67246957372457488722223817208b4887208b3817208b0b67081769370817310708094d97080904a708011bb707fd427707fd248707fb1de707f77f5707f770b) else (if i < 191 then 0x7527a7ed752771147327309c7525b4b97525b02c7425b4b97425b02c7524f7ed7424f7ed742407ed732265e673226475751ef7ed741ef7ed731e222f751cc7ed751cc362751a336a751a32e7741a336a741a32e77318d09c751857ed7517c7ed7417a2e77514f4c27414f4c27512a7ed74107665751004dd75100114750f54b9 else 0x753c74c2743c74c2733a9448733a909c7436c665753504dd75350114753464b97534602c743464b97434602c753244c2743244c2753177527331322f7331309c743047ed742f2665742f264c742ea64c732ea64b752d12e7742d12e7752c87ed752b9734742b9734732a945d742a27347429c6657329c6647528c2997428c299)))

private def stateWordsPart24 (i : ℕ) : ℕ :=
  (if i < 196 then (if i < 194 then (if i < 193 then 0x755b62e7745b67ed745b62e7755987ed7358424e735705907357009c7354f1687354f09c735295907352909c744d67fe744d6665744d664c734d67fd734d6664734d664b744c5665754b44dd754b4114754ad4b9754ad02c744ad4b9744ad02c7547610c7447610c7546f2e77446f2e77346802b7346600b7344b572753e17ed else 0x746f57ed756e82e7756e1114756d602c746d602c756b54c2746b54c27569d5b67369522f7369509c756887ed746887ed7366d45d7366d16875665734756652e774665734746652e77564c2997464c29973635168756232e77361d4487361d09c756034dd75603114755ee02c745ee02c745db7ed755c44d3755c410c755b67ed) else (if i < 195 then 0x757fe2e7747fe7ed747fe2e7747f1665747f164c737f1664737f164b747bc7ed747bc36a757aa4c2747aa4c2737a3590747987ed7378c168747837ed747832e77575a7ed7575a2e77475a7ed7475a2e77574c7ed7374845d7574173474741734747377fe74737665737377fd737376647372545d7571429974714299756f57ed else 0x7a08205d7a0515407970135f7928935f7870146c7828946c777a94e277757803776b44e2775bd117774ed4e2774ed117774b7803764ae4f7774a14e277478803773f8803773c64e2763474f777339803773234e27625c4f777247803771c8803771ad4e27714e4e27711d4e2760f64f7770914e2738111687381109c757fe7ed)) else (if i < 198 then (if i < 197 then 0x7a31040c7a3102687b2cc7f87a2cc7f87b2c42007a2c42007b2847f87a2847f87b27e7f87a27e7f87b26e5407a26e5407b2164427a2164427b1e87e27a1e87e27b1de5f77b1de5407b1de40c7a1de5f77a1de5407a1de40c7b1ab4427a1ab4427a1895407b1325407b1322687a1325407a1322687b0824427b08205d7a082442 else 0x7b5fd5407a5fd5407b5ce40c7a5ce40c7a59d5407b5750817b57505d7a5750817a57505d7a56850c7a5682147b54a5407a54a5407b5215f77b5215407a5215f77a5215407b44d4427b44d05d7c44d4427a44d4427a44d05d7b3f63967b3f60227a3f63967a3f60227b37536f7a37536f7b3105407b31040c7b3102687a310540) else (if i < 199 then 0x7d3c657a7d3c621b7d3c60867d39776a7d3473bc7d3390187d3234527d3026ed7d25c3bc7d2473897d1c876a7d1ad67a7d14e4527d14e0867d12776a7d11d67a7d0f63bc7d0910867b82a5407a82a5407b7a12687a7a12687b7671c27a7671c27b7452007a7452007a6935407a69340c7b6771677a6771677b6195407a619540 else 0x8309e4d88309e3d88309e10f7f09e4d87f09e3d87f09e10f8308a4808308a0b18108606c7f08606c8307771f7f07771f8304d6da8304d34a8204d6da8204d34a8004d6da8004d34a8300f0807d7a94527d75776a7d6b40867d6ae0187d5bd81c7d4ed81c7d4ed67a7d4b75c07d4ae3bc7d4a167a7d47876a7d3f863d7d3ea1b0)))

private def stateWordsPart25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 0x833167df7f30d40a7f30d266832cb7f47f2cb7f4832c7366802c73667f2c11fe7f2a54348329f3948323362f832313d87f2313d87f22037c831e77df7f1e77df831e471f801e471f811b041a831aa4408319c0d58019c0d58315e34a8315e31b8215e34a8215e31b800dc6da800dc34a7e0b62127e0b6080820a062f820a034a else 0x7f45f4d87f45f3d88145206c7f45206c8344a7f47f44a7f47f424754834226e6833f5394833f5020803f5394803f5020833ee7f4833db7cc833db6da833db34a823db7cc823db6da823db34a803db7cc803db6da803db34a833be480833be0b17e3814408337b7397f37b7398337871f8332b62f8332b34a8232b62f8232b34a) else (if i < 203 then 0x7f67a06c836761667f6761667f669434836613947f6613947f61553e7f6093b383604754835b23b3805b23b3825af7df805af7df8259434a835924d88359210f7f5924d87f59210f8357e4808157a06c7f57a06c7e5730807e57305c825601427f54753e835304c88052e3b38050071f7e48855b7e4882128345f4d88345f3d8 else 0x8605024c8402c1b48401b38d8600c42b840063c47f80d53e837fa3b3807fa3b3837d371f837b134a827b134a7f79e2667f7963b38377c7f48176a1d87f76a1d8837661c07f7661c07f7551428373e681837183667f718366807080b17f70550a836be62f836be34a826be62f826be34a836966e67f68f53e7f68f40a8167a06c)) else (if i < 206 then (if i < 205 then 0x861cc24c861cc0a9861a3474861a342b8618524c8617a42b8614f4a78414439c8612a24c86124555841245548510f1798410c072861007ca861006d5860f57b7860f562d860f25d4840f25d3860e758a840d114b860b01f9840b01f8860aa33c860a624c860971568407d4058407d259840591f88405713a8405512f86053683 else 0x862d142b862c85e5862c824c862b95c2862b324c842a92fe862a21b5842953cd842951558628c3fd862776d58427367c84272589842720978426907b8526617986262539862621728625b7b78625b62d8624f5e58424f5e48624024c8622c1568622c13b84205097851fe179841fb03f861ef5e5861ef24c841e63cd861cc5e5) else (if i < 207 then 0x843b51d4853b31a2863b23f1843b23f0843ad59b863a8420863a80988439a0e1843771d484354717863507ca863506d58434953884349171863467b78634662d8633e5e5863244a7843194f18431939286315513863151c784315512843151c68431367c843132b0863045e5842e7072842e4060862e172c862dc33c842d3057 else 0x844df392844df120854d8179844d3072844b924b844b61d4864b47ca864b46d5864ad7b7864ad62d864aa5d4844aa5d38649a03b8447f1f88447d3df864766cd8646f42b844666118446412f844390978443906f854341798743243186432431864321728441206f86406431863e124c863cd156863c74a7863c70ef843bd39c)))

private def stateWordsPart26 (i : ℕ) : ℕ :=
  (if i < 212 then (if i < 210 then (if i < 209 then 0x865e0227845e0226845df1d4865db24c865c46cd865c433c865b642b865b624c8659824c8457081e8457067c84557538845574058454f6f98454f67c8454e5898454e0978454e06f845425548454207b8553e1798653a4318653a1728453339c8452981e8452967c8652858a8652809884506538864f8555844f8554844f7239 else 0x846d9171866d662d866b54a78469e3ac8469e13d8469567c846952b08468c20b8468c07b8668824c8466d6f98466d2fe8666542b866651b58466542a846651b48665f040866523ce846523cd8464f0e18664c3fd8464c3fc846356f98662814c8462814b8462612f8662342b8461d7878461d67c866036d586603345865ee62d) else (if i < 211 then 0x847ea060847c25d3867bc5e5867bc474867bc24c867aa4a7847a381e8479c554867985e58478c6f98678342b8678324c867750408676f3ce8675a5e58675a42b8675a24c857541ee867531f98674c5e584748792867415c28473424b8472d1d48672b3ce847252fe867143fd8671003b866f524c866e842b866e16d5866dd24c else 0x884d607d884d60598946820e894661408944b6ac893a9349893a931a893137cb89313349882ea059892a93498829c07d89273349892267f18922636c891e27cb8918d349890907f18904907d8804907d8682755584827554848116f98481167c867fe42b867fe24c847fe42a847fe24b857f4179867f3194847f3193847ed072)) else (if i < 214 then (if i < 213 then 0x897f107d897f1059887f107d887f1059897a36d98978c62e89748349897375578973707d887375578873707d89725349896957cb896953498966d62e8966d3498963562e8961d3498961d31a895847f1895706d989570349885706d9885703498954f62e8954f349895296d989529349894d6557894d607d894d6059884d6557 else 0x921ad09b901901b19214e328921273d39211d09b910fe57b910fe21c8f7765f38f77625f8f7505f38f75025f8f6e325f8f5a10f98f2ca25f8f28225f8f16325f8e16325f8f0ae25f8b7212608d5a34b08d5a30fa8c5a34b08c5a30fa8b5a34b08b5a30fa8d3ed2608c3ed2608b3ed2608a7015a78a2895a78981162e89811349) else (if i < 215 then 0x9070f63e916df57b936ae15b926ae15b9169a76b9065176b9060676b9160157b91601453925bd58f9055276b924ed58f924ed09b914b257b914b221c924783d39046b57b923f8044923ea731923c67ae923c66b9923c6328923973d39039076b9134e57b9134e21c9230215b9029276b902926ee9127557b9027557b9224715b else 0x9632b4ec9632b0309430d8109430d2a8942cb54c952c75d1942c178b942a52f99423127094220136941e7524951e41e19519c4629615e4ec9615e4a0950dc4ec950dc11c960a04ec960a00309409e54c9409e270940862d7940771e09604d4ec9604d11c9504d4ec9504d11c9076e76b927573d39071576b907153539170f63e)))

private def stateWordsPart27 (i : ℕ) : ℕ :=
  (if i < 218 then (if i < 217 then 0x966be4ec966be0309468f66c9468f2a89467a2d79467661c946692f99466118b9461566c946091e0955b21e1965af525955af525965944ec9459254c9457a2d7965605d19454766c9552e1e1955001e19445f54c9445f270944522d79444a54c944243a4953f51e1953f518c963db4ec963db11c953db4ec953db11c9437b270 else 0x9c2756bb9c1907329b190732a00fe7afa00fe6bc9f0fe7af9f0fe6bc9e0fe7af9e0fe6bc9a7768089a7508089a6e38089a5a14e69a2ca8089a2828089a16380899163808980ea8059a0ae808975a34e8973ed80a9480d66c957fa1e1967b14ec9479e810947961e09476a76194766747947555d0947185d0957083a59470561c) else (if i < 219 then 0x9e6df6bc9d6ae5f1a069a3d69f69a3d69e69a3d69c6513d5a06016bca06013299f6016bc9f6013299e6016bc9e6013299c5523d5a04b27afa04b26bc9f4b27af9f4b26bc9e4b27af9e4b26bc9c46b6bb9c3903d5a034e7afa034e6bc9f34e7af9f34e6bc9e34e7af9e34e6bc9c2923d59c29215ca02756bc9f2756bc9e2756bc else 0x9c76e3d59c7154fd9c7153d59e70f046a06df6bc9f6df6bc))

private def stateWords (i : ℕ) : ℕ :=
  if i < 220 then (if (i / 8) < 14 then (if (i / 8) < 7 then (if (i / 8) < 3 then (if (i / 8) < 1 then stateWordsPart0 i else (if (i / 8) < 2 then stateWordsPart1 i else stateWordsPart2 i)) else (if (i / 8) < 5 then (if (i / 8) < 4 then stateWordsPart3 i else stateWordsPart4 i) else (if (i / 8) < 6 then stateWordsPart5 i else stateWordsPart6 i))) else (if (i / 8) < 10 then (if (i / 8) < 8 then stateWordsPart7 i else (if (i / 8) < 9 then stateWordsPart8 i else stateWordsPart9 i)) else (if (i / 8) < 12 then (if (i / 8) < 11 then stateWordsPart10 i else stateWordsPart11 i) else (if (i / 8) < 13 then stateWordsPart12 i else stateWordsPart13 i)))) else (if (i / 8) < 21 then (if (i / 8) < 17 then (if (i / 8) < 15 then stateWordsPart14 i else (if (i / 8) < 16 then stateWordsPart15 i else stateWordsPart16 i)) else (if (i / 8) < 19 then (if (i / 8) < 18 then stateWordsPart17 i else stateWordsPart18 i) else (if (i / 8) < 20 then stateWordsPart19 i else stateWordsPart20 i))) else (if (i / 8) < 24 then (if (i / 8) < 22 then stateWordsPart21 i else (if (i / 8) < 23 then stateWordsPart22 i else stateWordsPart23 i)) else (if (i / 8) < 26 then (if (i / 8) < 25 then stateWordsPart24 i else stateWordsPart25 i) else (if (i / 8) < 27 then stateWordsPart26 i else stateWordsPart27 i))))) else 0


private def historyCodesPart0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0xe3b1a0e31bb0e31ae0e2ce30e26ce0bb3300bb3180bb2690bb2640bb2490bb1ac0bb1ab0bb1a30bb1990bb18c0bb0ec0bb0e30bac3b0b8ec90b8ec60b8ec30b8e3b0b8e330b8cec0b38ec0b339a0b338c0b332c0b2cec06ce3806cbb106cb8e else 0xec6b20ec6b10ec68e0ec68c0ec3b30ec3b20ec3b10ec3a30ec2ec0eb3180eb23b0eb2330eb1990eb18c0eb0b30eac9b0eac990eac390e8ecc0e8ec60e8ec30e8e330e8cb30e4e6b0e4e6a0e4e680e4cec0e4b3b0e4b380e3b330e3b310e3b26) else (if i < 3 then 0x18cbb118cb3818bb3318bb2618bb1a18bb1818bb0e18bb0b18b3b218b3b118b38e18b38c189bb2138bac0eec6b0ecec60eccc30eccc20ecc630ecc620ecb2c0ecb2b0ecb0e0ecb0b0eca3b0ec9b30ec9b00ec9a60ec9a40ec9930ec8b30ec6b3 else 0x1a3b1a1a3b181a3b0e1a3b0b1a33b21a33b11a338e1a338c1a2ce3199acb199aca199ac3199ac2199ab2199ab0199a3b18ecb218ec6b18ec6818eb3218eb1a18eb0b18e8cb18e3b118e3b018e3a318e38e18cecb18ceca18cec818ce3818cbb2)) else (if i < 6 then (if i < 5 then 0x1acc621acb231acac91acac31ac9a61ac9a41ac9931ac6b31ac6b21ac6b11ac6b01ac6ac1ac68e1ac68c1ac6331ac3b21ac3b01ac3a31ac3921ac38b1ac3891ac2e31ac2cb1ab3301ab3181ab2691ab2491ab1991ab18c1ab0eb1a3b331a3b26 else 0x249b8e23b31823b26023b1ac23b1ab23b1a323b19923b18c23b0e423b0e323b0bb23b0b823b0b3233b31233b26233b1a2338ec2338e322ce3b22ce331bb2cc1bb2c61b3ab31b3ab11b38e31b2ec61b2e3b1aec991aec6a1accc31accc21acc63) else (if i < 7 then 0x26cec626ce3b26ccc226cc6326cc6226c99326c98626c93326c1b326c1b226bb2626bb1a269b1326992626939a269398264eb2264eb1264eb0264eac264e8e264e8c264e2e264cb8261b3a260eec260ece24ce3a24ce2e24ce2c24acb3249bb1 else 0x2b330b2b318e2b318b2b2cec2b2cce2b26cc2b26c92b26c12b26992b26932b264e2b264c2b249b2b199a2b18ce2b18cb2b0eb32b0eb12b0e4e2b0e4b2b0e312938ce2938cb28ec3926ecb226ecb126ecb026ecac26ec6b26ec6a26e3b226e3b1)))

private def historyCodesPart1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then (if i < 9 then 0x2cb3b12cb23b2cb2332cac9b2cac992cac392cac382c9a642c9a4e2c993a2c8ecc2c8ec62c8cec2c8ce32c6b312c6b2b2c6b262c6b1a2c6acc2c6ac62c68ec2c68ce2c3b2c2c3b222c3b0e2c3b0b2c3a3b2c392c2c38b32c389b2c2e3b2b330e else 0x2e38ec2e38ce2e33b22e338e2cecb32cecb22cecb12cecb02cecac2cec9a2cec992cec8e2cec8c2cec6b2cec6a2cec682ce3b22ce3b12ce38e2ce33b2ce3382ccec62cce692cce682cce332cccb22ccc3a2ccc2e2cc63a2cc62e2cbb1a2cb3b2) else (if i < 11 then 0x2eccc22ecc632ecc622ec9b22ec9a62ec9a42ec9932ec9832ec9262ec6b32ec6b22ec6b12ec6b02ec6ac2ec68e2ec68c2ec6662ec6332ec6322ec3b32ec3b22ec3b12ec3b02ec3922ec38e2ec38c2ec2ec2ec2ce2eb0ec2e3b262e3b1a2e3b0e else 0x324acb31bb2c31aec931aec6318ecb318ec6318eb3318eb1318eb0318e8c318e3b318e3a318e38318bb3318bb2318bb1318bb0318b3b318b383189bb30eb2330eb0b30eac930eac330bb3330bb2630bb1a30bac330b8e330b33930b3322eccc3)) else (if i < 14 then (if i < 13 then 0x338e3b338e38338cec338ce3338bb1338b3b3338ce332cbb330eb2330eb0330eac330bb3330bb2330bb1330bac330b8e330b3332eccc32ecc632ec9b32ec9a32ec9932ec6b32ec6a32e33832cec932cec632ce3b32ce3832ccec32cbb132938c else 0x38bb1a38bac338b3b138b38e389b3b389b3833b31833b2cb33b2ca33b2c333b2b333b2b233b2b133b2b033b26c33b26933b26433b23b33b23333b1ac33b1ab33b1a333ac66339a6b339a6a339a3a339a38338ec9338ec6338eb3338eb1338eb0) else (if i < 15 then 0x38ec9938ec6b38ec6a38ec6838ec6638ec3b38ec2e38eb3238eb1a38eb0b38e8cc38e3b238e3b138e3b038e38e38e38c38e33b38e33838cec938cec638ceb138ce3b38ce3838ce3338cbb338cbb238cbb138c6ec38c6bb38bb3338bb3138bb26 else 0x39ab3139ab2639ab1939ab1839a6b239a6ac39a3b339a3b239a3b139a3b039a3ac39a38e39a33b39a338398ecb398ec8398ec6398eb3398eb1398eb0398e3b398e383939ac3939ab3939a33933b2392cec392ce338eccc38ecc638ec9b38ec9a)))

private def historyCodesPart2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 0x3ac2cc3ab3303ab3183ab26c3ab2693ab2643ab2493ab1993ab18c3ab0eb3ab0e43a3b333a3b313a3b263a3b1a3a3b193a3b183a3b0e3a3b0b3a38ce3a33b23a33b13a338e3a33383a32ce3a32cc39acb239acac39ac3b39ac3a39ac3839ab33 else 0x3b0ec33b0e8c3b0e4e3b0e4c3b0e4b3b0e313b0bb23b0bb03b0b8e3b0b383acca43acc923acc633acc623acb233acac93acac33ac8ec3ac8ce3ac6b23ac6b03ac68b3ac6663ac6333ac3b33ac3b23ac3b13ac3b03ac3a33ac3893ac2ec3ac2e3) else (if i < 19 then 0x3b26c93b26c13b26993b26933b264e3b260e3b23b23b23b13b23b03b233b3b23383b22ce3b1acc3b1acb3b1aca3b1ac93b1ac63b1ac33b1ac23b1ab33b1ab23b1ab13b1ab03b1a3b3b1a333b199a3b18ce3b18cb3b0ecc3b0eca3b0ec93b0ec6 else 0x49bb2c49bb2b49bb1a49b8ec49aec949aec63bb1ac3b3b1a3b330e3b330b3b318e3b318b3b2cc63b2cb23b2cac3b2c9a3b2c993b2c6b3b2c6a3b2c3b3b2c3a3b2c383b2c2e3b2b333b2b313b2b263b2b243b2b193b2b183b2b0e3b28ec3b26cc)) else (if i < 22 then (if i < 21 then 0x4e8ce34e6b2c4e6b2b4e6b0e4e6acc4e6ac94e6ac64e69ab4e68ec4e68ce4e63b24e63b14e63ac4e638e4e33ac4e338e4e32ec4e2ecc4e2ec94e2ec64e2eb04cec8e4ce3ac4ce2ec4ce2ce4cb8ce4b3b2c4b3b2b4b38ec4b38e34acb3b4acb33 else 0x62ec3862ec2e62ec2c62cecb62cec962cec862cec662ce3862ce33626ecb626eca61b3ab60eec660ecec4eb2c84eb2b24eb2b04eb1ac4eb0ec4eb0e84eb0e24eaccc4eacc64eac9a4eac924eac664eac634eac3a4e8ec94e8ec64e8ec24e8cec) else (if i < 23 then 0x649aec63b2cc63b2c963b2c663b23b63b1ac63b1ab63b1a363acca63acc963ac6b63ac6863ac2e63a32c638ec6638ec2638e8c638e3b633b2c633b2b633b236338e3632ec9632ec6632ce362eccc62ec9862ec6b62ec6a62ec6862ec6362ec39 else 0x66b2c866b2b266b2b066b0ec66b0e866b0b266ac9a66ac9266ac3a668ecc668ec2666b2c666b2b666b0e666b0b666ac9666ac36668ec64eb2c64eb2b64eb1a64eb0e64eacc64eac964eac664eac364e8ec64e8ce64e2ec64cb8c649bb2649b8e)))

private def historyCodesPart3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 0x6ac39269b13869ac8e69ac8c69ab2669ab0e69926e69926b6939a66939a369398e68eccc68ecc668ec9968ec9868ec6b68ec6a68ec6868ec6368ec3968ec3868ec2e68ec2c68eb0e68e38e68e38c68cec968cec668ce3b68ce3368b38e68b38c else 0x6b1ac96b1ac66b1ac36b1ab36b1ab16b1a3b6b1a336b18ce6b0ecb6b0ec86b0ec36b0ec26b0e8e6b0e4b6b0e2c6b0e266b0b8e6b0b2c6accc36accc26acc636acc626ac9b36ac9a66ac9a46ac9936ac9266ac6666ac6336ac6326ac3ac6ac393) else (if i < 27 then 0x6ccc2c6cc6386cc62c6cc6266cbb1a6cb8ec6c99386c986c6c93386c4e2e6c1b386c1b2e6bb26c6bb2646bb1ab6b330e6b330b6b318e6b318b6b2c8e6b2c8c6b2b266b2b0e6b26996b26936b264e6b23b36b23b16b233b6b1acc6b1acb6b1aca else 0x8bb0b38bac3b8b3b2c8b3b268b3b238b3b1a8b38ec8b38e38b38ce89bb2c89bb2b89b3b189b38e86ceac83bb1a83b3b16ecb336ecb2b6ecb1a6ecb0e6ecacc6ecac66ec6b26ec6b06ec6ac6e3b266e3b1a6cec6a6ceacc6ceac66ce3b16ce38e)) else (if i < 30 then (if i < 29 then 0x8cec6a8cec688ceb198ce3b28ce3b18ce38e8ce33b8ce3388cce338cbb338cbb318cbb268cbb1a8cb3b28cb3b18cb38e8cb33b8c6ecb8c6bb28c6bb18bb3308bb3188bb2698bb2648bb2608bb1ac8bb1ab8bb1a38bb18c8bb0e48bb0e38bb0bb else 0x8ec2ec8ec2e38ec2ce8eb3298eb3248eb1ac8eb1a28eb0ec8eb0bb8eb0b88e8cce8e8cb38e3b268e3b1a8e3b0e8e3b0b8e3a338e38ec8e38ce8e33b28e33b18e338c8cecc68cecb28cecb08cecac8cec9b8cec9a8cec998cec8e8cec8c8cec6b) else (if i < 31 then 0x926bb2926bb18eccc38eccc28ecc638ecc628ecb318ecb268ecb1a8ec9b38ec9b28ec9b08ec9a68ec9a48ec9938ec9838ec8ec8ec6b38ec6b28ec6b18ec6b08ec6ac8ec68e8ec68c8ec6668ec6338ec6328ec3b28ec3b08ec3938ec3928ec38c else 0x939aca939ac3939ab3939ab2939ab1939a6a939a3b939a339398ec9398eb9398e3938ceb938ce3938cbb938bb3938bb2938bb1933b239338eb9338bb9338b3932e3392cecb92ceca92ce3b92ce3892b2ce92b2cc926ecb926eca926ec6926e3b)))

private def historyCodesPart4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 0x98ecb198ec8e98ec6b98ec6a98ec6898eb3298eb1a98eb0b98e3b198e38e986cea983bb1983b3b93acb293acac93ac6b93ac3b93ac3a93ac3893ab3393ab3193ab2693ab2493ab1993ab1893ab0e93a3b293a3b193a3b093a33b93a338939acb else 0x9a3b1a9a3b0b9a3ac39a38e39a33b19a338e99acb299acac99ac3b99ac3a99ac2c99ab2699ab2499ab0e99a3b399a3b0993acb993aca993ac6993ac3993ab3993ab2993ab1993ab0993a3b993a339938bb9932e39926ec9926e39926bb98ecb3) else (if i < 35 then 0x9acb239acac99acac39ac8ec9ac8ce9ac3b29ac3b09ac3a39ac3899ac2cb9ab3309ab3189ab26c9ab2699ab2649ab2499ab1999ab18c9ab0eb9ab0e49a6c4e9a6b239a6ac99a6ac39a649b9a649a9a4e699a4e689a4e639a3b339a3b319a3b26 else 0xa33b1aa338eca338cea3338ca32ceca32ccea2ce3ba2ce339bb2ca9bb2c69bb2c39bb2b39bb2b19bb1ac9bb1ab9b8ec99b8ec69b3b1a9b38ec9b330b9b318e9b318b9b31899b264e9b261b9b24ce9b138b9b06ce9b06cb9aec9b9aec999aec6a)) else (if i < 38 then (if i < 37 then 0xa6ac99a6ac39a649bba649b8a649aea4e69aa4e68ea4e63ba4e63aa4e638a4e33aa4e338a4e32ea3b330a3b318a3b264a3b260a3b1aca3b1aba3b1a3a3b199a3b18ca3b0e4a3b0e3a3b0bba3b0b8a3b0b3a3ac3ba38e3ba38e33a38ceca33b26 else 0xac3939ac392cac38c6ac38b3ac389bac2eccac2ec6ac2e3bac2e33ac2cceac2cb3ab330eab330bab318eab318bab26ccab2699ab2693ab264eab264cab249bab199aab18ceab18cbab0eb3ab0eb1ab0e4eab0e4ba6c4e2a6b23ba6b233a6ac9b) else (if i < 39 then 0xac926eac8eccac8ec6ac8cecac6b31ac6b2cac6b2bac6b26ac6b1aac6b0eac6b0bac6accac6ac6ac68ecac68ceac68b3ac666bac666aac6668ac633bac632eac3b31ac3b2cac3b26ac3b22ac3b1aac3b0eac3b0bac3accac3ac6ac3a3bac3a38 else 0xb06cbbb06cb8aec9b2aec9b0aec993aec6acaccc3aaccc2eacca4eacc92bacc63bacc63aacc62eacc62cacb3b2acb3b1acb33bacb23bacb233acac9bacac99acac39acac38ac9b33ac9b31ac9b26ac9b24ac9b06ac9a64ac9a4eac993aac9932)))

private def historyCodesPart5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 0xb0ec3bb0ec3ab0ec2eb0eb31b0eb19b0eb18b0e8ecb0e8e3b0e8cbb0e4e6b0e4ceb0e4b3b0e3b3b0e3b2b0e3b1b0e31bb0e31ab0e2ceb0e26cb0bb33b0bb31b0bb26b0bb24b0bb19b0bb18b0bb0eb0b8ecb0b8ceb0b38eb0b338b0b2ceb06ce3 else 0xb1ab31b1ab26b1ab24b1ab19b1ab18b1ab0eb1a3b3b1a3b2b1a3b1b1a3b0b1a33bb1a338b1a2ceb199acb199abb199a3b18cecb18ce3b18cbbb18cb3b138bab0ecccb0ecc6b0ecb2b0ecb0b0eca3b0ec9bb0ec9ab0ec99b0ec8bb0ec6bb0ec68) else (if i < 43 then 0xb24ce2b249bbb249b8b23b31b23b26b23b1ab23b19b23b18b23b0eb23b0bb233b3b233b2b233b1b2338eb22ce3b1acccb1acc6b1acb2b1acacb1ac9ab1ac99b1ac6bb1ac6ab1ac68b1ac63b1ac3bb1ac3ab1ac39b1ac38b1ac2eb1ac2cb1ab33 else 0xb2c389b2c2e3b2b330b2b318b2b26cb2b269b2b264b2b249b2b199b2b18cb2b0ebb2b0e4b2b0e3b28ec3b26cccb26cc6b26c99b26c98b26c93b26c1bb269b1b26992b26939b264ebb264eab264e8b264e2b264cbb261b3b260eeb260ecb24ce3)) else (if i < 46 then (if i < 45 then 0xb318b3b3189bb2ec6bb2ec6ab2e3b2b2e3b1b2cec9b2cec6b2ccecb2ccc3b2ccc2b2cc63b2cc62b2cb23b2cac9b2cac3b2c9a6b2c9a4b2c993b2c8ecb2c8ceb2c6b3b2c6b2b2c6b1b2c6acb2c68eb2c68cb2c3b2b2c3b0b2c3a3b2c392b2c38b else 0xb3b264b3b23bb3b233b3b1acb3b1abb3b1a3b3ab31b3ab19b38ec9b38ec6b38e3bb38e38b38cecb38ce3b33b1ab339a6b339a3b338ceb332cbb330ebb330eab330bbb330bab330b8b330b3b32938b324acb318ecb318ebb318e8b318e3b318bb) else (if i < 47 then 0xbb18cebb18cbbb0eccbb0ec9bb0ec6bb0ec3bb0e4bbb0e3bbb0e31bb0bb0bb0b38bac3b3bac3b2bac3b1b8ec9bb8ec9ab8ec99b8ec6bb8ec6ab8ec68b8ec39b8e3b1b8e33bb8cec9b8ce3bb3b2ccb3b2c9b3b2c6b3b2c3b3b2b3b3b2b1b3b269 else 0xbb2cccbb2cacbb2c6bbb2c6abb2c68bb2c3bbb2c3abb2c39bb2b33bb2b31bb2b19bb2b18bb26c9bb26c1bb269bbb2699bb2693bb264ebb260ebb249bbb1accbb1acbbb1acabb1ac9bb1ac6bb1ac3bb1ab3bb1ab2bb1ab1bb1a3bbb1a33bb199a)))

private def historyCodesPart6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 0xc389b3c2ecccc2ecc6c2ec9ac2ec99c2ec92c2ec6bc2ec6ac2ec68c2ec66c2ec63c2ec3bc2ec38c2eb0ec2e3b2c2e3b1c2e3b0c2e38ec2e38cc2e33bc2ce3bc2cce6c2cce3c2cccbc2cb3bc1b38ec1b2ecc1b2e3bb330ebb330bbb318ebb318b else 0xc3b28ec3b26cc3b269c3b264c3b22cc3b1acc3b1a3c3b0ecc3b0e8c3b0bbc3acc6c3ac8ec3ac8cc3ac66c3ac63c3ac2cc3ab26c3ab0ec3a3b3c3a3b1c3a3b0c3a38cc3a32cc3939ac3933bc392cec38eccc38ec9c38ec6c38c6ec38c6bc38b38) else (if i < 51 then 0xc666b2c666b0c666acc6668ec63b2cc63b1ac63accc63ac6c63ac2c63a32c638ecc638e8c638e3c633b2c6338ec632ecc632cec62eccc62ec9c62ec6c62ec3c62ec2c62cecc62ce3c626ecc4e2ebc3b330c3b318c3b2cbc3b2cac3b2c3c3b2c2 else 0xc6b330c6b318c6b2c8c6b2b2c6b2b0c6b269c6b264c6b1acc6b1abc6b1a3c6b18cc6b0ecc6b0e8c6b0e4c6b0e2c6b0b8c6b0b2c6acccc6acc6c6ac9ac6ac92c6ac66c6ac63c6ac3ac68eccc68ec9c68ec6c68ec3c68ec2c68cecc68ce3c68b38)) else (if i < 54 then (if i < 53 then 0xc9938bc9932ec986cec983bbc983b3c9338ec9338bc92b2cc926ecc926e3c8ecc6c8ec98c8ec6bc8ec6ac8ec68c8ec66c8ec63c8ec39c8ec38c8ec2ec8ec2cc8ceccc8cec9c8cec6c8ce3bc8ce38c8b38ec8b38cc6ecb3c6ecb1c6bb26c6bb1a else 0xcaccc2cacc63cacc62cac9b3cac9b2cac9b0cac9a6cac9a4cac993cac926cac666cac633cac632cac3accac393cac392cac38cca4e33ca4e32ca3b0ec9b330c9b318c9b264c9b261c9b24cc9b06cc9a6c4c9a649c9a4e6c993acc993abc993a3) else (if i < 55 then 0xcb318ecb318bcb2ec6cb2c8ecb2c8ccb2b26cb2b0ecb2699cb2693cb264ecb23b3cb23b1cb233bcb2338cb1acccb1acacb1ac9cb1ac6cb1ab3cb1ab1cb1a3bcb1a33cb0ecbcb0ec8cb0ec3cb0ec2cb0e8ecb0e4bcb0e2ccb0e26cb0b8ecaccc3 else 0xcc638ecc62eccc62cecc626ecc3ac8cc3ac2cc3ab2cc3ab0cc2ecccc2ec9cc2ec6cc2eb0cc2e38cc2ccecc2ccccbb330cbb318cbb26ccbb269cbb264cbb1accbb1abcb8ec9cb8ec6cb8ce3cb3b26cb3b1acb38eccb38e3cb33b1cb330ecb330b)))

private def historyCodesPart7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 0xce3b26ce3b1ace3b19ce3accce3ac6ce3ac2ce38ecce38e3ce33b2ce33b1ce338ece2ec6ce2cecccec6bccec6acce69acce68ecce338cccb2eccc3acccc3abccc2ecccc2ebccc2e3ccc2ccccb2eccca4e3cc92b2cc63b2cc63b1cc63accc63a3 else 0xe26cece26ce3cecc62cecb31cecb2ccecb2bcecb26cecb1acecb0ececacccecac9cecac6cecac3cec9b2cec9a6cec9a4cec993cec8eccec8cecec6b3cec6b2cec6b1cec6b0cec6accec68eceb199ceacc6ceac66ce69acce69abce68ebce68e3) else (if i < 59 then 0xe3ac6be3ac68e3ac2ee3a333e38ec9e38ec6e38ec3e38e3be38e33e38cece38ce3e33b26e33b1ae33ac6e338ece338e3e338cee32ecce32ec9e32ec6e31bb2e31aece2eccce2ecc6e2ec9ae2ec99e2ec6be2ec6ae2ec68e2eb0ee2cec6e2ce3b else 0xe68cece68ce3e63b2ce63b23e63b1ae63acce63ac6e63ac2e638ece638e3e4e6b2e4e6b0e4e6ace4e68ee4e68ce4cec8e4b3b2e4b38ee3b330e3b318e3b26ce3b269e3b264e3b1ace3b1abe3b1a3e3b199e3b0ece3b0e4e3b0bbe3accae3acc9)) else (if i < 62 then (if i < 61 then 0xe8ec66e8ec63e8ec39e8ec2ee8ec2ce8e33be8cec9e8cec6e8ce3be8cce3e8cb3be8cb33e6b2c8e6b2b2e6b2b0e6b0ece6b0e8e6b0e2e6accce6acc6e6ac9ae6ac66e6ac63e69ac8e69ab2e69ab0e68ecce68ec9e68ec6e68ec2e68eb0e68e38 else 0xeb0ecbeb0ec9eb0ec8eb0ec6eb0ec3eb0ec2eb0e8eeb0e26eb0bb3eb0bb1eb0b8ceb0b33eaccc3eaccc2eacc63eacc62eac9b3eac9a6eac9a4eac993eac926eac666eac633eac632eac3aceac393eac392e8eccce8ecc6e8ec98e8ec6be8ec68) else (if i < 63 then 0xec3b26ec3b1aec3b0eec3a32ec3939ec3933ec392cec38ecec38c6ec2ec9ec2ec3ec2e3bec2ce3eb3293eb324aeb318eeb318beb2c8eeb2c8ceb2b26eb2b0eeb23b3eb23b1eb233beb1acbeb1acaeb1ac3eb1ac2eb1a2ceb199aeb18ceeb0ecc else 0xec8ec9ec8ec6ec8ec3ec8ec2ec8cecec8ce3ec8b38ec6b33ec6b31ec6b2cec6b2bec6b26ec6b1aec6b18ec6b0eec6b0bec6accec6ac9ec6ac6ec6ac3ec68ecec68ceec666bec666aec6668ec633bec6338ec632eec632cec3b33ec3b31ec3b28)))

private def historyCodesPart8 (i : ℕ) : ℕ :=
  (if i < 65 then 0xecb2c8ecb2b2ecb2b0ecb269ecb264ecb1acecb1abecb1a3ecb0ececb0e8ecb0e4ecb0e2ecb0b8ecacccecacc6ecac9aecac92ecac66ecac63ecac3aeca3b0ec9b33ec9b31ec9b26ec9b24ec9b06ec9a6cec9a64ec9a4eec993aec983bec926e else 0xeec6b1ecec6becec6aeccc3aeccc2eecc63becc63aecc638ecc62eecc62cecb330ecb318)

private def historyCodes (i : ℕ) : ℕ :=
  if i < 66 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then historyCodesPart0 i else historyCodesPart1 i) else (if (i / 8) < 3 then historyCodesPart2 i else historyCodesPart3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then historyCodesPart4 i else historyCodesPart5 i) else (if (i / 8) < 7 then historyCodesPart6 i else (if (i / 8) < 8 then historyCodesPart7 i else historyCodesPart8 i)))) else 0


private def descriptorsPart0 (i : ℕ) : ℕ :=
  (if i < 3 then (if i < 1 then 0xaeb1980004382b1980004310000800043100000000431000000803310000804033100000040331000000003310000008023100000040233000b040442200028002422000200024210000800042300018404322000080023220000000232aeb1980003282b1980003210000800032100000000321000080402210000004022100000000221000000801210000004012100008000311000080002110000000021100000000111000080001010000000000 else (if i < 2 then 0x10000808044100000080441000080404410000004044100000000441000080c0341000000c03410000008034beb19804034100000040344002c9008534002c1008534000b8808533000b0804533000988045330003840453300030404533000b0004533000380045320000840253200028002532000200025310000800053100000000534000c90084340006900843400039008433000180044320000840243200000402432000080024320000000243 else 0x3000b0804643000a08046430009080464300018804643000b040464300098404643000b000464300038004643000300046420002840264200020402642000084026420002800264200020002642000080026410000800064100000000645000ba010544000c880854400068808544000388085450019880454300030804543000188045430001800454200008002542000000025410000808054aeb1980005482b198000541000080005410000000054)) else (if i < 4 then 0x20000c0c0562000040c0561000081c0465001980c04620000c0c0462000040c0464000b840a854000b8008753000b000475300098004752000280027520002000275200008002751000080806582b198000651000080006570b1980405510000804055100000040551000080c0451000000c0455001980c0351000000c035500b1a010645003b20106440023900864400231008644000e9008644000e1008644002c8808644002c0808644000b840864 else (if i < 5 then 0x4002c41c0684002c01c0684002b01c0684000ec1c0684000cc1c0684002c43c0584000ec3c0583000b03c05840002c3c0483000ac0c06730008c0c0673000380c0673000ac1c05730008c1c05720002c1c05720000c1c05720002c3c04720000c3c04720000c3c0372000043c0372000003c0374000b800a9630002c002863000240028670b1980406620002c040662000240406620000c0406620002c0c0562000280c0562000240c0562000200c056 else 0x4002cc1c068)))

private def descriptors (i : ℕ) : ℕ :=
  if i < 6 then descriptorsPart0 i else 0


private def wordAt (table : ℕ → ℕ) (width i : ℕ) : ℕ :=
  ((table (i / 32)) >>> (width * (i % 32))) % (2 ^ width)

/-- The original state at position i, decoded from Ho's state chunks. -/
def stateAt (i : ℕ) : State :=
  let word := wordAt stateWords 32 i
  let d := wordAt descriptors 44 (word >>> 24)
  ⟨((d % 16 : ℕ) : ℤ) - 4, (((d >>> 4) % 16 : ℕ) : ℤ) - 4,
    (d >>> 8) % 32, (d >>> 13) % 32, (d >>> 18) % 16,
    wordAt historyCodes 24 ((word >>> 12) % 4096),
    decode ((d >>> 22) % 262144) ((d >>> 40) % 16),
    wordAt historyCodes 24 (word % 4096)⟩

def stateIndex : BinaryTree (ℕ × State) := intervalIndex stateAt 13 0 7014

theorem state_lookup {i : ℕ} (hi : i < 7014) :
    indexedLookup i stateIndex = some (stateAt i) :=
  intervalIndex_lookup stateAt 13 0 7014 i (by decide) (Nat.zero_le i) hi

theorem state_entries (s : State) (i : ℕ) :
    (i,s) ∈ indexedEntries stateIndex ↔ i < 7014 ∧ s = stateAt i := by
  simpa [stateIndex] using intervalIndex_mem_iff stateAt 13 0 7014 (by decide) (i,s)

end Queens.Finite.Data

-- Queens.Finite.History
/-!
# The checked history graph

This file checks the twelve-symbol presentation of Definition 11 and
Proposition 17: encodings are bounded and unique, every labeled edge has a
listed destination, and the vertex and edge counts agree with Section 6.2.
The graph interfaces for arbitrary history lengths are in `HistoryCore`;
these checks concern the concrete graph used for the main theorem.
-/

namespace Queens.Finite

set_option maxRecDepth 100000 in

set_option maxHeartbeats 20000000 in
-- Kernel reduction checks the complete finite certificate at this declaration.
/-- Proposition 17: the supplied graph has no duplicate or malformed vertices,
and every allowed transition stays inside it. The balanced-table checker reduces
to an ordinary proof checked by the Lean kernel. -/
theorem historyGraph_wellFormed : Data.historyGraph.WellFormed :=
  checkHistoryGraph_sound (by decide +kernel)


end Queens.Finite

-- Queens.Finite.Seed
/-!
# The first thirty queens

Section 6.1 of *Greedy Queens and the Golden Ratio* starts the local calculation
before column 30. The table here is checked against the greedy rule itself:
each listed row is unattacked, and every smaller row is attacked. The uniqueness
of the least available row identifies the table with the actual sequence `q`.
Thus the table is data, not an assumption about the greedy sequence.
-/

namespace Queens.Finite

/-- Section 6.1: the displayed first thirty rows, used as a finite certificate. -/
def seedRows : List ℕ :=
  [0, 2, 4, 1, 3, 8, 10, 12, 14, 5,
   7, 18, 6, 21, 9, 24, 26, 28, 30, 11,
   13, 34, 36, 38, 40, 15, 17, 44, 16, 47]

/-- Section 6.1: read an entry of the finite row certificate. -/
def seedRow (n : ℕ) : ℕ := seedRows[n]?.getD 0

/-- Section 6.1: every listed queen is exactly the least available row against
the earlier entries. The finite check is reduced directly by the Lean kernel. -/
theorem seedRows_greedy : ∀ n : Fin 30,
    Available n.val (seedRow n.val) (fun i => seedRow i.val) ∧
      ∀ r : Fin (seedRow n.val), ¬Available n.val r.val (fun i => seedRow i.val) := by
  decide

/-- Section 6.1: the checked finite table agrees with the actual greedy sequence
in all first thirty columns. No infinite-sequence value is trusted as input. -/
theorem q_eq_seedRow {n : ℕ} (hn : n < 30) : q n = seedRow n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hprev : (fun i : Fin n => q i.val) = fun i => seedRow i.val := by
        funext i
        exact ih i.val i.isLt (by omega)
      have hspec := seedRows_greedy ⟨n, hn⟩
      have hle : q n ≤ seedRow n := by
        apply q_le_of_available
        rw [hprev]
        exact hspec.1
      apply Nat.le_antisymm hle
      by_contra hlt
      have hsmall : q n < seedRow n := by omega
      have havailable := q_available n
      rw [hprev] at havailable
      exact hspec.2 ⟨q n, hsmall⟩ havailable

/-- Definition 9 evaluated on the first thirty columns, independently of the
local calculation. -/
def seedSymbol (n : ℕ) : ℕ :=
  2 * (if n < seedRow n then 1 else 0) +
    if ∃ i : Fin n, i.val < seedRow i.val ∧ seedRow i.val = n then 1 else 0

/-- Section 6.1: the computed finite queen word is the actual queen word. -/
theorem queenSymbol_eq_seedSymbol {n : ℕ} (hn : n < 30) :
    queenSymbol n = seedSymbol n :=
  queenSymbol_eq_of_prefix (fun i hi => q_eq_seedRow (by omega))

/-- Section 6.1: every lower queen in the starting prefix has discrepancy at
most four, measured against its lower-queen rank through the current column. -/
theorem seed_discrepancy : ∀ n : Fin 30, seedRow n.val < n.val →
    |(n.val : ℤ) - seedRow n.val -
      (((Finset.range (n.val + 1)).filter (fun i => seedRow i < i)).card : ℤ)| ≤ 4 := by
  decide

/-- Section 6.1: the finite lower-discrepancy check holds for the actual board. -/
theorem prefix_discrepancy {n : ℕ} (hn : n < 30) (hlower : q n < n) :
    |(n : ℤ) - q n -
      (((Finset.range (n + 1)).filter (fun i => q i < i)).card : ℤ)| ≤ 4 := by
  have hsets : (Finset.range (n + 1)).filter (fun i => q i < i) =
      (Finset.range (n + 1)).filter (fun i => seedRow i < i) := by
    apply Finset.filter_congr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [q_eq_seedRow (by omega)]
  rw [hsets, q_eq_seedRow hn]
  exact seed_discrepancy ⟨n, hn⟩ (by rwa [← q_eq_seedRow hn])

/-- Section 6.1: occupied rows obtained directly from the checked prefix. -/
theorem occupiedRows_seed : occupiedRows 30 = (Finset.range 30).image seedRow :=
  occupiedRows_eq_of_prefix (fun _ hi => q_eq_seedRow hi)

/-- Section 6.1: the lower columns obtained directly from the checked prefix. -/
theorem earlierLowerColumns_seed : earlierLowerColumns 30 =
    (Finset.range 30).filter (fun i => seedRow i < i) :=
  earlierLowerColumns_eq_of_prefix (fun _ hi => q_eq_seedRow hi)

/-- Section 6.1: used lower diagonals obtained directly from the checked prefix. -/
theorem lowerDiagonals_seed : lowerDiagonals 30 =
    ((Finset.range 30).filter (fun i => seedRow i < i)).image (fun i => i - seedRow i) :=
  lowerDiagonals_eq_of_prefix (fun _ hi => q_eq_seedRow hi)

/-- Section 6.1: the actual least unused row before column 30 is 19. -/
theorem rowReference_thirty : rowReference 30 = 19 := by
  unfold rowReference
  rw [occupiedRows_seed]
  apply leastUnused_eq_of_spec
  · decide
  · have hfinite : ∀ r : Fin 19, r.val ∈ (Finset.range 30).image seedRow := by decide
    intro r hr
    exact hfinite ⟨r, hr⟩

/-- Section 6.1: the actual least unused positive lower diagonal is 11. -/
theorem diagonalReference_thirty : diagonalReference 30 = 11 := by
  unfold diagonalReference
  rw [lowerDiagonals_seed]
  apply leastUnused_eq_of_spec
  · decide
  · have hfinite : ∀ r : Fin 11, r.val ∈ insert 0
        (((Finset.range 30).filter (fun i => seedRow i < i)).image
          (fun i => i - seedRow i)) := by decide
    intro r hr
    exact hfinite ⟨r, hr⟩

/-- Section 6.1: the actual upper-count reference before column 30 is 12. -/
theorem countReference_thirty : countReference 30 = 12 := by
  unfold countReference
  rw [rowReference_thirty]
  rw [upperCount_eq_of_prefix (rows := seedRow) (n := 18)
    (fun i hi => q_eq_seedRow (by omega))]
  decide

/-- Section 6.1: the actual window record is the displayed initial value. -/
theorem window_thirty : window 30 = initialState.w := by
  simp [window, rowReference_thirty, diagonalReference_thirty, initialState]

/-- Section 6.1: the actual upper displacement is the displayed initial value. -/
theorem upperDisplacement_thirty : upperDisplacement 30 = initialState.z := by
  simp [upperDisplacement, rowReference_thirty, countReference_thirty, initialState]

/-- Section 6.1: the actual row record before column 30 is empty. -/
theorem rowOffsets_thirty : rowOffsets 30 = offsets initialState.R := by
  rw [rowOffsets_eq_of_prefix (rows := seedRow) (n := 30)
    (fun i hi => q_eq_seedRow hi), rowReference_thirty]
  decide

/-- Section 6.1: the actual diagonal record before column 30 consists of offset one. -/
theorem diagonalOffsets_thirty : diagonalOffsets 30 = offsets initialState.D := by
  unfold diagonalOffsets
  rw [lowerDiagonals_seed, diagonalReference_thirty]
  decide

/-- Section 6.1: the actual antidiagonal record before column 30 is empty. -/
theorem antidiagonalOffsets_thirty : antidiagonalOffsets 30 = offsets initialState.A := by
  rw [antidiagonalOffsets_eq_of_prefix (rows := seedRow) (n := 30)
    (fun i hi => q_eq_seedRow hi), rowReference_thirty]
  decide

/-- Section 6.1: a word segment computed from the finite seed table. -/
def seedSegment (start length : ℕ) : List ℕ :=
  (List.range length).map (fun k => seedSymbol (start + k))

/-- Section 6.1: finite seed segments are actual queen-word segments whenever
all their indices belong to the verified thirty-column prefix. -/
theorem wordSegment_eq_seedSegment {start length : ℕ} (h : start + length ≤ 30) :
    wordSegment start length = seedSegment start length := by
  unfold wordSegment seedSegment
  apply List.map_congr_left
  intro i hi
  exact queenSymbol_eq_seedSymbol (by have := List.mem_range.mp hi; omega)

/-- Section 6.1: all eight displayed records, including the three word fields,
represent the actual board before column 30. -/
theorem initialState_represented : StateRepresented 30 initialState where
  window_eq := window_thirty
  upperDisplacement_eq := upperDisplacement_thirty
  rowOffsets_eq := rowOffsets_thirty
  diagonalOffsets_eq := diagonalOffsets_thirty
  antidiagonalOffsets_eq := antidiagonalOffsets_thirty
  history_start := by rw [rowReference_thirty]; decide
  input_eq := by
    rw [rowReference_thirty]
    rw [wordSegment_eq_seedSegment (by decide)]
    decide
  queue_eq := by
    rw [rowReference_thirty]
    rw [wordSegment_eq_seedSegment (by decide)]
    decide
  output_eq := by
    rw [wordSegment_eq_seedSegment (by decide)]
    decide
  queue_nonempty := by decide
  queue_before_column := by rw [rowReference_thirty]; decide

/-- Section 6.1: the seed word follows the checked history graph. -/
theorem seedWord_follows : Data.historyGraph.FollowsThrough seedSymbol 29 := by
  have hcheck : ∀ t : Fin 30, historyLength ≤ t.val →
      (Data.historyGraph.lookup (historyWindow seedSymbol t.val)).isSome = true ∧
        (t.val < 29 →
          ((Data.historyGraph.answers (historyWindow seedSymbol t.val)).getD []).contains
          (seedSymbol (t.val + 1)) = true) := by
    decide +kernel
  intro t ht
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
  have h := hcheck ⟨t, by omega⟩ hlo
  exact ⟨HistoryGraph.mem_of_lookup_isSome h.1, h.2⟩

/-- Section 6.1: the actual queen word through column 29 follows the graph,
so the initial input and output histories are grounded in the greedy board. -/
theorem queenWord_follows_through_twentyNine :
    Data.historyGraph.FollowsThrough queenSymbol 29 := by
  intro t ht
  have ht' := Finset.mem_Icc.mp ht
  have hw : historyWindow queenSymbol t = historyWindow seedSymbol t := by
    apply congrArg encode
    exact wordSegment_eq_seedSegment (by dsimp [historyLength] at ht' ⊢; omega)
  have hs := seedWord_follows t ht
  rw [hw]
  refine ⟨hs.1, ?_⟩
  intro hlt
  rw [queenSymbol_eq_seedSymbol (by omega)]
  exact hs.2 hlt

end Queens.Finite

-- Queens.LocalBounds
/-!
# Causal bounds for the actual branch

Lemma 16 uses `κ ≥ 12` and Condition 15 to show that every requested symbol
precedes the current column. The verified starting board and monotonicity of
the actual row reference establish the lower bound on `κ` for all later columns.
-/

namespace Queens

/-- The actual upper-count reference never decreases as the board grows.
This propagates the starting inequality `κ ≥ 12` in Section 6.4. -/
theorem countReference_mono : Monotone countReference := by
  intro i j hij
  exact upperCount_mono (Nat.sub_le_sub_right (rowReference_mono hij) 1)

/-- The starting row reference is 19, and later row references are no smaller.
Thus all later twelve-symbol input histories have positive indices. -/
theorem rowReference_ge_nineteen {n : ℕ} (hn : 30 ≤ n) : 19 ≤ rowReference n := by
  have h := rowReference_mono hn
  rwa [Finite.rowReference_thirty] at h

/-- The upper-count reference stays at least twelve after the verified start,
as required by Lemma 16. -/
theorem countReference_ge_twelve {n : ℕ} (hn : 30 ≤ n) : 12 ≤ countReference n := by
  have h := countReference_mono hn
  rwa [Finite.countReference_thirty] at h

/-- Under Condition 15 and `κ ≥ 12`, every symbol through offset six is already
determined. This is the strict causality inequality of Lemma 16(i), independent
of the history length used in the forty-symbol extension of Corollary 19. -/
theorem StateRepresented.requests_causal_general {memory n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s (memory := memory))
    (hcount : 12 ≤ countReference n) (hc : Finite.Condition s) :
    rowReference n + 6 < n := by
  apply request_before_current_column hcount
  change -4 ≤ upperDisplacement n
  rw [hrep.upperDisplacement_eq]
  exact hc.2.1

/-- Lemma 16(i): the checked starting board supplies the count bound needed
for causality in the twelve-symbol calculation from column 30 onwards. -/
theorem StateRepresented.requests_causal {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s) (hn : 30 ≤ n) (hc : Finite.Condition s) :
    rowReference n + 6 < n :=
  hrep.requests_causal_general (countReference_ge_twelve hn) hc

/-- The actual history graph path supplies the queue-extension guarantee
used by the executable candidate and row-search loops (Lemma 16(i)). The history
length and graph are arbitrary, as required by Corollary 19's larger graph. -/
theorem StateRepresented.extendsActualWord_general {memory n : ℕ} {s : Finite.State}
    {graph : Finite.HistoryGraph} (hrep : StateRepresented n s (memory := memory))
    (hstart : memory < rowReference n)
    (hword : graph.FollowsThrough queenSymbol (n - 1) (memory := memory)) :
    Finite.ExtendsActualWord graph s.input (rowReference n) (n - rowReference n)
      (memory := memory) := by
  intro k request out hk hrequest hok
  have hmn : rowReference n ≤ n := by have := hrep.queue_before_column; omega
  have hinput : s.input = inputHistoryAt (rowReference n) (memory := memory) :=
    hrep.input_eq.symm
  rw [hinput] at hok
  have hmem := extendQueue_contains_actual (request := (request : ℤ))
    hstart (by simp only [Int.toNat_natCast]; omega) hword hok
  refine ⟨max k request, Nat.le_max_left _ _, Nat.le_max_right _ _, by omega, ?_⟩
  simpa using hmem

/-- Lemma 16(i): queue extension along the checked twelve-symbol graph retains
the actual word after the verified starting column. -/
theorem StateRepresented.extendsActualWord {n : ℕ} {s : Finite.State}
    (hrep : StateRepresented n s) (hn : 30 ≤ n)
    (hword : Finite.Data.historyGraph.FollowsThrough queenSymbol (n - 1)) :
    Finite.ExtendsActualWord Finite.Data.historyGraph s.input (rowReference n)
      (n - rowReference n) := by
  have hm := rowReference_ge_nineteen hn
  exact hrep.extendsActualWord_general (by dsimp [Finite.historyLength]; omega) hword

end Queens

-- Queens.Finite.MaskSemantics
/-!
# Semantics of offset bit masks

The records of Definition 10 are ordinary finite sets on the actual board and
bit masks in Algorithm 1. These kernel-checked identities justify insertion,
reference shifts, and the least-unused-diagonal search in the implementation.
-/

namespace Queens.Finite

/-- Section 4.2: the offset-membership test is the standard natural-number bit test. -/
theorem hasOffset_eq_testBit (mask offset : ℕ) :
    hasOffset mask offset = mask.testBit offset := by
  simp [hasOffset, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
    Bool.beq_eq_decide_eq]

/-- Section 4.5: shifting a mask advances the reference by the shift amount. -/
theorem hasOffset_shiftRight (mask shift offset : ℕ) :
    hasOffset (mask >>> shift) offset = hasOffset mask (shift + offset) := by
  simp [hasOffset_eq_testBit, Nat.testBit_shiftRight]

/-- Section 4.5: mask insertion adds exactly the requested offset. -/
theorem hasOffset_insertOffset (mask added offset : ℕ) :
    hasOffset (insertOffset mask added) offset =
      (hasOffset mask offset || decide (added = offset)) := by
  simp [hasOffset_eq_testBit, insertOffset, Nat.shiftLeft_eq, Nat.testBit_two_pow]

/-- Section 4.5: mask insertion is precisely finite-set insertion. -/
@[simp] theorem offsets_insertOffset (mask added : ℕ) :
    offsets (insertOffset mask added) = insert added (offsets mask) := by
  ext offset
  simp only [mem_offsets, hasOffset_insertOffset, Finset.mem_insert,
    Bool.or_eq_true_iff, decide_eq_true_eq]
  exact or_comm.trans (or_congr eq_comm Iff.rfl)

/-- Equation (update), Section 4.5: right shift implements truncation followed
by subtraction of the new reference. -/
theorem offsets_shiftRight (mask shift : ℕ) :
    offsets (mask >>> shift) = retainedOffsets shift (offsets mask) := by
  ext offset
  rw [mem_offsets, hasOffset_shiftRight, mem_retainedOffsets]
  constructor
  · intro h
    exact ⟨shift + offset, mem_offsets.mpr h, by omega, by omega⟩
  · rintro ⟨v, hv, hshift, heq⟩
    have hveq : v = shift + offset := by omega
    simpa only [← hveq] using mem_offsets.mp hv

/-- Section 4.5: the mask-based diagonal search returns the least absent
nonnegative offset; its fallback is therefore unreachable. -/
theorem diagonalAdvance_spec (mask : ℕ) :
    diagonalAdvance mask ∉ offsets mask ∧
      ∀ offset < diagonalAdvance mask, offset ∈ offsets mask := by
  have hlast : hasOffset mask mask = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hm := (Finset.mem_filter.mp (mem_offsets.mpr h)).1
    have := Finset.mem_range.mp hm
    omega
  unfold diagonalAdvance
  cases hf : (List.range (mask + 1)).find? (fun h => !hasOffset mask h) with
  | none =>
      have hnone := List.find?_eq_none.mp hf mask (List.mem_range.mpr (by omega))
      simp [hlast] at hnone
  | some first =>
      obtain ⟨hfirst, i, hi, heq, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [List.length_range, List.getElem_range] at hi heq hbefore
      subst first
      simp only [Option.getD_some]
      constructor
      · simpa only [mem_offsets, Bool.not_eq_true, Bool.not_eq_true'] using hfirst
      · intro offset hoffset
        have h := hbefore offset hoffset
        simpa only [Bool.not_not, mem_offsets] using h

/-- Section 4.5: the executable diagonal advance agrees with the mathematical
least-unused position of its decoded record. -/
theorem diagonalAdvance_eq_leastUnused (mask : ℕ) :
    diagonalAdvance mask = leastUnused (offsets mask) := by
  have hs := diagonalAdvance_spec mask
  apply Nat.le_antisymm
  · by_contra h
    exact leastUnused_not_mem _ (hs.2 _ (by omega))
  · exact leastUnused_le_of_not_mem hs.1

end Queens.Finite

-- Queens.Finite.UpdateSemantics
/-!
# The record update reproduces the actual board update

This file proves the last stage of Lemma 16, using the mathematical reference
updates from Section 4.5 and the exact bit-mask and word encodings. Its hypotheses
explicitly identify the selected queen and reference advances; choosing that
queen and finding those advances are separate stages of Algorithm 1.
-/

namespace Queens.Finite

/-- Section 4.5: recording the actual queen produces the actual three temporary
sets. The lower-diagonal insertion uses signed arithmetic before conversion to
its nonnegative offset. -/
theorem inserted_masks_represented {n : ℕ} {s : State}
    (hrep : RecordsRepresented n s) {choice : Option ℕ}
    (hchoice : choice = if q n < n then some (rowOffset n) else none) :
    insertedRowOffsets n = offsets (choice.elim s.R (insertOffset s.R)) ∧
    insertedDiagonalOffsets n = offsets
      (choice.elim s.D (fun r => insertOffset s.D (s.w - r).toNat)) ∧
    insertedAntidiagonalOffsets n = offsets (choice.elim s.A (insertOffset s.A)) := by
  subst choice
  by_cases hn : q n < n
  · have hdiag : (s.w - rowOffset n).toNat = n - q n - diagonalReference n := by
      have hm := rowReference_le_q n
      have hd := diagonalReference_le_lowerDiagonal hn
      rw [← hrep.window_eq]
      unfold window rowOffset
      omega
    simp only [if_pos hn, Option.elim_some, offsets_insertOffset, hdiag,
      insertedRowOffsets, insertedDiagonalOffsets, insertedAntidiagonalOffsets]
    simp only [hrep.rowOffsets_eq, hrep.diagonalOffsets_eq,
      hrep.antidiagonalOffsets_eq, and_self]
  · simp only [if_neg hn, Option.elim_none, insertedRowOffsets,
      insertedDiagonalOffsets, insertedAntidiagonalOffsets]
    simp only [hrep.rowOffsets_eq, hrep.diagonalOffsets_eq,
      hrep.antidiagonalOffsets_eq, and_self]

/-- Section 4.5: once the temporary diagonal mask represents the actual set,
the executable least-absent-bit search finds exactly the actual advance `ν`. -/
theorem diagonalAdvance_actual {n mask : ℕ}
    (hmask : insertedDiagonalOffsets n = offsets mask) :
    diagonalAdvance mask = lowerDiagonalAdvance n := by
  have hs := diagonalAdvance_spec mask
  have hfree := lowerDiagonalAdvance_free n
  rw [hmask] at hfree
  apply Nat.le_antisymm
  · by_contra h
    exact hfree (hs.2 _ (by omega))
  · by_contra h
    have hm := lowerDiagonalAdvance_minimal
      (by omega : diagonalAdvance mask < lowerDiagonalAdvance n)
    rw [hmask] at hm
    exact hs.1 hm

/-- Equation (update): correctly represented temporary records, actual advances,
and actual consumed symbols yield all five actual numerical/set records. -/
theorem updateState_records {n : ℕ} {s : State}
    (hn : 0 < n) (hrep : RecordsRepresented n s)
    {rows diagonals antidiagonals : ℕ} {queue : List ℕ} (symbol : ℕ)
    (hrows : insertedRowOffsets n = offsets rows)
    (hdiagonals : insertedDiagonalOffsets n = offsets diagonals)
    (hantidiagonals : insertedAntidiagonalOffsets n = offsets antidiagonals)
    (hconsumed : queue.take (rowAdvance n) = wordSegment (rowReference n) (rowAdvance n))
    (memory : ℕ := historyLength) :
    RecordsRepresented (n + 1)
      (updateState s rows diagonals antidiagonals (lowerDiagonalAdvance n)
        (rowAdvance n) queue symbol (memory := memory)) where
  window_eq := by
    simpa only [updateState, hrep.window_eq] using window_succ n
  upperDisplacement_eq := by
    simpa only [updateState, hrep.upperDisplacement_eq, hconsumed]
      using upperDisplacement_succ_word hn
  rowOffsets_eq := by
    simpa only [updateState, offsets_shiftRight, hrows] using rowOffsets_succ n
  diagonalOffsets_eq := by
    simpa only [updateState, offsets_shiftRight, hdiagonals] using diagonalOffsets_succ n
  antidiagonalOffsets_eq := by
    simpa only [updateState, offsets_shiftRight, hantidiagonals] using antidiagonalOffsets_succ n

/-- Lemma 16(ii), final update stage: actual temporary records, advances, and
symbols produce a completely represented state at the next column. The strict
queue bound records that the row-search stopping bit remains in the queue. -/
theorem updateState_represented {memory n : ℕ} {s : State}
    (hn : 0 < n) (hrep : StateRepresented n s (memory := memory))
    {rows diagonals antidiagonals : ℕ} {queue : List ℕ} {symbol : ℕ}
    (hrows : insertedRowOffsets n = offsets rows)
    (hdiagonals : insertedDiagonalOffsets n = offsets diagonals)
    (hantidiagonals : insertedAntidiagonalOffsets n = offsets antidiagonals)
    (hqueue : wordSegment (rowReference n) queue.length = queue)
    (hmu : rowAdvance n < queue.length)
    (hbefore : rowReference n + queue.length ≤ n)
    (hsymbol : symbol = queenSymbol n) :
    StateRepresented (n + 1)
      (updateState s rows diagonals antidiagonals (lowerDiagonalAdvance n)
        (rowAdvance n) queue symbol (memory := memory)) (memory := memory) := by
  have hconsumed : queue.take (rowAdvance n) =
      wordSegment (rowReference n) (rowAdvance n) := by
    calc
      queue.take (rowAdvance n) =
          (wordSegment (rowReference n) queue.length).take (rowAdvance n) :=
        congrArg (fun word => word.take (rowAdvance n)) hqueue.symm
      _ = wordSegment (rowReference n) (rowAdvance n) :=
        wordSegment_take _ _ _ (by omega)
  refine
    { toRecordsRepresented := updateState_records hn hrep.toRecordsRepresented symbol
        hrows hdiagonals hantidiagonals hconsumed (memory := memory)
      history_start := ?_
      input_eq := ?_
      queue_eq := ?_
      output_eq := ?_
      queue_nonempty := ?_
      queue_before_column := ?_ }
  · have hmono := rowReference_mono (show n ≤ n + 1 by omega)
    exact hrep.history_start.trans hmono
  · change inputHistoryAt (rowReference (n + 1)) (memory := memory) =
      (queue.take (rowAdvance n)).foldl (destination (memory := memory)) s.input
    rw [hconsumed, ← hrep.input_eq]
    change inputHistoryAt (rowReference (n + 1)) (memory := memory) =
      (wordSegment (rowReference n) (rowAdvance n)).foldl (destination (memory := memory))
        (inputHistoryAt (rowReference n) (memory := memory))
    rw [fold_destination_wordSegment _ _ hrep.history_start, rowReference_add_advance]
  · have hdrop := wordSegment_drop (rowReference n) queue.length (rowAdvance n) (by omega)
    rw [hqueue, rowReference_add_advance] at hdrop
    simpa only [updateState, List.length_drop] using hdrop.symm
  · change inputHistoryAt (n + 1) (memory := memory) =
      destination s.output symbol (memory := memory)
    have hout : inputHistoryAt n (memory := memory) = s.output := hrep.output_eq
    rw [← hout, hsymbol, destination_inputHistoryAt]
    have hh := hrep.history_start
    omega
  · change 0 < (queue.drop (rowAdvance n)).length
    rw [List.length_drop]
    omega
  · change rowReference (n + 1) + (queue.drop (rowAdvance n)).length ≤ n + 1
    rw [List.length_drop]
    have href := rowReference_add_advance n
    omega

end Queens.Finite

-- Queens.Finite.FinishSemantics
/-!
# Completing the actual local step

After the actual queen choice is known, the output-symbol check and reference
searches of Algorithm 1 produce the actual successor state. The checked output
edge extends the actual queen word's path in the history graph.
-/

namespace Queens.Finite

/-- An allowed four-symbol label occurs in the graph's answer list. -/
theorem HistoryGraph.answer_contains {graph : HistoryGraph} {vertex mask symbol : ℕ}
    (hlookup : graph.lookup vertex = some mask) (hsymbol : symbol < 4)
    (hallowed : hasOffset mask symbol = true) :
    ((graph.answers vertex).getD []).contains symbol = true := by
  simp [HistoryGraph.answers, hlookup, List.mem_filter, hsymbol, hallowed]

/-- A checked next-symbol edge extends the actual word's verified graph path. -/
theorem HistoryGraph.followsThrough_succ {memory : ℕ} {graph : HistoryGraph} {n mask : ℕ}
    (hgraph : graph.WellFormed (memory := memory)) (hn : memory < n)
    (hprevious : graph.FollowsThrough queenSymbol (n - 1) (memory := memory))
    (hlookup : graph.lookup (inputHistoryAt n (memory := memory)) = some mask)
    (hallowed : hasOffset mask (queenSymbol n) = true) :
    graph.FollowsThrough queenSymbol n (memory := memory) := by
  have hentry := HistoryGraph.lookup_mem hlookup
  have hnew := (hgraph.2 _ hentry).2.2 ⟨queenSymbol n, queenSymbol_lt_four n⟩ hallowed
  rw [destination_inputHistoryAt n (by omega)] at hnew
  intro t ht
  have ht' := Finset.mem_Icc.mp ht
  by_cases htn : t < n
  · have hold := hprevious t (Finset.mem_Icc.mpr ⟨ht'.1, by omega⟩)
    refine ⟨hold.1, fun _ => ?_⟩
    by_cases heq : t = n - 1
    · subst t
      rw [historyWindow_previous (by omega), Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact HistoryGraph.answer_contains hlookup (queenSymbol_lt_four n) hallowed
    · exact hold.2 (by omega)
  · have heq : t = n := by omega
    subst t
    exact ⟨hnew, fun h => False.elim (by omega)⟩

/-- The symbol formed from the actual upper/lower choice and the actual row
bit is exactly Definition 9's queen-word symbol. -/
theorem choice_symbol_eq {n : ℕ} (hn : 0 < n) {choice : Option ℕ}
    (hchoice : choice = if q n < n then some (rowOffset n) else none) :
    (if choice.isSome then 0 else 2) + upperRowBit n = queenSymbol n := by
  subst choice
  unfold queenSymbol columnBit
  by_cases hlower : q n < n
  · have hupper : ¬ n < q n := by omega
    simp [hlower, hupper]
  · have hupper : n < q n := by have hne := q_ne_self hn; omega
    simp [hlower, hupper]

/-- A successful finish of the actual queen choice contains the actual next
state and extends the verified queen-word path. This is the final operational
part of Section 5, Lemma 16, generalized to any memory of at least twelve symbols
for the forty-symbol construction of Corollary 19. The geometric count bound
remains twelve, independently of the larger memory. -/
theorem finishChoice_contains_actual_of_extensions_general {memory : ℕ}
    {graph : HistoryGraph} {n length : ℕ} {s : State} {choice : Option ℕ}
    {out : List State} (hmemory : 12 ≤ memory) (hstart : memory < rowReference n)
    (hcount : 12 ≤ countReference n) (hrep : StateRepresented n s (memory := memory))
    (hc : Condition s) (hword : graph.FollowsThrough queenSymbol (n - 1) (memory := memory))
    (hgraph : graph.WellFormed (memory := memory))
    (hextends : ExtendsActualWord graph s.input (rowReference n) (n - rowReference n)
      (memory := memory))
    (hchoice : choice = if q n < n then some (rowOffset n) else none)
    (hlength : length ≤ n - rowReference n) (hzlength : s.z ≤ (length : ℤ))
    (hok : finishChoice graph s (choice, wordSegment (rowReference n) length)
      (memory := memory) = .ok out) :
    ∃ t ∈ out, StateRepresented (n + 1) t (memory := memory) ∧
      graph.FollowsThrough queenSymbol n (memory := memory) := by
  have hnpos : 0 < n := by have := hrep.queue_before_column; omega
  have hm : rowReference n ≤ n := by have := hrep.queue_before_column; omega
  have hbit := hrep.adjustment_difference_eq_upperRowBit hnpos
    (by rw [hrep.upperDisplacement_eq]; exact hc.2.1)
    (by rw [hrep.upperDisplacement_eq]; exact hzlength) (hmemory := hmemory)
  have hbitbound := upperRowBit_le_one n
  have hvalid : ¬ ((upperRowBit n : ℤ) < 0 ∨ 1 < (upperRowBit n : ℤ)) := by omega
  have hsymbol := choice_symbol_eq hnpos hchoice
  have hmasks := inserted_masks_represented hrep.toRecordsRepresented hchoice
  let rows := choice.elim s.R (insertOffset s.R)
  let diagonals := choice.elim s.D (fun r => insertOffset s.D (s.w - r).toNat)
  let antidiagonals := choice.elim s.A (insertOffset s.A)
  have hnu : diagonalAdvance diagonals = lowerDiagonalAdvance n := diagonalAdvance_actual hmasks.2.1
  unfold finishChoice at hok
  simp only [hbit, if_neg hvalid, Int.toNat_natCast, hsymbol] at hok
  cases hlookup : graph.lookup s.output with
  | none =>
    simp only [hlookup] at hok
    change (Except.error Failure.missingOutputEdge : Except Failure (List State)) = .ok out at hok
    cases hok
  | some mask =>
    have hallowed : hasOffset mask (queenSymbol n) = true := by
      by_contra h
      have hfalse : hasOffset mask (queenSymbol n) = false := by simpa using h
      simp only [hlookup, hfalse, Bool.not_false, if_true] at hok
      change (Except.error Failure.missingOutputEdge : Except Failure (List State)) = .ok out at hok
      cases hok
    have hword' : graph.FollowsThrough queenSymbol n (memory := memory) := by
      have hout : inputHistoryAt n (memory := memory) = s.output := hrep.output_eq
      apply HistoryGraph.followsThrough_succ hgraph (by omega) hword
      · rwa [hout]
      · exact hallowed
    simp only [hlookup, hallowed, Bool.not_true, Bool.false_eq_true, if_false] at hok
    change (findFreeRow graph s.input rows 8 0
      (wordSegment (rowReference n) length) (memory := memory) >>= fun advances =>
      pure (advances.map (fun (mu, queue) =>
        updateState s rows diagonals antidiagonals (diagonalAdvance diagonals) mu queue
          (queenSymbol n) (memory := memory)))) = .ok out at hok
    cases hsearch : findFreeRow graph s.input rows 8 0
        (wordSegment (rowReference n) length) (memory := memory) with
    | error e =>
      rw [hsearch] at hok
      change (Except.error e : Except Failure (List State)) = .ok out at hok
      cases hok
    | ok advances =>
      have hout : advances.map (fun (mu, queue) =>
          updateState s rows diagonals antidiagonals (lowerDiagonalAdvance n) mu queue
            (queenSymbol n) (memory := memory)) = out := by
        rw [hsearch] at hok
        change Except.ok (advances.map (fun (mu, queue) =>
          updateState s rows diagonals antidiagonals (diagonalAdvance diagonals) mu queue
            (queenSymbol n) (memory := memory))) = Except.ok out at hok
        have h := Except.ok.inj hok
        rwa [hnu] at h
      have hw : window n ≤ 4 := by rw [hrep.window_eq]; exact hc.1
      have hR : rowOffsets n ⊆ Finset.Icc 1 4 := by
        rw [hrep.rowOffsets_eq]; exact hc.offsets_subset.1
      have hcausal := hrep.requests_causal_general hcount hc
      have hmu := rowAdvance_le_six hw hR
      have hfree := rowAdvance_free hnpos hw hR hcausal
      have hfreeMask : hasOffset rows (rowAdvance n) = false := by
        have hnot : hasOffset rows (rowAdvance n) ≠ true := by
          intro h
          apply hfree.1
          rw [hmasks.1]
          exact mem_offsets.mpr h
        simpa using hnot
      have hblocked : ∀ r < rowAdvance n,
          hasOffset rows r = true ∨ upperRowBit (rowReference n + r) = 1 := by
        intro r hr
        rcases rowAdvance_minimal hnpos hw hR hcausal hr with hmem | hbit
        · left
          apply mem_offsets.mp
          rwa [← hmasks.1]
        · exact Or.inr hbit
      obtain ⟨length', hlength', hmulength', hlimit', hmem⟩ :=
        findFreeRow_contains_actual hextends
          ⟨hfreeMask, hfree.2⟩ hblocked (by omega) (by omega) (by omega) hlength hsearch
      let successor := updateState s rows diagonals antidiagonals (lowerDiagonalAdvance n)
        (rowAdvance n) (wordSegment (rowReference n) length') (queenSymbol n) (memory := memory)
      refine ⟨successor, ?_, ?_, hword'⟩
      · rw [← hout]
        exact List.mem_map.mpr ⟨(rowAdvance n, wordSegment (rowReference n) length'), hmem, rfl⟩
      · apply updateState_represented hnpos hrep hmasks.1 hmasks.2.1 hmasks.2.2
        · simp
        · simp only [wordSegment_length]
          omega
        · simp only [wordSegment_length]
          omega
        · rfl

/-- The finishing stage specialized to twelve-symbol histories after column
30. This wrapper supplies the numerical starting bounds used in Lemma 16. -/
theorem finishChoice_contains_actual_of_extensions {graph : HistoryGraph}
    {n length : ℕ} {s : State} {choice : Option ℕ} {out : List State}
    (hn : 30 ≤ n) (hrep : StateRepresented n s) (hc : Condition s)
    (hword : graph.FollowsThrough queenSymbol (n - 1)) (hgraph : graph.WellFormed)
    (hextends : ExtendsActualWord graph s.input (rowReference n) (n - rowReference n))
    (hchoice : choice = if q n < n then some (rowOffset n) else none)
    (hlength : length ≤ n - rowReference n) (hzlength : s.z ≤ (length : ℤ))
    (hok : finishChoice graph s (choice, wordSegment (rowReference n) length) = .ok out) :
    ∃ t ∈ out, StateRepresented (n + 1) t ∧ graph.FollowsThrough queenSymbol n := by
  have hm := rowReference_ge_nineteen hn
  exact finishChoice_contains_actual_of_extensions_general (by decide)
    (by dsimp [historyLength]; omega)
    (countReference_ge_twelve hn) hrep hc hword hgraph hextends hchoice hlength hzlength hok

/-- The actual finish stage for the paper's checked history graph. Its
well-formedness and the actual-word extension hypothesis have both been proved. -/
theorem finishChoice_contains_actual {n length : ℕ} {s : State} {choice : Option ℕ}
    {out : List State} (hn : 30 ≤ n) (hrep : StateRepresented n s)
    (hc : Condition s) (hword : Data.historyGraph.FollowsThrough queenSymbol (n - 1))
    (hchoice : choice = if q n < n then some (rowOffset n) else none)
    (hlength : length ≤ n - rowReference n) (hzlength : s.z ≤ (length : ℤ))
    (hok : finishChoice Data.historyGraph s
      (choice, wordSegment (rowReference n) length) = .ok out) :
    ∃ t ∈ out, StateRepresented (n + 1) t ∧ Data.historyGraph.FollowsThrough queenSymbol n :=
  finishChoice_contains_actual_of_extensions hn hrep hc hword historyGraph_wellFormed
    (hrep.extendsActualWord hn hword) hchoice hlength hzlength hok

end Queens.Finite

-- Queens.GeneralExactness
/-!
# Correctness with a variable history length

Lemma 16 uses twelve symbols to exclude old attacking sources. Retaining
more symbols preserves those exclusions. This file therefore proves the local
step for any history length at least twelve and any well-formed history graph.
The twelve-symbol verification and Corollary 19's forty-symbol verification
are instances of the same semantic theorem.
-/

namespace Queens

/-- **Lemma 16, candidate phase**, also used in Proposition 21. Preliminary
queue extension and candidate selection retain the actual queen choice, with
a queue long enough to finish the step and containing only determined symbols.
This shared statement separates candidate selection from the final record update. -/
theorem local_choices_exact_of_memory {memory n : ℕ} {graph : Finite.HistoryGraph}
    (hmemory : 12 ≤ memory) (hstart : memory < rowReference n)
    (hcount : 12 ≤ countReference n)
    {s : Finite.State} {queues : List (List ℕ)} {choices : List Finite.Choice}
    (hrep : StateRepresented n s memory) (hc : Finite.Condition s)
    (hword : graph.FollowsThrough queenSymbol (n - 1) (memory := memory))
    (hextend : Finite.extendQueue graph s.input s.queue s.z memory = .ok queues)
    (hchoose : Finite.allBranches queues
      (fun queue => Finite.chooseFrom graph s (s.w + 1).toNat 0 queue memory) = .ok choices) :
    ∃ (choice : Option ℕ) (length : ℕ), s.z ≤ (length : ℤ) ∧ length ≤ n - rowReference n ∧
      ChoiceMatches n choice ∧ (choice, wordSegment (rowReference n) length) ∈ choices := by
  have hcausal := hrep.requests_causal_general hcount hc
  have hqueue := hrep.queue_before_column
  have hz := hc.2.2.1
  let k := max s.queue.length s.z.toNat
  have hk : k ≤ n - rowReference n := by dsimp [k]; omega
  have hinput : inputHistoryAt (rowReference n) memory = s.input := hrep.input_eq
  have hextend' : Finite.extendQueue graph
      (inputHistoryAt (rowReference n) memory) (wordSegment (rowReference n) s.queue.length)
      s.z (memory := memory) = .ok queues := by
    rw [hinput, hrep.queue_eq]
    exact hextend
  have hactualQueue : wordSegment (rowReference n) k ∈ queues :=
    extendQueue_contains_actual hstart (by dsimp [k] at hk ⊢; omega) hword hextend'
  obtain ⟨actualChoices, hactualChoices, hchoicesSubset⟩ :=
    Finite.allBranches_branch hchoose hactualQueue
  obtain ⟨choice, length, hlength, hlimit, hmatches, hchoice⟩ :=
    chooseFrom_contains_actual hrep (by omega) hc
      (hrep.extendsActualWord_general hstart hword) (by omega) (by omega) hk hactualChoices
      (hmemory := hmemory)
  exact ⟨choice, length, by dsimp [k] at hlength; omega,
    hlimit, hmatches, hchoicesSubset _ hchoice⟩

/-- **Lemma 16 with longer histories**, as used in Corollary 19 and Appendix A.
Every successful complete calculation retains the actual next board and
extends the actual word's graph path. The lower bound on the upper-count
reference remains twelve, independently of the retained history length. -/
theorem local_step_exact_of_memory {memory n : ℕ} {graph : Finite.HistoryGraph}
    (hmemory : 12 ≤ memory) (hstart : memory < rowReference n)
    (hcount : 12 ≤ countReference n)
    (hgraph : graph.WellFormed (memory := memory))
    {s : Finite.State} {next : List Finite.State}
    (hrep : StateRepresented n s memory) (hc : Finite.Condition s)
    (hword : graph.FollowsThrough queenSymbol (n - 1) (memory := memory))
    (hcalculate : Finite.calculate graph s (memory := memory) = .ok next) :
    ∃ t ∈ next, StateRepresented (n + 1) t memory ∧
      graph.FollowsThrough queenSymbol n (memory := memory) := by
  obtain ⟨queues, choices, hextend, hchoose, hfinish⟩ :=
    Finite.calculate_decompose hcalculate
  obtain ⟨choice, length, hzlength, hlimit, hmatches, hchoice⟩ :=
    local_choices_exact_of_memory hmemory hstart hcount hrep hc hword hextend hchoose
  obtain ⟨actualNext, hactualNext, hnextSubset⟩ :=
    Finite.allBranches_branch hfinish hchoice
  obtain ⟨t, ht, hrep', hword'⟩ :=
    Finite.finishChoice_contains_actual_of_extensions_general hmemory hstart hcount
      hrep hc hword hgraph (hrep.extendsActualWord_general hstart hword)
      hmatches.eq_actual hlimit hzlength hactualNext
  exact ⟨t, hnextSubset _ ht, hrep', hword'⟩

end Queens

-- Queens.Finite.Certificate
namespace Queens.Finite.Compact

def Certified (s : State) : Prop := ∃ i < 7014, Data.stateAt i = s

theorem certified_of_lookup {s : State} (h : (lookupState s Data.stateIndex).isSome = true) :
    Certified s := by
  cases hi : lookupState s Data.stateIndex with
  | none => simp [hi] at h
  | some i =>
    obtain ⟨hlt, heq⟩ := (Data.state_entries s i).mp (lookupState_mem hi)
    exact ⟨i, hlt, heq.symm⟩

/-- Ho's Condition 15 and the complete branching calculation of Proposition 17. -/
def checkState (s : State) : Bool :=
  decide (Condition s) &&
    match calculate Data.historyGraph s with
    | .error _ => false
    | .ok next => next.all (fun t => (lookupState t Data.stateIndex).isSome)

theorem checkState_sound {s : State} (hs : checkState s = true) :
    Condition s ∧ ∃ next, calculate Data.historyGraph s = .ok next ∧ ∀ t ∈ next, Certified t := by
  unfold checkState at hs
  obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp hs
  refine ⟨of_decide_eq_true hc, ?_⟩
  cases h : calculate Data.historyGraph s with
  | error failure => simp [h] at hn
  | ok next =>
    have hv : next.all (fun t => (lookupState t Data.stateIndex).isSome) = true := by
      simpa [h] using hn
    exact ⟨next, rfl, fun t ht => certified_of_lookup (List.all_eq_true.mp hv t ht)⟩

def checkRange (start count : ℕ) : Bool :=
  (List.range count).all (fun offset => checkState (Data.stateAt (start + offset)))

theorem checkRange_sound {start count : ℕ} (h : checkRange start count = true)
    {i : ℕ} (lo : start ≤ i) (hi : i < start + count) :
    Condition (Data.stateAt i) ∧ ∃ next, calculate Data.historyGraph (Data.stateAt i) = .ok next ∧
       ∀ t ∈ next, Certified t := by
  have hm : i - start ∈ List.range count := List.mem_range.mpr (by omega)
  have result := List.all_eq_true.mp h (i - start) hm
  have he : start + (i - start) = i := by omega
  apply checkState_sound
  simpa [he] using result

end Queens.Finite.Compact

namespace Queens.Finite.Compact

private def beginsPart0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0x7c01e007401c006c01a0064018005c0160054014004c0120044010003c00e003400c002c00a0024008001c0060014004000c0020004000 else 0xfc03e00f403c00ec03a00e403800dc03600d403400cc03200c403000bc02e00b402c00ac02a00a4028009c0260094024008c0220084020) else (if i < 3 then 0x17c05e017405c016c05a0164058015c0560154054014c0520144050013c04e013404c012c04a0124048011c0460114044010c0420104040 else 0x1fc07e01f407c01ec07a01e407801dc07601d407401cc07201c407001bc06e01b406c01ac06a01a4068019c0660194064018c0620184060)) else (if i < 6 then (if i < 5 then 0x27c09e027409c026c09a0264098025c0960254094024c0920244090023c08e023408c022c08a0224088021c0860214084020c0820204080 else 0x2fc0be02f40bc02ec0ba02e40b802dc0b602d40b402cc0b202c40b002bc0ae02b40ac02ac0aa02a40a8029c0a602940a4028c0a202840a0) else (if i < 7 then 0x37c0de03740dc036c0da03640d8035c0d603540d4034c0d203440d0033c0ce03340cc032c0ca03240c8031c0c603140c4030c0c203040c0 else 0x3fc0fe03f40fc03ec0fa03e40f803dc0f603d40f403cc0f203c40f003bc0ee03b40ec03ac0ea03a40e8039c0e603940e4038c0e203840e0)))

private def beginsPart1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then (if i < 9 then 0x47c11e047411c046c11a0464118045c1160454114044c1120444110043c10e043410c042c10a0424108041c1060414104040c1020404100 else 0x4fc13e04f413c04ec13a04e413804dc13604d413404cc13204c413004bc12e04b412c04ac12a04a4128049c1260494124048c1220484120) else (if i < 11 then 0x57c15e057415c056c15a0564158055c1560554154054c1520544150053c14e053414c052c14a0524148051c1460514144050c1420504140 else 0x5fc17e05f417c05ec17a05e417805dc17605d417405cc17205c417005bc16e05b416c05ac16a05a4168059c1660594164058c1620584160)) else (if i < 14 then (if i < 13 then 0x67c19e067419c066c19a0664198065c1960654194064c1920644190063c18e063418c062c18a0624188061c1860614184060c1820604180 else 0x6fc1be06f41bc06ec1ba06e41b806dc1b606d41b406cc1b206c41b006bc1ae06b41ac06ac1aa06a41a8069c1a606941a4068c1a206841a0) else (if i < 15 then 0x77c1de07741dc076c1da07641d8075c1d607541d4074c1d207441d0073c1ce07341cc072c1ca07241c8071c1c607141c4070c1c207041c0 else 0x7fc1fe07f41fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f007bc1ee07b41ec07ac1ea07a41e8079c1e607941e4078c1e207841e0)))

private def beginsPart2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 0x87c21e087421c086c21a0864218085c2160854214084c2120844210083c20e083420c082c20a0824208081c2060814204080c2020804200 else 0x8fc23e08f423c08ec23a08e423808dc23608d423408cc23208c423008bc22e08b422c08ac22a08a4228089c2260894224088c2220884220) else (if i < 19 then 0x97c25e097425c096c25a0964258095c2560954254094c2520944250093c24e093424c092c24a0924248091c2460914244090c2420904240 else 0x9fc27e09f427c09ec27a09e427809dc27609d427409cc27209c427009bc26e09b426c09ac26a09a4268099c2660994264098c2620984260)) else (if i < 22 then (if i < 21 then 0xa7c29e0a7429c0a6c29a0a642980a5c2960a542940a4c2920a442900a3c28e0a3428c0a2c28a0a242880a1c2860a142840a0c2820a04280 else 0xafc2be0af42bc0aec2ba0ae42b80adc2b60ad42b40acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa42a80a9c2a60a942a40a8c2a20a842a0) else (if i < 23 then 0xb7c2de0b742dc0b6c2da0b642d80b5c2d60b542d40b4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40b0c2c20b042c0 else 0xbfc2fe0bf42fc0bec2fa0be42f80bdc2f60bd42f40bcc2f20bc42f00bbc2ee0bb42ec0bac2ea0ba42e80b9c2e60b942e40b8c2e20b842e0)))

private def beginsPart3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 0xc7c31e0c7431c0c6c31a0c643180c5c3160c543140c4c3120c443100c3c30e0c3430c0c2c30a0c243080c1c3060c143040c0c3020c04300 else 0xcfc33e0cf433c0cec33a0ce43380cdc3360cd43340ccc3320cc43300cbc32e0cb432c0cac32a0ca43280c9c3260c943240c8c3220c84320) else (if i < 27 then 0xd7c35e0d7435c0d6c35a0d643580d5c3560d543540d4c3520d443500d3c34e0d3434c0d2c34a0d243480d1c3460d143440d0c3420d04340 else 0xdfc37e0df437c0dec37a0de43780ddc3760dd43740dcc3720dc43700dbc36e0db436c0dac36a0da43680d9c3660d943640d8c3620d84360)) else (if i < 30 then (if i < 29 then 0xe7c39e0e7439c0e6c39a0e643980e5c3960e543940e4c3920e443900e3c38e0e3438c0e2c38a0e243880e1c3860e143840e0c3820e04380 else 0xefc3be0ef43bc0eec3ba0ee43b80edc3b60ed43b40ecc3b20ec43b00ebc3ae0eb43ac0eac3aa0ea43a80e9c3a60e943a40e8c3a20e843a0) else (if i < 31 then 0xf7c3de0f743dc0f6c3da0f643d80f5c3d60f543d40f4c3d20f443d00f3c3ce0f343cc0f2c3ca0f243c80f1c3c60f143c40f0c3c20f043c0 else 0xffc3fe0ff43fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f20fc43f00fbc3ee0fb43ec0fac3ea0fa43e80f9c3e60f943e40f8c3e20f843e0)))

private def beginsPart4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 0x107c41e107441c106c41a1064418105c4161054414104c4121044410103c40e103440c102c40a1024408101c4061014404100c4021004400 else 0x10fc43e10f443c10ec43a10e443810dc43610d443410cc43210c443010bc42e10b442c10ac42a10a4428109c4261094424108c4221084420) else (if i < 35 then 0x117c45e117445c116c45a1164458115c4561154454114c4521144450113c44e113444c112c44a1124448111c4461114444110c4421104440 else 0x11fc47e11f447c11ec47a11e447811dc47611d447411cc47211c447011bc46e11b446c11ac46a11a4468119c4661194464118c4621184460)) else (if i < 38 then (if i < 37 then 0x127c49e127449c126c49a1264498125c4961254494124c4921244490123c48e123448c122c48a1224488121c4861214484120c4821204480 else 0x12fc4be12f44bc12ec4ba12e44b812dc4b612d44b412cc4b212c44b012bc4ae12b44ac12ac4aa12a44a8129c4a612944a4128c4a212844a0) else (if i < 39 then 0x137c4de13744dc136c4da13644d8135c4d613544d4134c4d213444d0133c4ce13344cc132c4ca13244c8131c4c613144c4130c4c213044c0 else 0x13fc4fe13f44fc13ec4fa13e44f813dc4f613d44f413cc4f213c44f013bc4ee13b44ec13ac4ea13a44e8139c4e613944e4138c4e213844e0)))

private def beginsPart5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 0x147c51e147451c146c51a1464518145c5161454514144c5121444510143c50e143450c142c50a1424508141c5061414504140c5021404500 else 0x14fc53e14f453c14ec53a14e453814dc53614d453414cc53214c453014bc52e14b452c14ac52a14a4528149c5261494524148c5221484520) else (if i < 43 then 0x157c55e157455c156c55a1564558155c5561554554154c5521544550153c54e153454c152c54a1524548151c5461514544150c5421504540 else 0x15fc57e15f457c15ec57a15e457815dc57615d457415cc57215c457015bc56e15b456c15ac56a15a4568159c5661594564158c5621584560)) else (if i < 46 then (if i < 45 then 0x167c59e167459c166c59a1664598165c5961654594164c5921644590163c58e163458c162c58a1624588161c5861614584160c5821604580 else 0x16fc5be16f45bc16ec5ba16e45b816dc5b616d45b416cc5b216c45b016bc5ae16b45ac16ac5aa16a45a8169c5a616945a4168c5a216845a0) else (if i < 47 then 0x177c5de17745dc176c5da17645d8175c5d617545d4174c5d217445d0173c5ce17345cc172c5ca17245c8171c5c617145c4170c5c217045c0 else 0x17fc5fe17f45fc17ec5fa17e45f817dc5f617d45f417cc5f217c45f017bc5ee17b45ec17ac5ea17a45e8179c5e617945e4178c5e217845e0)))

private def beginsPart6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 0x187c61e187461c186c61a1864618185c6161854614184c6121844610183c60e183460c182c60a1824608181c6061814604180c6021804600 else 0x18fc63e18f463c18ec63a18e463818dc63618d463418cc63218c463018bc62e18b462c18ac62a18a4628189c6261894624188c6221884620) else (if i < 51 then 0x197c65e197465c196c65a1964658195c6561954654194c6521944650193c64e193464c192c64a1924648191c6461914644190c6421904640 else 0x19fc67e19f467c19ec67a19e467819dc67619d467419cc67219c467019bc66e19b466c19ac66a19a4668199c6661994664198c6621984660)) else (if i < 54 then (if i < 53 then 0x1a7c69e1a7469c1a6c69a1a646981a5c6961a546941a4c6921a446901a3c68e1a3468c1a2c68a1a246881a1c6861a146841a0c6821a04680 else 0x1afc6be1af46bc1aec6ba1ae46b81adc6b61ad46b41acc6b21ac46b01abc6ae1ab46ac1aac6aa1aa46a81a9c6a61a946a41a8c6a21a846a0) else (if i < 55 then 0x1b7c6de1b746dc1b6c6da1b646d81b5c6d61b546d41b4c6d21b446d01b3c6ce1b346cc1b2c6ca1b246c81b1c6c61b146c41b0c6c21b046c0 else 0x1bfc6fe1bf46fc1bec6fa1be46f81bdc6f61bd46f41bcc6f21bc46f01bbc6ee1bb46ec1bac6ea1ba46e81b9c6e61b946e41b8c6e21b846e0)))

private def beginsPart7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 0x1c7c71e1c7471c1c6c71a1c647181c5c7161c547141c4c7121c447101c3c70e1c3470c1c2c70a1c247081c1c7061c147041c0c7021c04700 else 0x1cfc73e1cf473c1cec73a1ce47381cdc7361cd47341ccc7321cc47301cbc72e1cb472c1cac72a1ca47281c9c7261c947241c8c7221c84720) else (if i < 59 then 0x1d7c75e1d7475c1d6c75a1d647581d5c7561d547541d4c7521d447501d3c74e1d3474c1d2c74a1d247481d1c7461d147441d0c7421d04740 else 0x1dfc77e1df477c1dec77a1de47781ddc7761dd47741dcc7721dc47701dbc76e1db476c1dac76a1da47681d9c7661d947641d8c7621d84760)) else (if i < 62 then (if i < 61 then 0x1e7c79e1e7479c1e6c79a1e647981e5c7961e547941e4c7921e447901e3c78e1e3478c1e2c78a1e247881e1c7861e147841e0c7821e04780 else 0x1efc7be1ef47bc1eec7ba1ee47b81edc7b61ed47b41ecc7b21ec47b01ebc7ae1eb47ac1eac7aa1ea47a81e9c7a61e947a41e8c7a21e847a0) else (if i < 63 then 0x1f7c7de1f747dc1f6c7da1f647d81f5c7d61f547d41f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7c21f047c0 else 0x1ffc7fe1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1fa47e81f9c7e61f947e41f8c7e21f847e0)))

private def beginsPart8 (i : ℕ) : ℕ :=
  (if i < 68 then (if i < 66 then (if i < 65 then 0x207c81e207481c206c81a2064818205c8162054814204c8122044810203c80e203480c202c80a2024808201c8062014804200c8022004800 else 0x20fc83e20f483c20ec83a20e483820dc83620d483420cc83220c483020bc82e20b482c20ac82a20a4828209c8262094824208c8222084820) else (if i < 67 then 0x217c85e217485c216c85a2164858215c8562154854214c8522144850213c84e213484c212c84a2124848211c8462114844210c8422104840 else 0x21fc87e21f487c21ec87a21e487821dc87621d487421cc87221c487021bc86e21b486c21ac86a21a4868219c8662194864218c8622184860)) else (if i < 70 then (if i < 69 then 0x227c89e227489c226c89a2264898225c8962254894224c8922244890223c88e223488c222c88a2224888221c8862214884220c8822204880 else 0x22fc8be22f48bc22ec8ba22e48b822dc8b622d48b422cc8b222c48b022bc8ae22b48ac22ac8aa22a48a8229c8a622948a4228c8a222848a0) else (if i < 71 then 0x237c8de23748dc236c8da23648d8235c8d623548d4234c8d223448d0233c8ce23348cc232c8ca23248c8231c8c623148c4230c8c223048c0 else 0x23fc8fe23f48fc23ec8fa23e48f823dc8f623d48f423cc8f223c48f023bc8ee23b48ec23ac8ea23a48e8239c8e623948e4238c8e223848e0)))

private def beginsPart9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then (if i < 73 then 0x247c91e247491c246c91a2464918245c9162454914244c9122444910243c90e243490c242c90a2424908241c9062414904240c9022404900 else 0x24fc93e24f493c24ec93a24e493824dc93624d493424cc93224c493024bc92e24b492c24ac92a24a4928249c9262494924248c9222484920) else (if i < 75 then 0x257c95e257495c256c95a2564958255c9562554954254c9522544950253c94e253494c252c94a2524948251c9462514944250c9422504940 else 0x25fc97e25f497c25ec97a25e497825dc97625d497425cc97225c497025bc96e25b496c25ac96a25a4968259c9662594964258c9622584960)) else (if i < 78 then (if i < 77 then 0x267c99e267499c266c99a2664998265c9962654994264c9922644990263c98e263498c262c98a2624988261c9862614984260c9822604980 else 0x26fc9be26f49bc26ec9ba26e49b826dc9b626d49b426cc9b226c49b026bc9ae26b49ac26ac9aa26a49a8269c9a626949a4268c9a226849a0) else (if i < 79 then 0x277c9de27749dc276c9da27649d8275c9d627549d4274c9d227449d0273c9ce27349cc272c9ca27249c8271c9c627149c4270c9c227049c0 else 0x27fc9fe27f49fc27ec9fa27e49f827dc9f627d49f427cc9f227c49f027bc9ee27b49ec27ac9ea27a49e8279c9e627949e4278c9e227849e0)))

private def beginsPart10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 0x287ca1e2874a1c286ca1a2864a18285ca162854a14284ca122844a10283ca0e2834a0c282ca0a2824a08281ca062814a04280ca022804a00 else 0x28fca3e28f4a3c28eca3a28e4a3828dca3628d4a3428cca3228c4a3028bca2e28b4a2c28aca2a28a4a28289ca262894a24288ca222884a20) else (if i < 83 then 0x297ca5e2974a5c296ca5a2964a58295ca562954a54294ca522944a50293ca4e2934a4c292ca4a2924a48291ca462914a44290ca422904a40 else 0x29fca7e29f4a7c29eca7a29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662994a64298ca622984a60)) else (if i < 86 then (if i < 85 then 0x2a7ca9e2a74a9c2a6ca9a2a64a982a5ca962a54a942a4ca922a44a902a3ca8e2a34a8c2a2ca8a2a24a882a1ca862a14a842a0ca822a04a80 else 0x2afcabe2af4abc2aecaba2ae4ab82adcab62ad4ab42accab22ac4ab02abcaae2ab4aac2aacaaa2aa4aa82a9caa62a94aa42a8caa22a84aa0) else (if i < 87 then 0x2b7cade2b74adc2b6cada2b64ad82b5cad62b54ad42b4cad22b44ad02b3cace2b34acc2b2caca2b24ac82b1cac62b14ac42b0cac22b04ac0 else 0x2bfcafe2bf4afc2becafa2be4af82bdcaf62bd4af42bccaf22bc4af02bbcaee2bb4aec2bacaea2ba4ae82b9cae62b94ae42b8cae22b84ae0)))

private def beginsPart11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then (if i < 89 then 0x2c7cb1e2c74b1c2c6cb1a2c64b182c5cb162c54b142c4cb122c44b102c3cb0e2c34b0c2c2cb0a2c24b082c1cb062c14b042c0cb022c04b00 else 0x2cfcb3e2cf4b3c2cecb3a2ce4b382cdcb362cd4b342cccb322cc4b302cbcb2e2cb4b2c2cacb2a2ca4b282c9cb262c94b242c8cb222c84b20) else (if i < 91 then 0x2d7cb5e2d74b5c2d6cb5a2d64b582d5cb562d54b542d4cb522d44b502d3cb4e2d34b4c2d2cb4a2d24b482d1cb462d14b442d0cb422d04b40 else 0x2dfcb7e2df4b7c2decb7a2de4b782ddcb762dd4b742dccb722dc4b702dbcb6e2db4b6c2dacb6a2da4b682d9cb662d94b642d8cb622d84b60)) else (if i < 94 then (if i < 93 then 0x2e7cb9e2e74b9c2e6cb9a2e64b982e5cb962e54b942e4cb922e44b902e3cb8e2e34b8c2e2cb8a2e24b882e1cb862e14b842e0cb822e04b80 else 0x2f24bc72f14bc32f08bc02ef8bbc2eecbba2edcbb42eccbb22ec4bb02ebcbae2eb4bac2eacbaa2ea4ba82e9cba62e94ba42e8cba22e84ba0) else (if i < 95 then 0x3034c0b3024c073014c033008c013000bfe2ff0bf92fd4bf32fc4bef2fb8bec2facbea2fa4be62f88bde2f74bda2f64bd82f58bd32f44bcd else 0x313cc4e3130c4a3124c453108c4130f8c3d30ecc3a30e0c3730d8c3430c4c3030b4c2b30a8c283098c243088c203070c1a3060c143048c0f)))

private def beginsPart12 (i : ℕ) : ℕ :=
  (if i < 100 then (if i < 98 then (if i < 97 then 0x3238c8c3228c88321cc85320cc8131f8c7d31f0c7931dcc7531d0c7331c8c7131bcc6d31a4c65318cc61317cc5d316cc59315cc543148c50 else 0x3368cd63350cd23340cce332ccc9331ccc332fccbe32f0cbb32e8cb932e0cb432cccb132bccad32a4ca53288c9f326cc973258c953250c90) else (if i < 99 then 0x3438d0d3430d0b3428d083418d053410d023404d0033fccfe33f4cfc33eccf933dccf533cccf233bccee33b4ceb33a4ce73398ce43388cde else 0x3510d423500d3f34f4d3c34ecd3a34e0d3434ccd3234c4d2f34b4d2a349cd243488d20347cd1d3470d1b3468d19345cd163454d133448d0f)) else (if i < 102 then (if i < 101 then 0x35d8d7535d0d7135c0d6f35b0d6b35a0d663594d64358cd623584d603578d5b3568d59355cd55354cd51353cd4d3530d4b3528d493520d46 else 0x369cda63694da4368cda1367cd9d3670d9a3660d963650d933648d91363cd8e3634d8c3628d863614d843604d7f35f8d7d35f0d7b35e8d78) else (if i < 103 then 0x3740dcf3738dcd3730dcb3720dc73718dc53710dc23700dbe36f0dbb36e8db936e0db736d8db536d0db236c0daf36b8dad36b0daa36a4da8 else 0x380ce0137fcdfe37f0dfa37e0df737d8df537ccdf037b4deb37a8de937a0de73798de5378cde23784dde376cdda3764dd73758dd5374cdd1)))

private def beginsPart13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then (if i < 105 then 0x38bce2e38b4e2b38a8e2938a0e273898e253890e223884e20387ce1e3870e193858e153850e133848e11383ce0e3834e0c3824e063814e04 else 0x3970e5b3968e593960e573958e553948e513940e4e3930e4a3924e48391ce463914e433904e3f38f8e3d38f0e3b38e8e3938d8e3438c8e30) else (if i < 107 then 0x3a2ce8a3a24e883a1ce863a14e843a08e813a00e7e39f4e7a39dce7539cce7239c4e7039b4e6a39a4e673994e64398ce623984e60397ce5d else 0x3ae8eb93ae0eb73ad0eb13ab8eab3aa8ea93aa0ea73a98ea53a8cea13a7ce9d3a70e9b3a68e993a60e973a58e943a4ce923a44e903a38e8c)) else (if i < 110 then (if i < 109 then 0x3b7cede3b74edc3b6ceda3b64ed83b5ced63b54ed43b4ced23b44ed03b3cece3b34ecb3b20ec73b14ec33b08ec13b00ebf3af8ebd3af0ebb else 0x3bfcefe3bf4efc3becefa3be4ef83bdcef63bd4ef43bccef23bc4ef03bbceee3bb4eec3baceea3ba4ee83b9cee63b94ee43b8cee23b84ee0) else (if i < 111 then 0x3c80f1f3c78f1d3c70f1b3c68f193c60f173c58f153c50f123c44f103c3cf0e3c34f0c3c2cf0a3c24f083c1cf063c14f043c0cf023c04f00 else 0x3d00f3f3cf8f3d3cf0f3b3ce8f393ce0f373cd8f353cd0f333cc8f313cc0f2f3cb8f2d3cb0f2b3ca8f293ca0f273c98f253c90f233c88f21)))

private def beginsPart14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then (if i < 113 then 0x3d80f5f3d78f5d3d70f5b3d68f593d60f573d58f553d50f533d48f513d40f4f3d38f4d3d30f4b3d28f493d20f473d18f453d10f433d08f41 else 0x3e08f813e00f7f3df8f7d3df0f7b3de8f793de0f773dd8f753dd0f733dc4f703db8f6d3db0f6b3da8f693da0f673d98f653d90f633d88f61) else (if i < 115 then 0x3e9cfa63e94fa43e8cfa23e84fa03e78f9d3e6cf9a3e64f983e5cf963e50f933e48f903e38f8d3e30f8b3e28f893e20f873e18f853e10f83 else 0x3f20fc73f18fc53f10fc33f08fc13f00fbf3ef8fbd3ef0fbb3ee8fb83edcfb63ed4fb43eccfb23ec4fb03ebcfae3eb4fac3eacfaa3ea4fa8)) else (if i < 118 then (if i < 117 then 0x3fa4fe83f9cfe63f94fe43f8cfe23f84fe03f7cfde3f70fdb3f68fd93f60fd73f58fd53f50fd33f48fd13f40fcf3f38fcd3f30fcb3f28fc9 else 0x403500c402d00a4025008401d006401500440090013ffcffe3ff0ffa3fe4ff83fdcff63fd4ff43fccff23fc4ff03fbcfee3fb4fec3facfea) else (if i < 119 then 0x40c903140c102e40b102a40a5028409d0264095024408d022408101e407501c406d01a4065018405d0164055014404d0124045010403d00e else 0x4149051414104f413904d413104b41290494121047411904541110434109041410103f40f903d40f103b40e903940e103740d903540d1033)))

private def beginsPart15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 0x41c907141c106f41b906d41b106b41a906941a1067419906541910634189061418105f417905d417105b4169059416105741590554151053 else 0x4255094424d0924245090423d08e423508c42290894221087421908542110834209081420107f41f907d41f107b41e907941e107741d5073) else (if i < 123 then 0x42d50b442cd0b242c50b042bd0ae42b50ac42ad0aa42a50a8429d0a642950a4428d0a242850a0427d09e427509c426d09a4265098425d096 else 0x43590d5434d0d243450d0433d0ce43350cc432d0ca43250c8431d0c643150c4430d0c243050c042fd0be42f50bc42ed0ba42e50b842dd0b6)) else (if i < 126 then (if i < 125 then 0x43e90f943e10f743d90f543d10f343c90f043b90ed43b10eb43a90e943a10e643910e343890e143810df43790dd43710db43690d943610d7 else 0x447911d446d11a4465117445911544511134449111443d10e443510c442d10a4425108441d1064415104440d102440510043f90fd43f10fb) else (if i < 127 then 0x4509141450113e44f113b44e913944e113744d913544d113344c913144c112f44b912d44b112a44a1127449912544911234489121448111f else 0x458d1624585160457d15e457515c456d15a4565158455d15545511534549151454114f453914d453114b4529149452114745191454511143)))

private def beginsPart16 (i : ℕ) : ℕ :=
  (if i < 132 then (if i < 130 then (if i < 129 then 0x461d1864615184460d182460518045fd17e45f517c45e917845dd17545d117345c917145c116e45b516c45ad16a45a5168459d1664595164 else 0x46b91ad46b11ab46a91a946a11a746991a546911a2468119e467119a4661197465919546511934649191464118f463918c462d18a4625188) else (if i < 131 then 0x47411cf47391cd47311cb47291c9471d1c547111c347091c147011bf46f91bd46f11bb46e91b946e11b746d91b546d11b346c91b146c11af else 0x47cd1f247c51f047bd1ee47b51ec47ad1ea47a51e8479d1e647911e247811df47791dd47711db47691d947611d747591d547511d347491d1)) else (if i < 134 then (if i < 133 then 0x4855214484d2124845210483d20e483120b4829209482120748192054811203480920148011ff47f91fd47f11fb47e91f947e11f747d51f4 else 0x48ed23a48e523848dd23648d123248c523048bd22e48b522c48ad22a48a5228489d2264895224488d222488121f487521b4865218485d216) else (if i < 135 then 0x498125f497925d497125b496925949612574955253494524f493524c492d24a4925248491d2464915244490d242490524048fd23e48f523c else 0x4a5d2964a552944a492914a3928b4a212864a112824a0127f49f527c49ed27849dd27549d127249c126e49b126a49a526649912634989261)))

private def beginsPart17 (i : ℕ) : ℕ :=
  (if i < 140 then (if i < 138 then (if i < 137 then 0x4b312cb4b292c94b212c74b192c44b092bf4af52bc4aed2b94add2b54acd2b24ac52ae4aad2a84a992a44a892a14a8129f4a7529c4a65298 else 0x4c053004bfd2fe4bf52fc4bed2f94bdd2f64bcd2f04bb92ec4ba52e84b992e34b852e04b7d2de4b752da4b652d74b552d44b4d2d04b3d2cd) else (if i < 139 then 0x4cd53334cc532f4cb532c4ca93284c993244c8d3224c8131e4c7531c4c6d31a4c653184c5d3154c4d3124c4530f4c3530a4c213064c15302 else 0x4db136a4da13674d993654d913624d8135e4d7135a4d613564d513524d4134f4d3934c4d293484d193454d113434d0533f4cf533b4ce5337)) else (if i < 142 then (if i < 141 then 0x4e7139a4e613964e513934e493904e3938c4e293894e213874e193844e093814e0137f4df537b4de93794de13774dd53734dc536f4db936d else 0x4ef93bd4ef13bb4ee93b94ee13b74ed93b54ed13b34ec93b14ec13af4eb93ad4eb13ab4ea93a94ea13a74e993a54e913a34e893a14e8139e) else (if i < 143 then 0x4f913e34f893e14f813df4f793dd4f713db4f693d94f613d74f553d34f493d14f413cf4f393cd4f313cb4f293c84f193c54f113c34f093c0 else 0x5025408501d4065015404500d40250054004ffd3fe4ff53fc4fed3fa4fe53f84fdd3f64fd53f44fcd3f24fc13ee4fb53eb4fa53e74f993e5)))

private def beginsPart18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then (if i < 145 then 0x50b542c50ad429509d4265095424508d4225085420507d41e507541c506d41a5065418505d4165055414504d4125045410503d40e503140a else 0x51514535149451513d44d512d44a51254475115444510d44150fd43e50f543c50ed43a50e543850dd43650d543450cd43250c543050bd42e) else (if i < 147 then 0x51dd47651d547451cd47251c547051bd46e51b546c51ad46a51a5468519d4665195464518d462518145e517145b516945951614575159455 else 0x525d4965255494524d4925245490523d48e523548c522d48a5225488521d4865215484520d482520548051fd47e51f547c51ed47a51e5478)) else (if i < 150 then (if i < 149 then 0x52dd4b652d54b452cd4b252c54b052bd4ae52b54ac52ad4aa52a54a8529d4a652954a4528d4a252854a0527d49e527549c526d49a5265498 else 0x535d4d653554d4534d4d253454d0533d4ce53354cc532d4ca53254c8531d4c653154c4530d4c253054c052fd4be52f54bc52ed4ba52e54b8) else (if i < 151 then 0x53dd4f653d54f453cd4f253c54f053bd4ee53b54ec53ad4ea53a54e8539d4e653954e4538d4e253854e0537d4de53754dc536d4da53654d8 else 0x545d5165455514544d5125445510543d50e543550c542d50a5425508541d5065415504540d502540550053fd4fe53f54fc53ed4fa53e54f8)))

private def beginsPart19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 0x54f553c54ed53a54e553854dd53654d553454cd53254c552f54b952c54a9528549d52554915235489521547d51e547551c546d51a5465518 else 0x55a156655915635589561558155f557955c556955755595545549550553d54e552d54a5525548551d5465515544550d542550554054fd53e) else (if i < 155 then 0x569d5a656915a2568559f567559c566d5985659594564d592563d58e562d5885619584560d58255f957b55e957955dd57555c556f55b956a else 0x57615d757595d557515d357495d1573d5cd57315ca57255c557115c257015be56f55bc56e95b956dd5b656d15b256c15ad56b15ab56a95a8)) else (if i < 158 then (if i < 157 then 0x57e15f757d95f557d15f357c95f157c15ef57b95ed57b15eb57a95e957a15e757995e557915e357895e157815df57795dd57715db57695d9 else 0x58e563658cd63158b962a5899622587961b585d613584560f583560b582960858196055811603580960158015ff57f95fd57f15fb57e95f9) else (if i < 159 then 0x5a2d6885a196845a0567e59e967859d567259c166e59b166b59a56675995662597d65d596d659595d653593d64b5925645590563f58f563b else 0x5b4d6d25b456d05b3d6ce5b356cc5b2d6c85b156c45b016be5af16ba5ad96b25ab96ac5aa96a85a996a55a8969f5a756995a596935a3d68d)))

private def beginsPart20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then (if i < 161 then 0x5bf16fb5be56f75bd96f55bcd6f25bc16ef5bb96ed5bb16eb5ba96e95b9d6e65b956e35b856df5b756dc5b6d6da5b656d85b5d6d65b556d4 else 0x5c997255c917235c897215c8171f5c7971d5c7171b5c697195c617175c597155c4d7115c4170d5c297075c197055c117035c097015c016fe) else (if i < 163 then 0x5d3574c5d297485d197455d117435d097415d0173f5cf973c5ced73a5ce17375cd97345cc97315cc172f5cb972d5cb172b5ca97295ca1727 else 0x5dcd7725dc57705dbd76e5db576b5da97695da17675d997655d917625d8575f5d7575c5d697585d5d7565d557545d4d7525d457505d3d74e)) else (if i < 166 then (if i < 165 then 0x5e997a45e8579e5e7579b5e697985e557945e497915e4178f5e3978d5e2d7895e197835e097815e0177f5df977d5df17795ddd7765dd5774 else 0x5f5d7d65f557d45f4d7d05f3d7cd5f2d7ca5f257c85f1d7c65f157c25efd7bc5eed7b95ee17b75ed97b55ed17b35ec97af5eb17ab5ea97a8) else (if i < 167 then 0x6021807601980360017ff5ff17fb5fe97f95fe17f75fd97f55fcd7f15fbd7ee5fb57ec5fad7ea5fa57e85f9d7e65f8d7e15f7d7dc5f6d7d9 else 0x60c583060bd82e60b582c60ad82a60a58286099825608981f607181b60698196061817605981560518136049811604180f603980d603180a)))

private def beginsPart21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 0x617185b61698596161857615985561518536149851614184f613984d613184b61298486119843610183f60f983d60f183b60e183560d1832 else 0x623188962218876219884620988061f587a61e187761d987461c987161c186e61b186b61a986961a186761998656191863618585f617985d) else (if i < 171 then 0x63098c162f98bb62e98b962e18b662d18b362c98af62b58ab62a18a562918a362898a1628189f627189b6265898625d8966251892624188e else 0x63ed8f963d98f463cd8f163bd8ed63ad8ea63a58e6638d8e0637d8de63718da635d8d663558d4634d8d263458d063398cb63298c763158c3)) else (if i < 174 then (if i < 173 then 0x648d9226485920647d91e647591c646d91a6465918645d9166455913644590e642d90a6425908641d9066415904640d902640590063fd8fd else 0x65219476519945650d94164fd93e64f593c64ed93a64e593864dd93664d193264c593064bd92e64b592c64ad92a64a5928649d9266495924) else (if i < 175 then 0x65c596e65ad96a65a59676595964658d9626585960657d95e657595c656d95a6565958655995565519536549951654194f653994d653194a else 0x667999c6669998665d9966655994664d991664198f663598c662d98a66259886619983660598065fd97e65f197b65e997865d997565d1972)))

private def beginsPart22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then (if i < 177 then 0x67319ca67219c767199c567119c267059c066fd9be66f59bc66e99b866dd9b666d59b466c99b066bd9ae66b59ac66a99a966a19a566899a0 else 0x68059fe67f59fc67ed9fa67e59f867dd9f667d59f467cd9f267bd9ee67b59eb67a99e9679d9e5678d9e067719d867519d267419cf67399cd) else (if i < 179 then 0x68a9a2968a1a256891a236889a216881a1f6879a1d686da1a6865a18685da166855a14684da126845a10683da0e6835a0a6821a066815a03 else 0x6965a58695da566955a54694da526945a50693da4e6935a4c692da49691da466911a4168f9a3d68f1a3a68e5a3668cda3168c1a2e68b1a2b)) else (if i < 182 then (if i < 181 then 0x6a25a866a11a826a05a8069fda7e69f5a7b69e9a7969e1a7769d5a7369c9a7169bda6d69ada696999a65698da616981a5f6979a5d6971a5a else 0x6aedab96addab56acdab26ac5aaf6ab5aac6aa5aa66a95aa46a8daa26a85aa06a7da9d6a71a996a5da956a4da926a41a8f6a39a8d6a31a8a) else (if i < 183 then 0x6ba9ae96ba1ae66b95ae46b8dae26b85adf6b75adc6b6dada6b5dad46b4dad16b3dace6b35acc6b2daca6b25ac76b19ac56b11ac36b01abd else 0x6c55b136c49b116c41b0f6c39b0c6c2db096c1db056c09b016c01aff6bf1afa6be5af86bddaf66bd1af36bc9af16bc1aef6bb9aed6bb1aeb)))

private def beginsPart23 (i : ℕ) : ℕ :=
  (if i < 188 then (if i < 186 then (if i < 185 then 0x6d15b426cf9b3c6ce9b396ce1b376cd9b356ccdb306cbdb2e6cb1b2b6ca9b296ca1b266c91b236c89b206c79b1d6c71b1b6c69b196c61b17 else 0x6de5b776dd5b736dc5b6f6db9b6d6dadb6a6da5b686d9db666d91b616d81b5e6d71b5a6d65b576d59b546d4db516d39b4b6d29b496d21b47) else (if i < 187 then 0x6e95ba46e8dba26e85ba06e7db9e6e75b9b6e69b986e5db966e51b936e45b906e3db8e6e35b8c6e2db886e1db866e15b836e09b806df5b7c else 0x6f41bcf6f39bcd6f31bc96f19bc56f11bc36f05bc06efdbbe6ef1bbb6ee9bb96ee1bb66ed5bb46ecdbb26ec5bb06ebdbae6eb1bab6ea5ba7)) else (if i < 190 then (if i < 189 then 0x6ffdbfe6ff1bfb6fe9bf96fe1bf76fd9bf46fcdbf26fc1bef6fb9beb6fa1be66f91be36f89be16f81bdf6f79bdd6f6dbd96f5dbd56f49bd1 else 0x709dc25708dc227085c1f7079c1d7071c1b7069c18705dc167055c14704dc127045c10703dc0e7031c0a7025c08701dc05700dc027005c00) else (if i < 191 then 0x7135c4c712dc4a7125c477115c447109c4070fdc3e70f5c3c70edc3a70e5c3870ddc3570cdc3270c5c3070bdc2e70b5c2c70adc2a70a5c28 else 0x71c9c7171c1c6f71b9c6d71b1c6b71a9c687199c657191c637189c617181c5f7179c5d7171c5b7165c58715dc567155c537149c517141c4e)))

private def beginsPart24 (i : ℕ) : ℕ :=
  (if i < 196 then (if i < 194 then (if i < 193 then 0x7275c9b7265c98725dc95724dc927245c90723dc8e7235c8c7229c887219c857211c837209c8171fdc7d71f1c7a71e5c7771d9c7571d1c73 else 0x730dcc27305cc072f9cbd72f1cbb72e9cb972e1cb772d9cb572d1cb372c5caf72b9cac72adcaa72a5ca8729dca67295ca37285ca0727dc9e) else (if i < 195 then 0x73c5cef73b5cec73adce9739dce5738dce27385ce0737dcde7371cda7365cd87359cd4734dcd27345cd0733dcce7331cca7325cc87319cc5 else 0x7489d217481d1f7479d1d7471d1b7469d187455d127445d0f7431d0a7425d087419d04740dd0173fdcfe73f1cfb73e1cf673d5cf473cdcf2)) else (if i < 198 then (if i < 197 then 0x7509d417501d3f74f9d3d74f1d3b74e9d3974e1d3774d9d3574d1d3374c9d3174c1d2f74b9d2d74b1d2b74a9d2974a1d277499d257491d23 else 0x7589d617581d5f7579d5d7571d5b7569d597561d577559d557551d537549d517541d4f7539d4d7531d4b7529d497521d477519d457511d43) else (if i < 199 then 0x7625d877615d84760dd827605d8075fdd7d75f1d7a75e1d7675d5d7375c9d7175c1d6f75b9d6d75b1d6b75a9d6975a1d677599d657591d63 else 0x76cddb276c5db076bddae76b5dac76addaa76a5da8769dda67691da27685da0767dd9e7671d9b7665d977655d937649d917641d8e7631d8b)))

private def beginsPart25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 0x775ddd67755dd4774ddd27745dd0773ddce7735dcc772ddca7725dc8771ddc67715dc4770ddc27705dc076f9dbc76eddba76e5db876d9db4 else 0x77f1dfb77e9df977e1df777d9df577d1df377c9df177c1def77b9ded77adde9779dde67795de4778dde27785de0777ddde7775ddc7769dd8) else (if i < 203 then 0x7871e1b7869e197861e177859e157851e137849e117841e0f7839e0d7831e0b7829e097821e077819e057811e037809e017801dff77f9dfd else 0x78fde3e78f5e3c78ede3a78e5e3878dde3678d1e3378c9e3178c1e2f78b9e2d78b1e2b78a9e2978a1e277899e25788de217881e1f7879e1d)) else (if i < 206 then (if i < 205 then 0x7985e60797de5e7975e5c796de5a7965e58795de557951e537949e517941e4f7939e4d7931e4b7929e497921e477919e457911e427905e40 else 0x7a1de867a15e847a0de827a05e8079fde7e79f5e7c79e9e7879dde7579d1e7379c9e7179c1e6f79b9e6d79b1e6a79a1e667995e64798de62) else (if i < 207 then 0x7aa9ea87a9dea57a91ea37a89ea07a7de9e7a75e9c7a6de9a7a65e987a5de967a55e947a4de927a45e907a3de8e7a35e8c7a2de8a7a25e88 else 0x7b3dece7b31ecb7b29ec97b21ec77b19ec57b11ec37b09ec17b01ebf7af9ebd7af1eba7ae1eb67ad5eb47acdeb17ac1eaf7ab9ead7ab1eab)))

private def beginsPart26 (i : ℕ) : ℕ :=
  (if i < 212 then (if i < 210 then (if i < 209 then 0x7bd1ef37bc9ef17bc1eef7bb9eed7bb1eeb7ba9ee97ba1ee77b99ee47b89ee07b7dede7b71edb7b69ed87b5ded67b55ed47b4ded27b45ed0 else 0x7c59f157c51f137c49f117c41f0f7c39f0d7c31f0b7c29f097c21f077c19f057c0df027c05f007bfdefe7bf1efb7be9ef97be1ef77bd9ef5) else (if i < 211 then 0x7cd9f357cd1f337cc9f317cc1f2f7cb9f2d7cb1f2b7ca9f297ca1f277c99f257c91f237c89f217c81f1f7c79f1d7c71f1b7c69f197c61f17 else 0x7d85f607d7df5d7d71f5a7d61f567d51f537d45f507d3df4e7d35f4b7d25f487d1df467d15f447d0df427d05f407cfdf3e7cf1f3b7ce5f38)) else (if i < 214 then (if i < 213 then 0x7e39f8d7e31f8b7e25f877e15f847e0df827e05f7f7df5f7b7de5f777dd5f737dc5f707dbdf6e7db5f6c7dadf6a7da1f667d95f647d8df62 else 0x7f15fc37f09fc17f01fbd7ee9fb87ed9fb37ec1fad7eadfa87e95fa47e8dfa07e7df9e7e75f9c7e6df9a7e65f987e5df967e51f937e45f8f) else (if i < 215 then 0x7ff9ffb7fe9ff97fd9ff47fcdff07fb5fec7fa9fe97fa1fe57f89fe17f79fdd7f71fdb7f69fd97f61fd77f51fd17f41fcf7f39fcb7f21fc6 else 0x808201f807a01d807201b806a0198062017805a0158052013804a011804200f803a00d803200b802a0098022007801a00580120028001fff)))

private def beginsPart27 (i : ℕ) : ℕ :=
  (if i < 218 then (if i < 217 then 0x810203f80fa03d80f203b80ea03980e203780da03580d203380ca03180c202f80ba02d80b202b80aa02980a2027809a0258092023808a021 else 0x818205f817a05d817205b816a0598162057815a0558152053814a051814204f813a04d813204b812a0498122047811a0458112043810a041) else (if i < 219 then 0x820207f81fa07d81f207b81ea07981e207781da07581d207381ca07181c206f81ba06d81b206b81aa06981a2067819a0658192063818a061 else 0x2087821a0858212083820a081))

private def begins (i : ℕ) : ℕ :=
  if i < 220 then (if (i / 8) < 14 then (if (i / 8) < 7 then (if (i / 8) < 3 then (if (i / 8) < 1 then beginsPart0 i else (if (i / 8) < 2 then beginsPart1 i else beginsPart2 i)) else (if (i / 8) < 5 then (if (i / 8) < 4 then beginsPart3 i else beginsPart4 i) else (if (i / 8) < 6 then beginsPart5 i else beginsPart6 i))) else (if (i / 8) < 10 then (if (i / 8) < 8 then beginsPart7 i else (if (i / 8) < 9 then beginsPart8 i else beginsPart9 i)) else (if (i / 8) < 12 then (if (i / 8) < 11 then beginsPart10 i else beginsPart11 i) else (if (i / 8) < 13 then beginsPart12 i else beginsPart13 i)))) else (if (i / 8) < 21 then (if (i / 8) < 17 then (if (i / 8) < 15 then beginsPart14 i else (if (i / 8) < 16 then beginsPart15 i else beginsPart16 i)) else (if (i / 8) < 19 then (if (i / 8) < 18 then beginsPart17 i else beginsPart18 i) else (if (i / 8) < 20 then beginsPart19 i else beginsPart20 i))) else (if (i / 8) < 24 then (if (i / 8) < 22 then beginsPart21 i else (if (i / 8) < 23 then beginsPart22 i else beginsPart23 i)) else (if (i / 8) < 26 then (if (i / 8) < 25 then beginsPart24 i else beginsPart25 i) else (if (i / 8) < 27 then beginsPart26 i else beginsPart27 i))))) else 0


private def destsPart0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0x7883c01dc0e9072835c1a80ce05a02d41660af05702a814e0a604d026012e09704b025412408b04481f00ee07503581a40c805b else 0xd606543101870c3861830a1850c2060c30617f0bf05f42f817b0bd05e42e41530a905142841400a084dc26612508a044c21810a) else (if i < 3 then 0x10d086c43221810b8854428213109884842220e106883041420810387e03ee1f90fb871c38c1c80e006fc3641b20d806bc35c1ad else 0x122090448023d11e08ec47423911b88d846a23211988c445e23011708b045a22b114089844e2221128890446221110087843a21c)) else (if i < 6 then (if i < 5 then 0x13689b44d826b13509a44d026513389884c8260130897c4ba25c12c89604b225712b09544a024f127093449824b1250920492246 else 0x1640b0457e2b915d0ab45522a114e0a685082821420a004fe27d13e09ec4f427913b89d84ea27413909c44e027013789bc4dc26e) else (if i < 7 then 0x1940c9864431c1880c286163091838c2060c30517f0bf45f22f617a8bd05c42e31700b845b82db16c0b5c5a82d31690b4459c2cc else 0x1b90dbc6d836d1b58da46d43681b30d9c6c83651ab8d486a23501a60d3468a3481a38d186823421a00cfc67a33c19a0cbc656327)))

private def destsPart1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then (if i < 9 then 0x1d50e7873a39b1cc8e5c7303931c80e3071638a1c38e1470c3841c10e0c7023801bf0dfc6f437b1bc8ddc6f03761ba0dd46e6370 else 0x1f90fcc7e23ee1f50fa47d03e71f20f8c7c03df1ef0f747b83da1ec8f6079a3cb1e30f1c7803bf1e08ef87783b41d98ec075e3ab) else (if i < 11 then 0x2249120888443221110488043f21f10f487243a21b10dc86a42c215909084241d20a905882641420110007fe3fb1fe0fe87f23f7 else 0x25992d09624b225512a09524a5251928894249d24e1260922490241920890047b23d11d88e647223611848c045f22d91648ac455)) else (if i < 14 then (if i < 13 then 0x27f93fc9fc4fa27c93e09ee4ef27713c09da4eb27513a49d04e327013849bc4df26793389924c526393089864bf26092d496e4b6 else 0x2a51524a905472a314fca7a53a29c94d4a6652128f1448a2250f2851424a105072831418a0a505281940ca045022809404a00500) else (if i < 15 then 0x2c61628b125862c09608afc5792bc15dcaea5742b915c0ade56d2af9574ab655a2ac1564aae5552aa1554aa65532a79534a9854b else 0x31b18d4c3c61d30e9828b905c62e416fcb7c5bd2de16ecb745b82db96d8b6a5b42d996b4b545a92d29680b3859b2cd1664b26594)))

private def destsPart2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 0x332198ccc46613301980cbe65e32e9970cb665a32c9960cae65532b1950ca66523289940c9e64e3269930c9664931e98f0c7c63b else 0x34019fccfc67d33e19eccf267a33c19dccec67533a19ccce867233899c8ce066f33819b8cda66c33599a8cd266833399a4ccc665) else (if i < 19 then 0x34f9a78d3a69c34d9a68d3069934b9a58d2a6943491a4cd206913471a3cd1868d3451a2cd126893441a1cd0c6843419a14d04681 else 0x35e1aecd746b835c9adcd6c6b535a1accd646b13581ab8d5e6ad3561aacd546a93541a9cd4c6a53521a8cd486a23509a88d406a0)) else (if i < 22 then (if i < 21 then 0x3891c44e2070f3871c34e107013781bbcde26ec3739b98dce6dd36e1b6cda86d13689b24d906c73611b04d846c035f9b00d7c6bd else 0x39a1cc8e627303979cb4e5c72c3959ca8e527273931c94e487233911c84e4071f38f1c74e3871b38d1c64e3071738b1c54e28713) else (if i < 23 then 0x3aa1d4cea27523a79d38e9a74c3a59d28e927483a39d18e8a7443a19d08e8274039f9cf8e7a73c39d1cece7073939b1cdce6a733 else 0x3b99dc8ee27703b79db4edc76c3b59da8ed27683b39d98eca7643b19d88ec27603af9d78eba75c3ad9d68eb27583ab9d5ceac755)))

private def destsPart3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 0x3c91e44f2078f3c71e34f1878b3c51e24f127883c41e1cf0c7853c21e0cf047813bf9e00efc77c3be9decef47783bb9dd8ee8775 else 0x3d99ec8f627b03d79eb8f5a7ac3d59ea4f547a83d39e94f487a33d11e84f4079f3cf1e74f3879a3cd1e64f307973cb1e54f28793) else (if i < 27 then 0x3e91f4cfa27d03e71f3cf9a7cc3e59f28f927c83e39f18f8a7c43e19f08f827c03df9ef8f7a7bb3dd1ee4f767b83db9ed4f6c7b4 else 0x3f59fa8fd07e83f39f98fce7e53f21f94fc67e23f19f84fbe7de3f09f80fba7dc3ee9f6cfb47db3ec9f60fae7d63ea9f50faa7d3)) else (if i < 30 then (if i < 29 then 0x403a01900a80340220050048003ff9ff8ffa7fc3fd9fe8ff27f83fb9fd8fee7f53fa9fd0fe67f23f89fbcfdc7ef3f69fb0fda7e9 else 0x418a0bd05c82d41620ad054829413a09904a824411a08904282040f207103281840ba059028812408a04101e80d406202d014808) else (if i < 31 then 0x42921450a084f426a13909884b4242129092847423211d08a844421210d08084141f20fd07a83c41d20ed07083941ba0d9060832 else 0x438a1c10de86e43721b50d886b43621a90d0869433a19d0cc86543221890c6861430217d0bc85d42e216d0b485942c21510aa853)))

private def destsPart4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 0x44aa24d124890448a23d11a88e446222d114889444221510e886442220510688244021fd0fa87a43ba1e50f087643aa1d10e6872 else 0x459a2c11628af45722b515a8ac455a2ad1548a9454229d14c8a545222891468a1450227d13a89e44e226d13489844ba26512c894) else (if i < 35 then 0x46923451a08cf46723351988cb46523251908c746323151868c4460a3011848be45ea2fd1788bb45d22e51708b645ba2d116a8b2 else 0x47923cd1e08f1477a3b91da8ec47523ad1d28e8473a3991c88e3472a3891c28e046ea3791b88db46ca3691ae8d846aa3591a88d3)) else (if i < 38 then (if i < 37 then 0x48aa451226912488a44121e90e486a431216909484241d20c905481a40520090247ea3fd1fc8fa47e23ed1f08f947b23dd1ea8f4 else 0x497a4b525a92c49624ad25692a494249d250926493249524a9234912485242920490247d23c91e48ea47123691a48ca46122e916) else (if i < 39 then 0x4a6a53129694a4a4a52128e9464a2a5112849434a0250527c93f49ea4f127693a49ba4d926a934499a4c926693149824c125e92e else 0x4b825bd2dc96d4b625ad2d49694b4259d2cc9654b2258d2c49614b025852be95e4aea5712b695a4aca5612ac9544a9a54929e94e)))

private def destsPart5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 0x4cb26553269944c9264131e98d4c626293129884c3a6193069824c0a6012fe97e4bea5e92f69784bca5dd2ec9754ba25cd2e4971 else 0x4dc26dd36c9b54da26cd3649b14d826bd35c9ad4d626ad3549a84d4a69d34a9a64d2268534099f4cf267533899b4cd2665330997) else (if i < 43 then 0x4eba7613aa9d64ea274d3a49d14e8273d39c9ce4e6a7313969ca4e4271d38c9c54e1a7113849c14e026fd37a9be4de26ed3749b9 else 0x4fca7dd3ec9f44faa7cd3e49f14f827b93de9ed4f627ad3d29ea4f427993ce9e44f2a78d3c29e24f027793be9dd4ee27653b69da)) else (if i < 46 then (if i < 45 then 0x510a88143ca1c50ea869436a1850a2845420a0f5072831416a0d504a821414a075032815408a0350128054009fe4ffa7f53f69fa else 0x521290d480a4151f28fd478a3b51ea8e1474a3551ba8d1464a33518a8c5460a2e517a8b5458a2a515a8a5450a275132895448a23) else (if i < 47 then 0x532298d4c4a61530297d4bca5d52da9714b2a5a52b29554a8a55529294d4a2a50527293d49aa4c525a931490a4a523a915488a46 else 0x5882c3561eb0c585ac21602b0057fabf9600afb57a2bcd5e0aef5772bad5d2ae8571ab895b6adc56cab5959cacd5662b2d594ac9)))

private def destsPart6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 0x5afad796b8b595ab2d5d6aab4e5a7ad29696b455a22d09680b3959c2cd966ab315962cad646b2458f2c7d636b1c58bac51622b12 else 0x614b095848c25610b069814c0b602b0097f0bef5f62f957bebde5e4af21780bbf5daaded6e4b725b8adb96dab685b32d956c4b61) else (if i < 51 then 0x63331958c8c6363131858c0c5f62f31718bac5b62d31658b0c5762b31558a8c536273135888c4061fb0f9874c3961ab0d9866c28 else 0x641b209902c8063fb1f98fac7c63db1e98f2c7863c31dd8eec7663b31d58e8c7363931c58dec7063731b58d8c6b63531a58d0c67)) else (if i < 54 then (if i < 53 then 0x64fb27993ac9c64d326d932c9964c325d92cc94649b255924c91648324191ec8f647323991ac8c645b221914c89643b21990ac84 else 0x65f32f1976cba65cb2e196ecb765b32d5968cb365932c5960caf65732b995acac655b2a9952ca8653b29994aca4651b289942ca0) else (if i < 55 then 0x690b481a34d1868b3449a22d1068334159e2cf0674b37d9bccd866bb3599aacd3669334599accc665b32998acc4660b2fd980cbd else 0x6b6b5adad8d696b5358dac4d5f6adb569ab2d586a6b525a90d476a43515a88d3d69c34dda6cd31696b4b9a50d27694b495a48d26)))

private def destsPart7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 0x6eab751ba6dd26e8b741b9edce6e6b731b96dca6e4b721b8edc66e2b711b86dab6cdb669b2ed8c6c0b601afed7e6beb5f1ae4d6e else 0x6fab7d1be6df26f837c5bdcdef6f637b5bd6dea6f4b7a1bcede66f2b791bc6de26f0b781bbedde6eeb76dbb8dd96ed3761baedd6) else (if i < 59 then 0x70a3855c24e137083845c1ee0e706b831c16e097053821c0ee057033811c06e02700b801bfedfd6ff37e9bf8dfb6fcb7e1beedf6 else 0x71ab8d1c66e32718b8c1c5ee2e716b8b1c56e2a714b8a1c4ee26712b891c46e22710b881c3ee1e70eb871c36e1a70cb861c2ee16)) else (if i < 62 then (if i < 61 then 0x729b949ca2e50727b939c9ae4b7263929c92e48723b919c8ae44721b909c82e427203901c7ee3e71eb8f1c76e3a71cb8e1c6ee36 else 0x739b9c9ce2e7073739bdcdae6c735b9a1cd4e69733b999ccae64731b989cc2e6072fb979cbae5c72db969cb2e5872bb959caae54) else (if i < 63 then 0x746ba3dd18e8c745ba2dd14e8a744ba25d10e877433a19d0ae84741ba09d02e8073fb9f9cfae7c73db9e9cf2e7873bb9d9ceae74 else 0x753ba95d48ea37513a85d40e9f74f3a79d3ae9c74dba69d32e9874bba5dd2ce9674aba51d2ae937493a49d22e917483a41d1ee8e)))

private def destsPart8 (i : ℕ) : ℕ :=
  (if i < 68 then (if i < 66 then (if i < 65 then 0x762bb19d88ec37613b05d80ebf75f3af5d76ebc75cbae9d70eb775b3ad5d68eb37593ac5d60eaf7573ab5d58eab7553aa5d50ea6 else 0x7733b95dc8ee37713b85dc0edf76f3b75db8eda76dbb65daeed876b3b55da8ed37693b45da0ece767bb31d9aecb7653b25d8eec8) else (if i < 67 then 0x782bc11e04f03780bc01dfeefe77ebbf1df6efa77cbbe1deeef677abbd1de6ef2778bbc1ddeef0776bbb9dd8eeb774bba9dd0ee7 else 0x791bc89e42f2078fbc79e3af1c78ebc6de34f1978c3c5de2cf1578a3c4de24f117883c3de1cf0e786bc31e16f0a7843c25e0ef06)) else (if i < 70 then (if i < 69 then 0x79ebcf9e78f3b79d3cdde72f3879b3cd5e68f3379a3cc9e62f30798bcbde5cf2f7963cb5e54f2b794bca1e4ef297933c95e48f26 else 0x7abbd65eb0f567aabd51ea6f527a8bd45ea0f507a7bd3de9cf4e7a6bd35e98f4b7a53d25e90f477a33d15e88f437a13d05e80f3f) else (if i < 71 then 0x7babdd1ee8f737b93dc5ee2f707b83dbdedef6e7b6bdb1ed6f6a7b4bda1eccf677b2bd91ec6f627b0bd7dec0f5d7af3d69eb8f5b else 0x7c83e3df20f8e7c6be39f18f8c7c5be2df14f897c43e21f0ef867c2be11f06f827c0be01efef7e7bebdf1ef6f797bd3de1eeef76)))

private def destsPart9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then (if i < 73 then 0x7d83ebdf5cfad7d63eadf54fa97d43e9df4cfa57d23e8df42fa27d03e79f3ef9d7ce3e6df34f997cc3e5df2cf957ca3e45f26f92 else 0x7e7bf41f9cfcd7e63f2df94fc97e43f1df8cfc57e23f0df84fc17e03efdf7cfbd7de3eedf74fb87dcbeddf6cfb57da3ecdf64fb1) else (if i < 75 then 0x7f83fbdfdafee7f5bfb1fd4fe97f43f9dfccfe57f23f8dfc4fe17f03f7dfbcfdd7ee3f6dfb4fd97ec3f5dfaafd67e9bf51fa2fd2 else 0x806c03201700a804c026011008803c01a00b004801c00a0030007ffbff9ffaffc7fdbfe9ff2ff87fbbfd9feaff47f9bfc9fe2ff1)) else (if i < 78 then (if i < 77 then 0x81740b205702a814c0a204f026812c092047021811408203f01e80ec07203701a80cc06202f01680ac052027012808c04201f00e else 0x826412e09704a824c12208f046822c112087042820c10207f03e81ec0f207703a81cc0e206f03681ac0d206703281840c605f02d) else (if i < 79 then 0x83541a60d506883341960cf06383241860c506082fc1760bd05c82dc16a0b305882bc15a0ab054829c14a0a3050828413e09d04d else 0x843421a10b084842c20e10508184041fe0fd07d83e41ee0f507983c41de0eb07683941d20e706f838c1c20dd06d83741b20d706c)))

private def destsPart10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 0x852428e1450a2850c28614109e84ec27e13909a84cc26e13109784b425612709284a424211f091847423611908b8454226111087 else 0x85f42fa17b0bc85ec2ee1750bb85cc2e21730b785b42da16b0b4859c2ce1650b1857c2c215d0ad85642ae1550a9854429e14d0a5) else (if i < 83 then 0x877c3b21d70d786b43561a90d3869434619f0d086743361990cb86543261910c6863c3161890c5861c30a1830c2860430217f0bf else 0x87f43f61f90fb87d43e61f10f787b43d61e90f387943ba1db0e9875439e1d10e6872c3921c70e287143861c312c895c4121e30f0)) else (if i < 86 then (if i < 85 then 0x88fc47a23b11c88dc46a23311888bc45a22b11388a444a223110887c43a21b10b8854432211107884c41a20b10388144062010ff else 0x8a0c50227f13e89ec4f227713a89cc4e226f13689ac4d2267132898c4c225f12e896c4aa253128893c49624d123892448a243120) else (if i < 87 then 0x8da46c63651af8d846ba35b1ac8d5c6aa3531a88d2c6923471a28d0c54229f14e8a6c53229714a8a4c52228f1468a2c512287142 else 0x8e9474e3a11d18e7c73639d1cb8e6472a3931c88e3c71638d1c38e2470a3831c08dfc6fa37b1bc8ddc6ea3731b88db46de3671b5)))

private def destsPart11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then (if i < 89 then 0x8f7c7c23dd1ec8f6c7ae3d51e98f4479e3cd1e58f2478e3c51e38f0c7823bf1e18ef47763b91db8ecc7623b51d78eb47523ab1d3 else 0x907c84241b20e906482e415209904481e40d205902480e40520190047fe3fd1fd8fe47ee3f51f98fc47da3ef1f58fa47ce3e51f1) else (if i < 91 then 0x917c8ba45b22c915c8aa453228913c89644f226912488e445221910487e43d21d90e486e43521990c485e42d215909c852425211 else 0x984cc1e60d308982c92a493246922c91247523b91c492248f243921490648123e91fc8f247b23991bc8da46b23391a48ca463230)) else (if i < 94 then (if i < 93 then 0x9934c966493239914c8664132198fcc7a63b31c98dcc6a63331898bcc5a62b314989cc4a6253119884c3e61f30e986cc3261730a else 0x5907a069634a1a48cec1403130d0027061a19b9c34e167093839c14e0670137f9bf4df66f937b9bd4de665932b9954ca6651327) else (if i < 95 then 0x7d9590ac655e07415701bc52227a07281564e5272132c99406f20d03ec82e07020d83f083040f205904481a3ed06b0edc7523a8 else 0x41055410215403f9660b2e07e2cb0530b2a5922c79644b1c5902c68518afe13d09d95f0af657108595b80e056807e15940de567)))

private def destsPart12 (i : ℕ) : ℕ :=
  (if i < 100 then (if i < 98 then (if i < 97 then 0x3790681f641720510248020e70310ff81c63fd02c83647d80cf1f5815818e34f1a70bfc2e85d72ea9758ba85c90c59714b8859e else 0x6d0e507220b10f38ccc6623300e5870c1521b50508c5034230f04e8c383380a00d01258916488245121c9164882239118868433) else (if i < 99 then 0x20690041ce0a00d00eec7723ba1dc020075a1501d6053c75814f09d0e8c7443a11d003c873e06a1ce03bc7340631cb03901c4395 else 0x28b02e816c1c305593949c84cb26512f89784ba03c10ec87842e08d10b423207120e03f483207020d83f0830412207103c816411)) else (if i < 102 then (if i < 101 then 0x708174aa40dd2a88174aa40dd2a883341980c902a94c818053129814b4a5e52c29714aca4e0be2921494a4651d05e1470176050 else 0x17305440f412f1598ac85582a402d0a801b629f14e8a6c1aa5d72ea975cbaa0712b483f4acc06f2b383ecac80602ab03840c0556) else (if i < 103 then 0x7e90640de41a07d905c0e041b07e106082040c200839c7da0d61968cb01403130d00c1060630418182185d215917382145d0158 else 0x3de000008804502208105320ad0de132c9944bd25d92e41324990c5925492c48a243922490c0910bc11b48d613f23504f80e241c)))

private def destsPart13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then (if i < 105 then 0x4fc08d071233710b272441699115aa63930a2812d915f44e651449213d492e83341a20a04a281f40aa04d01c7f01439748b6427e else 0x46fa1f90f8a5752c29244cc4c6131a8e4980a36246a88943e25322909508a624550ca854486a17509890942ca124fe0fe047e3f6) else (if i < 107 then 0x12390c903643040d109d01221f19d0a1cba42862e88a14ba02872e90a0cb8e7a63cda5f09ac90a133131898090412d926c4b449a else 0x1fc0b753469a2108083c41298b1030a8d30a98413c255d2aa9514a809cca2892411c08a90f635842ba15906683541a094c4a481d)) else (if i < 110 then (if i < 109 then 0x24da1f90f84d6133131898077912d926c4b449a3a808f8e502291ab295c9b6a4913313184c6a3926028d891848e12128594249fc else 0x478f5011c3d30b605ac7923bd1be0df4be835b0f317c81481aa0d4027833c31204d8c303329514a824e527092926b897894c25b) else (if i < 111 then 0x2b003a80cc561075836018c04f05c94389e61ba0dc86dcc1a1b6253863c31c18d0c6052829060803601b41f00f904805cc11a3d2 else 0xb3064031e5cf0c7173831e5cf0c6863031a5c30c48250b6218204996c03020900b982382da16c0b585a029c5840a204400d8065)))

private def destsPart14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then (if i < 113 then 0xcf82a09281890a50520c1014b0a4982428644530190c4c0442608b01b00da5fb02f0fd01be05f1fa8380bf43ef1aa8ce43b208a else 0x30281b80d806d07d03e01f209b1f286681201730478f5011c3d30b605ac79208c0b48f0c77a0f303087a467c1d405286ac35209f) else (if i < 115 then 0x29e14e0a6e0ca06594d018261430982fc0a6052290147c0a20b80dd06e437060e0db983436c4ad257129c94e12d09604a8c0812b else 0xc7973c31a0942d8860829614930e160c28657a08a843c0dc0f303415881da0652b003a81cc05c2a80170aa00d802b81601a60d2)) else (if i < 118 then (if i < 117 then 0x18605845d8160042020c2ae1562f597a80fa14409a84d00f212e0938b182502c70930ae022010d03701b01f40f803283a8c3e61f else 0x87843421c06e03601b41f40f807c81a080e0ed03390181d806520283a80bc3f406f8e20bf235a0f0078467c31d0d8829035409b) else (if i < 119 then 0x1498a483841c105606ec9aa4d40db1310c184ad2521290c1660b0c0860030417724085282906080a184a48a21272280448220111 else 0xff87f851e2031010a5c52c28b1460a245102031008a5c52a29714b9b60406201146880c40420314b8a5852e2031008a5c52a291)))

private def destsPart15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 0x19c56a2b4f5a7ad3569ab495a5ad196b2b445a42d11686b435a0acf967eb3d59dace566eb344fcaccd662b2f596aca880452a203 else 0xaddd6eeb755b9add56e2b6f5b6adad6d08fe47ead9ac1560d5b1ad911bc8e15b0ad7d6bab5ab04204100eb575ac581d6a87e15a9) else (if i < 123 then 0xaea574aba75d0ae8d73ab9f5cd1e15732b995cbae58eb875d5ca1c95726b8f5c8ae35716b875c4ae15706b815bfadf1282b795bd else 0xaf5d7a8b595e9af4579ebcb5e62b9d78ebc95e2af094a165f5e028bacb6bbf5ddaef57716555dbaecd76abaf5d825592b2bad5d5)) else (if i < 126 then (if i < 125 then 0x1b72d52bf632119057e863d5f9afc2d4c632b5218bd7dc5ca2e41728b905775f6afa8aac5555f4af9d7cabe35f0af7d7babdb5ec else 0x22d584ac27611217d840850b5a212908c84560f5ac583ac1b60cb05d82ac13608b03d81ac0b604b01d806c05600aff57febfb5fc) else (if i < 127 then 0xb1558ac99a4ccb14d8a0991626b12d89ec49623b1112e2c41621255d87c91f61eb0ed872c3761ab0cad6ec3046fb0bd85ac2b614 else 0x57c58f8b4caf62d1abd6c7b63cb1d9676c756395792bc6c71637b1b58d49ed634b1991a2c65631273d8bec6162eb1693896bb62c)))

private def destsPart16 (i : ℕ) : ℕ :=
  (if i < 132 then (if i < 130 then (if i < 129 then 0x1eaac86c9f64e58d2c66c9ab18b26592ec94b1658ad926c91647589d91ac8ab0ab22590ec8433619ad90466564018dac26c7e5a8 else 0x25592b2cbf660b2f5975652b28b2e596ecb5659b2bd962cad655214ac98850b252152c9c846422212d952ca7652b28d9407acb22) else (if i < 131 then 0xb3cd9e2cef676b3ad9d08d3673b39174cba7671b3859becdd66d308d9aecd8b2ab3559a6cd1667b32d99acc9663b30d9889604b0 else 0x2d75a36d1968d2d616acb5968bb4516a15f05a757bda26d11687b435a14b17683b425a0ad036802bb15cecff67eb3ed9f2cf767a)) else (if i < 134 then (if i < 133 then 0xb51da886bb6a1b505a7ed3d69cb4eda6ed35699b4c5a66d2f696b4ada52d276952e5abf6d25692b48da42d205b92dcda3ed1c5af else 0x23f5aeed756b9b5bdae2d6d6b4b5adacad66b075835ac6d5f6b023891bc8e16ae2375ab48bd6acb55daaad536a8b53da9ad4b6a4) else (if i < 135 then 0xb695b42da2b2ab67db36d9d6cbb6612ac9583cc1e55b2ad916c9b63db1ad8b6c4b61db0ad836c02789362d7e4a0b5f5af6d7847f else 0x2a014fadc96e3b715b86dc16dfb6f5b76db96dbb6d14a8a52b302942cbedb36d8b6bdb62dab6d628bacb4a30b2eb6a1454a216d3)))

private def destsPart17 (i : ℕ) : ℕ :=
  (if i < 140 then (if i < 138 then (if i < 137 then 0xb7b5bd6de82c05a1dbcede42b45a08abc55d6f1b780aa054e2a6152dbbeddd6edb760a8add76eab74dba2dce29eb732cfd67d6e5 else 0x1772d305deb4d176dc0ee09702b805c05692b48b7fdbf85be2deb7e8b6adf82d916aad185acb47b7d8b4059e2cbb7d5be6df16f7) else (if i < 139 then 0xb8b5c5c845715b8a5c4ee25711b880ca865370fb875c36e1970cb85dc2ee15709b845c1cbda5ecb835c156a0b511790bcc5e02f1 else 0x1acdcaae5372818cab5c634ad818b8c455ab727b932b52e4b7242762d82e477225aedc86e4171fb8f5c76e3971bb8d5c66e304ab)) else (if i < 142 then (if i < 141 then 0x1eaab7c79cadd1e7ab78790adab9d5ceee73738b9b8ec8763736b9adcd074e3a61d2dccee65731b985cbc74972eb96dcb0beb72b else 0xba95d46ea174fba75d3495774bba65d2ae92ae75735d22e8f746ba2dd108a9743ba15d06e8173f1eddcfae7b73c1ebab847acae0) else (if i < 143 then 0xbb25d92ec77632dc96e6ec5760bb0dd7eebb75e2c39622eb8585bad5d6cb01759bac2bb6eae51b5761468a33756baadd515d5753 else 0xbbb5de2eef775bba5dceee5771bb80c6d612318bb7ddbaedb76cbb5ac08ba776abb4dda2ecf766bb2dd98b96afd2e52bf0b96afd)))

private def destsPart18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then (if i < 145 then 0xbc40f596443cf5900f2163b787bc35e0ef0b784bc117d8bf05f72fade046e2b0ebbfde02efd77dbbe0d8c6c43615855deeef5779 else 0xbceacd166779c59914aaf3779abccde60a52b302942cbef2f796bcade52f27792bc8de42f1f78ebc6de32f1778a594de24854b27) else (if i < 147 then 0xbd7debef5d7adbd55eb2f577a9bd4151567a54459e150567454259d94ed66f7a7bd31860c2f7a529b5e8ef497a2bd0de82f3f79e else 0xf80d103be1de0ee028862a1a60d10af82405e703a15b00e456a080186c1fc6190510f9834407320f84201fe5fd0c98646f617b1)) else (if i < 150 then (if i < 149 then 0xef07603ae1d50518c5834e1a30b285902c616227306f823c07421004240e441e08381cc83e10808017f81fc5fc07f97f43ec1f4 else 0x8383f8bf85f12f801ccad60722b503fcc340fe30c864c32207421004240e441e08381cc83e10808017f81fc5fc07f97f42ca164) else (if i < 151 then 0xee0cb8bde0a218a8698344088175821c5d415b0ad01ec59a1320980490246122084841c1880c5061030c0a852605e98480e441e else 0xca06443241630b101c8ad40fe30c83700e441e08381cc83e10807f17f01fe5fd0510c5434c1a227306f80e641f08403fcbfa1de)))

private def destsPart19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 0x1885b83481dd01487743ba11f0ee81c8ad40fe30c831018405429302f4c2407421004242005fe0fa87cc3de0a318b069c346193 else 0xf807823a01702700540960160260418206104080841420400e01e80e83e41a400b813802a04b083040c20810101a00cc06416f) else (if i < 155 then 0xb813802a04b00b013020c103082040420a102002008c0441d60268694008023011075802004101f84e00321bd01a00c82de003 else 0x1980c82de0310b705742b802d098805c09c015025841820610408080d006603201905bc06216e0f287903c61e20088108080139)) else (if i < 158 then (if i < 157 then 0xa812c20810100b813820c10300680f00721f10268694208101082840801803b01c05c40961a400c86f402c04c0828408348034 else 0x2e69730c2a4dc26e93649b43c51e20d806bc48524212148f847d23c91e08ee4042859430a084fd2792e9d74cb7c2ec9888bb8623) else (if i < 159 then 0x30097fcc0035c2f71840c1e4dc26e934c9a24d226812bc93c49f249124c90847c23c91d489e44c226912887043818f8af056e2b6 else 0x1af8d8090a48423e91e48f047723a91d08ba45c303181c89a44a227112cbe63541a99734b985cd2e61708b805c257d2be4a184fb)))

private def destsPart20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then (if i < 161 then 0x1da8e349b83251920c086043011800bf05f62fa17c0bdc5942c92f417a45882c21628b0c5622b02f31858c2a4d926d0e3871e38d else 0xe61538a8661630a944cc0238f1b00d70b845c12e11434a1846723311948c8463231115d5c845857297fcc003e21f08f447a03b6) else (if i < 163 then 0xe687302be15e06805a833a1c40e28c8c3681c50e207143880f707a83d81e81cd0e605a83880b01a181d857a1c50e207343981cd else 0xbe75f36f997cbbe55f26f917c7be35f16f897c3be15f06f817bfbdf5ef6f797bbbdd5ee6f6f7b8bdb5ed6f697b3bd903441ee0f5)) else (if i < 166 then (if i < 165 then 0xbf55fa6fd17e8bf3df9afcb7e4bf1df8afc37e0befdf7afbb7dcbeddf6afb37d8bebdf5afab7d4be9df4efa57d2be8df42fa17cf else 0xc04601f00d805c02600f005801c005ffefff7febff5ff6ff97fbbfd5fe6ff17f7bfb5fd6fe97f3bf95fc2fe37efbf75fb6fd97eb) else (if i < 167 then 0xc14609b04f825c12608f043822c0fe08303b81ec0e606f035819c0c605f02d815c09e053025810c08e03f01d80dc06602f015809 else 0xc24611b08f844c22e10f085841c2060ff07d83dc1e60ef075839c1c60db06f835c1a60cb067830c18e0bb05f82dc1660af055829)))

private def destsPart21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 0xe48004055862c30e17f0c185dc2f61730b785ac2ce1630af858c2b61570a9853c2961430a384fc27613f09b84cc26e12f095849 else 0xc3761bb0db86cc35e1ab0d3868c33e19b0cb864c3180140480120c506cc0021c900906280021c900d800439200500786cc010001) else (if i < 171 then 0x5b52da402604600a011c2ec0430ba87e827801a0cc012833004a5b3ad9c0121ea01861e70f1877c3b61d30eb873c3961c70e186f else 0xe846c3a40200e800682ce196024005008e00208e007423611800d07f40161ee01b87b03b40270cc012832e0495b82dbc3f81fc)) else (if i < 174 then (if i < 173 then 0x12845c03002c01587480401d00cc012833004a5b3ad9c2ec0430ba87f03a60210e8873c0381ce0cc012832c0485b62dac00411c else 0xcb01216c8b6308b80603f40350b8059c26c03e0ed80a00260460bb010c2ea1fa01780b800e1210fe07ec02604600a011c3f4006) else (if i < 175 then 0x2ee976cbb45df2ef1760bb65da2ef9778bb65dac3de1e81900b700d0660094b6c01005343fa00a0f680d83d60260a3807033004a else 0x2f018a8bc85e25c198a4c506275be9890c40b89310ae1570cb823131895702b805bfadfd6fcb843131895718b8b5c52e2170eb86)))

private def destsPart22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then (if i < 177 then 0xc4429cd4e5887538e2194e188453762154df883536a9b14d7881c3fe20b100a6a534e1f94cea655342998bc65e22f29784bc45e5 else 0x53fa9f94fb899c4c625f12d89553e625312aa7cc4a624f12589153de24311ca79c45a9db11ea7ac4629df11aa78c4529d7112a74) else (if i < 179 then 0x549aa4551ea925486297148a8e546e28d5198a0544e28551589e543e28951789f5442a1950b89d542627150789b5416269502a80 else 0xc5aaa8f168aa2c59aa85540a9fc58aa7715f8b254f62c1538a9a54daa65530a97c5662b71558aec55aa5952b8a9c53aa531518a6)) else (if i < 182 then (if i < 181 then 0x558630f1858c1557e30155d8bf556e2fb17eaadc5f62f55598bc555aaa9552aaa554aaa3176aa7c5d62e31738b755362d9548aa5 else 0x5632b1558cac55622b0f196ac2c652b07192ac0c642aff18eabec632af5578aba55daae5570ab755b2ad5568ab3c62aac55658c4) else (if i < 183 then 0xc83642720f905c82640b207901c8063f71ff8fec7d63f31f78f8c7ce3df1ed8f5c7a63cf1e38efc7963c31dd8edc66ab23198ac7 else 0xc916483247921c8fe4756e991e5bae47323791ac8ce46322eb73c8b6457229913c89644722190fc87643721990bc85642720f908)))

private def destsPart23 (i : ℕ) : ℕ :=
  (if i < 188 then (if i < 186 then (if i < 185 then 0xca064ff27d93dc9e64ef275939c9ce4e3271937c9ae4db269933c98e4bb257932c97e4b326192dc9564a7251929c93e49b24b924 else 0xcaf65772b8b77cade56b2b2b76cac655f2ad955caa654f2a5950ca8e53b29f94dca6652f295949ca4651f28d945ca2650f285941) else (if i < 187 then 0x5bd65e72f1977cbb65d72e8b79cb9e5cb2e5971cb865bf2dd96dcb665af2d5969cb42de32cf965cb365932c7963cb165872c195f else 0x92ae62f315989cc449524a7987929661a4a3250928e61330b983cc1660730197f927c93a49d24d926c9332fd97dcbe492f2f797a)) else (if i < 190 then (if i < 189 then 0x93349924c799b9314987335260cccc97e4bd998ccbc97732d995cca664e4b999192d664a4b798f92c495b32125992be63b31b98c else 0x93b66ae4e9273cd566a64e59a7cd449c64e19a6cd2e69334526e936668e4df26dcd0c9af34126accfc9a733d268ccec99e4cb99c) else (if i < 191 then 0x942e6f2507282cdde6ea5039b994049fe4fd9b8cdbe6da4fb27c93de6d64f59b493ce6cf3659b1cd866bf35d9ac93bc9d735b278 else 0xce7e73a523290ce6673651f9cbce567273919c7947671a51b9c59464a2e51528994467133879c2ce0e70337f28794366f65099be)))

private def destsPart24 (i : ℕ) : ℕ :=
  (if i < 196 then (if i < 194 then (if i < 193 then 0x94de78a53d29ccf067833bf9deceee7733b729994d676b3b39d8cebca625319d6cea4a5b3ab297ce9e74b3a1294949674652b293 else 0xcfae7d33e79f2cf8e7c254d2a5cf7ca925472a2cf74a873db2a0cf667af3d59e9cf3e7a33cd9e5cf24a7f3c79e294f4a733c329d) else (if i < 195 then 0x95a6817409a03d01680b403a01d0067ff3fd9fd959caca5632b0957cabb3f92adcfde7eb3f12abcfccab33ed2a9953e7de5552a8 else 0xd0c4afa579a1995fcaf742f2bb95d4aeb42b2b8d0b4ae7429a13d08cadb4252b7d08683f41da0dd06682f413a0ad04681e56ba06)) else (if i < 198 then (if i < 197 then 0xd1668ae5992cbd1568a6595a28d13e89b44b2c9d11cb1f4492c8d114b1b4432c5d104b12587a1fd0f68774392c2d0dcb074352c0 else 0x96dcb6b47b2d996c68f34772d7d1d4b5b4732d5d1be8e346d2d4969e8d25a3a3596968ca59f2cdd19cb4259da30d18e8bf45da2d) else (if i < 199 then 0xd2769374992ead25cba74952e8973cb9a5cb2e4971e927491a47d234b8b48b2e197069134872df96f690a5bba4196e690347fa3e else 0xd2f696e5f1a5d97d69725f3a5a97bcbdb4b32f5d2c695e5e9a56979e9525e3a55979694f4a5a4f9774baf4a32f0976e9425df2ec)))

private def destsPart25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 0xa4bb549aa2d506a5351a907a6bd35e9ab4d5a68981e9a6609a66980cbff4cf30298069934cba63d3169865fd2fd97e4bef4c1a5f else 0xa6f53729b6c13a6d30469b2c07604d33d8074cd6025339a2f4c3a622fba9854b8a5ad2d29614b0a563125b16c43620d28a942c3b) else (if i < 203 then 0xa80d406a01500a7fd3fe9fcbe6684b4217bb4f5a79d3c69e14f0a74d3a19d0ce75e353957874e46a653829bec1469a34ca9bad33 else 0x6c6b63db0ad82a9cd4e2a6ed74a9b35cea6b52d618d481860c27a8f547184d51da8db519a80c23a8cb08aa30c1960c2fe6a07502)) else (if i < 206 then (if i < 205 then 0x67db3e19f4cf75ed559d7b3566ab23392ac4ce3aafd526a90bb9664331d98cbb4aa054fea7cc4c6cb365589753da9e312aa7753a else 0x68eb472af15775fdd5d97ef57568bd5d2ae7572ab8b4557e75705f955bd7e156e68a344d7db56d5ee55b2ad4bdbab5d5a59f9568) else (if i < 207 then 0x60fd61da7758560ed619a7558460fd61da7758569cd60d83958260c305d82ed336095605825581608d5faafb57c604d5eeaf5579 else 0x6c7d2a5b154a7a533621b134a4a51b5e1a9ed4a60ab48d84d593ac8d642b1ed436a13505a8158eac65636b1758a69e3082b13588)))

private def destsPart26 (i : ℕ) : ℕ :=
  (if i < 212 then (if i < 210 then (if i < 209 then 0xa832fe9a2abf3a82d4117d4be9a7ed3f29f74faa7cd3e29ef4f667fb3f99fabd3a7653ad7974e65e6539d794bc6a72af0e9c8c46 else 0xa8ed46da80d3ea8bb4f1840c1fa8b544d83b514a88b4e6a20c1c60bd43d82f50fa86542ea155096095422a0ec1169834bd802c00) else (if i < 211 then 0x6bd35e693f49e6bbb5d9aeb49ca4ed26dae149aa4cd259a9cd4a6a5d2269114786263615b055366b9b5bdaa8d53613d47aa38c26 else 0xa5c52e296ed9d6ce52c295f4b062652ba95ad966cab651b28d926c8364db22c47a553122956c456c752a1884d866c1b615b04c3d)) else (if i < 214 then (if i < 213 then 0x691347da3cbfe5fed332996d19a652ff2992bf6a64531d7eb4c6a62d3059e54c0677b3ba97ebd7a5f52f57ad4bc5ead2ee9754b9 else 0x615d38daacc16a70b051a68d32a6eb4ce9bcc1069634ada54c0fa6c303a9af4d6606d3569a6c0ca6a534a9a34d0604301d812c06) else (if i < 215 then 0xa90b0c6a40c30616b0b184f51ea8e309aa3b51b6a0308ea32c22a8c30658314f2a7853be9e0bcfa7533ad9d0ce767330aa9c4d55 else 0x664aee2a8d5455dbd512a86bb6aa1550598ecc6661b30aa7d535a9954c5acd52ea96d4aea5952a6b2b592a51529a92548aa46c32)))

private def destsPart27 (i : ℕ) : ℕ :=
  (if i < 220 then (if i < 218 then (if i < 217 then 0x66e336aab8cd9aadd56aab3558aabaefaaacbbdaaad551778cd4aa9554d9a0ccf6675542a9d551aa7aeeea9abbaaa6552ea95547 else 0x69d5611a7358360e5609830c1960bd5feb0157168aaf72ad956aab2b3ad78f5635e2af12ac35605e133859c155eaaeaf059bacdb) else (if i < 219 then 0x5f051e68ed474a3bd1d68e6ceda392f3979b471a38338a8dec26ac9d64584f594ac9563da82d406115629a78c20ac4d62183b586 else 0x5f9d21a90b4845f5d209a1ebe8a3fafaa902be9a4034368fad0ea3f34317ced0b685341d7c6be2681340da0347c5f0b4028f747a)) else (if i < 222 then (if i < 221 then 0x6b8d261abcd546a9d2569294936a034fa924d3c61034e6922c1ca48523e91d48da46304a91748a608b4c1a5ed1ba43affd7e8d15 else 0x674339d78d4e5672d2de96b4b66ceb6729674b1a5952c295ed986ccb131b2cd95a52b61db08d866c1b615b04d7b6bcb0f293f4a0) else (if i < 223 then 0x5f8b4117c8cfb67c33e99eecf967b33ed9f0bd8a7a33d69e74f167a33cd9e94ee5ea53b59d8bd3a7653ad7a2bd05e92f3e9d4cea else 0xa95d4a9acad64a93d49aa4ad616b05489abad5c617b55d85d51fa8d34fd83f516a89b07aa2b51260bd43da6b50ea86d432a14d30)))

private def destsPart28 (i : ℕ) : ℕ :=
  (if i < 228 then (if i < 226 then (if i < 225 then 0x38519134dda6e3201bb74dba6c374991989ec4f62931458a0c51628314586f53361c54d2a6553161a359ea5ed68a98359aa5d52d else 0xd3969c4c646d7d3818b8c5e6483231c1ce0870538169bcc8063336b18e8dd662e3631914c8a6433211bf8df86fd37d9900c9470b) else (if i < 227 then 0x36f9b78daba763231c14e0464431f9bcf4ea6e33701b7f4e863436d1b64c66645d39990cc846fe37e1bf4df664137d1be4dec6f4 else 0x37e1bf4df664a3859c28c8c70538169f74f9a7b31b98e8dd7a79d3d1bb4c8a6453219908dfc6fc37e9becc746eb31869e34ee6d3)) else (if i < 230 then (if i < 229 then 0x325191cc8c7063819c14e04640d466a2f513a8ad446a1f50da85d421b30d966cad41ea03505a7fd40e9f8d8c645322990cc846fe else 0x37e9becc746eb318ea4f52462e369ea4352263831c9b8cdc06e437098d0db46d9d47991b51ba8e3229914c846fd37d9bd8de864a) else (if i < 231 then 0x369ea68dca6e23721b84c8e6463831c0ce0a7023226a64c7e6f33771bb7531a96d4bea5752863436d1b64c566c53621918c8a642 else 0x1450a60e122943750800da42943801bfcdd5aa1d5018b4c586d03671b3cd9a6cb3656a7f53ba9ed4e1bd8de86f737a98e8dd7a9b)))

private def destsPart29 (i : ℕ) : ℕ :=
  (if i < 236 then (if i < 234 then (if i < 233 then 0xd5161f70f86ea1471ba8e122941001b485282003690a50d8670037f8800dd02943790a605206ea3801bfcdf028a3751c00dfe6f8 else 0x8b7c5ba2db16c8b5c5aa2d31688b3c59a2cb1648b1c58a2c31608afc57a2bb15c8adc56a2b11598ab455e2ab1548a9c54a2a3aa3) else (if i < 235 then 0x8c7c63a31b18c8c5c62a3111898c3c61a30b1848c1c60a3031808bfc5fa2fb17b8be45e62f51788bbc5d62e91768b945c62e7170 else 0x5ca2e4f580b925c8eafd721abd5c86af7578b8fd5dae3971b1a08cfc67a33b19c8cdc66a3331988cbc65a32b1948c9c64a323190)) else (if i < 238 then (if i < 237 then 0x996ae95749ae35d1eb775b8ba2d6b2e875a8ba0d69ae7d73cb9d5ce6b41737aced66ae67596b9ad662e63595ac95cbae5972bac5 else 0xd794cf35e333bd77ebc2675339d76ccdf5dd33899b4cd666daecd75ebb2669334999ebaa665ae99984cc75cf32ed744cbf5cbae6) else (if i < 239 then 0xd804d3a69934dd7f4d2b5ff34b9a4ebf35fb348d7dcd1f5f5af9d7c4d1a68b344d7bebda687af59a16bd268334099febce67d33d else 0x9afcd766b9b0bd854d6f61335ad846c1e6b33579ac6c1760d3569aacd526abb049a9ec0e6a5b049a9ec0b603b029a8cd466a134f)))

private def destsPart30 (i : ℕ) : ℕ :=
  (if i < 244 then (if i < 242 then (if i < 241 then 0xd8eec726d5b1b9b4ec6b633368d8c6c5f62d3679b36c57629b13d894d966cbb11d88cd926c7b109b14d8761fb0e9b06c3761935e else 0x9f9d1aa8c33e1a25ecaa6f1b299bbcddb651375d93ec9a6e9373d92cdcb649b239b8cdc3645b21d904dba6dfb1e9b66c7e6db36b) else (if i < 243 then 0x9dccee276b3b09f851b27d33e8a2f515a8ab4529f04f7e7b73da9ec50fa79341e9dbd0367c73de9ead0ea877424a11d08a8433ca else 0xa344fb67bf44aa24d11e891446a22d1128873dd9ee4f6e7b53d9a1fcf5e7ab3d4a1cd0de86b434a19d0ca79f3cfa15cf327993cb)) else (if i < 246 then (if i < 245 then 0xa2651367c13dfa2151067b73da9eccf4e85f42e9e6cf3a85942da1450a6799417a0b4efe77d4129dc4eda76d3b49d7d1ae7df467 else 0x9f14f8688143ca1cd0de871436a1ad0d27a53d09e8d0528273bc9d9cfca7e13f0a3651a68cd4659f751928c74629f5cfb28c145f) else (if i < 247 then 0x9fe4fee7f53f99d8ceca7f13f79fb4fd675d3ad9fa4fa28bd45da2cd16a8ad455a29513e89d3e09efcf6e7b53d8a1f4f0681b40c else 0xa0aceee823410a07cee28154099efcf827b53d8a1f50f67af3bd9df4ee27753b5a04501e80d405a02500e8053ffa00cffa8013fd)))

private def destsPart31 (i : ℕ) : ℕ :=
  (if i < 252 then (if i < 250 then (if i < 249 then 0xa36cfc68d73ed9f54f927c33df9ef51067b53d3a1850c6851429a13d09679941fa104f1a78f41ca0ecf1678941ba0d5066787418 else 0xa2bd1628ad4559f2d1528a7452a28d14287d3d79eb4f5e7a742aa134f3283f3c69e44f0a7813ba9dc4eea81d3b79db502e76946e) else (if i < 251 then 0x6dfb6f9b7adae6d5369db52da66d5369db54da786db6d1b650dc6e036d5b6cdaa6d3b6f1b74db56dbc37e7d145ea2e516e7cd3e7 else 0x6d936a9b4edaa6d3b6cdb62db46d93709b82dbc6dd36edb72db56d7b6c21bb0de6d636b5b50da56d5369db40d9f6cf436a1b30d8)) else (if i < 254 then (if i < 253 then 0x569ab495a4ad1568ecb3658ad0567ecac40a70c102b68db42da46d1367db3d0d986c36a1b4adb36d8b6f1b74db86dbc3821bedb4 else 0xd9dece766fb3cd9d6ce1767b365d9ecd9765b355d8aecb66abb15d86cd175fb335d72eb7664bac5d5ecc5755b30d97aea765aba8) else (if i < 255 then 0x9cb4e567293939c94e46725390da5ed2768fb45da56d2368d38fda26d0f685b41da06cfe71d38d9c64e2e715b3ed9ece26711387 else 0xdb14e7f6c3b60dafed7a73db5ddae6d6f6b539d9ce6d676afb55dac6d5b6a939bda9ce6a733398da8ed3f69bb52da86d3a72fb4c)))

private def destsPart32 (i : ℕ) : ℕ :=
  (if i < 258 then (if i < 257 then 0xd68e37f1bd8d4d64634f1d98e7c72e3875c9ae1d6c6b5f59facfd63eb1b1cd8e7c72638b585ac2d60eb076cb3a2db1ce836c93a1 else 0xd5ce3771bd8dbc6d63671b18d2c68eb8b5c1adfd6f634319fadbc676b6b5b38e6c73e3931c78e0d626b0f585ac2d60eb071d1ad2) else (if i < 259 then 0xd586abf559aabd556aa7551aa79d64eae7553a99d44e9e74d3a59d24e8e34f1a6c756b575a58dfc6e635f1ad8d5c75eafb1d3aba else (if i < 260 then 0xd976a9b54baa4d596aaf559aa9d556a9f551aaed566aaf555aa9d546a9f567ab4d566aaf555aa9d546a9f56fab8d55eaa754fab3 else 0x6ac756dab5d56eaaf553aa7)))

private def dests (i : ℕ) : ℕ :=
  if i < 261 then (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then destsPart0 i else destsPart1 i) else (if (i / 8) < 3 then destsPart2 i else destsPart3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then destsPart4 i else destsPart5 i) else (if (i / 8) < 7 then destsPart6 i else destsPart7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then destsPart8 i else destsPart9 i) else (if (i / 8) < 11 then destsPart10 i else destsPart11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then destsPart12 i else destsPart13 i) else (if (i / 8) < 15 then destsPart14 i else destsPart15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then destsPart16 i else destsPart17 i) else (if (i / 8) < 19 then destsPart18 i else destsPart19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then destsPart20 i else destsPart21 i) else (if (i / 8) < 23 then destsPart22 i else destsPart23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then destsPart24 i else destsPart25 i) else (if (i / 8) < 27 then destsPart26 i else destsPart27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then destsPart28 i else destsPart29 i) else (if (i / 8) < 31 then destsPart30 i else (if (i / 8) < 32 then destsPart31 i else destsPart32 i)))))) else 0


private def readPacked (a : ℕ → ℕ) (width i : ℕ) : ℕ :=
  ((a (i / 32)) >>> (width * (i % 32))) % 2^width

def beginAt (i : ℕ) : ℕ := readPacked begins 14 i
def targetAt (i : ℕ) : ℕ := readPacked dests 13 i

end Queens.Finite.Compact

namespace Queens.Finite.Compact

/-- Check every computed successor against a bounded index in Ho's state table. -/
def verifyTargets : List State → ℕ → ℕ → Bool
  | [], j, stop => j == stop
  | s :: ss, j, stop =>
    let i := targetAt j
    decide (j < stop) && decide (i < 7014) && decide (s = Data.stateAt i) &&
      verifyTargets ss (j + 1) stop

theorem verifyTargets_sound {next : List State} {j stop : ℕ}
    (h : verifyTargets next j stop = true) : ∀ s ∈ next, Certified s := by
  induction next generalizing j with
  | nil => simp
  | cons t ts ih =>
    simp only [verifyTargets, Bool.and_eq_true, decide_eq_true_eq] at h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | htail
    · exact ⟨targetAt j, h.1.1.2, h.1.2.symm⟩
    · exact ih h.2 s htail

def verifyAt (i : ℕ) : Bool :=
  decide (Condition (Data.stateAt i)) &&
    match calculate Data.historyGraph (Data.stateAt i) with
    | .error _ => false
    | .ok next => verifyTargets next (beginAt i) (beginAt (i + 1))

def verifyRange (start count : ℕ) : Bool :=
  (List.range count).all (fun j => verifyAt (start + j))

theorem verifyRange_sound {start count : ℕ} (h : verifyRange start count = true)
    {i : ℕ} (lo : start ≤ i) (hi : i < start + count) :
    Condition (Data.stateAt i) ∧ ∃ next, calculate Data.historyGraph (Data.stateAt i) = .ok next ∧
      ∀ t ∈ next, Certified t := by
  have hm : i - start ∈ List.range count := List.mem_range.mpr (by omega)
  have result := List.all_eq_true.mp h (i - start) hm
  have he : start + (i - start) = i := by omega
  have hv : verifyAt i = true := by simpa [he] using result
  unfold verifyAt at hv
  obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp hv
  refine ⟨of_decide_eq_true hc, ?_⟩
  cases eqn : calculate Data.historyGraph (Data.stateAt i) with
  | error e => simp [eqn] at hn
  | ok next =>
    have chk : verifyTargets next (beginAt i) (beginAt (i+1)) = true := by simpa [eqn] using hn
    exact ⟨next, rfl, verifyTargets_sound chk⟩

end Queens.Finite.Compact



namespace Queens.Finite

abbrev Certified := Compact.Certified

theorem initialState_certified : Certified initialState :=
  Compact.certified_of_lookup (by decide +kernel)

private def verifiedAt (i : ℕ) : Prop := Condition (Data.stateAt i) ∧
  ∃ next, calculate Data.historyGraph (Data.stateAt i) = .ok next ∧ ∀ t ∈ next, Certified t


private def Covers (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → verifiedAt i

private theorem cover_adjacent {lo mid hi : ℕ}
    (left : Covers lo mid) (right : Covers mid hi) : Covers lo hi := by
  intro i hl hr
  by_cases hm : i < mid
  · exact left i hl hm
  · exact right i (Nat.le_of_not_gt hm) hr

private theorem cover_block (start count : ℕ) (checked : Compact.verifyRange start count = true) :
    Covers start (start + count) :=
  fun _ hl hr => Compact.verifyRange_sound checked hl hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
private theorem finiteCoverage : Covers 0 7014 := by
  refine cover_adjacent (mid := 3520) ?_ ?_
  · refine cover_adjacent (mid := 1728) ?_ ?_
    · refine cover_adjacent (mid := 832) ?_ ?_
      · refine cover_adjacent (mid := 384) ?_ ?_
        · refine cover_adjacent (mid := 192) ?_ ?_
          · refine cover_adjacent (mid := 64) ?_ ?_
            · apply cover_block 0 64
              decide +kernel
            · refine cover_adjacent (mid := 128) ?_ ?_
              · apply cover_block 64 64
                decide +kernel
              · apply cover_block 128 64
                decide +kernel
          · refine cover_adjacent (mid := 256) ?_ ?_
            · apply cover_block 192 64
              decide +kernel
            · refine cover_adjacent (mid := 320) ?_ ?_
              · apply cover_block 256 64
                decide +kernel
              · apply cover_block 320 64
                decide +kernel
        · refine cover_adjacent (mid := 576) ?_ ?_
          · refine cover_adjacent (mid := 448) ?_ ?_
            · apply cover_block 384 64
              decide +kernel
            · refine cover_adjacent (mid := 512) ?_ ?_
              · apply cover_block 448 64
                decide +kernel
              · apply cover_block 512 64
                decide +kernel
          · refine cover_adjacent (mid := 704) ?_ ?_
            · refine cover_adjacent (mid := 640) ?_ ?_
              · apply cover_block 576 64
                decide +kernel
              · apply cover_block 640 64
                decide +kernel
            · refine cover_adjacent (mid := 768) ?_ ?_
              · apply cover_block 704 64
                decide +kernel
              · apply cover_block 768 64
                decide +kernel
      · refine cover_adjacent (mid := 1280) ?_ ?_
        · refine cover_adjacent (mid := 1024) ?_ ?_
          · refine cover_adjacent (mid := 896) ?_ ?_
            · apply cover_block 832 64
              decide +kernel
            · refine cover_adjacent (mid := 960) ?_ ?_
              · apply cover_block 896 64
                decide +kernel
              · apply cover_block 960 64
                decide +kernel
          · refine cover_adjacent (mid := 1152) ?_ ?_
            · refine cover_adjacent (mid := 1088) ?_ ?_
              · apply cover_block 1024 64
                decide +kernel
              · apply cover_block 1088 64
                decide +kernel
            · refine cover_adjacent (mid := 1216) ?_ ?_
              · apply cover_block 1152 64
                decide +kernel
              · apply cover_block 1216 64
                decide +kernel
        · refine cover_adjacent (mid := 1472) ?_ ?_
          · refine cover_adjacent (mid := 1344) ?_ ?_
            · apply cover_block 1280 64
              decide +kernel
            · refine cover_adjacent (mid := 1408) ?_ ?_
              · apply cover_block 1344 64
                decide +kernel
              · apply cover_block 1408 64
                decide +kernel
          · refine cover_adjacent (mid := 1600) ?_ ?_
            · refine cover_adjacent (mid := 1536) ?_ ?_
              · apply cover_block 1472 64
                decide +kernel
              · apply cover_block 1536 64
                decide +kernel
            · refine cover_adjacent (mid := 1664) ?_ ?_
              · apply cover_block 1600 64
                decide +kernel
              · apply cover_block 1664 64
                decide +kernel
    · refine cover_adjacent (mid := 2624) ?_ ?_
      · refine cover_adjacent (mid := 2176) ?_ ?_
        · refine cover_adjacent (mid := 1920) ?_ ?_
          · refine cover_adjacent (mid := 1792) ?_ ?_
            · apply cover_block 1728 64
              decide +kernel
            · refine cover_adjacent (mid := 1856) ?_ ?_
              · apply cover_block 1792 64
                decide +kernel
              · apply cover_block 1856 64
                decide +kernel
          · refine cover_adjacent (mid := 2048) ?_ ?_
            · refine cover_adjacent (mid := 1984) ?_ ?_
              · apply cover_block 1920 64
                decide +kernel
              · apply cover_block 1984 64
                decide +kernel
            · refine cover_adjacent (mid := 2112) ?_ ?_
              · apply cover_block 2048 64
                decide +kernel
              · apply cover_block 2112 64
                decide +kernel
        · refine cover_adjacent (mid := 2368) ?_ ?_
          · refine cover_adjacent (mid := 2240) ?_ ?_
            · apply cover_block 2176 64
              decide +kernel
            · refine cover_adjacent (mid := 2304) ?_ ?_
              · apply cover_block 2240 64
                decide +kernel
              · apply cover_block 2304 64
                decide +kernel
          · refine cover_adjacent (mid := 2496) ?_ ?_
            · refine cover_adjacent (mid := 2432) ?_ ?_
              · apply cover_block 2368 64
                decide +kernel
              · apply cover_block 2432 64
                decide +kernel
            · refine cover_adjacent (mid := 2560) ?_ ?_
              · apply cover_block 2496 64
                decide +kernel
              · apply cover_block 2560 64
                decide +kernel
      · refine cover_adjacent (mid := 3072) ?_ ?_
        · refine cover_adjacent (mid := 2816) ?_ ?_
          · refine cover_adjacent (mid := 2688) ?_ ?_
            · apply cover_block 2624 64
              decide +kernel
            · refine cover_adjacent (mid := 2752) ?_ ?_
              · apply cover_block 2688 64
                decide +kernel
              · apply cover_block 2752 64
                decide +kernel
          · refine cover_adjacent (mid := 2944) ?_ ?_
            · refine cover_adjacent (mid := 2880) ?_ ?_
              · apply cover_block 2816 64
                decide +kernel
              · apply cover_block 2880 64
                decide +kernel
            · refine cover_adjacent (mid := 3008) ?_ ?_
              · apply cover_block 2944 64
                decide +kernel
              · apply cover_block 3008 64
                decide +kernel
        · refine cover_adjacent (mid := 3264) ?_ ?_
          · refine cover_adjacent (mid := 3136) ?_ ?_
            · apply cover_block 3072 64
              decide +kernel
            · refine cover_adjacent (mid := 3200) ?_ ?_
              · apply cover_block 3136 64
                decide +kernel
              · apply cover_block 3200 64
                decide +kernel
          · refine cover_adjacent (mid := 3392) ?_ ?_
            · refine cover_adjacent (mid := 3328) ?_ ?_
              · apply cover_block 3264 64
                decide +kernel
              · apply cover_block 3328 64
                decide +kernel
            · refine cover_adjacent (mid := 3456) ?_ ?_
              · apply cover_block 3392 64
                decide +kernel
              · apply cover_block 3456 64
                decide +kernel
  · refine cover_adjacent (mid := 5248) ?_ ?_
    · refine cover_adjacent (mid := 4352) ?_ ?_
      · refine cover_adjacent (mid := 3904) ?_ ?_
        · refine cover_adjacent (mid := 3712) ?_ ?_
          · refine cover_adjacent (mid := 3584) ?_ ?_
            · apply cover_block 3520 64
              decide +kernel
            · refine cover_adjacent (mid := 3648) ?_ ?_
              · apply cover_block 3584 64
                decide +kernel
              · apply cover_block 3648 64
                decide +kernel
          · refine cover_adjacent (mid := 3776) ?_ ?_
            · apply cover_block 3712 64
              decide +kernel
            · refine cover_adjacent (mid := 3840) ?_ ?_
              · apply cover_block 3776 64
                decide +kernel
              · apply cover_block 3840 64
                decide +kernel
        · refine cover_adjacent (mid := 4096) ?_ ?_
          · refine cover_adjacent (mid := 3968) ?_ ?_
            · apply cover_block 3904 64
              decide +kernel
            · refine cover_adjacent (mid := 4032) ?_ ?_
              · apply cover_block 3968 64
                decide +kernel
              · apply cover_block 4032 64
                decide +kernel
          · refine cover_adjacent (mid := 4224) ?_ ?_
            · refine cover_adjacent (mid := 4160) ?_ ?_
              · apply cover_block 4096 64
                decide +kernel
              · apply cover_block 4160 64
                decide +kernel
            · refine cover_adjacent (mid := 4288) ?_ ?_
              · apply cover_block 4224 64
                decide +kernel
              · apply cover_block 4288 64
                decide +kernel
      · refine cover_adjacent (mid := 4800) ?_ ?_
        · refine cover_adjacent (mid := 4544) ?_ ?_
          · refine cover_adjacent (mid := 4416) ?_ ?_
            · apply cover_block 4352 64
              decide +kernel
            · refine cover_adjacent (mid := 4480) ?_ ?_
              · apply cover_block 4416 64
                decide +kernel
              · apply cover_block 4480 64
                decide +kernel
          · refine cover_adjacent (mid := 4672) ?_ ?_
            · refine cover_adjacent (mid := 4608) ?_ ?_
              · apply cover_block 4544 64
                decide +kernel
              · apply cover_block 4608 64
                decide +kernel
            · refine cover_adjacent (mid := 4736) ?_ ?_
              · apply cover_block 4672 64
                decide +kernel
              · apply cover_block 4736 64
                decide +kernel
        · refine cover_adjacent (mid := 4992) ?_ ?_
          · refine cover_adjacent (mid := 4864) ?_ ?_
            · apply cover_block 4800 64
              decide +kernel
            · refine cover_adjacent (mid := 4928) ?_ ?_
              · apply cover_block 4864 64
                decide +kernel
              · apply cover_block 4928 64
                decide +kernel
          · refine cover_adjacent (mid := 5120) ?_ ?_
            · refine cover_adjacent (mid := 5056) ?_ ?_
              · apply cover_block 4992 64
                decide +kernel
              · apply cover_block 5056 64
                decide +kernel
            · refine cover_adjacent (mid := 5184) ?_ ?_
              · apply cover_block 5120 64
                decide +kernel
              · apply cover_block 5184 64
                decide +kernel
    · refine cover_adjacent (mid := 6144) ?_ ?_
      · refine cover_adjacent (mid := 5696) ?_ ?_
        · refine cover_adjacent (mid := 5440) ?_ ?_
          · refine cover_adjacent (mid := 5312) ?_ ?_
            · apply cover_block 5248 64
              decide +kernel
            · refine cover_adjacent (mid := 5376) ?_ ?_
              · apply cover_block 5312 64
                decide +kernel
              · apply cover_block 5376 64
                decide +kernel
          · refine cover_adjacent (mid := 5568) ?_ ?_
            · refine cover_adjacent (mid := 5504) ?_ ?_
              · apply cover_block 5440 64
                decide +kernel
              · apply cover_block 5504 64
                decide +kernel
            · refine cover_adjacent (mid := 5632) ?_ ?_
              · apply cover_block 5568 64
                decide +kernel
              · apply cover_block 5632 64
                decide +kernel
        · refine cover_adjacent (mid := 5888) ?_ ?_
          · refine cover_adjacent (mid := 5760) ?_ ?_
            · apply cover_block 5696 64
              decide +kernel
            · refine cover_adjacent (mid := 5824) ?_ ?_
              · apply cover_block 5760 64
                decide +kernel
              · apply cover_block 5824 64
                decide +kernel
          · refine cover_adjacent (mid := 6016) ?_ ?_
            · refine cover_adjacent (mid := 5952) ?_ ?_
              · apply cover_block 5888 64
                decide +kernel
              · apply cover_block 5952 64
                decide +kernel
            · refine cover_adjacent (mid := 6080) ?_ ?_
              · apply cover_block 6016 64
                decide +kernel
              · apply cover_block 6080 64
                decide +kernel
      · refine cover_adjacent (mid := 6592) ?_ ?_
        · refine cover_adjacent (mid := 6336) ?_ ?_
          · refine cover_adjacent (mid := 6208) ?_ ?_
            · apply cover_block 6144 64
              decide +kernel
            · refine cover_adjacent (mid := 6272) ?_ ?_
              · apply cover_block 6208 64
                decide +kernel
              · apply cover_block 6272 64
                decide +kernel
          · refine cover_adjacent (mid := 6464) ?_ ?_
            · refine cover_adjacent (mid := 6400) ?_ ?_
              · apply cover_block 6336 64
                decide +kernel
              · apply cover_block 6400 64
                decide +kernel
            · refine cover_adjacent (mid := 6528) ?_ ?_
              · apply cover_block 6464 64
                decide +kernel
              · apply cover_block 6528 64
                decide +kernel
        · refine cover_adjacent (mid := 6784) ?_ ?_
          · refine cover_adjacent (mid := 6656) ?_ ?_
            · apply cover_block 6592 64
              decide +kernel
            · refine cover_adjacent (mid := 6720) ?_ ?_
              · apply cover_block 6656 64
                decide +kernel
              · apply cover_block 6720 64
                decide +kernel
          · refine cover_adjacent (mid := 6912) ?_ ?_
            · refine cover_adjacent (mid := 6848) ?_ ?_
              · apply cover_block 6784 64
                decide +kernel
              · apply cover_block 6848 64
                decide +kernel
            · refine cover_adjacent (mid := 6976) ?_ ?_
              · apply cover_block 6912 64
                decide +kernel
              · apply cover_block 6976 38
                decide +kernel

private theorem verified_at (i : ℕ) (hi : i < 7014) : verifiedAt i :=
  finiteCoverage i (Nat.zero_le i) hi

theorem certified_condition {s : State} (hs : Certified s) : Condition s := by
  obtain ⟨i, hi, rfl⟩ := hs
  exact (verified_at i hi).1

theorem certified_successors {s : State} (hs : Certified s) :
    ∃ next, calculate Data.historyGraph s = .ok next ∧ ∀ t ∈ next, Certified t := by
  obtain ⟨i, hi, rfl⟩ := hs
  exact (verified_at i hi).2

end Queens.Finite

-- Queens.Identification
/-!
# Following the actual queens forever

This file formalizes the induction of Section 6.4 and its deduction of Lemma 5
and Theorem 1. The one-step correspondence of Lemma 16 is stated explicitly as
`LocalStepExact` and is proved in `Queens.Exactness`. This separates the infinite
induction from the operational details of the local calculation.

All other inputs are proved: the seed is the actual board, the finite invariant
is closed, its states satisfy Condition 15, and actual records satisfying those
bounds give the required discrepancy. The induction tracks the queen word as well
as the represented state, because input requests use the previously verified word.
-/

namespace Queens

/-- The precise one-step correspondence of **Lemma 16**. If all branches
of the finite calculation succeed, its successor list contains the actual next
state, and its checked output extends the actual word's path in the history graph.
The universal success hypothesis is supplied by Proposition 17 in the induction;
it is not claimed to follow from Condition 15 alone. -/
def LocalStepExact : Prop :=
  ∀ (n : ℕ), 30 ≤ n → ∀ (s : Finite.State) (next : List Finite.State),
    StateRepresented n s → Finite.Condition s →
    Finite.Data.historyGraph.FollowsThrough queenSymbol (n - 1) →
    Finite.calculate Finite.Data.historyGraph s = .ok next →
    ∃ t ∈ next, StateRepresented (n + 1) t ∧
      Finite.Data.historyGraph.FollowsThrough queenSymbol n

/-- The three simultaneous assertions in the induction of Section 6.4:
the state represents the actual board, belongs to the finite invariant, and the
already determined queen word follows the history graph. -/
def ActualInvariant (n : ℕ) : Prop :=
  ∃ s, StateRepresented n s ∧ Finite.Certified s ∧
    Finite.Data.historyGraph.FollowsThrough queenSymbol (n - 1)

/-- The verified starting board establishes all three assertions at column 30
(Section 6.1 and the base case of Section 6.4). -/
theorem actualInvariant_thirty : ActualInvariant 30 :=
  ⟨Finite.initialState, Finite.initialState_represented,
    Finite.initialState_certified, Finite.queenWord_follows_through_twentyNine⟩

/-- The induction step of Section 6.4, conditional only on the explicitly
stated one-step correspondence. The finite checker supplies all successor bounds. -/
theorem ActualInvariant.succ (hexact : LocalStepExact) {n : ℕ} (hn : 30 ≤ n)
    (hinv : ActualInvariant n) : ActualInvariant (n + 1) := by
  obtain ⟨s, hrep, hcert, hword⟩ := hinv
  obtain ⟨next, hnext, hall⟩ := Finite.certified_successors hcert
  obtain ⟨t, ht, hrep', hword'⟩ :=
    hexact n hn s next hrep (Finite.certified_condition hcert) hword hnext
  exact ⟨t, hrep', hall t ht, by simpa using hword'⟩

/-- The complete infinite induction of Section 6.4. Its hypothesis is precisely
the separately proved semantic correspondence in `LocalStepExact`. -/
theorem actualInvariant_of_localStepExact (hexact : LocalStepExact)
    (n : ℕ) (hn : 30 ≤ n) : ActualInvariant n := by
  induction n, hn using Nat.le_induction with
  | base => exact actualInvariant_thirty
  | succ n hn ih => exact ih.succ hexact hn


end Queens

-- Queens.Exactness
/-!
# The local calculation follows the actual board

This file assembles Lemma 16 from the separately proved request, candidate,
source-test, row-search, and update semantics. Proposition 17 supplies successful
termination of every branch. The actual branch is retained at each traversal,
and therefore one certified successor represents the next actual board.
-/

namespace Queens

/-- **Lemma 16 (the records determine the actual step)**, in the exact form
needed by the induction of Section 6.4. The preliminary extension, candidate
choice, and finishing traversal each retain the actual branch. -/
theorem local_step_exact : LocalStepExact := by
  intro n hn s next hrep hc hword hcalculate
  apply local_step_exact_of_memory (by decide)
    (show Finite.historyLength < rowReference n from
      lt_of_lt_of_le (by decide) (rowReference_ge_nineteen hn))
    (countReference_ge_twelve hn) Finite.historyGraph_wellFormed hrep hc hword hcalculate


end Queens

-- Queens.Finite.RunBounds
/-!
# Finite exclusions for the basic runs and gaps

For the first, second, fourth, and fifth rows of Corollary 19, only the column
bits of the twelve-symbol history graph are needed. Every vertex has an upper
column among its first four symbols and a lower column among its first six.
The transfer to the actual infinite word is proved in `Queens.RunsAndGaps`.
-/

namespace Queens.Finite


/-- Corollary 19: the initial `length` column bits of a decoded history are
not all equal to `bit`. Option-valued indexing makes this a total finite test. -/
def HistoryHasDifferentBit (history length bit : ℕ) : Prop :=
  ∃ i : Fin length, upperBit ((decode history historyLength)[i.val]?.getD 0) ≠ bit

/-- The finite forbidden-block test is decidable. -/
instance (history length bit : ℕ) : Decidable (HistoryHasDifferentBit history length bit) :=
  inferInstanceAs (Decidable (∃ _i : Fin length, _))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
-- Kernel reduction checks the entire finite certificate at this declaration.
/-- Corollary 19, exclusion bounds: no history vertex starts with four lower
columns or six upper columns. This finite fact is checked using `decide +kernel`. -/
theorem historyGraph_run_bounds : ∀ v ∈ Data.historyGraph.map Prod.fst,
    HistoryHasDifferentBit v 4 0 ∧ HistoryHasDifferentBit v 6 1 := by
  decide +kernel

end Queens.Finite

-- Queens.RunsAndGaps
/-!
# The basic column runs and gaps of Corollary 19

This file proves the first, second, fourth, and fifth rows of Corollary 19.
Exclusion comes from the actual queen word following the twelve-symbol graph;
attainment comes from independently checked actual greedy queens. In keeping
with the paper and the OEIS entries, the origin is counted as an upper column.
-/

namespace Queens

/-- Corollary 19: upper-column membership with the origin included, as required
by A275886 and A275888. Away from zero this is the usual strict upper condition. -/
def IsUpperColumnWithOrigin (n : ℕ) : Prop := n = 0 ∨ n < q n

/-- Corollary 19: lower columns are exactly the complement of upper columns
when the origin is counted as upper. -/
theorem not_upperColumnWithOrigin_iff (n : ℕ) :
    ¬IsUpperColumnWithOrigin n ↔ q n < n := by
  unfold IsUpperColumnWithOrigin
  by_cases hn : n = 0
  · simp [hn]
  · have hne := q_ne_self (show 0 < n by omega)
    simp only [hn, false_or]
    omega

/-- Section 6.4 applied to an arbitrary positive starting column: every
consecutive twelve-symbol block of the actual word is a history vertex. -/
theorem queenWord_history_vertex {start : ℕ} (hstart : 0 < start) :
    Finite.encode (wordSegment start Finite.historyLength) ∈
      Finite.Data.historyGraph.map Prod.fst := by
  obtain ⟨_, _, _, hword⟩ := actualInvariant_of_localStepExact local_step_exact
    (start + 30) (by omega)
  have ht : start + 11 ∈ Finset.Icc Finite.historyLength (start + 30 - 1) := by
    simp only [Finset.mem_Icc, Finite.historyLength]
    omega
  have hv := (hword (start + 11) ht).1
  have heq : start + 11 + 1 - Finite.historyLength = start := by
    simp [Finite.historyLength]
  simpa only [Finite.historyWindow, heq, wordSegment] using hv

private theorem decoded_history_symbol (start : ℕ) {i : ℕ}
    (hi : i < Finite.historyLength) :
    (Finite.decode (Finite.encode (wordSegment start Finite.historyLength))
      Finite.historyLength)[i]?.getD 0 = queenSymbol (start + i) := by
  have hdecode : Finite.decode (Finite.encode (wordSegment start Finite.historyLength))
      Finite.historyLength = wordSegment start Finite.historyLength := by
    have hvalid : ∀ s ∈ wordSegment start Finite.historyLength, s < 4 := by
      intro s hs
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
      exact queenSymbol_lt_four _
    simpa using Finite.decode_encode hvalid
  rw [hdecode]
  simp [wordSegment, hi]

/-- Corollary 19: four consecutive lower columns never occur. The origin is
handled directly; every positive-index block lies in a certified history. -/
theorem no_four_lower_columns (start : ℕ) :
    ¬∀ i : Fin 4, q (start + i.val) < start + i.val := by
  intro h
  by_cases hs : start = 0
  · simpa [hs] using h 0
  · obtain ⟨i, hi⟩ := (Finite.historyGraph_run_bounds _
        (queenWord_history_vertex (by omega : 0 < start))).1
    have hib : i.val < Finite.historyLength := by
      dsimp [Finite.historyLength]
      omega
    rw [decoded_history_symbol start hib, upperBit_queenSymbol] at hi
    have hlower := h i
    have hnot : ¬ start + i.val < q (start + i.val) := by omega
    exact hi (by simp [columnBit, hnot])


end Queens

namespace QueensIndexBridge

open OMA.S_oeis_a275885

/-- The available zero-based positions used by the greedy queens recurrence. -/
def available (Q : ℕ → ℕ) (n r : ℕ) : Prop :=
  ∀ i : Fin n, r ≠ Q i ∧ r + i.val ≠ Q i + n ∧ r + n ≠ Q i + i.val

/-- The registered list uses the one-based translation of any safe, least-choice board. -/
theorem placed_agrees (Q : ℕ → ℕ) (safe : ∀ n, available Q n (Q n))
    (least : ∀ n r, available Q n r → Q n ≤ r) (n : ℕ) :
    (placed n).length = n ∧ ∀ i < n, (placed n).getD i 0 = Q i + 1 := by
  induction n with
  | zero => simp [placed]
  | succ n ih =>
    let A := {c : ℕ | 1 ≤ c ∧ ∀ i < (placed n).length,
      ((placed n).getD i 0 : ℤ) ≠ c ∧
      (c : ℤ) - ((placed n).getD i 0 : ℤ) ≠ ((n : ℤ) - i) ∧
      ((placed n).getD i 0 : ℤ) - (c : ℤ) ≠ ((n : ℤ) - i)}
    have ha (r : ℕ) : r+1 ∈ A ↔ available Q n r := by
      constructor
      · intro h i
        have hlen : i.val < (placed n).length := ih.1.symm ▸ i.isLt
        obtain ⟨h₁,h₂,h₃⟩ := h.2 i.val hlen
        rw [ih.2 i.val i.isLt] at h₁ h₂ h₃
        push_cast at h₁ h₂ h₃
        exact ⟨by omega, by omega, by omega⟩
      · intro h
        refine ⟨by omega, fun i hi => ?_⟩
        have hi' : i < n := ih.1 ▸ hi
        rw [ih.2 i hi']
        obtain ⟨h₁,h₂,h₃⟩ := h ⟨i, hi'⟩
        simp only [Fin.val_mk] at h₁ h₂ h₃
        push_cast
        exact ⟨by omega, by omega, by omega⟩
    have hs : sInf A = Q n + 1 := by
      apply IsLeast.csInf_eq
      refine ⟨(ha _).mpr (safe n), ?_⟩
      intro c hc
      cases c with
      | zero => exact False.elim ((by decide : ¬ 1 ≤ (0 : ℕ)) hc.1)
      | succ r => exact Nat.succ_le_succ (least n r ((ha r).mp hc))
    have happ : placed (n + 1) = placed n ++ [Q n + 1] := by
      change placed n ++ [sInf A] = _
      rw [hs]
    rw [happ]
    refine ⟨by simp [ih.1], ?_⟩
    intro i hi
    by_cases h : i < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (ih.1.symm ▸ h),
        ← List.getD_eq_getElem?_getD, ih.2 i h]
    · have he : i = n := by omega
      subst i
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq ih.1), ih.1]
      simp

theorem entry_agrees (Q : ℕ → ℕ) (safe : ∀ n, available Q n (Q n))
    (least : ∀ n r, available Q n r → Q n ≤ r) (n : ℕ) :
    q (n + 1) = Q n + 1 := by
  simpa [q] using (placed_agrees Q safe least (n+1)).2 n (by omega)

/-- Transfer a global exclusion on the zero-based board to the exact indexed run statement. -/
theorem main_of_no_four (Q : ℕ → ℕ) (safe : ∀ n, available Q n (Q n))
    (least : ∀ n r, available Q n r → Q n ≤ r)
    (noFour : ∀ t : ℕ, ¬ ∀ i : Fin 4, Q (t+i.val) < t+i.val) :
    type_of% @OMA.S_oeis_a275885.main := by
  classical
  have lower (r : ℕ) : S (r+1) ↔ Q r < r := by
    unfold S
    rw [entry_agrees Q safe least]
    omega
  intro n _
  let t := Nat.nth IsStart (n-1)
  let breaks := {k : ℕ | 1 ≤ k ∧ ¬ S (t+k)}
  have existsBreak : ∃ j ∈ breaks, j ≤ 3 := by
    by_cases ht : t = 0
    · refine ⟨1, ⟨by decide, ?_⟩, by decide⟩
      rw [ht, Nat.zero_add]
      exact fun h => Nat.not_lt_zero _ ((lower 0).mp h)
    · have start : IsStart t := Nat.nth_mem_of_ne_zero ht
      by_contra hnone
      have hpos (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 3) : S (t+k) := by
        by_contra h
        exact hnone ⟨k, ⟨hk,h⟩,hl⟩
      apply noFour (t-1)
      intro i
      apply (lower (t-1+i.val)).mp
      rw [show t-1+i.val+1 = t+i.val by omega]
      by_cases hi : i.val = 0
      · simpa only [hi, Nat.add_zero] using start.1
      · exact hpos i.val (by omega) (by have := i.isLt; omega)
  obtain ⟨j,hj,hj3⟩ := existsBreak
  have hmem : sInf breaks ∈ breaks := Nat.sInf_mem ⟨j,hj⟩
  have hlo : 1 ≤ sInf breaks := hmem.1
  have hhi : sInf breaks ≤ 3 := (Nat.sInf_le hj).trans hj3
  change sInf breaks = 1 ∨ sInf breaks = 2 ∨ sInf breaks = 3
  omega

end QueensIndexBridge


theorem OMA.solution : type_of% @OMA.S_oeis_a275885.main :=
  QueensIndexBridge.main_of_no_four Queens.q Queens.q_available
    (fun _ _ h => Queens.q_le_of_available h) Queens.no_four_lower_columns
