import Mathlib

/-!
# A block criterion for the max-hat image of d-ascent sequences

Source: https://users.math.msu.edu/users/bsagan/Papers/Old/mda-pub.pdf#page=26 (Question 9.3 of
G. Cerbai, A. Claesson and B. E. Sagan, Modified difference ascent sequences and Fishburn
structures, Discrete Math. 349 (2026) 114719, https://doi.org/10.1016/j.disc.2025.114719,
arXiv:2406.12610).
The precise block criterion stated here is the candidate answer of the community proposal
https://lefttosolve.com/p/d-ascent-subdiagonal (proposal text CC BY-SA 4.0), not a statement of the
paper.

Fix an integer d ≥ 0. A d-ascent sequence is a finite sequence a_1 a_2 ⋯ a_n of positive integers
with a_1 = 1 and, for i ≥ 2, a_i ≤ 1 + asc_d(a_1 ⋯ a_{i-1}), where asc_d counts the d-ascents of a
sequence: position 1 is a d-ascent, and a later position j is a d-ascent when a_j + d > a_{j-1}
(the paper writes a_j > a_{j-1} - d). A_d is the set of d-ascent sequences (A_0 is the set of ascent
sequences, A_1 the set of weak ascent sequences).

The max-hat map hatmax of Cerbai, Claesson and Sagan (Section 5.1 and Lemma 5.3 of the paper)
builds a permutation from a by inserting the values one at a time at the right end, each new value
a_i being inserted after first increasing by one every existing value that is at least a_i. For
example, it sends 1224315 to 2637415.

For a permutation w = w_1 ⋯ w_n, cut w immediately before position i whenever w_{i-1} > w_i and at
least d of the entries w_1, …, w_{i-2} have values strictly between w_i and w_{i-1}; this splits w
into blocks 1, 2, … from left to right. For d = 0 the blocks are the maximal increasing runs.

Question (the proposal): is it true, for every d ≥ 0 and every n, that a permutation w of length
n lies in hatmax(A_d) if and only if every value in the b-th block of w is at most n + 1 - b, for
every b? Prove this, or give a counterexample. For d = 0 this is Theorem 6.2 of the paper
(hatmax(A_0) is the set of ir-subdiagonal permutations); Question 9.3 asks whether hatmax(A_d),
d > 0, can be described by a similar notion of subdiagonality.

Conventions:
- The yes/no question is stated as the claim it asks about (the positive answer); a counterexample
  is a proof of the negation of main.
- d and n range over ℕ, both including 0: d = 0 is part of the question, and n = 0 is the empty
  permutation, for which both sides hold.
- Sequences and permutations are lists of natural numbers read left to right. Lean indices are
  0-based: the source entry w_i is the list entry at index i - 1. List.getD with default 0 is only
  read at indices inside the list.
- A permutation of length n is a list w with w.Perm (List.range' 1 n): a rearrangement of 1, 2, …, n
  written in one-line form.
- IsDAscentSeq uses the uniform form of the paper: every entry is positive and at most 1 + asc_d of
  the entries before it; for the first entry the empty sequence has asc_d = 0, which forces a_1 = 1,
  so this is exactly the definition above. The d-ascent test a_{j-1} < a_j + d is the source test
  a_j + d > a_{j-1}, with no subtraction in ℕ.
- hatmax is the insertion process exactly as described above (a left fold over a); on inversion
  sequences it is the max-hat map of the paper by Lemma 5.3. Membership of w in hatmax(A_d) is
  ∃ a, IsDAscentSeq d a ∧ hatmax a = w (hatmax preserves length, so such an a has length n).
- The cut before source position i ≥ 2 (Lean index k = i - 1 ≥ 1) uses the strict inequalities and
  the count at least d of the source. Blocks are numbered from 1: the entry at Lean index k lies in
  block 1 + (the number of cuts before Lean indices 1, …, k).
- Every value in block b is at most n + 1 - b, for every b, is stated entry by entry (each entry
  lies in exactly one block) as w_k + b(k) ≤ n + 1, where b(k) is the block number of index k and n
  is the length of w. This is equivalent, since b(k) ≤ k + 1 ≤ n, and avoids truncated subtraction.

Not stated here: the open-ended rest of Question 9.3 (what else can be said about hatmax(A_d)) and
the other questions of Section 9 of the paper.

Credit: @cenyejinxi
-/

namespace OMA.S_d_ascent_subdiagonal

/-- The number `asc_d a` of `d`-ascents of a sequence `a`: the 0-based indices `j < a.length` with
`j = 0` (the first position) or `a_{j-1} < a_j + d`. -/
def ascD (d : ℕ) (a : List ℕ) : ℕ :=
  ((Finset.range a.length).filter fun j => j = 0 ∨ a.getD (j - 1) 0 < a.getD j 0 + d).card

/-- `a` is a `d`-ascent sequence: every entry is positive and at most `1 + asc_d` of the entries
before it (for the first entry this forces it to be `1`). -/
def IsDAscentSeq (d : ℕ) (a : List ℕ) : Prop :=
  ∀ i < a.length, 1 ≤ a.getD i 0 ∧ a.getD i 0 ≤ 1 + ascD d (a.take i)

/-- The max-hat map: the entries of `a` are inserted one at a time at the right end, each new entry
`x` after first increasing by one every existing value `c` with `x ≤ c`. -/
def hatmax (a : List ℕ) : List ℕ :=
  a.foldl (fun w x => w.map (fun c => if x ≤ c then c + 1 else c) ++ [x]) []

/-- `w` is cut immediately before its 0-based index `k` (source position `k + 1`): `1 ≤ k`,
`k < w.length`, `w_{k-1} > w_k`, and at least `d` of the entries at indices `0, …, k - 2` have
values strictly between `w_k` and `w_{k-1}`. -/
abbrev IsCut (d : ℕ) (w : List ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < w.length ∧ w.getD k 0 < w.getD (k - 1) 0 ∧
    d ≤ (w.take (k - 1)).countP fun x => w.getD k 0 < x ∧ x < w.getD (k - 1) 0

/-- The number, counted from `1`, of the block of `w` containing its 0-based index `k`. -/
def blockIndex (d : ℕ) (w : List ℕ) (k : ℕ) : ℕ :=
  1 + ((Finset.range (k + 1)).filter fun m => IsCut d w m).card

/-- Every value in the `b`-th block of `w` is at most `n + 1 - b`, for every `b`, where `n` is the
length of `w`; stated entry by entry, in additive form. -/
def IsBlockSubdiagonal (d : ℕ) (w : List ℕ) : Prop :=
  ∀ k < w.length, w.getD k 0 + blockIndex d w k ≤ w.length + 1

theorem main :
    ∀ d n : ℕ, ∀ w : List ℕ, w.Perm (List.range' 1 n) →
      ((∃ a : List ℕ, IsDAscentSeq d a ∧ hatmax a = w) ↔ IsBlockSubdiagonal d w) := by
  sorry

end OMA.S_d_ascent_subdiagonal
