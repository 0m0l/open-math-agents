import FormalConjectures.OEIS.«238902»

/-!
# Square hits near the multiples and jumps into squares

Write F(x) = π(π(x)). In each direction look a short distance w from each
multiple kn, excluding the multiple itself. Count k once even if several
shifted arguments give squares. Separate two estimates on these short bands.

* A lower bound on coverage in both directions.
* An upper bound in at least one direction on the number of k whose band
  contains a change of F into a square, moving away from kn.

The second estimate concerns a sparse set. On the right a change is possible
only at a prime with prime index, and on the left just after passing one in
reverse. The square condition further restricts the index. A covered band
with no such change forces the desired value at its unshifted endpoint.

The logarithmic width and the two bounds are proposed hypotheses.
The finite range is contained in the computation reported in OEIS A238902.
-/

namespace OMA.R_OeisA238902_conjecture_1_R3

open Finset

/-- Finite initial range, also covered by the first reduction's finite task. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n < 65536 → 0 < OeisA238902.a n

/-- More than w distinct multiples have a shifted hit on each side.
The sets of multiples on the two sides may differ. -/
def H2 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → ∀ right : Bool,
    let w := n.log2 / 7
    let F := fun k j : ℕ => Nat.primeCounting (Nat.primeCounting
      (if right then k * n + j else k * n - j))
    w < ((Icc 1 n).filter fun k =>
      ∃ j ∈ range w, (F k (j + 1)).sqrt ^ 2 = F k (j + 1)).card

/-- In at least one direction, at most w bands contain a jump into a square. -/
def H3 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → ∃ right : Bool,
    let w := n.log2 / 7
    let F := fun k j : ℕ => Nat.primeCounting (Nat.primeCounting
      (if right then k * n + j else k * n - j))
    ((Icc 1 n).filter fun k =>
      ∃ j ∈ range w, F k j ≠ F k (j + 1) ∧
        (F k (j + 1)).sqrt ^ 2 = F k (j + 1)).card ≤ w

/-- Walk back from a hit until a change is encountered or the base is reached. -/
lemma first_entry (s : ℕ → ℕ) (t : ℕ)
    (h : (s (t + 1)).sqrt ^ 2 = s (t + 1)) (h0 : (s 0).sqrt ^ 2 ≠ s 0) :
    ∃ i ≤ t, s i ≠ s (i + 1) ∧ (s (i + 1)).sqrt ^ 2 = s (i + 1) := by
  induction t with
  | zero =>
    exact ⟨0, le_rfl, fun e => h0 (e.symm ▸ h), h⟩
  | succ t ih =>
    by_cases he : s (t + 1) = s (t + 1 + 1)
    · obtain ⟨i, hi, hrest⟩ := ih (by rw [he]; exact h)
      exact ⟨i, Nat.le_succ_of_le hi, hrest⟩
    · exact ⟨t + 1, le_rfl, he, h⟩

/-- The argument works for any table with a distinguished zeroth column. -/
lemma band_transfer (n w : ℕ) (F : ℕ → ℕ → ℕ)
    (hc : w < ((Icc 1 n).filter fun k =>
      ∃ j ∈ range w, (F k (j + 1)).sqrt ^ 2 = F k (j + 1)).card)
    (hj : ((Icc 1 n).filter fun k =>
      ∃ j ∈ range w, F k j ≠ F k (j + 1) ∧
        (F k (j + 1)).sqrt ^ 2 = F k (j + 1)).card ≤ w) :
    ∃ k ∈ Icc 1 n, (F k 0).sqrt ^ 2 = F k 0 := by
  by_contra h
  apply (not_lt_of_ge hj) (lt_of_lt_of_le hc (card_le_card ?_))
  intro k hk
  obtain ⟨hk, j, hjw, hs⟩ := mem_filter.mp hk
  have h0 : (F k 0).sqrt ^ 2 ≠ F k 0 := fun e => h ⟨k, hk, e⟩
  obtain ⟨i, hi, he⟩ := first_entry (F k) j hs h0
  exact mem_filter.mpr ⟨hk, i, mem_range.mpr (lt_of_le_of_lt hi (mem_range.mp hjw)), he⟩

theorem main : H1 → H2 → H3 → type_of% @OeisA238902.conjecture_1 := by
  intro hsmall hcover hjump n hn
  by_cases h : n < 65536
  · exact hsmall n hn h
  have hlarge := le_of_not_gt h
  obtain ⟨right, hr⟩ := hjump n hlarge
  let F := fun k j : ℕ => Nat.primeCounting (Nat.primeCounting
    (if right then k * n + j else k * n - j))
  obtain ⟨k, hk, he⟩ := band_transfer n (n.log2 / 7) F (hcover n hlarge right) hr
  apply Finset.card_pos.mpr
  refine ⟨k, mem_filter.mpr ⟨hk, ?_⟩⟩
  simpa only [F, Nat.add_zero, Nat.sub_zero, ite_self] using he

end OMA.R_OeisA238902_conjecture_1_R3
