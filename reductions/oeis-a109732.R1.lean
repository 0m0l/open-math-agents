import OMAStatements.S_oeis_a109732

-- Reduction oeis-a109732.R1 of A109732: a(1) = 1; for n > 1, a(n) is the smallest number not already present which is entailed by the rules (i) k present => 2k+1 present;
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A109732 reduces to the 3x-1 variation of the Collatz problem

The Lean target asks whether every positive `n` reaches `1` using the two moves
`n ↦ n / 2` (only for even `n`) and `n ↦ 3 * n - 1` in any order.

The deterministic map `det` below applies `3 * n - 1` only at odd `n` and
`n / 2` at even `n`.  The OEIS entry (comment by M. Alekseyev, 2015) records
the standard reduction: if every `det`-orbit reaches one of the three known
cycles `(1,2)`, `(5,14,7,20,10)`, `(17,...,34)` of the 3x-1 problem, then the
target follows, because `5` and `17` themselves reach `1` through the extra
freedom of applying `3 * n - 1` to an even argument:

`5 → 14 → 7 → 20 → 10 → 29 → 86 → 43 → 128 → … → 1`,
`17 → 50 → … → 19 → 56 → 28 → 14 → … → 1`.

Those two explicit chains are proved here.  The 3x-1 conjecture is split the
same way as the classical Collatz decomposition (no divergent trajectories,
no cycles other than the known ones); both halves are open.

* `H1`: every `det`-trajectory of a positive integer is bounded.
* `H2`: every periodic point of `det` reaches `1`, `5`, or `17` under `det`
  (equivalently, every `det`-cycle contains one of `1`, `5`, `17`).

`main` runs the pigeonhole argument: a bounded trajectory repeats, the repeated
value is periodic, `H2` sends it to `1`, `5`, or `17` by `det`-steps, and each
`det`-step is a permitted `Step`; the two explicit chains finish the job.
-/

namespace OMA.R_oeis_a109732_R1

open OMA.S_oeis_a109732
open Relation

/-- Deterministic 3x-1 map: halve even inputs, send odd inputs to `3 * n - 1`. -/
private abbrev det (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n - 1

/-- No divergent `det`-trajectories. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ m : ℕ, det^[m] n ≤ B

/-- Every periodic point of `det` reaches `1`, `5`, or `17` under `det`. -/
def H2 : Prop := ∀ n k : ℕ, 0 < n → 0 < k → det^[k] n = n →
  ∃ j : ℕ, det^[j] n = 1 ∨ det^[j] n = 5 ∨ det^[j] n = 17

lemma step_three (n : ℕ) : Step n (3 * n - 1) := Or.inr rfl

lemma step_half {n : ℕ} (h : Even n) : Step n (n / 2) := Or.inl ⟨h, rfl⟩

lemma step_det (n : ℕ) : Step n (det n) := by
  unfold det
  by_cases h : Even n
  · rw [if_pos h]; exact step_half h
  · rw [if_neg h]; exact step_three n

lemma det_pos {n : ℕ} (hn : 0 < n) : 0 < det n := by
  unfold det
  by_cases h : Even n
  · rw [if_pos h]
    obtain ⟨r, hr⟩ := h
    omega
  · rw [if_neg h]
    omega

lemma det_iterate_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < det^[m] n := by
  induction m generalizing n with
  | zero => simpa using hn
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (det_pos hn)

lemma reaches_of_det : ∀ (m x : ℕ), ReachesOne (det^[m] x) → ReachesOne x := by
  intro m
  induction m with
  | zero => intro x h; simpa using h
  | succ m ih =>
    intro x h
    rw [Function.iterate_succ_apply] at h
    exact ReflTransGen.head (step_det x) (ih (det x) h)

lemma reaches_two_pow : ∀ k : ℕ, ReachesOne (2 ^ k) := by
  intro k
  induction k with
  | zero => exact ReflTransGen.refl
  | succ k ih =>
    rw [pow_succ]
    refine ReflTransGen.head ?_ ih
    refine Or.inl ⟨⟨2 ^ k, by ring⟩, by omega⟩

lemma reaches_fourteen : ReachesOne 14 := by
  refine ReflTransGen.head (show Step 14 7 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 7 20 by exact step_three 7) ?_
  refine ReflTransGen.head (show Step 20 10 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 10 29 by exact step_three 10) ?_
  refine ReflTransGen.head (show Step 29 86 by exact step_three 29) ?_
  refine ReflTransGen.head (show Step 86 43 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 43 128 by exact step_three 43) ?_
  exact reaches_two_pow 7

lemma reaches_five : ReachesOne 5 := by
  refine ReflTransGen.head (show Step 5 14 by exact step_three 5) ?_
  exact reaches_fourteen

lemma reaches_seventeen : ReachesOne 17 := by
  refine ReflTransGen.head (show Step 17 50 by exact step_three 17) ?_
  refine ReflTransGen.head (show Step 50 25 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 25 74 by exact step_three 25) ?_
  refine ReflTransGen.head (show Step 74 37 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 37 110 by exact step_three 37) ?_
  refine ReflTransGen.head (show Step 110 55 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 55 164 by exact step_three 55) ?_
  refine ReflTransGen.head (show Step 164 82 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 82 41 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 41 122 by exact step_three 41) ?_
  refine ReflTransGen.head (show Step 122 61 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 61 182 by exact step_three 61) ?_
  refine ReflTransGen.head (show Step 182 91 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 91 272 by exact step_three 91) ?_
  refine ReflTransGen.head (show Step 272 136 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 136 68 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 68 203 by exact step_three 68) ?_
  refine ReflTransGen.head (show Step 203 608 by exact step_three 203) ?_
  refine ReflTransGen.head (show Step 608 304 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 304 152 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 152 76 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 76 38 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 38 19 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 19 56 by exact step_three 19) ?_
  refine ReflTransGen.head (show Step 56 28 by exact step_half (by decide)) ?_
  refine ReflTransGen.head (show Step 28 14 by exact step_half (by decide)) ?_
  exact reaches_fourteen

lemma exists_repeat {n B : ℕ} (hB : ∀ m : ℕ, det^[m] n ≤ B) :
    ∃ i j : ℕ, i < j ∧ det^[i] n = det^[j] n := by
  have hmaps : ∀ m ∈ Finset.range (B + 2), det^[m] n ∈ Finset.range (B + 1) := by
    intro m _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB m))
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, heq⟩
  · exact ⟨b, a, h, heq.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109732.main := by
  intro h1 h2 n hn
  obtain ⟨B, hB⟩ := h1 n (by omega)
  obtain ⟨i, j, hij, heq⟩ := exists_repeat (n := n) (B := B) hB
  set x := det^[i] n with hx
  have hxpos : 0 < x := by rw [hx]; exact det_iterate_pos (by omega) i
  have hcyc : det^[j - i] x = x := by
    rw [hx, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  obtain ⟨t, ht⟩ := h2 x (j - i) hxpos (by omega) hcyc
  have hxr : ReachesOne x := by
    apply reaches_of_det t x
    rcases ht with h | h | h
    · rw [h]; exact ReflTransGen.refl
    · rw [h]; exact reaches_five
    · rw [h]; exact reaches_seventeen
  apply reaches_of_det i n
  rwa [← hx]

end OMA.R_oeis_a109732_R1
