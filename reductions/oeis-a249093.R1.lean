import OMAStatements.S_oeis_a249093

-- Reduction oeis-a249093.R1
-- Credit: @RoaringRagnar
-- Source: https://oeis.org/A249093
-- The run comparison and recurrence criterion appear in @wzwzwz9394's
-- desk note 2492516. Here we induct on the start to get a whole initial
-- segment of exact generations, without assuming any growth law for b.

namespace OMA.R_oeis_a249093_R1

open OMA.S_oeis_a249093

/-- Prefix recurrence. There is no condition on the next letter. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ n : ℕ, 2 ≤ n ∧ ∀ i, 0 < i → i ≤ r → kol (n + i - 1) = kol i

/-- Local comparison under run decoding. A return of 12211 puts the two
double runs in phase with the initial ones. The intended m is the index
of the run ending at n. The next two lengths are 2,2, so the lengths on
either side are 1. After j equal runs the next letter still agrees, and
agreement for one more letter forces equality of the next run lengths. -/
def H2 : Prop :=
  let P := fun n r : ℕ => ∀ i, 0 < i → i ≤ r → kol (n + i - 1) = kol i
  ∀ n : ℕ, 2 ≤ n → P n 5 →
    ∃ m : ℕ, 2 ≤ m ∧ m < n ∧ P m 4 ∧
      ∀ j : ℕ, (P m j → P n (1 + kSum j)) ∧ (P n (1 + kSum j + 1) → P m (j + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249093.main := by
  intro returns decode k
  let P := fun n r : ℕ => ∀ i, 0 < i → i ≤ r → kol (n + i - 1) = kol i
  let E := fun n r : ℕ => P n r ∧ ¬ P n (r + 1)
  have cut {n r s : ℕ} (h : P n r) (hs : s ≤ r) : P n s :=
    fun i hi hi' => h i hi (le_trans hi' hs)
  have bound {n r s : ℕ} (he : E n r) (hs : P n s) : s ≤ r := by
    by_contra! h
    exact he.2 (cut hs h)
  have e0 : E 4 (b 0) := by
    change P 4 1 ∧ ¬ P 4 2
    constructor
    · intro i hi hu
      interval_cases i <;> decide +kernel
    · intro h
      exact (by decide +kernel : kol (4 + 2 - 1) ≠ kol 2) (h 2 (by decide) (by decide))
  have e1 : E 5 (b 1) := by
    rw [show b 1 = 2 by decide +kernel]
    constructor
    · intro i hi hu
      interval_cases i <;> decide +kernel
    · intro h
      exact (by decide +kernel : kol (5 + 3 - 1) ≠ kol 3) (h 3 (by decide) (by decide))
  -- Decoding strictly decreases the start, even for a putative infinite return.
  have segment (n : ℕ) (hn : 2 ≤ n) (hp : P n 4) :
      ∃ r : ℕ, E n (b r) ∧ ∀ j ≤ r, ∃ t : ℕ, 2 ≤ t ∧ E t (b j) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h5 : P n 5
      · obtain ⟨m, hm, hmn, hm4, transfer⟩ := decode n hn h5
        obtain ⟨r, hr, old⟩ := ih m hmn hm hm4
        have en : E n (b (r + 1)) := by
          rw [b]
          exact ⟨(transfer (b r)).1 hr.1, fun h => hr.2 ((transfer (b r)).2 h)⟩
        refine ⟨r + 1, en, ?_⟩
        intro j hj
        rcases hj.eq_or_lt with h | h
        · exact ⟨n, hn, h.symm ▸ en⟩
        · exact old j (Nat.le_of_lt_succ h)
      · have en : E n (b 2) := by
          rw [show b 2 = 4 by decide +kernel]
          exact ⟨hp, h5⟩
        refine ⟨2, en, ?_⟩
        intro j hj
        interval_cases j
        · exact ⟨4, by decide, e0⟩
        · exact ⟨5, by decide, e1⟩
        · exact ⟨n, hn, en⟩
  -- Outgrow every earlier generation at once.
  obtain ⟨n, hn, hp⟩ := returns (4 + (Finset.range (k + 1)).sup b + 1)
  obtain ⟨r, hr, all⟩ := segment n hn (cut hp (by omega))
  have hkr : k ≤ r := by
    by_contra! h
    have hu : b r ≤ (Finset.range (k + 1)).sup b :=
      Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega : r < k + 1))
    have := bound hr hp
    omega
  obtain ⟨t, ht, he⟩ := all k hkr
  have greatest : IsGreatest {j : ℕ | P t j} (b k) := ⟨he.1, fun _ hj => bound he hj⟩
  exact ⟨t, ht, greatest.csSup_eq⟩

end OMA.R_oeis_a249093_R1

