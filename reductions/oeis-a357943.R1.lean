import OMAStatements.S_oeis_a357943

-- Reduction oeis-a357943.R1 of A357943: a(0) = 0; a(1) = 1, a(2) = 2; for n > 2, a(n) is the number of times the term a(n - 1 - a(n-1)) has appeared in the sequence.
-- Credit: @Lamb-Stephen
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a357943_R1

open OMA.S_oeis_a357943

private theorem len (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

private theorem extend {k l : ℕ} (h : k ≤ l) :
    ∃ t, (terms l).reverse = (terms k).reverse ++ t := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ l _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ [OMA.S_oeis_a357943.next (terms l)], by
      rw [terms, List.reverse_cons, ht, List.append_assoc]⟩

private theorem stable {k l j : ℕ} (h : k ≤ l) (hj : j < k + 3) :
    (terms l).reverse.getD j 0 = (terms k).reverse.getD j 0 := by
  obtain ⟨t, ht⟩ := extend h
  rw [ht, List.getD_append _ _ _ _ (by simpa [len] using hj)]

private theorem entry {k j : ℕ} (hj : j < k + 3) :
    (terms k).reverse.getD j 0 = a j := by
  unfold a
  rcases le_total k j with h|h
  · exact (stable h hj).symm
  · exact stable h (by omega)

private theorem step_value (k : ℕ) :
    a (k + 3) = OMA.S_oeis_a357943.next (terms k) := by
  rw [← entry (k := k+1) (by omega), terms, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by simp [len])]
  simp [len]

private theorem head_value (k : ℕ) : (terms k).getD 0 0 = a (k + 2) := by
  cases k with
  | zero => rfl
  | succ k => exact (step_value k).symm

private theorem recurrence (k : ℕ) :
    a (k + 3) = (terms k).reverse.count (a (k + 2 - a (k + 2))) := by
  rw [step_value, OMA.S_oeis_a357943.next, len, head_value, List.count_reverse]
  rw [show k+3-1 = k+2 by omega, entry (by omega)]

private theorem plateau {j k v : ℕ} (hj : 3 ≤ j) (hk : j ≤ k+2)
    (gap : ∀ r, j < r → r ≤ k+2 → a r ≠ v) :
    (terms k).count v = (terms (j-2)).count v := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k+3
    · rw [show j-2 = k+1 by omega]
    have hn := gap (k+3) (by omega) (by omega)
    rw [step_value] at hn
    rw [terms, List.count_cons_of_ne hn]
    exact ih (by omega) (fun r hr hu => gap r hr (by omega))

/- For a label v, look at its m-th occurrence j. A hit means a later
   recurrence reads index j by time (8m)^2. Count labels, not lookups.
   Both estimates are finite for each m. The cutoff and constants are
   motivated by computation only, and the estimates remain open. -/
open Classical in
def H1 : Prop := ∀ m : ℕ, 3 ≤ m →
  3*m ≤ ((Finset.Icc 1 (6*m)).filter fun v =>
    ∃ j k : ℕ, 3 ≤ j ∧ j ≤ k+2 ∧ k+3 ≤ 64*m^2 ∧
      a j = v ∧ (terms (j-2)).count v = m ∧ k+2 - a (k+2) = j).card

/- Fewer than half the labels have a hit whose first lookup is late:
    v has already occurred again in the intervening positions. -/
open Classical in
def H2 : Prop := ∀ m : ℕ, 3 ≤ m →
  ((Finset.Icc 1 (6*m)).filter fun v =>
    ∃ j k : ℕ, 3 ≤ j ∧ j ≤ k+2 ∧ k+3 ≤ 64*m^2 ∧
      a j = v ∧ (terms (j-2)).count v = m ∧ k+2 - a (k+2) = j ∧
      (∀ i < k, i+2 - a (i+2) ≠ j) ∧
      ∃ r, j < r ∧ r ≤ k+2 ∧ a r = v).card < 3*m

/-- In fact the two bounds imply a quadratic bound on the first occurrence. -/
theorem bounded_occurrence (hh : H1) (hl : H2) (m : ℕ) (hm : 1 ≤ m) :
    ∃ n, n ≤ 64*m^2 ∧ a n = m := by
  classical
  by_cases hs : 3 ≤ m
  · by_contra! miss
    have h := hh m hs
    have g := hl m hs
    apply (Nat.not_le.mpr (lt_of_lt_of_le g h))
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hv, j, k, hj, hjk, hcap, hvj, hcnt, hp⟩ := Finset.mem_filter.mp hv
    have ex : ∃ i : ℕ, i+2 - a (i+2) = j := ⟨k, hp⟩
    let t := Nat.find ex
    have ht : t+2 - a (t+2) = j := Nat.find_spec ex
    have htk : t ≤ k := Nat.find_min' ex hp
    have hjt : j ≤ t+2 := by omega
    refine Finset.mem_filter.mpr ⟨hv, j, t, hj, hjt, by omega, hvj, hcnt, ht, ?_, ?_⟩
    · exact fun i hi => Nat.find_min ex hi
    · by_contra! gap
      apply miss (t+3) (by omega)
      rw [recurrence, ht, hvj, List.count_reverse, plateau hj hjt gap, hcnt]
  · interval_cases m
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357943.main := by
  intro hh hl m hm
  obtain ⟨n, _, hn⟩ := bounded_occurrence hh hl m hm
  exact ⟨n, hn⟩

end OMA.R_oeis_a357943_R1
