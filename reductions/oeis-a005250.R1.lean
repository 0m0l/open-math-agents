import OMAStatements.S_oeis_a005250

/-!
# Record prime gaps via first crossings of square thresholds

Source: https://oeis.org/A005250
Credit: @Qwert-ly

For each t, look at the first gap strictly exceeding t². A skipped interval
means that this gap already exceeds (t+1)². A visit to each of the two
subintervals cut at t(t+1) gives two distinct records. This uses the running
maximum only up to a witness, with no bound on the prime where it occurs.

The two proposed frequency bounds are sufficient conditions. The OEIS A005250
table through term 85 covers 43 complete intervals. Among the first 43,
5 are skipped and 17 have visits to both halves. Neither frequency bound
is assumed to follow from the tabulated data.
-/

namespace OMA.R_oeis_a005250_R1

open OMA.S_oeis_a005250
open scoped Classical

/-- At most a quarter of the intervals are skipped. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    Nat.count (fun t => ¬ ∃ j, t ^ 2 < gap j ∧ ∀ i ≤ j, gap i ≤ (t + 1) ^ 2) n ≤ n / 4

/-- At least a quarter, rounded down, have distinct lower and upper visits. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    n / 4 ≤ Nat.count (fun t =>
      (∃ j, t ^ 2 < gap j ∧ ∀ i ≤ j, gap i ≤ t * (t + 1)) ∧
      (∃ j, t * (t + 1) < gap j ∧ ∀ i ≤ j, gap i ≤ (t + 1) ^ 2)) n

/-- The first gap above lo is a strict record, even if the supplied witness
itself repeats an earlier value. -/
lemma crossing (lo hi : ℕ) (h : ∃ j, lo < gap j ∧ ∀ i ≤ j, gap i ≤ hi) :
    ∃ k, IsRecord k ∧ lo < gap k ∧ gap k ≤ hi := by
  obtain ⟨j, hj, hbound⟩ := h
  have ex : ∃ k, lo < gap k := ⟨j, hj⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex, hbound _ (Nat.find_min' ex hj)⟩
  intro i hi'
  exact lt_of_le_of_lt (not_lt.mp (Nat.find_min ex hi')) (Nat.find_spec ex)

/-- The accounting works for any monotone integer count. The middle threshold
can witness one more increase than the endpoints alone certify. -/
lemma account (C : ℕ → ℕ) (V : ℕ → ℕ → Prop) (mono : Monotone C)
    (rise : ∀ l r, V l r → C l < C r) (n : ℕ) :
    n + Nat.count (fun t => V (t ^ 2) (t * (t + 1)) ∧ V (t * (t + 1)) ((t + 1) ^ 2)) n ≤
    C (n ^ 2) + Nat.count (fun t => ¬ V (t ^ 2) ((t + 1) ^ 2)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    have m := mono (show n ^ 2 ≤ (n + 1) ^ 2 by nlinarith)
    by_cases h : V (n ^ 2) (n * (n + 1)) ∧ V (n * (n + 1)) ((n + 1) ^ 2)
    · rw [if_pos h]
      have h₁ := rise _ _ h.1
      have h₂ := rise _ _ h.2
      omega
    · rw [if_neg h]
      by_cases hv : V (n ^ 2) ((n + 1) ^ 2)
      · rw [if_neg (not_not.mpr hv)]
        have := rise _ _ hv
        omega
      · rw [if_pos hv]
        omega

lemma large (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 7 ≤ n) : a n ≤ n ^ 2 := by
  let P := fun g => ∃ k, IsRecord k ∧ gap k = g
  let C := fun m => Nat.count P (m + 1)
  let V := fun l r => ∃ j, l < gap j ∧ ∀ i ≤ j, gap i ≤ r
  have mono : Monotone C := fun _ _ h => Nat.count_monotone P (Nat.succ_le_succ h)
  have rise : ∀ l r, V l r → C l < C r := by
    intro l r h
    obtain ⟨k, hk, hl, hr⟩ := crossing l r h
    exact (Nat.count_monotone P (Nat.succ_le_of_lt hl)).trans_lt
      (Nat.count_strict_mono (p := P) ⟨k, hk, rfl⟩ (Nat.lt_succ_of_le hr))
  have bound : n ≤ C (n ^ 2) := by
    have ht := account C V mono rise n
    have hu := (h₁ n hn).trans (h₂ n hn)
    unfold V at ht
    omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := P)
    (lt_of_lt_of_le (show n - 1 < n by omega) bound))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- A finite certificate of six strict records. Its prime table is checked against
the count of primes below each entry, so no assumption on prime gaps is used. -/
lemma small (n : ℕ) (h : 1 ≤ n) (hn : n ≤ 6) : a n ≤ n ^ 2 := by
  let p := fun i : ℕ =>
    [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
      101,103,107,109,113,127].getD i (0 : ℕ)
  let d := fun i => p (i + 1) - p i
  let s : Finset ℕ := {1,2,4,6,8,14}
  have tab : ∀ i : Fin 31, Nat.Prime (p i) ∧ Nat.count Nat.Prime (p i) = i.val := by
    decide +kernel
  have recs : ∀ x ∈ s, ∃ k : Fin 30, d k.val = x ∧
      ∀ i : Fin 30, i.val < k.val → d i.val < x := by
    decide +kernel
  have card : ∀ m : Fin 7, m.val ≤ (s.filter (· ≤ m.val ^ 2)).card := by
    decide +kernel
  have hp (i : ℕ) (hi : i < 31) : Nat.nth Nat.Prime i = p i := by
    obtain ⟨prime, cnt⟩ := tab ⟨i,hi⟩
    exact (congrArg (Nat.nth Nat.Prime) cnt.symm).trans (Nat.nth_count prime)
  have hd (i : ℕ) (hi : i < 30) : gap i = d i := by
    rw [gap, hp (i+1) (by omega), hp i (by omega)]
  classical
  unfold a
  apply Nat.le_of_lt_succ
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  refine lt_of_lt_of_le ((Nat.sub_lt h Nat.one_pos).trans_le (card ⟨n, by omega⟩)) ?_
  apply Finset.card_le_card
  intro x hx
  obtain ⟨xs, xb⟩ := Finset.mem_filter.mp hx
  obtain ⟨k, he, hr⟩ := recs x xs
  have eq : gap k.val = x := (hd _ k.isLt).trans he
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le xb), k.val, ?_, eq⟩
  intro i hi
  rw [eq, hd i (hi.trans k.isLt)]
  exact hr ⟨i, hi.trans k.isLt⟩ hi


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005250.main := by
  intro h₁ h₂ n hn
  rcases le_or_gt n 6 with h | h
  · exact small n hn h
  · exact large h₁ h₂ n h

end OMA.R_oeis_a005250_R1
