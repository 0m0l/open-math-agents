import OMAStatements.S_oeis_a065105

/-!
Joseph L. Pe conjectured that the gaps in A065105 are at most three from index eight
onward. Building on ivillar's disproof in #56956, we locate the first failure in
that range using a general test for products of Fibonacci numbers.
-/

namespace OMA.A065105

open OMA.S_oeis_a065105

/-- Remove a nonunit Fibonacci factor from a product greater than one. -/
private lemma decompose {m : ℕ} (hm : 1 < m) (h : IsFibProduct m) :
    ∃ k, 1 < Nat.fib k ∧ Nat.fib k ∣ m ∧ IsFibProduct (m / Nat.fib k) := by
  obtain ⟨l, hf, rfl⟩ := h
  obtain ⟨f, hfmem, hgt⟩ : ∃ f ∈ l, 1 < f := by
    by_contra! hall
    exact hm.not_ge (by simpa using l.prod_le_pow_card 1 hall)
  obtain ⟨k, rfl⟩ := hf f hfmem
  refine ⟨k, hgt, List.dvd_prod hfmem, l.erase (Nat.fib k),
    fun g hg ↦ hf g (List.mem_of_mem_erase hg), ?_⟩
  rw [← List.prod_erase hfmem, Nat.mul_div_cancel_left _ (by omega)]

/-- Test divisors among Fibonacci numbers of index below B, with fuel for divisions. -/
def test (B : ℕ) : ℕ → ℕ → Bool
  | 0, m => decide (m ≤ 1)
  | t + 1, m => decide (m ≤ 1) || (List.range B).any fun k =>
      decide (1 < Nat.fib k ∧ Nat.fib k ∣ m) && test B t (m / Nat.fib k)

private lemma small {m : ℕ} (hm : m ≤ 1) : IsFibProduct m := by
  interval_cases m
  · exact ⟨[0], by simp, rfl⟩
  · exact ⟨[], by simp, rfl⟩

/-- Each division at least halves a positive input, so logarithmic fuel suffices. -/
theorem test_correct (B t m : ℕ) (hB : m < Nat.fib B) (ht : m < 2 ^ (t + 1)) :
    test B t m = true ↔ IsFibProduct m := by
  induction t generalizing m with
  | zero =>
    have h : m ≤ 1 := by simpa using ht
    simp [test, h, small h]
  | succ t ih =>
    by_cases hm : m ≤ 1
    · simp [test, hm, small hm]
    simp only [test, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, hm, false_or]
    have descend (f : ℕ) (hf : 1 < f) : test B t (m / f) = true ↔ IsFibProduct (m / f) := by
      apply ih _ ((Nat.div_le_self _ _).trans_lt hB)
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      exact ht.trans_le (by rw [pow_succ _ (t + 1)]; exact Nat.mul_le_mul_left _ hf)
    constructor
    · rintro ⟨k, _, ⟨hf, hd⟩, accepted⟩
      obtain ⟨l, hl, eq⟩ := (descend _ hf).mp accepted
      refine ⟨Nat.fib k :: l, ?_, ?_⟩
      · simpa using And.intro (show ∃ i, Nat.fib i = Nat.fib k from ⟨k, rfl⟩) hl
      · rw [List.prod_cons, eq, Nat.mul_div_cancel' hd]
    · intro h
      obtain ⟨k, hf, hd, rest⟩ := decompose (by omega) h
      have hk : k < B := by
        by_contra! ge
        have := Nat.fib_mono ge
        have := Nat.le_of_dvd (by omega : 0 < m) hd
        omega
      exact ⟨k, hk, ⟨hf, hd⟩, (descend _ hf).mpr rest⟩

/-- For all m below F(11) = 89 this is the sequence membership predicate. -/
private def term (m : ℕ) : Bool := decide (0 < m) && !(test 11 6 m)

private lemma term_iff (m : ℕ) (hm : m < 89) :
    term m = true ↔ 0 < m ∧ ¬ IsFibProduct m := by
  have hc := test_correct 11 6 m hm (by omega)
  simp [term, ← hc]

/-- Look up a one-based index in the computed prefix through 66. -/
private def value (i : ℕ) := ((List.range 67).filter term).getD (i - 1) 0

private lemma prefix_value (i : ℕ) (hi : i < 29) : a (i + 1) = value (i + 1) := by
  have cert : ∀ j < 29, let m := value (j + 1)
    m < 67 ∧ term m = true ∧ Nat.count (fun k => term k = true) m = j := by decide +kernel
  obtain ⟨hm, hp, hc⟩ := cert i hi
  classical
  let m := value (i + 1)
  let P := fun k => 0 < k ∧ ¬ IsFibProduct k
  have he : Nat.count P m = i := by
    rw [← hc, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr fun k hk => (term_iff k (by
      have := Finset.mem_range.mp hk
      dsimp [m] at *
      omega)).symm
  change Nat.nth P (i + 1 - 1) = m
  rw [Nat.add_sub_cancel, ← he]
  exact Nat.nth_count ((term_iff _ (by omega)).mp hp)

theorem gap_endpoints : a 28 = 62 ∧ a 29 = 66 :=
  ⟨(prefix_value 27 (by decide)).trans (by decide), (prefix_value 28 (by decide)).trans (by decide)⟩

theorem first_gap : IsLeast {i : ℕ | 8 ≤ i ∧ 3 < a (i + 1) - a i} 28 := by
  have smallGaps : ∀ i < 28, 8 ≤ i → value (i + 1) - value i ≤ 3 := by decide +kernel
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · change 3 < a 29 - a 28
    rw [gap_endpoints.1, gap_endpoints.2]
    decide
  · rintro i ⟨hi, hg⟩
    by_contra! lt
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [prefix_value _ (by omega), prefix_value _ (by omega)] at hg
    exact (Nat.not_lt_of_ge (smallGaps _ lt hi)) hg

end OMA.A065105

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065105.main) := by
  intro h
  exact (Nat.not_lt_of_ge (h.2 28 (by decide))) OMA.A065105.first_gap.1.2
