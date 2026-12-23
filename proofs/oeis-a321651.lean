import OMAStatements.S_oeis_a321651

/-!
Disproof of the second conjunct (Sun's Conjecture 2) for n = 146. g M certifies that M is not
practical: some j with j at most M exceeds the sum of the divisors of M up to j. Q k says g holds
for 2(k+1), 3(k+1) and 5(k+1); there are 72 such k (the old explicit list), and for them and every
m with m < 3 or Q m, (k+1)(m+1) is not practical. So f maps the 72 values with Q into the 71
values outside, contradicting injectivity.
-/

open OMA.S_oeis_a321651 Finset

abbrev g (M : ℕ) : Prop := ∃ j < 14, j ≤ M ∧ ∑ d ∈ (range (j+1)).filter (· ∣ M), d < j

abbrev Q (k : Fin 146) : Prop := ∀ i ∈ [2,3,5], g (i*(k+1))

lemma c : ∀ k m : Fin 146, Q k → (m < 3 ∨ Q m) → g ((k+1)*(m+1)) := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321651.main) := fun h => by
  obtain ⟨f, hf⟩ := h.2 146 (by omega)
  refine absurd (card_le_card_of_injOn f (s := univ.filter Q) (t := univ.filter fun m => ¬(m < 3 ∨ Q m)) (fun k hk => mem_filter.2 ⟨mem_univ _, fun hm => ?_⟩) f.injective.injOn) (by decide +kernel)
  obtain ⟨j, -, hj, hs⟩ := c k (f k) (mem_filter.1 hk).2 hm
  obtain ⟨s, hs', e⟩ := (hf k).2 j hj
  exact hs.not_ge (e.ge.trans (sum_le_sum_of_subset fun d hd => mem_filter.2 ⟨mem_range_succ_iff.2 ((single_le_sum_of_canonicallyOrdered hd).trans e.le), Nat.dvd_of_mem_divisors (hs' hd)⟩))
