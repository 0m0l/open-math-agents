import OMAStatements.S_oeis_a386992

open List OMA.S_oeis_a386992

lemma L (t) : ∀ x c f, (x :: t).Pairwise (· < ·) → (∀ a, 2 * a ∈ t → a ∈ t ∨ a ≤ x) →
    (splitBy.loop (fun x y => y ≤ 2 * x) t x c f).length =
      f.length + 1 + ((x :: t).zip t).countP fun p => Odd p.2 ∧ 2 * p.1 ≤ p.2 := by
  induction' t with y
  · simp [splitBy.loop]
  grind [splitBy.loop, pairwise_cons, y.even_or_odd']

theorem OMA.solution : type_of% @OMA.S_oeis_a386992.main := by
  intro n _
  have m a : a ∈ n.divisors.sort ↔ a ∣ n ∧ n ≠ 0 := by simp
  cases h : n.divisors.sort <;> grind [row, denseBlocks, a237271, sortedDivisors, splitBy, L, dvd_of_mul_left_dvd, m 1, n.divisors.sortedLT_sort.pairwise]
