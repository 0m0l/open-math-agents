import OMAReductions.R_oeis_a329413_R1
-- Credit: @MBimrose
-- Reduction oeis-a329413.R1.H1.R1 of step R1.H1 of A329413.  It builds on the merged
-- reduction reductions/oeis-a329413.R1.lean by @perturbedmuffin by importing its
-- module (import OMAReductions.R_oeis_a329413_R1); no proof code from R1 is copied.
-- The new contribution is the weakening of R1.H1 to omitted values m > 3 together
-- with an explicit-prefix and lexicographic-minimality proof of the initial values
-- 1, 2, 3 from the extension hypothesis H2.

namespace OMA.R_oeis_a329413_R1_H1_R1

open OMA.S_oeis_a329413 (IsLexEarliest IsValid LexLt primeSums)

/-- Any omitted integer larger than 3 can replace a later larger entry while
keeping the new five-term window valid and retaining a prime sum among the last
four entries. -/
def H1 : Prop :=
  ∀ (s : ℕ → ℕ) (m : ℕ), IsLexEarliest s → 3 < m → (∀ k : ℕ, s k ≠ m) →
    ∃ n : ℕ, 4 ≤ n ∧ m < s n ∧
      let t := Function.update s n m
      primeSums t (n - 4) = 2 ∧
      ∃ i j : ℕ, n - 3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i + t j).Prime

/-- A legal prefix whose last four entries have a prime sum has an infinite
continuation. -/
def H2 : Prop :=
  ∀ (t : ℕ → ℕ) (n : ℕ), 4 ≤ n →
    (∀ i ≤ n, 0 < t i) → Set.InjOn t {i | i ≤ n} →
    (∀ i : ℕ, i + 4 ≤ n → primeSums t i = 2) →
    (∃ i j : ℕ, n - 3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i + t j).Prime) →
    ∃ u : ℕ → ℕ, IsValid u ∧ ∀ i ≤ n, u i = t i

/-- Extending the explicit valid prefix 1,2,3,7,13 gives a valid sequence whose
first three entries are 1,2,3. -/
lemma initial_three (h2 : H2) :
    ∃ u : ℕ → ℕ, IsValid u ∧ u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 3 := by
  let p : ℕ → ℕ := fun k =>
    if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 3
    else if k = 3 then 7 else if k = 4 then 13 else 0
  have hPositive : ∀ k : ℕ, k ≤ 4 → 0 < p k := by
    intro k hk
    interval_cases k <;> simp [p]
  have hDistinct : Set.InjOn p {i | i ≤ 4} := by
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy
    interval_cases x <;> interval_cases y <;> simp [p] at hxy ⊢
  have hWindows : ∀ k : ℕ, k + 4 ≤ 4 → primeSums p k = 2 := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    simp [primeSums, p]
    decide
  have hPrime : ∃ i j : ℕ, 4 - 3 ≤ i ∧ i < j ∧ j ≤ 4 ∧ (p i + p j).Prime := by
    refine ⟨1, 2, by omega, by omega, by omega, ?_⟩
    simp [p]
    decide
  obtain ⟨u, huValid, huAgree⟩ := h2 p 4 (by omega) hPositive hDistinct hWindows hPrime
  exact ⟨u, huValid, by simpa [p] using huAgree 0 (by omega),
    by simpa [p] using huAgree 1 (by omega), by simpa [p] using huAgree 2 (by omega)⟩

/-- Any lexicographically earliest valid sequence starts with 1, 2, 3. -/
lemma initial_values (h2 : H2) {s : ℕ → ℕ} (least : IsLexEarliest s) :
    s 0 = 1 ∧ s 1 = 2 ∧ s 2 = 3 := by
  obtain ⟨u, huValid, hu0, hu1, hu2⟩ := initial_three h2
  have hs0 : s 0 = 1 := by
    by_contra hne
    have hlt : 1 < s 0 := by have := least.1.1 0; omega
    exact (least.2 u huValid ⟨0, by intro k hk; omega, by rw [hu0]; exact hlt⟩).elim
  have hs1 : s 1 = 2 := by
    by_contra hne
    have hne0 : s 1 ≠ 1 := by
      intro h
      have h10 : (1 : ℕ) = 0 := least.1.2.1 (by simpa [hs0] using h)
      omega
    have hlt : 2 < s 1 := by have := least.1.1 1; omega
    exact (least.2 u huValid ⟨1, by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      rw [hu0, hs0], by rw [hu1]; exact hlt⟩).elim
  have hs2 : s 2 = 3 := by
    by_contra hne
    have hne0 : s 2 ≠ 1 := by
      intro h
      have h20 : (2 : ℕ) = 0 := least.1.2.1 (by simpa [hs0] using h)
      omega
    have hne1 : s 2 ≠ 2 := by
      intro h
      have h21 : (2 : ℕ) = 1 := least.1.2.1 (by simpa [hs1] using h)
      omega
    have hlt : 3 < s 2 := by have := least.1.1 2; omega
    exact (least.2 u huValid ⟨2, by
      intro k hk
      interval_cases k <;> simp [hu0, hu1, hs0, hs1], by rw [hu2]; exact hlt⟩).elim
  exact ⟨hs0, hs1, hs2⟩

/-- The weakened insertion hypothesis, together with H2, entails R1's insertion
hypothesis: an omitted m with m <= 3 is impossible once 1,2,3 are known to occur. -/
lemma r1_insert (h1 : H1) (h2 : H2) : OMA.R_oeis_a329413_R1.H1 := by
  intro s m least positive missing
  have hs := initial_values h2 least
  by_cases hm : m ≤ 3
  · have hmpos : 0 < m := positive
    interval_cases m
    · exact (missing 0 hs.1).elim
    · exact (missing 1 hs.2.1).elim
    · exact (missing 2 hs.2.2).elim
  · exact h1 s m least (by omega) missing

theorem main : H1 → H2 → OMA.R_oeis_a329413_R1.H1 := by
  intro h1 h2
  exact r1_insert h1 h2

end OMA.R_oeis_a329413_R1_H1_R1
