import OMAReductions.R_oeis_a396607_R1

-- Reduction oeis-a396607.R1.H2.R1 of step oeis-a396607.R1.H2
-- Credit: @survexman
-- If the all-ones word 2^(k+1)-1 never occurs then, the terms being distinct, eventually every
-- term exceeds it; so it must stay ineligible forever. H1 (proved below as h1_proof) says the
-- all-ones word is eligible as soon as it is unused and its window of k+2 cells (its k+1 ones
-- and its provisional cell) is free of diagonal conflicts; H2 says that for each k such free
-- windows occur infinitely often.

namespace OMA.R_oeis_a396607_R1_H2_R1

open OMA.S_oeis_a396607

private theorem bitLength_ones (k : ℕ) : bitLength (2 ^ (k + 1) - 1) = k + 1 := by
  unfold bitLength
  have hpos : 2 ^ (k + 1) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 : (2 ^ (k + 1) - 1).log2 < k + 1 := by
    rw [Nat.log2_lt hpos]; omega
  have h2 : k ≤ (2 ^ (k + 1) - 1).log2 := by
    rw [Nat.le_log2 hpos]
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  omega

private theorem oneAt_ones (s k i : ℕ) : OneAt s (2 ^ (k + 1) - 1) i ↔ s ≤ i ∧ i ≤ s + k := by
  unfold OneAt
  rw [bitLength_ones]
  constructor
  · rintro ⟨m, hm, rfl, _⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨i - s, by omega, by omega, ?_⟩
    rw [Nat.testBit_two_pow_sub_one]
    simp

private theorem diag_symm {u v : ℤ × ℤ} (h : DiagonallyAdjacent u v) : DiagonallyAdjacent v u := by
  unfold DiagonallyAdjacent at *
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← h1, ← Int.natAbs_neg]; congr 1; ring
  · rw [← h2, ← Int.natAbs_neg]; congr 1; ring

/-- Eligibility criterion for the all-ones word `2^(k+1)-1`: from the third term on, it is an
eligible next term as soon as it is unused and no cell of its window `start, …, start+k+1`
(its `k+1` ones and its provisional cell) is diagonally adjacent to an earlier 1-cell or to
another cell of the window. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ n k : ℕ, 2 ≤ n → (∀ j < n, a j ≠ 2 ^ (k + 1) - 1) →
      (∀ i : ℕ, ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨
          (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + (k + 1))) →
        ∀ l : ℕ, l ≤ k + 1 →
          ¬ DiagonallyAdjacent (position i) (position (bitOffset a n + l))) →
      Eligible a n (2 ^ (k + 1) - 1)

/-- For every `k`, infinitely often the window of `k+2` cells starting at the start of the current
term has no diagonal conflict, neither with an earlier 1-cell nor inside the window. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ i : ℕ, ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨
          (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + (k + 1))) →
        ∀ l : ℕ, l ≤ k + 1 →
          ¬ DiagonallyAdjacent (position i) (position (bitOffset a n + l))

theorem main : H1 → H2 → OMA.R_oeis_a396607_R1.H2 := by
  intro h1 h2 a ha0 ha k _
  by_contra hne
  push_neg at hne
  have hdist : ∀ m n : ℕ, m < n → a m ≠ a n := by
    intro m n hmn
    have := (ha n (by omega)).1
    exact this.2.1 m hmn
  have hinj : Function.Injective a := by
    intro m n h
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact absurd h (hdist m n hmn)
    · rfl
    · exact absurd h.symm (hdist n m hmn)
  have hfin : Set.Finite {n : ℕ | a n < 2 ^ (k + 1) - 1} := by
    have : Set.Finite (a ⁻¹' (Set.Iio (2 ^ (k + 1) - 1))) :=
      Set.Finite.preimage (hinj.injOn) (Set.finite_Iio _)
    simpa [Set.preimage] using this
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hNn, hfree⟩ := h2 a ha0 ha k (B + 2)
  have helig := h1 a ha0 ha n k (by omega) (fun j _ => hne j) hfree
  have hle : a n ≤ 2 ^ (k + 1) - 1 := (ha n (by omega)).2 helig
  have hlt : a n < 2 ^ (k + 1) - 1 := lt_of_le_of_ne hle (hne n)
  have : n ≤ B := hB hlt
  omega

/-- H1 holds (to be submitted as the step H1 once this reduction is merged). -/
private theorem h1_proof : H1 := by
  intro a _ ha n k hn hunused hfree
  have hprev := (ha (n - 1) (by omega)).1
  obtain ⟨_, _, hpairs⟩ := hprev
  have hoff : bitOffset a n = bitOffset a (n - 1) + bitLength (a (n - 1)) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    rfl
  have hold : ∀ i, (∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) →
      ((∃ j : ℕ, j < n - 1 ∧ OneAt (bitOffset a j) (a j) i) ∨
        OneAt (bitOffset a (n - 1)) (a (n - 1)) i ∨
        i = bitOffset a (n - 1) + bitLength (a (n - 1))) := by
    rintro i ⟨j, hj, hi⟩
    by_cases hjn : j < n - 1
    · exact Or.inl ⟨j, hjn, hi⟩
    · have : j = n - 1 := by omega
      subst this
      exact Or.inr (Or.inl hi)
  have hvpos : 0 < 2 ^ (k + 1) - 1 := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hvpos, hunused, ?_⟩
  intro i hi j hj
  simp only [Set.mem_setOf_eq, oneAt_ones, bitLength_ones] at hi hj
  have hcase : ∀ x, ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) x) ∨
      (bitOffset a n ≤ x ∧ x ≤ bitOffset a n + k) ∨ x = bitOffset a n + (k + 1)) →
      (∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) x) ∨
        (bitOffset a n ≤ x ∧ x ≤ bitOffset a n + (k + 1)) := by
    rintro x (h | h | h)
    · exact Or.inl h
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  rcases hcase i hi with hi' | hiw <;> rcases hcase j hj with hj' | hjw
  · exact hpairs i (hold i hi') j (hold j hj')
  · have := hfree i (Or.inl hi') (j - bitOffset a n) (by omega)
    rwa [show bitOffset a n + (j - bitOffset a n) = j by omega] at this
  · intro h
    have := hfree j (Or.inl hj') (i - bitOffset a n) (by omega)
    rw [show bitOffset a n + (i - bitOffset a n) = i by omega] at this
    exact this (diag_symm h)
  · have := hfree i (Or.inr hiw) (j - bitOffset a n) (by omega)
    rwa [show bitOffset a n + (j - bitOffset a n) = j by omega] at this

end OMA.R_oeis_a396607_R1_H2_R1
