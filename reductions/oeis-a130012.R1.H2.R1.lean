import OMAReductions.R_oeis_a130012_R1

-- Credit: @mjkang-estrella

/-!
Split of the window construction H2 of oeis-a130012.R1 by the size of n.
H3 is a uniform construction for all large n (one deep hole plus near-top exchanges
chosen digit by digit); H1 and H2 are the finite range below it, checked witness by witness.
-/

namespace OMA.R_oeis_a130012_R1_H2_R1

/-- Window witnesses for the lower finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 107 ≤ n → n < 23369 →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

/-- Window witnesses for the upper finite range. -/
def H2 : Prop :=
  ∀ n : ℕ, 23369 ≤ n → n < 31741 →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

/-- The uniform construction for large n. -/
def H3 : Prop :=
  ∀ n : ℕ, 31741 ≤ n →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a130012_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases ha : n < 23369
  · exact h1 n hn ha
  · by_cases hb : n < 31741
    · exact h2 n (by omega) hb
    · exact h3 n (by omega)

end OMA.R_oeis_a130012_R1_H2_R1
