import OMAStatements.S_oeis_a084758

-- Reduction oeis-a084758.R1 of A084758
-- Credit: @TheBeems
-- The first gap is odd. Start counting at n = 1.
-- Count smaller gaps before N and prime opportunities from N onwards.

namespace OMA.R_oeis_a084758_R1

open OMA.S_oeis_a084758

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    0 < a (n+1) - a n ∧ Even (a (n+1) - a n) ∧
    ∀ i < n, a (n+1) - a n ≠ a (i+1) - a i

def H2 : Prop :=
  ∀ e : ℕ, 0 < e → Even e → ∃ N : ℕ, 1 ≤ N ∧
    ∃ s : Finset ℕ, e / 2 ≤ s.card ∧ ∀ n ∈ s, 1 ≤ n ∧
      ((n < N ∧ a (n+1) - a n < e) ∨ (N ≤ n ∧ (a n + e).Prime))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084758.main := by
  intro h1 h2 e he hev
  by_contra hm
  have missing (n : ℕ) : a (n+1) - a n ≠ e := by
    intro hn
    exact hm ⟨n+1, by omega, by simpa using hn⟩
  obtain ⟨N, _, s, hs, hS⟩ := h2 e he hev
  obtain ⟨q, hq⟩ := hev
  have small (n : ℕ) (hn : n ∈ s) : a (n+1) - a n < e := by
    rcases (hS n hn).2 with ⟨_, hlt⟩ | ⟨_, hp⟩
    · exact hlt
    · have hle : a (n+1) ≤ a n + e := by
        rw [a]
        apply Nat.sInf_le
        refine ⟨hp, by omega, ?_⟩
        intro i _ hi
        apply missing i
        omega
      have hne := missing n
      omega
  have hc : s.card ≤ (Finset.range (e / 2 - 1)).card := by
    refine Finset.card_le_card_of_injOn
      (fun n => (a (n+1) - a n) / 2 - 1) ?_ ?_
    · intro n hn
      obtain ⟨hp, ⟨r, hr⟩, _⟩ := h1 n (hS n hn).1
      have hlt := small n hn
      apply Finset.mem_range.mpr
      change (a (n+1) - a n) / 2 - 1 < e / 2 - 1
      omega
    · intro i hi j hj hij
      change (a (i+1) - a i) / 2 - 1 =
        (a (j+1) - a j) / 2 - 1 at hij
      obtain ⟨hip, ⟨u, hu⟩, hui⟩ := h1 i (hS i hi).1
      obtain ⟨hjp, ⟨v, hv⟩, hvj⟩ := h1 j (hS j hj).1
      have heq : a (i+1) - a i = a (j+1) - a j := by omega
      rcases lt_trichotomy i j with h | h | h
      · exact (hvj i h heq.symm).elim
      · exact h
      · exact (hui j h heq).elim
  rw [Finset.card_range] at hc
  omega

end OMA.R_oeis_a084758_R1
