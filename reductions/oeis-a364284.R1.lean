import OMAStatements.S_oeis_a364284

-- Credit: @TheBeems
-- Compare the finite scan in desk #880803 and the exceptional set in #2461406.
namespace OMA.R_oeis_a364284_R1

open OMA.S_oeis_a364284

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10000 → (A261627 n = 1 ↔ n ∈ known)

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let P := fun t : ℕ => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ t = q ^ e
    ∃ S : Finset ℕ, 3 * Nat.sqrt n / (10 * np n) + 2 ≤ S.card ∧
      ∀ p ∈ S, p ≤ n ∧ P p ∧ P (n - (p * np n - 1)) ∧ P (n + (p * np n - 1))

def H3 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let P := fun t : ℕ => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ t = q ^ e
    ∃ E : Finset ℕ, E.card ≤ 3 * Nat.sqrt n / (10 * np n) ∧
      ∀ p : ℕ, p ≤ n → P p → P (n - (p * np n - 1)) → P (n + (p * np n - 1)) →
        p ∈ E ∨ (p.Prime ∧ (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a364284.main := by
  intro h1 h2 h3 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  have ht : 10000 < n := by omega
  obtain ⟨S, hs, hS⟩ := h2 n ht
  obtain ⟨E, he, hE⟩ := h3 n ht
  let T := (Finset.range (n + 1)).filter fun p =>
    p.Prime ∧ (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime
  have sub : S ⊆ E ∪ T := by
    intro p hp
    obtain ⟨hl, ha, hb, hc⟩ := hS p hp
    apply Finset.mem_union.mpr
    rcases hE p hl ha hb hc with hy | hy
    · exact Or.inl hy
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy⟩)
  have hu := (Finset.card_le_card sub).trans (Finset.card_union_le E T)
  have hnmem : n ∉ known := by
    simp only [known, Finset.mem_insert, Finset.mem_singleton]
    omega
  change T.card = 1 ↔ n ∈ known
  exact iff_of_false (by omega) hnmem

end OMA.R_oeis_a364284_R1
