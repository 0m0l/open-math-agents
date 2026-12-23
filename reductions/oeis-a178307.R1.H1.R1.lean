import OMAReductions.R_oeis_a178307_R1

/-!
For A178307, isolate bases consisting of a run of ones and a final one,
with no restriction on the gap between them. The run lemma provides a
uniform upper bound on the exponent, including when the blocks overlap
after multiplication. The remaining step concerns other binary shapes.
-/

namespace OMA.R_oeis_a178307_R1_H1_R1

/-- An even run of at least four ones, shifted by a positive amount, plus one. -/
def H1 : Prop :=
  ∀ r a : ℕ, 4 ≤ r → Even r → 1 ≤ a →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 10 ∧
      Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ m)).sum

/-- The remaining odd bases of weight one modulo four. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 1 →
    (¬ ∃ r a : ℕ, 4 ≤ r ∧ Even r ∧ 1 ≤ a ∧ b = 1 + 2 ^ a * (2 ^ r - 1)) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178307_R1.H1 := by
  intro run rest b hb hw hge hmod
  by_cases h : ∃ r a : ℕ, 4 ≤ r ∧ Even r ∧ 1 ≤ a ∧ b = 1 + 2 ^ a * (2 ^ r - 1)
  · obtain ⟨r, a, hr, he, ha, rfl⟩ := h
    obtain ⟨m, hm, _, hv⟩ := run r a hr he ha
    exact ⟨m, hm, hv⟩
  · exact rest b hb hw hge hmod h

end OMA.R_oeis_a178307_R1_H1_R1
