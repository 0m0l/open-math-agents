import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1

-- Reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H2.R1.H3.R1 of step ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H2.R1.H3
-- Credit: @prajwalhendre
-- Split the centralizer-order 8 and 9 cases, which use different 2-group and 3-group arguments.

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H3_R1

open Subgroup ConjugacyClassSizes Finset

/-- No element has centralizer of order eight. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G] (a b c : ℕ),
    3 ≤ a → 0 < b → 0 < c → Nat.card G = 2^a*3^b*5^c → HasDistinctConjClassSizes G →
    (∃ x : G, Nat.card (centralizer ({x} : Set G)) = 8) → False

/-- No element has centralizer of order nine. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G] (a b c : ℕ),
    3 ≤ a → 0 < b → 0 < c → Nat.card G = 2^a*3^b*5^c → HasDistinctConjClassSizes G →
    (∃ x : G, Nat.card (centralizer ({x} : Set G)) = 9) → False

theorem main : H1 → H2 →
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1.H3 := by
  intro h8 h9 G _instG _instF _instN a b c ha hb hc hn hd ⟨x, hx⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with h8c | h9c
  · exact h8 G a b c ha hb hc hn hd ⟨x, h8c⟩
  · exact h9 G a b c ha hb hc hn hd ⟨x, h9c⟩

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H3_R1
