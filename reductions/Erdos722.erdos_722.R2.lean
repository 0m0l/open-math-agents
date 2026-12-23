import FormalConjectures.ErdosProblems.«722»

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos722_erdos_722_R2

open Filter

/-- The binary projective Steiner triple systems: use nonzero vectors as points
and triples of the form `{x, y, x + y}` as blocks. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ H : Finset (Finset (Fin (2 ^ m - 1))), H.IsBlockDesign 2 3

/-- Eventual existence for the admissible parameters not covered by the
binary projective family. -/
def H2 : Prop :=
  ∀ r k : ℕ, 1 ≤ r → r < k → ∀ᶠ n : ℕ in atTop,
    (r ≠ 2 ∨ k ≠ 3 ∨ ¬ (∃ m : ℕ, 2 ≤ m ∧ n = 2 ^ m - 1)) →
    (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
      ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign r k

theorem main : H1 → H2 → type_of% @Erdos722.erdos_722 := by
  intro h1 h2 r k hr hk
  filter_upwards [h2 r k hr hk] with n hrem hdiv
  by_cases hr2 : r = 2
  · by_cases hk3 : k = 3
    · by_cases hn : ∃ m : ℕ, 2 ≤ m ∧ n = 2 ^ m - 1
      · obtain ⟨m, hm, rfl⟩ := hn
        subst r
        subst k
        exact h1 m hm
      · exact hrem (Or.inr (Or.inr hn)) hdiv
    · exact hrem (Or.inr (Or.inl hk3)) hdiv
  · exact hrem (Or.inl hr2) hdiv

end OMA.R_Erdos722_erdos_722_R2
