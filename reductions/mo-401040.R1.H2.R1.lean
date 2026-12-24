import OMAReductions.R_mo_401040_R1

namespace OMA.R_mo_401040_R1_H2_R1

open OMA.S_mo_401040 (Polybounded Topologizable)

/-- Solvable nonabelian polybounded non-topologizable witness with an infinite-order element. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsSolvable G ∧ Countable G ∧ Polybounded G ∧ ¬ Topologizable G ∧
    (∃ a b : G, a * b ≠ b * a) ∧ ∃ x : G, ¬ IsOfFinOrder x

/-- Non-solvable witness. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G), ¬ Group.IsSolvable G ∧ Countable G ∧ Polybounded G ∧ ¬ Topologizable G ∧
    (∃ a b : G, a * b ≠ b * a) ∧ ∃ x : G, ¬ IsOfFinOrder x

theorem main : H1 → H2 → OMA.R_mo_401040_R1.H2 := by
  intro h1 _
  rcases h1 with ⟨G, g, _, hc, hp, ht, hna, hx⟩
  exact ⟨G, g, hc, hp, ht, hna, hx⟩

end OMA.R_mo_401040_R1_H2_R1
