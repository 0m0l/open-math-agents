import OMAStatements.S_mo_387264

namespace OMA.R_mo_387264_R1

open OMA.S_mo_387264

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2*k ≤ n → (bound n k) ∈ {s : ℕ | ∃ F : Finset (Finset (Fin n)), feasible n k F ∧ F.card = s}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2*k ≤ n → ∀ m ∈ {s : ℕ | ∃ F : Finset (Finset (Fin n)), feasible n k F ∧ F.card = s}, m ≤ (bound n k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_387264.main := by
  intro h1 h2 n k hnk
  exact ⟨h1 n k hnk, fun m hm => h2 n k hnk m hm⟩

end OMA.R_mo_387264_R1
