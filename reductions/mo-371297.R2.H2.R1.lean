import OMAReductions.R_mo_371297_R2

namespace OMA.R_mo_371297_R2_H2_R1

/-- Even-base witness (`Even n`). -/
def H1 : Prop :=
  ∃ n : ℕ, 0 < n ∧ Even n ∧ ∀ k : ℕ, ¬ (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime

/-- Odd-base witness (`Odd n`). -/
def H2 : Prop :=
  ∃ n : ℕ, 0 < n ∧ Odd n ∧ ∀ k : ℕ, ¬ (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime

theorem main : H1 → H2 → OMA.R_mo_371297_R2.H2 := by
  intro h1 _
  rcases h1 with ⟨n, hn, _, hp⟩
  exact ⟨n, hn, hp⟩

end OMA.R_mo_371297_R2_H2_R1
