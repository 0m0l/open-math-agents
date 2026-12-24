import OMAReductions.R_mo_66311_R2

namespace OMA.R_mo_66311_R2_H2_R1

open OMA.S_mo_66311 (schurCharacter)

/-- Cubic degree case (`k = 3`). -/
def H1 : Prop :=
  IsLeast {n : ℕ | LinearIndependent ℂ
    (fun (shape : Nat.Partition 3) (σ : Equiv.Perm (Fin n)) =>
      (schurCharacter shape σ : ℂ))} 3 ∧
  IsLeast {n : ℕ | LinearIndependent ℂ
    (fun (shape : Σ d : Fin 4, Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
      (schurCharacter shape.2 σ : ℂ))} 6

/-- Higher degree cases (`4 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape σ : ℂ))} k ∧
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape.2 σ : ℂ))} (2 * k)

theorem main : H1 → H2 → OMA.R_mo_66311_R2.H2 := by
  intro h1 h2 k hk
  by_cases h3 : k = 3
  · subst h3
    exact h1
  · exact h2 k (by omega)

end OMA.R_mo_66311_R2_H2_R1
