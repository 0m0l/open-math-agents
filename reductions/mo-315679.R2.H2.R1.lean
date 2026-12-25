import OMAReductions.R_mo_315679_R2

/-!
Split tail 12 ≤ n at n = 312.
-/

namespace OMA.R_mo_315679_R2_H2_R1

open OMA.S_mo_315679 (PrimeProductsMinusTwo)

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 312 → (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ PrimeProductsMinusTwo σ) ∧
    (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧ PrimeProductsMinusTwo σ)

def H2 : Prop :=
  ∀ n : ℕ, 312 < n → (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ PrimeProductsMinusTwo σ) ∧
    (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧ PrimeProductsMinusTwo σ)

theorem main : H1 → H2 → OMA.R_mo_315679_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 312
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_315679_R2_H2_R1
