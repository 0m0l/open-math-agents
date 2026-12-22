import Mathlib

namespace OMA.S_mo_134345

def symProdSetoid (m n : ℕ) : Setoid (Fin m → Fin n → ℂ) where
  r x y := ∃ σ : Equiv.Perm (Fin m), ∀ i, x (σ i) = y i
  iseqv :=
    { refl := fun _ => ⟨1, fun _ => rfl⟩
      symm := fun ⟨σ, h⟩ => ⟨σ⁻¹, fun i => by simpa using (h (σ⁻¹ i)).symm⟩
      trans := fun ⟨σ, h1⟩ ⟨τ, h2⟩ => ⟨σ * τ, fun i => by rw [Equiv.Perm.mul_apply, h1, h2]⟩ }

theorem main : ∀ (m n : ℕ), 3 ≤ n →
    SimplyConnectedSpace (Quotient (symProdSetoid m n)) := by
  sorry

end OMA.S_mo_134345
