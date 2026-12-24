import Mathlib

namespace OMA.S_mo_275059

def J (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 1, 0]

def isSU2 {K : Type} [Field K] (σ : K ≃+* K) (g : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.det = 1 ∧ (g.map σ).transpose * J K * g = J K

def unipotentGen {K : Type} [Field K] (σ : K ≃+* K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {g | (∃ b : K, σ b = -b ∧ g = !![1, b; 0, 1]) ∨ (∃ c : K, σ c = -c ∧ g = !![1, 0; c, 1])}

theorem main :
    ∀ (K : Type) [Field K] (σ : K ≃+* K),
      (∀ x, σ (σ x) = x) →
      (∃ x, σ x ≠ x) →
      ∀ g : Matrix (Fin 2) (Fin 2) K,
        isSU2 σ g → g ∈ Submonoid.closure (unipotentGen σ) := by
  sorry

end OMA.S_mo_275059
