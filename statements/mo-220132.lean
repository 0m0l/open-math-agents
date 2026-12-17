import Mathlib
/-! # Characteristic classes of a covering space with symmetric group action
https://mathoverflow.net/questions/220132

The determinant of the permutation representation is the sign. Thus a subgroup has
its image in the special orthogonal group exactly when all its permutations are even.
Nevertheless, the associated bundle need not have nonzero characteristic classes:
for the regular torsor over a point it is trivial.
-/
namespace OMA.S_mo_220132
abbrev G (n : ℕ) := Equiv.Perm (Fin n)
instance (n : ℕ) : TopologicalSpace (G n) := ⊥
instance (n : ℕ) : DiscreteTopology (G n) := ⟨rfl⟩
def Rel (n : ℕ) (K : Type) (p q : G n × (Fin n → K)) : Prop :=
  ∃ h : G n, q.1 = h * p.1 ∧ q.2 = p.2 ∘ h.symm

theorem main : (∀ (n : ℕ) (σ : G n), (σ.permMatrix ℝ).det = (σ.sign : ℤ)) ∧
  ∀ n : ℕ, 2 ≤ n → (∃ σ : G n, (σ.permMatrix ℝ).det = -1) ∧
    ∀ (K : Type) [DivisionRing K] [TopologicalSpace K],
      ∃ T : Quot (Rel n K) ≃ₜ (Fin n → K), ∀ g : G n,
        ∃ L : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ v, T (Quot.mk _ (g,v)) = L v := by sorry
end OMA.S_mo_220132
