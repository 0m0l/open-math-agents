import OMAReductions.R_mo_348340_R1

-- Reduction mo-348340.R1.H3.R1 of step mo-348340.R1.H3
-- Credit: @Genovia35

namespace OMA.R_mo_348340_R1_H3_R1

open OMA.S_mo_348340 (QuiverConnected HasQuiver RepFinite GlDimLE)

/-- The multiplicative basis theorem (Bautista, Gabriel, Roiter and Salmerón, Invent. Math. 81
(1985), for an algebraically closed field) for the algebras of interest: a basic split
representation-finite algebra `A` over an infinite field has a multiplicative basis, that is a
`K`-basis `b 0, …, b (m-1)` in which the product of two basis vectors is zero or again a basis
vector. No bound on the dimension is involved. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n : ℕ) (a : Fin n → Fin n → ℕ), QuiverConnected a →
    ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A], HasQuiver K A a →
      RepFinite A → (∃ d : ℕ, GlDimLE A d) →
      ∃ (m : ℕ) (b : Fin m → A), LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤ ∧
        ∀ i j, b i * b j = 0 ∨ ∃ k, b i * b j = b k

/-- Counting: over any field there are finitely many algebras of dimension at most `D` with a
multiplicative basis, since such an algebra is determined by the size of the basis and its
multiplication table with entries in `Option (Fin m)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (D : ℕ),
    ∃ (N : ℕ) (B : Fin N → AlgCat.{0} K),
      ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
        (∃ (m : ℕ) (b : Fin m → A), LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤ ∧
          ∀ i j, b i * b j = 0 ∨ ∃ k, b i * b j = b k) →
        Module.finrank K A ≤ D → ∃ k, Nonempty (A ≃ₐ[K] B k)

theorem main : H1 → H2 → OMA.R_mo_348340_R1.H3 := by
  intro h₁ h₂ K _ _ n a ha D
  obtain ⟨N, B, hB⟩ := h₂ K D
  refine ⟨N, B, ?_⟩
  intro A _ _ _ hQ hrep hgl hD
  exact hB A (h₁ K n a ha A hQ hrep hgl) hD

end OMA.R_mo_348340_R1_H3_R1
