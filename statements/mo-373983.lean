import Mathlib

/-!
MathOverflow 373983 asks whether the centers of three named Lie algebras are
trivial. This statement answers the question for the boundary version
`𝔥_{g,1}`, in every positive genus. Its elements are the derivations of the
free rational Lie algebra on the generators `aᵢ,bᵢ) that annihilate
the element `ω = ∑ i, [aᵢ,bᵢ]`. The same witness has degree two, so it
also establishes nontriviality for the positive-degree convention.

https://mathoverflow.net/questions/373983/center-of-symplectic-derivation-lie-algebra
-/
namespace OMA.S_mo_373983

abbrev SurfaceLie (g : ℕ) := FreeLieAlgebra ℚ (Fin (g + 1) ⊕ Fin (g + 1))

noncomputable def a (g : ℕ) (i : Fin (g + 1)) : SurfaceLie g := FreeLieAlgebra.of ℚ (Sum.inl i)

noncomputable def b (g : ℕ) (i : Fin (g + 1)) : SurfaceLie g := FreeLieAlgebra.of ℚ (Sum.inr i)

noncomputable def omega (g : ℕ) : SurfaceLie g := ∑ i, ⁅a g i, b g i⁆

/-- The center of the symplectic derivation algebra for a surface with boundary
is nonzero. The parameter `g + 1` is the genus. -/
theorem main : ∀ g : ℕ,
    ∃ D : LieDerivation ℚ (SurfaceLie g) (SurfaceLie g),
      D ≠ 0 ∧ D (omega g) = 0 ∧
        ∀ E : LieDerivation ℚ (SurfaceLie g) (SurfaceLie g),
          E (omega g) = 0 → ⁅E, D⁆ = 0 := by
  sorry

end OMA.S_mo_373983
