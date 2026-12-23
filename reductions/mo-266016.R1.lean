import OMAStatements.S_mo_266016

/-!
Credit @bigdegenenergy.

For two subspaces, put `x = codim U`, `y = codim V`, and `z = codim (U ⊓ V)`.
The inclusions of the intersection into both subspaces give `x ≤ z` and `y ≤ z`.
The dimension formula gives `x + y - z = codim (U ⊔ V) ≥ 0`.
These inequalities survive multiplication by `log₂ p > 0` and conic combinations.
Conversely, `(x,y,z)` satisfying them is the sum of the rays `(1,0,1)`,
`(0,1,1)`, `(1,1,1)` with respective coefficients `z-y`, `z-x`, `x+y-z`.
Up to the common positive logarithmic factor, these rays are realized by taking
`(⊥, ⊤)`, `(⊤, ⊥)`, `(⊥, ⊥)` in dimension one.
-/

namespace OMA.R_mo_266016_R1

open S_mo_266016 (Idx gamma)

/-- The exact three-inequality description at arity two. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    let a : Idx 2 := ⟨{0}, by simp⟩
    let b : Idx 2 := ⟨{1}, by simp⟩
    let c : Idx 2 := ⟨Finset.univ, Finset.univ_nonempty⟩
    gamma p 2 = {x | x a ≤ x c ∧ x b ≤ x c ∧ x c ≤ x a + x b}

/-- The complementary range of arities, starting at three. -/
def H2 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 3 ≤ n →
    ∃ F : Finset ((Idx n → ℝ) →ₗ[ℝ] ℝ), gamma p n = {x | ∀ f ∈ F, 0 ≤ f x}

theorem main : H1 → H2 → type_of% @OMA.S_mo_266016.main := by
  classical
  intro h₁ h₂ p n hp hn
  by_cases h : n = 2
  · subst n
    let a : Idx 2 := ⟨{0}, by simp⟩
    let b : Idx 2 := ⟨{1}, by simp⟩
    let c : Idx 2 := ⟨Finset.univ, Finset.univ_nonempty⟩
    have hγ : gamma p 2 = {x | x a ≤ x c ∧ x b ≤ x c ∧ x c ≤ x a + x b} := h₁ p
    let A : (Idx 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
    let B : (Idx 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj b
    let C : (Idx 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj c
    refine ⟨{C - A, C - B, A + B - C}, ?_⟩
    rw [hγ]
    ext x
    simp [A, B, C, sub_nonneg]
  · exact h₂ p n (by omega)

end OMA.R_mo_266016_R1
