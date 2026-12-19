import Mathlib

namespace OMA.S_mo_354675

noncomputable def upperUnip {k : Type*} [Field k] (x : k) : GL (Fin 2) k :=
  Units.mk !![1, x; 0, 1] !![1, -x; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

def IsBessel (k : Type*) [Field k] (ψ : AddChar k ℂ) (B : GL (Fin 2) k → ℂ) : Prop :=
  ∀ (x y : k) (g : GL (Fin 2) k), B (upperUnip x * g * upperUnip y) = ψ x * ψ (-y) * B g

noncomputable def extendZero {k : Type*} [Field k] (B : GL (Fin 2) k → ℂ)
    (M : Matrix (Fin 2) (Fin 2) k) : ℂ := by
  classical
  exact if h : IsUnit M then B h.unit else 0

noncomputable def fourierBessel (k : Type*) [Field k] [Fintype k] (ψ : AddChar k ℂ)
    (B : GL (Fin 2) k → ℂ) (g : GL (Fin 2) k) : ℂ :=
  let X : Matrix (Fin 2) (Fin 2) k := g
  ∑ s1 : k, ∑ s2 : k, ∑ r1 : k, ∑ r2 : k,
    ψ (X 1 1 * r1 + X 1 0 * r2 + s1) *
      extendZero B (X * !![1 - s2 * r1, s2 * r2; s1 * r1, 1 - s1 * r2])

theorem main :
    ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      (∃ t : k, ψ t ≠ 1) →
      (∀ B, IsBessel k ψ B → IsBessel k ψ (fourierBessel k ψ B)) ∧
      (∀ B₁ B₂, IsBessel k ψ B₁ → IsBessel k ψ B₂ →
        fourierBessel k ψ B₁ = fourierBessel k ψ B₂ → B₁ = B₂) ∧
      (∀ C, IsBessel k ψ C → ∃ B, IsBessel k ψ B ∧ fourierBessel k ψ B = C) := by
  sorry

end OMA.S_mo_354675
