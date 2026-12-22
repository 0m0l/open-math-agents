import Mathlib

namespace OMA.S_mo_285880

/-- The submodule of distributional weak solutions: linear functionals on `B`
that vanish on the image of `P₁`. -/
def weakSolutions {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    (P₁ : A →ₗ[K] B) : Submodule K (B →ₗ[K] K) where
  carrier := { φ | ∀ a : A, φ (P₁ a) = 0 }
  add_mem' := fun h₁ h₂ a => by simp [h₁ a, h₂ a]
  zero_mem' := fun _ => rfl
  smul_mem' := fun k _ h a => by simp [h a]

/-- Given an exact sequence of `K`-vector spaces `A --P₁--> B --G--> C --P₂--> D`
(exact at `B` and `C`), linear functionals on the solution space `ker P₂` are linearly
equivalent to distributional weak solutions on `B`, i.e., linear functionals on `B`
vanishing on the image of `P₁`. -/
theorem main :
    ∀ (K : Type) [Field K]
      (A B C D : Type)
      [AddCommGroup A] [Module K A]
      [AddCommGroup B] [Module K B]
      [AddCommGroup C] [Module K C]
      [AddCommGroup D] [Module K D]
      (P₁ : A →ₗ[K] B) (G : B →ₗ[K] C) (P₂ : C →ₗ[K] D),
      LinearMap.range P₁ = LinearMap.ker G →
      LinearMap.range G = LinearMap.ker P₂ →
      Nonempty ((LinearMap.ker P₂ →ₗ[K] K) ≃ₗ[K] weakSolutions P₁) := by
  sorry

end OMA.S_mo_285880
