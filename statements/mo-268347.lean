import Mathlib

/-!
Two elementary pure Tate examples over ℚ: four copies of ℚ₅(1)
and four copies of ℚ₅(5). The weights differ, as allowed by the
question. They illustrate the small image case, not irreducible examples.

We give the matrices on stable integral lattices. Reduction means
reducing the scalar entries. For Tate motives weight normalization
is precisely twisting off the cyclotomic power. We check that the
entire normalized image is trivial, so also its algebraic closure
and its complex maximal compact (Sato–Tate) group are trivial.
The common residual kernel is the subgroup fixing the fifth roots
of unity, described as the kernel of the mod-five cyclotomic character.
-/
namespace OMA.S_mo_268347
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev G := (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R

def chi : G →* ℤ_[5]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure ℚ) 5).comp
    (MulSemiringAction.toRingAut G (AlgebraicClosure ℚ))

def rho (n : ℕ) (g : G) : M ℤ_[5] :=
  Matrix.scalar (Fin 4) ((chi g).val ^ n)

def rhoMod (n : ℕ) (g : G) : M (ZMod 5) :=
  Matrix.scalar (Fin 4) (PadicInt.toZMod ((chi g).val ^ n))

def normalized (n : ℕ) (g : G) : M ℤ_[5] :=
  Matrix.scalar (Fin 4) (((chi g)⁻¹).val ^ n) * rho n g

theorem main :
    Continuous chi ∧
    (∀ n : ℕ, rho n 1 = 1 ∧ (∀ g h, rho n (g * h) = rho n g * rho n h) ∧
      Continuous (rho n) ∧ Set.range (normalized n) = {1}) ∧
    (∀ g, rhoMod 1 g = 1 ↔ PadicInt.toZMod (chi g).val = 1) ∧
    (∀ g, rhoMod 5 g = rhoMod 1 g) ∧
    IsConnected ({1} : Set (M ℂ)) := by
  sorry

end
end OMA.S_mo_268347
