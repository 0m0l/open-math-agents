import Mathlib

/-!
# Characterization of biholomorphic complex tori

Source: https://mathoverflow.net/questions/369959
Asked on MathOverflow (2020).

Setup of the source. For `g ≥ 1`, an additive subgroup `Γ ⊂ ℂ^g` is a lattice if it is generated
over `ℤ` by `2g` vectors in `ℂ^g` that are linearly independent over `ℝ`. Two complex tori
`ℂ^g / Γ` and `ℂ^g / Γ'` are biholomorphic if and only if there exists a `ℂ`-linear
automorphism `A ∈ GL_g(ℂ)` satisfying `A(Γ) = Γ'`.

Translation notes.
* `ℂ^g` is represented as `Fin g → ℂ` (with its standard `ℂ`-normed space and `ℝ`-vector space
  structures).
* A lattice `Γ` is an `AddSubgroup (Fin g → ℂ)` equal to `AddSubgroup.closure (Set.range v)` for
  some `ℝ`-linearly independent family `v : Fin (2 * g) → (Fin g → ℂ)`.
* A map `f : ((Fin g → ℂ) ⧸ Γ) → ((Fin g → ℂ) ⧸ Γ')` is holomorphic if it is continuous and
  locally lifts around every `x ∈ ℂ^g` to a `ℂ`-differentiable map `F` on an open neighborhood
  `U ∋ x` satisfying `π_{Γ'}(F(z)) = f(π_Γ(z))` on `U`. A biholomorphism is an equivalence `e`
  such that both `e` and `e.symm` are holomorphic.
-/

namespace OMA.S_mo_369959

/-- A full-rank lattice in `ℂ^g`, generated over `ℤ` by `2g` `ℝ`-linearly independent vectors. -/
def IsLattice (g : ℕ) (Γ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ v : Fin (2 * g) → (Fin g → ℂ),
    LinearIndependent ℝ v ∧ Γ = AddSubgroup.closure (Set.range v)

/-- A map between complex tori `(Fin g → ℂ) ⧸ Γ → (Fin g → ℂ) ⧸ Γ'` is holomorphic if it is
continuous and admits local `ℂ`-differentiable lifts everywhere. -/
def IsHolomorphicTorusMap {g : ℕ} (Γ Γ' : AddSubgroup (Fin g → ℂ))
    (f : ((Fin g → ℂ) ⧸ Γ) → ((Fin g → ℂ) ⧸ Γ')) : Prop :=
  Continuous f ∧
    ∀ x : Fin g → ℂ, ∃ U : Set (Fin g → ℂ), IsOpen U ∧ x ∈ U ∧
      ∃ F : (Fin g → ℂ) → (Fin g → ℂ),
        DifferentiableOn ℂ F U ∧
          ∀ z ∈ U, (QuotientAddGroup.mk (F z) : (Fin g → ℂ) ⧸ Γ') = f (QuotientAddGroup.mk z)

/-- Two complex tori are biholomorphic if there is a bijection between them whose forward and
inverse maps are both holomorphic. -/
def AreBiholomorphic {g : ℕ} (Γ Γ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ e : ((Fin g → ℂ) ⧸ Γ) ≃ ((Fin g → ℂ) ⧸ Γ'),
    IsHolomorphicTorusMap Γ Γ' e ∧ IsHolomorphicTorusMap Γ' Γ e.symm

theorem main : ∀ (g : ℕ), 1 ≤ g →
    ∀ (Γ Γ' : AddSubgroup (Fin g → ℂ)),
      IsLattice g Γ → IsLattice g Γ' →
      (AreBiholomorphic Γ Γ' ↔
        ∃ A : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), Γ.map A.toAddMonoidHom = Γ') := by
  sorry

end OMA.S_mo_369959
