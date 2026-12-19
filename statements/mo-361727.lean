import Mathlib

/-! # Conjugacy classes in a reductive group under a parabolic subgroup
Source: https://mathoverflow.net/questions/361727

The conclusions hold for any group and subgroup, in particular for the
rational points of a reductive group and a parabolic over a finite field.
The first clause describes the splitting of each full conjugacy class:
the subgroup orbits are indexed by the double cosets of the centralizer.
-/
namespace OMA.S_mo_361727

theorem main :
    ∀ (G : Type*) [Group G] (P : Subgroup G),
      (∀ g x y : G,
        (∃ p : P, (p : G) * (x * g * x⁻¹) * (p : G)⁻¹ = y * g * y⁻¹) ↔
        (∃ (p : P) (c : G), c * g = g * c ∧ y = (p : G) * x * c)) ∧
      (∀ (Ω : Type*) (ρ : P →* Equiv.Perm Ω),
        ∃ F : G → Equiv.Perm Ω,
          (∀ p : P, F (p : G) = ρ p) ∧
          (∀ (p : P) (g : G),
            F ((p : G) * g * (p : G)⁻¹) = ρ p * F g * (ρ p)⁻¹)) := by
  sorry

end OMA.S_mo_361727
