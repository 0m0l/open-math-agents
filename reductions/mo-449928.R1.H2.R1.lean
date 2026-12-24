import OMAReductions.R_mo_449928_R1

namespace OMA.R_mo_449928_R1_H2_R1

open OMA.S_mo_449928 (IsBiholomorphic IsTorusSubgroup)

/-- Non-affine torus actions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : Subgroup (Equiv.Perm (Fin n → ℂ))),
    (∀ t : T, IsBiholomorphic (t : Equiv.Perm (Fin n → ℂ))) → IsTorusSubgroup T →
    (¬ ∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
      ∀ x, (t : Equiv.Perm (Fin n → ℂ)) x = l x + b) →
    ∃ (p : Fin n → ℂ) (g : Equiv.Perm (Fin n → ℂ)), IsBiholomorphic g ∧
      (∀ t : T, (t : Equiv.Perm (Fin n → ℂ)) p = p) ∧
      ∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
        ∀ x, g ((t : Equiv.Perm (Fin n → ℂ)) x) = l (g x) + b

/-- Affine torus actions with no uniquely fixing element. -/
def H2 : Prop :=
  ∀ (n : ℕ) (T : Subgroup (Equiv.Perm (Fin n → ℂ))),
    (∀ t : T, IsBiholomorphic (t : Equiv.Perm (Fin n → ℂ))) → IsTorusSubgroup T →
    (∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
      ∀ x, (t : Equiv.Perm (Fin n → ℂ)) x = l x + b) →
    (¬ ∃ u : T, ∃! p, (u : Equiv.Perm (Fin n → ℂ)) p = p) →
    ∃ (p : Fin n → ℂ) (g : Equiv.Perm (Fin n → ℂ)), IsBiholomorphic g ∧
      (∀ t : T, (t : Equiv.Perm (Fin n → ℂ)) p = p) ∧
      ∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
        ∀ x, g ((t : Equiv.Perm (Fin n → ℂ)) x) = l (g x) + b

theorem main : H1 → H2 → OMA.R_mo_449928_R1.H2 := by
  intro h1 h2 n T hbih htor hdisj
  by_cases haff : ∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
      ∀ x, (t : Equiv.Perm (Fin n → ℂ)) x = l x + b
  · exact h2 n T hbih htor haff (hdisj.resolve_left (not_not.mpr haff))
  · exact h1 n T hbih htor haff

end OMA.R_mo_449928_R1_H2_R1
