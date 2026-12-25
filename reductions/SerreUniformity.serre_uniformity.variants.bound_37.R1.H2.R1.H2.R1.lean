import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1

/-!
Split tail 37 ≤ C at C = 337.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1

open SerreUniformity

def H1 : Prop :=
  ∀ C : ℕ, 37 ≤ C → C ≤ 337 → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p) →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → 37 < p → p ≤ C → HasFullTorsionAction E p

def H2 : Prop :=
  ∀ C : ℕ, 337 < C → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p) →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → 37 < p → p ≤ C → HasFullTorsionAction E p

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1.H2 := by
  intro h1 h2 C hlo
  by_cases hle : C ≤ 337
  · exact h1 C hlo hle
  · exact h2 C (by omega)

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1
