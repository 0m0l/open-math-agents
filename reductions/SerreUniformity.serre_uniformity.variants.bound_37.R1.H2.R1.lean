import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R1

-- Reduction SerreUniformity.serre_uniformity.variants.bound_37.R1.H2.R1 of step SerreUniformity.serre_uniformity.variants.bound_37.R1.H2
-- Credit: @Tister

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1

open SerreUniformity

/-- The vacuous case of the bridge hypothesis: if the uniformity bound is below 37, there is no intermediate prime to verify. -/
def H1 : Prop :=
  ∀ C : ℕ, C < 37 →
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p) →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → 37 < p → p ≤ C → HasFullTorsionAction E p

/-- The substantive case: the effective bridge for bounds C at least 37. -/
def H2 : Prop :=
  ∀ C : ℕ, 37 ≤ C →
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p) →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → 37 < p → p ≤ C → HasFullTorsionAction E p

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1.H2 := by
  intro h1 h2 C hC E hE hj p hp h37 hpC
  by_cases hlt : C < 37
  · exact @h1 C hlt hC E hE hj p hp h37 hpC
  · exact @h2 C (Nat.le_of_not_lt hlt) hC E hE hj p hp h37 hpC

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1
