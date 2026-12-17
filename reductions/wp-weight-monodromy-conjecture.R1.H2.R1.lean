import OMAReductions.R_wp_weight_monodromy_conjecture_R1

namespace OMA.R_wp_weight_monodromy_conjecture_R1_H2_R1

open AlgebraicGeometry OMA.S_wp_weight_monodromy_conjecture

/-- Low-degree mixed-characteristic weight-monodromy (`i ≤ 2`, Rapoport–Zink / Saito degrees). -/
def H1 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K),
    CharZero K →
    ‖(D.p : K)‖ < 1 →
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 →
    ∀ (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ i : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p → i ≤ 2 →
    (∀ ρ : Galois K →* (Coordinates ℓ 0 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 0),
      HasPureMonodromy D ℓ i 0 ρ) →
    HasGeometricPureMonodromy D f ℓ i

/-- Higher-degree mixed-characteristic weight-monodromy (`3 ≤ i`, open Deligne regime). -/
def H2 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K),
    CharZero K →
    ‖(D.p : K)‖ < 1 →
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 →
    ∀ (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ i : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p → 3 ≤ i →
    (∀ ρ : Galois K →* (Coordinates ℓ 0 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 0),
      HasPureMonodromy D ℓ i 0 ρ) →
    HasGeometricPureMonodromy D f ℓ i

theorem main : H1 → H2 → OMA.R_wp_weight_monodromy_conjecture_R1.H2 := by
  intro hLow hHigh K _ _ D hch0 hp hpow X f hsm hpr ℓ i _ hℓ hzero
  by_cases hi : i ≤ 2
  · exact hLow K D hch0 hp hpow X f hsm hpr ℓ i hℓ hi hzero
  · exact hHigh K D hch0 hp hpow X f hsm hpr ℓ i hℓ (by omega) hzero

end OMA.R_wp_weight_monodromy_conjecture_R1_H2_R1
