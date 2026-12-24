import Mathlib

/-! # Action of left ℂ_q[SL₂]-crossed modules
Source: https://mathoverflow.net/questions/116080

For the displayed formulas to come from a crossed module, the four operators
must first be the generator actions of a left module. Here that assertion is
expressed using the generator-and-relation presentation of the quantum
coordinate algebra, with `da - q * bc = 1`. The disproof uses only `bc = cb`,
so is independent of the convention for the other relations. -/

namespace OMA.S_mo_116080

abbrev V := Fin 4 → ℂ

def e (i : Fin 4) : V := Pi.single i (1 : ℂ)

theorem main :
    ∀ (q : ℂ), q ≠ 0 → q ≠ 1 → q ≠ -1 →
    ∃ A B C D : Module.End ℂ V,
      let μ := 1 - q⁻¹ ^ 2
      (A (e 0) = q • e 0 + (q * μ ^ 2) • e 3 ∧
        A (e 1) = e 1 ∧ A (e 2) = e 2 ∧ A (e 3) = q⁻¹ • e 3 ∧
        B (e 0) = μ • e 2 ∧ B (e 1) = μ • e 3 ∧
        B (e 2) = 0 ∧ B (e 3) = 0 ∧
        C (e 0) = μ • e 1 ∧ C (e 1) = 0 ∧
        C (e 2) = (q * μ) • e 3 ∧ C (e 3) = 0 ∧
        D (e 0) = q⁻¹ • e 0 ∧ D (e 1) = e 1 ∧
        D (e 2) = e 2 ∧ D (e 3) = q • e 3) ∧
      (A * B = q⁻¹ • (B * A) ∧ A * C = q⁻¹ • (C * A) ∧
        D * B = q • (B * D) ∧ D * C = q • (C * D) ∧
        B * C = C * B ∧ A * D = 1 + q⁻¹ • (B * C) ∧
        D * A = 1 + q • (B * C)) := by
  sorry

end OMA.S_mo_116080
