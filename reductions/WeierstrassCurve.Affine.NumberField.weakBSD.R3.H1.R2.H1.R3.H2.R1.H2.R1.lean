import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2.R1.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Stratifies compact-set L-function property by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (C : Set ℂ),
    Module.finrank ℚ K = 1 →
 C ⊆ {s : ℂ | 1 / 2 < s.re} → IsCompact C →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ s ∈ C,
        ‖(∑ j ∈ Finset.range n,
            Complex.exp (-(j : ℂ) / ((n : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j) -
          (∑ j ∈ Finset.range m,
            Complex.exp (-(j : ℂ) / ((m : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j)‖ ≤ ε

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (C : Set ℂ),
    Module.finrank ℚ K = 2 →
 C ⊆ {s : ℂ | 1 / 2 < s.re} → IsCompact C →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ s ∈ C,
        ‖(∑ j ∈ Finset.range n,
            Complex.exp (-(j : ℂ) / ((n : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j) -
          (∑ j ∈ Finset.range m,
            Complex.exp (-(j : ℂ) / ((m : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j)‖ ≤ ε

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (C : Set ℂ),
    3 ≤ Module.finrank ℚ K →
 C ⊆ {s : ℂ | 1 / 2 < s.re} → IsCompact C →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ s ∈ C,
        ‖(∑ j ∈ Finset.range n,
            Complex.exp (-(j : ℂ) / ((n : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j) -
          (∑ j ∈ Finset.range m,
            Complex.exp (-(j : ℂ) / ((m : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j)‖ ≤ ε

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ C
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E C hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E C hd2
  exact h3 K E C (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1
