import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R3.H2.R1.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Stratifies BSD rank implication by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    let a := fun n : ℕ => (E.LFunction n : ℂ)
    let C (q : Polynomial ℂ) (k : ℕ) := (k.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * ((Polynomial.derivative^[i] q).eval 2) *
        ((-1 : ℂ)^(k-i) * LSeries (LSeries.logMul^[k-i] a) 2)
    let eligible (q : Polynomial ℂ) :=
      ∃ t : ℝ, 1 < t ∧ Summable (fun k : ℕ => C q k * (t : ℂ)^k)
    (∃ p : Polynomial ℂ, p.eval 1 ≠ 0 ∧ eligible p) →
    ∃ q : Polynomial ℂ, eligible q ∧
      ¬ Tendsto (fun n : ℕ => (n : ℂ)^(Module.finrank ℤ E.Point) *
        ∑' k : ℕ, C q k * ((1 + (n : ℂ)⁻¹) - 2)^k) atTop (𝓝 0)

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    let a := fun n : ℕ => (E.LFunction n : ℂ)
    let C (q : Polynomial ℂ) (k : ℕ) := (k.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * ((Polynomial.derivative^[i] q).eval 2) *
        ((-1 : ℂ)^(k-i) * LSeries (LSeries.logMul^[k-i] a) 2)
    let eligible (q : Polynomial ℂ) :=
      ∃ t : ℝ, 1 < t ∧ Summable (fun k : ℕ => C q k * (t : ℂ)^k)
    (∃ p : Polynomial ℂ, p.eval 1 ≠ 0 ∧ eligible p) →
    ∃ q : Polynomial ℂ, eligible q ∧
      ¬ Tendsto (fun n : ℕ => (n : ℂ)^(Module.finrank ℤ E.Point) *
        ∑' k : ℕ, C q k * ((1 + (n : ℂ)⁻¹) - 2)^k) atTop (𝓝 0)

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    let a := fun n : ℕ => (E.LFunction n : ℂ)
    let C (q : Polynomial ℂ) (k : ℕ) := (k.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * ((Polynomial.derivative^[i] q).eval 2) *
        ((-1 : ℂ)^(k-i) * LSeries (LSeries.logMul^[k-i] a) 2)
    let eligible (q : Polynomial ℂ) :=
      ∃ t : ℝ, 1 < t ∧ Summable (fun k : ℕ => C q k * (t : ℂ)^k)
    (∃ p : Polynomial ℂ, p.eval 1 ≠ 0 ∧ eligible p) →
    ∃ q : Polynomial ℂ, eligible q ∧
      ¬ Tendsto (fun n : ℕ => (n : ℂ)^(Module.finrank ℤ E.Point) *
        ∑' k : ℕ, C q k * ((1 + (n : ℂ)⁻¹) - 2)^k) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1_H2_R1
