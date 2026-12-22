import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! First moment identity for the ninth exterior coefficient (Zhang
`nonic_exterior_first_moment`). The Taylor series of the exterior multiplier and of
the Jacobian root satisfy the jet equations; the algebraic degree nine identity and
the critical value first moment then give the ninth coefficient. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Polynomial Complex Metric Set Finset

/-- Jet equations for the exterior multiplier and the Jacobian root
(Zhang `exterior_inverse_jet_equations`, degree nine). -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    let G : PowerSeries ℂ := PowerSeries.mk fun k => iteratedDeriv k g 0 / ((Nat.factorial k) : ℂ)
    let U : PowerSeries ℂ := PowerSeries.mk fun k => iteratedDeriv k H 0 / ((Nat.factorial k) : ℂ)
    PowerSeries.coeff 0 G = 1 ∧ PowerSeries.coeff 1 G = 0 ∧ PowerSeries.coeff 0 U = 1 ∧
    (∀ k, PowerSeries.coeff k (U^2) = (1-(k:ℂ))*PowerSeries.coeff k G) ∧
    (∀ k, (∑ j ∈ Finset.range (9+1), q.coeff j *
      (if 9-j ≤ k then PowerSeries.coeff (k-(9-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ))

/-- Degree nine first moment identity for formal jets (Zhang `identity9` with
`exists_critical_value_first_moment`). -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff 8 = 0 →
    ∀ G U : PowerSeries ℂ, PowerSeries.coeff 0 G = 1 → PowerSeries.coeff 1 G = 0 →
    PowerSeries.coeff 0 U = 1 →
    (∀ k, PowerSeries.coeff k (U^2) = (1-(k:ℂ))*PowerSeries.coeff k G) →
    (∀ k, (∑ j ∈ Finset.range (9+1), q.coeff j *
      (if 9-j ≤ k then PowerSeries.coeff (k-(9-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ)) →
    ∃ ζ : Fin 8 → ℂ, (∀ i, q.derivative.IsRoot (ζ i)) ∧
      PowerSeries.coeff 9 U = (∑ i, q.eval (ζ i))/18 +
        (let h : ℕ → ℂ := fun j => PowerSeries.coeff j U
         (h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) - (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) -
           (h 3)^3/3 + (h 2)^3*(h 3))

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hjet hid q hq hd hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := hjet q hq hd hc g H hg0 hga hg hH0 hHa hH
  have hc8 : q.coeff 8 = 0 := hc
  obtain ⟨ζ,hζ,ht⟩ := hid q hq hd hc8 _ _ g0 g1 u0 hsqrt he
  refine ⟨ζ,hζ,?_⟩
  simpa only [PowerSeries.coeff_mk] using ht

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
