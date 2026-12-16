import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n → Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength p) →
    (∫ z in Erdos114.lemniscate p, (Polynomial.C (1/2:ℂ) * (p^2/p.derivative).derivative).eval z ∂(μH[1] : Measure ℂ)) = 0

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∫ z in Erdos114.lemniscate q, (Polynomial.C (1/2:ℂ) * (q^2/q.derivative).derivative).eval z ∂(μH[1] : Measure ℂ)) = 0 →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∀ T : ℝ, 0 < T → (Erdos114.lemniscateLength q).toReal ≤ 2*Real.pi*(1+T) →
    2*Real.pi*(1+1/T)*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 ≤
        (∫⁻ z in Erdos114.lemniscate q, ENNReal.ofReal
          (‖(Polynomial.C (1/2:ℂ) * (q^2 / q.derivative).derivative).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
          2*Real.pi*(((n:ℝ)+1)/(2*n))^2

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 n hn q hq hd hc hu hm
  exact h2 n hn q hq hd hc hu (h1 n hn q hq hd hc hm)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
