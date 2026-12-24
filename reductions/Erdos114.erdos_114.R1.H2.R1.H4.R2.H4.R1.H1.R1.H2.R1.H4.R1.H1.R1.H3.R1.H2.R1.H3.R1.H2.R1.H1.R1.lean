import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Set Metric Filter
open scoped ENNReal Topology
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    (∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), Integrable (fun h => (9:ℝ)-N q Jr θ h)) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, (9:ℝ)-N q Jr θ h) (Ioo (0:ℝ) Real.pi) ∧
    D (fun θ h => ((9:ℝ) - N q Jr θ h)) = (limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R - (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^9)) (R^9)))).toReal)) + (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-3:ℝ) 3))).toReal

def H2 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum +
      ((Q - C (-r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum -
      2*r^((9:ℝ)⁻¹-1)
    let L : ℂ[X] → ℝ := fun q => (limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R - (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^9)) (R^9)))).toReal)) + (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-3:ℝ) 3))).toReal
    L (B 0) - L (B (Complex.I*(τ:ℂ))) = (∫ r in Ioi (3:ℝ), S (B (Complex.I*(τ:ℂ))) r) - (∫ r in Ioi (3:ℝ), S (B 0) r)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 τ B hτ ht hF hder hcv
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hb : Complex.I*(τ:ℂ) ∈ ball 0 1 := by
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    linarith
  obtain ⟨hpi,hpo,hpe⟩ := h1 (B 0) (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2
  obtain ⟨hqi,hqo,hqe⟩ := h1 (B (Complex.I*(τ:ℂ))) (hF _ hb).1 (hF _ hb).2.1 (hF _ hb).2.2
  have htail := h2 τ B hτ ht hF hder hcv
  dsimp only at hpi hpo hpe hqi hqo hqe htail ⊢
  let N := fun (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | Q.eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
  let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
  have heq : (fun θ : ℝ => ∫ h : ℝ, N (B (Complex.I*(τ:ℂ))) Jr θ h - N (B 0) Jr θ h) =ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)]
      (fun θ : ℝ => (∫ h : ℝ, (9:ℝ) - N (B 0) Jr θ h) - (∫ h : ℝ, (9:ℝ) - N (B (Complex.I*(τ:ℂ))) Jr θ h)) := by
    filter_upwards [hpi,hqi] with θ hp hq
    change Integrable (fun h : ℝ => (9:ℝ)-N (B 0) Jr θ h) at hp
    change Integrable (fun h : ℝ => (9:ℝ)-N (B (Complex.I*(τ:ℂ))) Jr θ h) at hq
    rw [← integral_sub hp hq]
    apply integral_congr_ae
    filter_upwards with h
    ring
  rw [integral_congr_ae heq,integral_sub hpo hqo,mul_sub,hpe,hqe]
  exact htail
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
