import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Extend the real coefficient trajectory and isolate the octic complex-flow estimate. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 ≤ τ → τ < 1 →
    F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    ∃ Fβ : ℂ → ℂ[X], Fβ 0 = F ∧ Fβ (Complex.I * (τ : ℂ)) = P 1 ∧
    (∀ β ∈ Metric.ball (0:ℂ) 1, (Fβ β).Monic ∧ (Fβ β).natDegree = n ∧ (Fβ β).coeff (n-1) = 0) ∧
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (Fβ t).coeff j)
      (((Fβ β)^2 % (Fβ β).derivative).coeff j) β)

/-- The complex-flow comparison, after identifying the endpoint of the real trajectory. -/
def H2 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/790 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 8 ∧ (B β).coeff (8-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫ r in Set.Icc (-3 : ℝ) 3, S ((B (Complex.I*(τ:ℂ)))) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S (B 0) (r : ℂ)) - ((∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (r : ℂ))) ≤ ((τ*3/Real.sqrt (1-(τ*3)^2)) + (τ*3/Real.sqrt (1-(τ*3)^2))^2) * ((2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) * (3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ))) + (1+(1/8:ℝ))*τ^2*(3:ℝ)^(2+(1/8:ℝ))/(2+(1/8:ℝ))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 τ F P hτ hs hF hd hc hcv hP0 hP
  have ht : τ < 1 := by linarith
  have hcv' (x : ℂ) (hx : F.derivative.IsRoot x) : ‖F.eval x‖ ≤ 1 := by
    obtain ⟨hi,hr⟩ := hcv x hx
    have he : F.eval x = ((F.eval x).re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hen := congrArg norm he
    rw [Complex.norm_real,Real.norm_eq_abs] at hen
    exact hen.le.trans hr
  obtain ⟨B,hB0,hB1,hB,hdB⟩ := h1 8 (by omega) τ F P hτ.le ht hF hd hc hcv' hP0 hP
  have hcB : ∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1 := by rw [hB0]; exact hcv
  have hh := h2 τ B hτ hs hB hdB hcB
  dsimp only at hh ⊢
  rw [hB0,hB1] at hh
  exact hh

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
