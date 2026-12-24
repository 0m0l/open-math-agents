import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
open Polynomial Metric Set

/-- Extend the real coefficient trajectory to the holomorphic unit disk flow. -/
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

/-- Laurent coefficients and fibre speed on the exterior of the bounded critical-value disk. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Fβ : ℂ → ℂ[X],
    (∀ β ∈ Metric.ball (0:ℂ) 1, (Fβ β).Monic ∧ (Fβ β).natDegree = n ∧ (Fβ β).coeff (n-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (Fβ t).coeff j)
      (((Fβ β)^2 % (Fβ β).derivative).coeff j) β) →
    (∀ x : ℂ, (Fβ 0).derivative.IsRoot x → ‖(Fβ 0).eval x‖ ≤ 1) →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ h : ℕ → ℂ → ℂ,
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), (Fβ β).Monic ∧ (Fβ β).natDegree = n) ∧
      (∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5))) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ →
        Summable (fun j : ℕ =>
          ‖h (j + 2) β‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))))) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ → ∀ θ : ℝ,
        S (Fβ β) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) β *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2)


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hn hn15 τ F P hτ hs hF hd hc hcv hP0 hP
  have ht : τ < 1 := by
    split at hs
    · linarith
    · have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn
      have hden : (1 : ℝ) < 128 * (n:ℝ)^2 := by nlinarith
      exact hs.trans_lt ((div_lt_one (by positivity)).mpr hden)
  have hcv' (x : ℂ) (hx : F.derivative.IsRoot x) : ‖F.eval x‖ ≤ 1 := by
    obtain ⟨hi,hr⟩ := hcv x hx
    have he : F.eval x = ((F.eval x).re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hen := congrArg norm he
    rw [Complex.norm_real,Real.norm_eq_abs] at hen
    exact hen.le.trans hr
  obtain ⟨B,hB0,hB1,hB,hdB⟩ := h1 n (by omega) τ F P hτ.le ht hF hd hc hcv' hP0 hP
  have hcB : ∀ x : ℂ, (B 0).derivative.IsRoot x → ‖(B 0).eval x‖ ≤ 1 := by rw [hB0]; exact hcv'
  have hh := h2 n (by omega) B hB hdB hcB
  obtain ⟨h,hh⟩ := hh
  exact ⟨B,h,hB0,hB1,hh⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
