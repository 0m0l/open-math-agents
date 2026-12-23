import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Set Filter
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → 
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h))
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    D (fun θ h => N (P 1) (Mb '' Ib) θ h - N F Ib θ h) =
      (∫ r in Set.Icc (-3 : ℝ) 3, S (P 1) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S F (r : ℂ))


def H2 : Prop :=
  ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ 1/790 →
    F.Monic → F.natDegree = 8 → F.coeff (8 - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = 8 ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫ r in Set.Icc (-3 : ℝ) 3, S (P 1) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S F (r : ℂ)) - ((∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (r : ℂ))) ≤ (1/8:ℝ)


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro hc hb τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨hFi,hFo,hFe⟩ := hc 8 (by decide) τ F P hτ hFm hFd hFc hFre hP0 hflow
  let Q : ℂ[X] := X^8
  have hQ : Q.Monic := monic_X_pow 8
  have hQd : Q.natDegree = 8 := by simp [Q]
  have hQc : Q.coeff (8-1) = 0 := by norm_num [Q, coeff_X_pow]
  have hQcv (z : ℂ) (hz : Q.derivative.IsRoot z) : (Q.eval z).im = 0 ∧ |(Q.eval z).re| ≤ 1 := by
    have hz0 : z = 0 := by norm_num [Q, IsRoot.def, derivative_X_pow] at hz; exact hz
    simp [Q,hz0]
  have hrem : Q^2 % Q.derivative = 0 := by
    apply (EuclideanDomain.mod_eq_zero).2
    refine ⟨C (8:ℂ)⁻¹ * X^9, ?_⟩
    norm_num [Q, derivative_X_pow, pow_mul, ← mul_assoc]
    rw [mul_assoc, ← C_mul]
    norm_num <;> ring
  have hflowQ : ∀ s ∈ Icc (0:ℝ) 1, Q.Monic ∧ Q.natDegree = 8 ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => Q.coeff k)
        (Complex.I * (τ : ℂ) * (Q ^ 2 % Q.derivative).coeff k) (Icc 0 1) s := by
    intro s hs
    refine ⟨hQ,hQd,fun k => ?_⟩
    simpa [hrem] using (hasDerivWithinAt_const s (Icc (0:ℝ) 1) (Q.coeff k))
  obtain ⟨hQi,hQo,hQe⟩ := hc 8 (by decide) τ Q (fun _ => Q) hτ hQ hQd hQc hQcv rfl hflowQ
  have hbound := hb τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only at hFi hFo hFe hQi hQo hQe hbound ⊢
  let N := (fun (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ))
  let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
  let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
  have heq : (fun θ : ℝ => ∫ h : ℝ, N Q Ib θ h - N F Ib θ h - N Q (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) =ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)]
      (fun θ : ℝ => (∫ h : ℝ, N (P 1) (Mb '' Ib) θ h - N F Ib θ h) - (∫ h : ℝ, N Q (Mb '' Ib) θ h - N Q Ib θ h)) := by
    filter_upwards [hFi,hQi] with θ hθF hθQ
    change Integrable (fun h : ℝ => N (P 1) (Mb '' Ib) θ h - N F Ib θ h) at hθF
    change Integrable (fun h : ℝ => N Q (Mb '' Ib) θ h - N Q Ib θ h) at hθQ
    rw [← integral_sub hθF hθQ]
    apply integral_congr_ae
    filter_upwards with h
    ring
  change (1/2:ℝ) * (∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, N Q Ib θ h - N F Ib θ h - N Q (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) ≤ _
  rw [integral_congr_ae heq, integral_sub hFo hQo, mul_sub, hFe, hQe]
  simpa [Q] using hbound
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
