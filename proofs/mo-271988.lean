import OMAStatements.S_mo_271988
import Mathlib

namespace OMA_H_S
open Matrix Filter Topology OMA.S_mo_271988

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma key (ρ : SpecialLinearGroup (Fin 2) ℝ →* (H ≃ₗᵢ[ℂ] H))
    (hc : ∀ v : H, Continuous fun g => ρ g v) (v : H) (g : SpecialLinearGroup (Fin 2) ℝ)
    (a b : ℕ → SpecialLinearGroup (Fin 2) ℝ)
    (ha : ∀ n, ρ (a n) v = v) (hb : ∀ n, ρ (b n) v = v)
    (h : Tendsto (fun n => a n * g * b n) atTop (𝓝 1)) : ρ g v = v := by
  have h1 : Tendsto (fun n => ρ (a n * g * b n) v) atTop (𝓝 v) := by
    have := ((hc v).tendsto 1).comp h
    simpa [Function.comp_def] using this
  have h2 : ∀ n, ‖ρ (a n * g * b n) v - v‖ = ‖ρ g v - v‖ := by
    intro n
    have e : ρ (a n * g * b n) v = ρ (a n) (ρ g v) := by
      simp [map_mul, hb n]
    rw [e]
    conv_lhs => arg 1; arg 2; rw [← ha n]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have h3 := (h1.sub_const v).norm
  simp only [h2, sub_self, norm_zero] at h3
  have h4 := tendsto_nhds_unique tendsto_const_nhds h3
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

end OMA_H_S

open Matrix Filter Topology OMA.S_mo_271988 in
theorem OMA.solution : type_of% @OMA.S_mo_271988.main := by
  intro H _ _ ρ hc v hv s
  have he : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => s * Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    simpa using he.const_mul s
  constructor
  · apply OMA_H_S.key ρ hc v _ (fun n : ℕ => geo (-(n:ℝ))) (fun n : ℕ => geo ((n:ℝ))) (fun n => hv _) (fun n => hv _)
    have e : ∀ n : ℕ, geo (-(n:ℝ)) * horoPlus s * geo ((n:ℝ)) = horoPlus (s * Real.exp (-(n:ℝ))) := by
      intro n
      apply Subtype.ext
      show (!![Real.exp ((-(n:ℝ))/2), 0; 0, Real.exp (-((-(n:ℝ))/2))] * !![1, s; 0, 1] * !![Real.exp (((n:ℝ))/2), 0; 0, Real.exp (-(((n:ℝ))/2))] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, s * Real.exp (-(n:ℝ)); 0, 1]
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      have a1 : Real.exp (-(n:ℝ)/2) * Real.exp ((n:ℝ)/2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      have a2 : Real.exp (-(-(n:ℝ)/2)) * Real.exp (-((n:ℝ)/2)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      have a3 : Real.exp ((n:ℝ)/2) * Real.exp (-(n:ℝ)/2) = 1 := by
        rw [mul_comm]; exact a1
      have a4 : Real.exp (-((n:ℝ)/2)) * Real.exp (-(-(n:ℝ)/2)) = 1 := by
        rw [mul_comm]; exact a2
      have b1 : Real.exp (-(n:ℝ)/2) * s * Real.exp (-((n:ℝ)/2)) = s * Real.exp (-(n:ℝ)) := by
        rw [mul_comm _ s, mul_assoc, ← Real.exp_add]; congr 2; ring
      have b2 : Real.exp (-((n:ℝ)/2)) * s * Real.exp (-(n:ℝ)/2) = s * Real.exp (-(n:ℝ)) := by
        rw [mul_comm _ s, mul_assoc, ← Real.exp_add]; congr 2; ring
      congr 1
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, a1, a2, a3, a4, b1, b2]
    simp only [e]
    apply tendsto_subtype_rng.2
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [horoPlus]
    exact hs
  · apply OMA_H_S.key ρ hc v _ (fun n : ℕ => geo ((n:ℝ))) (fun n : ℕ => geo (-(n:ℝ))) (fun n => hv _) (fun n => hv _)
    have e : ∀ n : ℕ, geo ((n:ℝ)) * horoMinus s * geo (-(n:ℝ)) = horoMinus (s * Real.exp (-(n:ℝ))) := by
      intro n
      apply Subtype.ext
      show (!![Real.exp (((n:ℝ))/2), 0; 0, Real.exp (-(((n:ℝ))/2))] * !![1, 0; s, 1] * !![Real.exp ((-(n:ℝ))/2), 0; 0, Real.exp (-((-(n:ℝ))/2))] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; s * Real.exp (-(n:ℝ)), 1]
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      have a1 : Real.exp (-(n:ℝ)/2) * Real.exp ((n:ℝ)/2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      have a2 : Real.exp (-(-(n:ℝ)/2)) * Real.exp (-((n:ℝ)/2)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      have a3 : Real.exp ((n:ℝ)/2) * Real.exp (-(n:ℝ)/2) = 1 := by
        rw [mul_comm]; exact a1
      have a4 : Real.exp (-((n:ℝ)/2)) * Real.exp (-(-(n:ℝ)/2)) = 1 := by
        rw [mul_comm]; exact a2
      have b1 : Real.exp (-(n:ℝ)/2) * s * Real.exp (-((n:ℝ)/2)) = s * Real.exp (-(n:ℝ)) := by
        rw [mul_comm _ s, mul_assoc, ← Real.exp_add]; congr 2; ring
      have b2 : Real.exp (-((n:ℝ)/2)) * s * Real.exp (-(n:ℝ)/2) = s * Real.exp (-(n:ℝ)) := by
        rw [mul_comm _ s, mul_assoc, ← Real.exp_add]; congr 2; ring
      congr 1
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, a1, a2, a3, a4, b1, b2]
    simp only [e]
    apply tendsto_subtype_rng.2
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [horoMinus]
    exact hs
