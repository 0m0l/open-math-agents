import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1

open Finset Real Filter BigOperators

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (ξ : (Fin 2 → ZMod p) → ZMod p) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    let M (h : Fin 2 → ZMod p) : ℝ := ‖∑ x : ZMod p,
        ((∏ τ : Fin 2 → Bool, f (x + ∑ r : Fin 2, if τ r then h r else 0) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
    (p : ℝ)^4 * η ≤ ∑ h, M h →
    ∃ H : Finset (Fin 2 → ZMod p), (p : ℝ)^2 * η / 2 ≤ H.card ∧
      (∀ h ∈ H, (p : ℝ)^2 * η / 2 ≤ M h) ∧
      (p : ℝ)^4 * η^4 ≤ ∑ h₀ : ZMod p,
        (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter (fun w ↦
          w.1 + w.2.1 = w.2.2.1 + w.2.2.2 ∧
          ξ ![h₀, w.1] + ξ ![h₀, w.2.1] = ξ ![h₀, w.2.2.1] + ξ ![h₀, w.2.2.2])).card : ℝ)

def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ S : Finset (ZMod p),
      let α : ℝ := (S.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
      (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (S.card : ℝ) →
      (∃ ξ : (Fin 2 → ZMod p) → ZMod p,
       let η := (α ^ 5 / (2 * (5 : ℝ))) ^ (2 ^ 4)
       let M (h : Fin 2 → ZMod p) : ℝ := ‖∑ x : ZMod p,
        ((∏ τ : Fin 2 → Bool, f (x + ∑ r : Fin 2, if τ r then h r else 0) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
       ∃ H : Finset (Fin 2 → ZMod p), (p : ℝ)^2 * η / 2 ≤ H.card ∧
      (∀ h ∈ H, (p : ℝ)^2 * η / 2 ≤ M h) ∧
      (p : ℝ)^4 * η^4 ≤ ∑ h₀ : ZMod p,
        (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter (fun w ↦
          w.1 + w.2.1 = w.2.2.1 + w.2.2.2 ∧
          ξ ![h₀, w.1] + ξ ![h₀, w.2.1] = ξ ![h₀, w.2.2.1] + ξ ![h₀, w.2.2.2])).card : ℝ)) →
      ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin 5, x + (i.val : ZMod p) * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro extract inc
  obtain ⟨A,c,hA,hc,hstep⟩ := inc
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [hstep] with p hp
  intro inst S α f hd hs
  obtain ⟨ξ,hξ⟩ := hs
  have hP : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα : α ≤ 1 := by
    apply (div_le_one hP).mpr
    exact_mod_cast (show S.card ≤ p by simpa [ZMod.card] using card_le_univ S)
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hf (x : ZMod p) : |f x| ≤ 1 := by
    dsimp only [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  exact hp S hd ⟨ξ, extract p f ξ _ hf (by positivity) hξ⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1
