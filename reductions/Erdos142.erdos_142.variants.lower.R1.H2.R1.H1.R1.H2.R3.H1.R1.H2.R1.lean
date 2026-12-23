import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1

open Finset Real Filter BigOperators

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p → ZMod p) (η : ℝ),
    (∀ x : ZMod p, |f x| ≤ 1) → 0 ≤ η →
    let M (h₁ h₂ : ZMod p) : ℝ := ‖∑ x : ZMod p,
        ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
    (p : ℝ)^4 * η ≤ ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, M h₁ h₂ →
    ∃ H : Finset (ZMod p × ZMod p), (p : ℝ)^2 * η / 2 ≤ H.card ∧
      (∀ h ∈ H, (p : ℝ)^2 * η / 2 ≤ M h.1 h.2) ∧
      (p : ℝ)^4 * η^4 ≤ ∑ h₁ : ZMod p,
        (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter (fun w ↦
          w.1 + w.2.1 = w.2.2.1 + w.2.2.2 ∧
          ξ h₁ w.1 + ξ h₁ w.2.1 = ξ h₁ w.2.2.1 + ξ h₁ w.2.2.2)).card : ℝ)

def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod p → ZMod p → ZMod p,
        let η := (α ^ 5 / 10) ^ 16
        let M (h₁ h₂ : ZMod p) : ℝ := ‖∑ x : ZMod p,
          ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
        ∃ H : Finset (ZMod p × ZMod p), (p : ℝ)^2 * η / 2 ≤ H.card ∧
          (∀ h ∈ H, (p : ℝ)^2 * η / 2 ≤ M h.1 h.2) ∧
          (p : ℝ)^4 * η^4 ≤ ∑ h₁ : ZMod p,
            (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter (fun w ↦
              w.1 + w.2.1 = w.2.2.1 + w.2.2.2 ∧
              ξ h₁ w.1 + ξ h₁ w.2.1 = ξ h₁ w.2.2.1 + ξ h₁ w.2.2.2)).card : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H1_R1.H2 := by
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

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1
