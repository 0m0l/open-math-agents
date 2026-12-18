import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H2_R1

open Filter Finset
open scoped BigOperators

/-- A large three-fold derivative spectrum forces additive energy on average over pairs of shifts. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (θ : ℝ),
    (∀ x : ZMod p, |f x| ≤ 1) → 0 ≤ θ →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    ∀ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      (p : ℝ) ^ 5 * θ ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      θ ^ 4 * (p : ℝ) ^ 5 ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ h₂ r.1 + ξ h₁ h₂ r.2.1 = ξ h₁ h₂ r.2.2.1 + ξ h₁ h₂ r.2.2.2)).card : ℕ) : ℝ)

/-- Six-term progression existence given the spectrum and the energy of the same phase slices. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
        (p : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        ((α ^ 6 / 12) ^ 32) ^ 4 * (p : ℝ) ^ 5 ≤
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ h₂ r.1 + ξ h₁ h₂ r.2.1 = ξ h₁ h₂ r.2.2.1 + ξ h₁ h₂ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E

lemma balanced_abs_le_one' {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3.H2 := by
  intro h1 h2
  obtain ⟨A, c, hA, hc, hev⟩ := h2
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with p hp
  intro _ E α f g1 g2 g3 hdense hspec
  obtain ⟨ξ, hcorr⟩ := hspec
  have hθ : (0 : ℝ) ≤ (α ^ 6 / 12) ^ 32 := Even.pow_nonneg (by decide) _
  exact hp E hdense ⟨ξ, hcorr,
    h1 p f _ (fun x => balanced_abs_le_one' E x) hθ ξ hcorr⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H2_R1
