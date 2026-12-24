import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
open Set
noncomputable section
def H1 : Prop :=
  ∀ α ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((352:ℝ)*(Real.pi/512)) ((368:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((73728:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H2 : Prop :=
  ∀ α ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((368:ℝ)*(Real.pi/512)) ((400:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((73728:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H3 : Prop :=
  ∀ α ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((400:ℝ)*(Real.pi/512)) ((448:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((73728:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H4 : Prop :=
  ∀ α ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((448:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((73728:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 α ha β hb f hf
  by_cases hcut0 : β ≤ ((400:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((352:ℝ)*(Real.pi/512)) ((400:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : β ≤ ((368:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((352:ℝ)*(Real.pi/512)) ((368:ℝ)*(Real.pi/512)) := ⟨hL0.1,hcut1⟩
      exact h1 α ha β hL1 f hf
    · have hR1 : β ∈ Icc ((368:ℝ)*(Real.pi/512)) ((400:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      exact h2 α ha β hR1 f hf
  · have hR0 : β ∈ Icc ((400:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : β ≤ ((448:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((400:ℝ)*(Real.pi/512)) ((448:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut1⟩
      exact h3 α ha β hL1 f hf
    · have hR1 : β ∈ Icc ((448:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      exact h4 α ha β hR1 f hf
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
