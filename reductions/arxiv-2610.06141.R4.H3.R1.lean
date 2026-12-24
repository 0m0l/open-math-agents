import OMAReductions.R_arxiv_2610_06141_R4
import Mathlib

namespace OMA.R_arxiv_2610_06141_R4_H3_R1

open Finset OMA.S_arxiv_2610_06141

private def packed {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (c : ℝ) : Prop :=
  ∃ x : Fin (Module.finrank ℝ V) → V, (∀ i, ‖x i‖ = 1) ∧
    ∀ j : Fin N, ∑ i, max (|(x i : Fin N → ℝ) j| - (1-c)) 0 ≤ c

/-- Existence of a minimizing projection, including the norm lower bound. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ →
    1 ≤ projectionConstant V ∧
    ∃ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P v.val = v) ∧ ‖P‖ ≤ projectionConstant V

/-- Attainment of the best clipping parameter starting with an arbitrary seed. -/
def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)) (b : ℝ), b ≤ 1 → packed V b →
    ∃ c : ℝ, b ≤ c ∧ c ≤ 1 ∧ packed V c ∧
      ∀ a : ℝ, a ≤ 1 → packed V a → a ≤ c

/-- Simultaneous excess bound at level fourteen fifteenths. -/
def H3 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ → packed V (1/15)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2610_06141_R4.H3 := by
  intro proj best seed N V hv
  obtain ⟨hl,P,hP,nP⟩ := proj N V hv
  obtain ⟨c,lo,hi,x,opt⟩ := best N V (1/15) (by norm_num) (seed N V hv)
  exact ⟨hl,⟨P,hP,nP⟩,c,lo,hi,x,fun a ha h => opt a ha h⟩

end OMA.R_arxiv_2610_06141_R4_H3_R1
