import OMAStatements.S_arxiv_2610_06141
import Mathlib

namespace OMA.R_arxiv_2610_06141_R4

open Finset OMA.S_arxiv_2610_06141

private def packed {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (c : ℝ) : Prop :=
  ∃ x : Fin (Module.finrank ℝ V) → V, (∀ i, ‖x i‖ = 1) ∧
    ∀ j : Fin N, ∑ i, max (|(x i : Fin N → ℝ) j| - (1-c)) 0 ≤ c

/-- Clip at a variable level before projecting. The columns have simultaneous
row sum control and individually large norms, even below the invertibility threshold. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)) (c L : ℝ),
    0 < c → c ≤ 1 → 1 ≤ L → packed V c →
    ∀ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P v.val = v) → ‖P‖ ≤ L →
      ∃ y : Fin (Module.finrank ℝ V) → V,
        (∀ i, L - (L-1)/c ≤ ‖y i‖) ∧
        ∀ j : Fin N, ∑ i, |(y i : Fin N → ℝ) j| ≤ L

/-- Normalize the columns to improve the packing parameter.
Once the peaks dominate their rows, also bound the distortion. -/
def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)) (b L : ℝ),
    0 < b → b ≤ L → L < 2*b →
    ∀ y : Fin (Module.finrank ℝ V) → V,
      (∀ i, b ≤ ‖y i‖) → (∀ j : Fin N, ∑ i, |(y i : Fin N → ℝ) j| ≤ L) →
      packed V (2 - L/b) ∧ distanceToSupSpace V ≤ L / (2*b-L)

/-- The initial geometric bound and finite-dimensional extrema. -/
def H3 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ →
    1 ≤ projectionConstant V ∧
    (∃ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P v.val = v) ∧ ‖P‖ ≤ projectionConstant V) ∧
    ∃ c : ℝ, 1/15 ≤ c ∧ c ≤ 1 ∧ packed V c ∧
      ∀ a : ℝ, a ≤ 1 → packed V a → a ≤ c

/-- Remaining range when even the optimal simultaneous packing falls short. -/
def H4 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ →
    ∀ c : ℝ, 1/15 ≤ c → c < 1/2 → packed V c →
    (∀ a : ℝ, a ≤ 1 → packed V a → a ≤ c) →
    let L := projectionConstant V
    435/421 ≤ L → L < 4/3 →
    c*(1-c) ≤ (L-1)*(1+(1-c)^2) →
    distanceToSupSpace V ≤ L/(4-3*L)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2610_06141.main := by
  intro clip improve start rest N V ne
  dsimp only
  intro lt
  let L := projectionConstant V
  change L < 4/3 at lt
  obtain ⟨hl,⟨P,hP,nP⟩,c,low,high,x,opt⟩ := start N V ne
  change 1 ≤ L at hl
  have hc : 0 < c := by linarith
  obtain ⟨y,hy,row⟩ := clip N V c L hc high hl x P hP nP
  let b := L - (L-1)/c
  have eq : c*b = c*L - (L-1) := by unfold b; field_simp
  have ub : b ≤ L := sub_le_self _ (div_nonneg (by linarith) hc.le)
  by_cases big : 1/2 ≤ c
  · have good : 2-L ≤ b := by
      unfold b
      have z : (L-1)/c ≤ 2*(L-1) := (div_le_iff₀ hc).mpr (by nlinarith)
      linarith
    have d := (improve N V b L (by linarith) ub (by linarith) y hy row).2
    exact d.trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
  · have le : c*b*(2-c) ≤ c*L := by
      by_cases good : L < 2*b
      · have u := (improve N V b L (by linarith) ub good y hy row).1
        have bp : 0 < b := by linarith
        have t := opt (2-L/b) (by rw [sub_le_comm,le_div_iff₀ bp]; linarith) u
        have z : (2-c)*b ≤ L := (le_div_iff₀ bp).mp (by linarith)
        nlinarith only [mul_le_mul_of_nonneg_left z hc.le]
      · have z : b*(2-c) ≤ L := by
          have := mul_le_mul_of_nonneg_right (le_of_not_gt good)
            (by linarith : 0 ≤ 2-c)
          nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left z hc.le]
    rw [eq] at le
    have crit : c*(1-c) ≤ (L-1)*(1+(1-c)^2) := by linarith
    have base : 14/225 ≤ c*(1-c) := by nlinarith
    have top : 1+(1-c)^2 ≤ (421:ℝ)/225 := by nlinarith
    have bound : 435/421 ≤ L := by
      linarith [mul_le_mul_of_nonneg_left top (sub_nonneg.mpr hl)]
    exact rest N V ne c low (lt_of_not_ge big) x opt bound lt crit

end OMA.R_arxiv_2610_06141_R4
