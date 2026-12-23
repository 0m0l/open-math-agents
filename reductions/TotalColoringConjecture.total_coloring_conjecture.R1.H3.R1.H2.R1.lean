import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1
import Mathlib.Tactic

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1 of regular TCC (Δ ≥ 6)
-- Credit: @zxcipo753

/-!
# Degree and subcubic-core split for regular graphs of degree `Δ ≥ 6`

Splits `TotalColoringConjecture.R1.H3.R1.H2` (`Δ`-regular graphs on `Fin n` with `6 ≤ Δ`) into:

* `H1`: 6-regular graphs (`Δ = 6`).
* `H2`: 7-regular graphs (`Δ = 7`).
* `H3`: `Δ`-regular graphs (`8 ≤ Δ`) possessing an independent set whose complement has maximum
  degree at most three.
* `H4`: remaining `Δ`-regular graphs (`8 ≤ Δ`) without such an independent set.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1

open SimpleGraph

/-- Total 8-colourability for finite 6-regular simple graphs on `Fin n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, G.degree v = 6) → G.totalChromaticNumber ≤ 8

/-- Total 9-colourability for finite 7-regular simple graphs on `Fin n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, G.degree v = 7) → G.totalChromaticNumber ≤ 9

/-- Regular graphs of degree at least eight with an independent set leaving a subcubic core. -/
def H3 : Prop :=
  ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    8 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) →
    (∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ v : Fin n, v ∉ I → (G.neighborFinset v \ I).card ≤ 3) →
    G.totalChromaticNumber ≤ Δ + 2

/-- Regular graphs of degree at least eight with no independent set leaving a subcubic core. -/
def H4 : Prop :=
  ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    8 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) →
    (¬ ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ v : Fin n, v ∉ I → (G.neighborFinset v \ I).card ≤ 3) →
    G.totalChromaticNumber ≤ Δ + 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n Δ G _ hΔ hreg
  by_cases h6 : Δ = 6
  · subst h6
    exact h1 n G hreg
  · by_cases h7 : Δ = 7
    · subst h7
      exact h2 n G hreg
    · have h8 : 8 ≤ Δ := by omega
      by_cases hcore : ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
          ∀ v : Fin n, v ∉ I → (G.neighborFinset v \ I).card ≤ 3
      · exact h3 n Δ G h8 hreg hcore
      · exact h4 n Δ G h8 hreg hcore

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1
