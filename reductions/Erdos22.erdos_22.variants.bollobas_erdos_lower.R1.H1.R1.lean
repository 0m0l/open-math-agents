import OMAReductions.R_Erdos22_erdos_22_variants_bollobas_erdos_lower_R1

/-!
# Reduction of the finite Bollobás–Erdős seed to the asymptotic theorem `erdos_22`
Credit: @

Step `H1` of the merged reduction `Erdos22.erdos_22.variants.bollobas_erdos_lower.R1` asks,
for arbitrary `η, δ > 0`, for a single finite `C₄`-free graph with independence at most
`δ m` and at least `(1/8 − η) m²` edges.  The solved asymptotic theorem `erdos_22` gives,
for every `ε > 0` and eventually all `n`, such a graph with independence at most `ε n` and
at least `n²/8` edges.  Taking `ε = δ` and a large `n` produces the finite seed.

`H1` is the asymptotic theorem `erdos_22`, `H2` its finite-seed consequence.
-/

open Filter SimpleGraph
open scoped Classical

namespace OMA.R_Erdos22_erdos_22_variants_bollobas_erdos_lower_R1_H1_R1

/-- The solved asymptotic theorem `erdos_22`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop,
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ ε * n ∧ (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card

/-- A large asymptotic witness is the finite seed for arbitrary `η, δ`. -/
def H2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop,
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ ε * n ∧ (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card) →
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ m : ℕ, 0 < m ∧ ∃ G : SimpleGraph (Fin m),
    G.CliqueFree 4 ∧ (G.indepNum : ℝ) ≤ δ * m ∧
      (1 / 8 - η) * (m : ℝ) ^ 2 ≤ G.edgeFinset.card

theorem main : H1 → H2 →
    OMA.R_Erdos22_erdos_22_variants_bollobas_erdos_lower_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos22_erdos_22_variants_bollobas_erdos_lower_R1_H1_R1
