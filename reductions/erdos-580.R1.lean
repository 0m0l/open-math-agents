import OMAStatements.S_erdos_580

/-!
# Diameter-Regime Reduction for Erdős Problem #580 (Loebl's Conjecture)

Splits Erdős Problem #580 (the `(n/2, n/2, n/2)` case of the Loebl–Komlós–Sós conjecture)
by the diameter of the tree `T`:
1. `H1`: all trees `T` of diameter at most `5` (`∀ u v, T.dist u v ≤ 5`), proved unconditionally
   for all `n` via Piguet and Stein (2008, `arXiv:0712.3382`, *Electron. J. Combin.* 15, #R106).
2. `H2`: the remaining open regime of trees of diameter at least `6` (`∃ u v, 6 ≤ T.dist u v`).
-/

namespace OMA.R_erdos_580_R1

open OMA.S_erdos_580

/-- Erdős Problem #580 restricted to trees of diameter at most `5` (proved for all `n` by
Piguet–Stein, 2008). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
    ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
    ∀ (T : SimpleGraph (Fin m)), T.IsTree → (∀ u v : Fin m, T.dist u v ≤ 5) → T.IsContained G

/-- Remaining open regime of Erdős Problem #580: trees of diameter at least `6`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
    ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
    ∀ (T : SimpleGraph (Fin m)), T.IsTree → (∃ u v : Fin m, 6 ≤ T.dist u v) → T.IsContained G

theorem main : H1 → H2 → type_of% @OMA.S_erdos_580.main := by
  intro h1 h2 n G hG m hm T hT
  by_cases hdiam : ∀ u v : Fin m, T.dist u v ≤ 5
  · exact h1 n G hG m hm T hT hdiam
  · push Not at hdiam
    obtain ⟨u, v, huv⟩ := hdiam
    exact h2 n G hG m hm T hT ⟨u, v, by omega⟩

end OMA.R_erdos_580_R1
