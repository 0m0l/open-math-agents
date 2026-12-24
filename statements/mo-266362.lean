import Mathlib

/-!
# Why the oscillatory term of a trace formula matters: the circle

Source: https://mathoverflow.net/questions/266362
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks how to read the Gutzwiller trace formula, where the periodic orbit term is of lower order than the Weyl term. Scope: main works out the exactly solvable model, the circle with spectrum the integers. The counting function is N(E) = 2 floor(E) + 1, the Weyl term is 2 E, and the remainder osc is bounded, never decays, is periodic with the period dual to the length of the closed orbit, and it equals 1 exactly at the eigenvalues. So the smooth leading term carries no information on individual eigenvalues and the lower order oscillatory term carries all of it. The semiclassical formula on general manifolds is not formalized.
-/

namespace OMA.S_mo_266362

/-- Counting function of the spectrum of -i d/dx on the circle of length 2 pi: the integers,
counted by absolute value. -/
noncomputable def N (E : ℝ) : ℕ := Set.ncard {n : ℤ | |(n : ℝ)| ≤ E}

/-- Counting function minus its Weyl term 2 E. -/
noncomputable def osc (E : ℝ) : ℝ := (N E : ℝ) - 2 * E

theorem main :
    (∀ E : ℝ, 0 ≤ E → (N E : ℝ) = 2 * ⌊E⌋ + 1) ∧
    (∀ E : ℝ, 0 ≤ E → -1 < osc E ∧ osc E ≤ 1) ∧
    (∀ E : ℝ, 0 ≤ E → osc (E + 1) = osc E) ∧
    (∀ E : ℝ, 0 ≤ E → (osc E = 1 ↔ ∃ n : ℤ, (n : ℝ) = E)) := by
  sorry

end OMA.S_mo_266362
