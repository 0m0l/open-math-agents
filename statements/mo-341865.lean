import Mathlib

/-!
# Diameter of finite rational matrix groups

Source: https://mathoverflow.net/questions/341865
Credit: @shingokmg

The question asks for an improvement on either of two exponential bounds. We interpret an
improvement as a change in the asymptotic scale of the exponent: an upper exponent
(o(n\log n)), or a lower exponent growing faster than every constant multiple of
(\sqrt{n\log n}). Writing the bounds with `Real.exp` absorbs the base 2 into the constants.
-/

namespace OMA.S_mo_341865

open Filter
open scoped Pointwise

/-- The least bound on positive word length in the generators, including the empty word. -/
noncomputable def directedDiameter {G : Type*} [Group G] (S : Set G) : ℕ :=
  sInf {k : ℕ | (⋃ i ∈ Set.Iic k, S ^ i) = (Subgroup.closure S : Set G)}

/-- The largest directed diameter among finite subgroups and their generating sets. -/
noncomputable def rationalDiameter (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set (Matrix.GeneralLinearGroup (Fin n) ℚ),
    (Subgroup.closure S : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)).Finite ∧
    k = directedDiameter S}

theorem main :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (rationalDiameter n : ℝ) ≤ Real.exp (ε * n * Real.log n)) ∨
    (∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
      Real.exp (C * Real.sqrt (n * Real.log n)) ≤ (rationalDiameter n : ℝ)) := by
  sorry

end OMA.S_mo_341865
