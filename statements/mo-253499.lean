import Mathlib

/-!
Source: https://mathoverflow.net/questions/253499
Credit: @Kay0k1

Topological isotopy extension for arbitrary graphs over a real coordinate. A continuous family of vertical shears extends the graph motion, with jointly continuous inverses. No general smooth extension theorem.
-/

namespace OMA.S_mo_253499

theorem main :
  ∀ (f : ℝ → ℝ → ℝ), Continuous (fun z : ℝ × ℝ => f z.1 z.2) →
    ∃ F G : ℝ → ℝ × ℝ → ℝ × ℝ,
      Continuous (fun z : ℝ × ℝ × ℝ => F z.1 z.2) ∧
      Continuous (fun z : ℝ × ℝ × ℝ => G z.1 z.2) ∧
      (∀ t z, G t (F t z) = z ∧ F t (G t z) = z) ∧
      (∀ z, F 0 z = z) ∧ ∀ t x, F t (x, f 0 x) = (x, f t x) := by
  sorry

end OMA.S_mo_253499
