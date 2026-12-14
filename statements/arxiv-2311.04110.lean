import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMA.S_arxiv_2311_04110

-- Section 2.4: the cubic equation for theta in the Hilbert class field example.
theorem main : ∀ (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 7),
    let θ := ζ + ζ⁻¹
    θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0 := by
  sorry

end OMA.S_arxiv_2311_04110
