import Mathlib

namespace OMA.S_mo_373813

/-- A combinatorial pants decomposition of a closed orientable surface of genus `g`:
`numPants` pairs of pants (each with 3 boundary cuffs and Euler characteristic `-1`)
glued in pairs along `numCurves` disjoint simple closed curves (each with Euler
characteristic `0`). -/
structure PantsDecomposition (g : ℕ) where
  numPants : ℕ
  numCurves : ℕ
  cuffPairing : 2 * numCurves = 3 * numPants
  eulerChar : (2 : ℤ) - 2 * (g : ℤ) = -(numPants : ℤ)

/-- Real dimension of the Fenchel-Nielsen parameter space `(ℝ_{>0} × ℝ)^{numCurves}`
associated to a pants decomposition (one length and one twist parameter per curve). -/
def fenchelNielsenRealDim {g : ℕ} (d : PantsDecomposition g) : ℕ :=
  2 * d.numCurves

/-- Riemann's formula for the complex dimension of the moduli space `M_g` for `g ≥ 2`. -/
def moduliComplexDim (g : ℕ) : ℕ :=
  3 * g - 3

/-- For every closed orientable surface of genus `g ≥ 2`, any pants decomposition has
`2g - 2` pairs of pants and `3g - 3` curves, and the real dimension of the associated
Fenchel-Nielsen coordinates equals twice the complex dimension `3g - 3` of `M_g`. -/
theorem main :
    ∀ (g : ℕ), 2 ≤ g → ∀ (d : PantsDecomposition g),
      d.numPants = 2 * g - 2 ∧
      d.numCurves = 3 * g - 3 ∧
      fenchelNielsenRealDim d = 2 * moduliComplexDim g := by
  sorry

end OMA.S_mo_373813
