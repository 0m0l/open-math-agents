import Mathlib

/-!
# Smallest spacing in the real Gaussian ensemble

Source <https://mathoverflow.net/questions/424831>

The upper triangle gives one real coordinate per independent entry of a real
symmetric matrix, with product Lebesgue measure. The density before normalization
is `exp (-N * tr(H ^ 2))` at size `N = n + 2`. The eigenvalues are listed in
decreasing order with multiplicity, so adjacent gaps are nonnegative.

The size of a gap is measured in units of the ensemble mean of the per-matrix
average adjacent gap, implementing the source's mean spacing of one. The common
normalizing constant for the density cancels in the ratio of weighted integrals.
The bounds express the proposed order `N ^ (-1/2)`. Integrability and positivity
ensure that these integrals and the gap normalization are defined.
-/

open Filter MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_424831

abbrev MatrixEntries (n : ℕ) := EuclideanSpace ℝ {ij : Fin n × Fin n // ij.1 ≤ ij.2}

def symmetricMatrix {n : ℕ} (a : MatrixEntries n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => a ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩

noncomputable def eigenvalue {n : ℕ} (a : MatrixEntries n) (i : Fin n) : ℝ :=
  let hermitian : (symmetricMatrix a).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (symmetricMatrix a).transpose = symmetricMatrix a
    ext row col
    simp [symmetricMatrix, min_comm, max_comm]
  hermitian.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

noncomputable def adjacentGap {n : ℕ} (a : MatrixEntries (n + 2)) (i : Fin (n + 1)) : ℝ :=
  eigenvalue a i.castSucc - eigenvalue a i.succ

noncomputable def minimumGap {n : ℕ} (a : MatrixEntries (n + 2)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (adjacentGap a)

noncomputable def averageGap {n : ℕ} (a : MatrixEntries (n + 2)) : ℝ :=
  (∑ i : Fin (n + 1), adjacentGap a i) / (n + 1 : ℝ)

noncomputable def gaussianWeight {n : ℕ} (a : MatrixEntries n) : ℝ :=
  Real.exp (-(n : ℝ) * ((symmetricMatrix a) ^ 2).trace)

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop,
        let weight := fun a : MatrixEntries (n + 2) => gaussianWeight a
        let weightedMinimum := fun a => weight a * minimumGap a
        let weightedAverage := fun a => weight a * averageGap a
        let average := ∫ a, weightedAverage a
        let normalizedMinimum := (∫ a, weightedMinimum a) / average
        Integrable weight ∧ 0 < (∫ a, weight a) ∧
          Integrable weightedMinimum ∧ Integrable weightedAverage ∧ 0 < average ∧
          c / Real.sqrt (n + 2 : ℝ) ≤ normalizedMinimum ∧
          normalizedMinimum ≤ C / Real.sqrt (n + 2 : ℝ) := by sorry

end OMA.S_mo_424831
