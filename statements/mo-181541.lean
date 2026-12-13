import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Modular

namespace OMA.S_mo_181541

open Set MeasureTheory
open scoped MatrixGroups ENNReal

/-- The Euclidean coordinates of the standard modular fundamental domain after applying g. -/
def tile (g : SL(2, ℤ)) : Set (ℝ × ℝ) :=
  (fun w : UpperHalfPlane => ((g • w).re, (g • w).im)) '' ModularGroup.fd

noncomputable def overlapArea (g : SL(2, ℤ)) (S : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  (volume.prod volume) (tile g ∩ S)

noncomputable def cutoff (R ε : ℝ) : ℝ :=
  min 1 (ε / (4 * R))

noncomputable def entryBound (R ε : ℝ) : ℝ :=
  2 / cutoff R ε * R + 2

/-- Enumerate the integer matrices whose four entries are between -N and N. -/
def matrixBox (N : ℤ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  let entries := (Finset.range (N + 1 - -N).toNat).map
    (Nat.castEmbedding.trans (addLeftEmbedding (-N)))
  Fintype.piFinset fun _ : Fin 2 => Fintype.piFinset fun _ : Fin 2 => entries

/-- Keep the determinant-one matrices that pass the Euclidean area test. -/
noncomputable def qualifyingMatrices (S : Set (ℝ × ℝ)) (ε : ℝ) (N : ℤ) :
    Finset (Matrix (Fin 2) (Fin 2) ℤ) := by
  classical
  exact (matrixBox N).filter fun m => ∃ hm : m.det = 1,
    ENNReal.ofReal ε ≤ overlapArea ⟨m, hm⟩ S

theorem main :
    ∀ S : Set (ℝ × ℝ), IsCompact S → (∀ z ∈ S, 0 ≤ z.2) →
      ∀ ε : ℝ, 0 < ε →
        (∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ S, |z.1| ≤ R) ∧
        ∀ R : ℝ, 1 ≤ R → (∀ z ∈ S, |z.1| ≤ R) →
          ∀ g : SL(2, ℤ),
            ((g : Matrix (Fin 2) (Fin 2) ℤ) ∈ qualifyingMatrices S ε ⌈entryBound R ε⌉ ↔
              ENNReal.ofReal ε ≤ overlapArea g S) ∧
            (ENNReal.ofReal ε ≤ overlapArea g S → ∀ i j, |(g i j : ℝ)| ≤ entryBound R ε) := by
  sorry

end OMA.S_mo_181541
