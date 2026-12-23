import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Scaling Bessel and Hankel columns in the scattering system

Source: https://mathoverflow.net/questions/82303
Credit: @samuelkahessay
Antoine's comments suggest diagonal preconditioning.

The displayed matrix is T times the diagonal of the four complex values
Jₙ(x), Jₙ(y), Hₙ(x), Hₙ(y), in that order. Quantify over the values themselves
so the rule works for all orders and arguments, including zeros. Scale each
unknown by its special function value times the corresponding column sum of
T. The resulting system can be assembled using T alone.

Measure conditioning by the induced matrix 1-norm. Ask for exact recovery of
the amplitudes, unit column norms, and optimal conditioning among all invertible
diagonal column scalings. Singular systems are treated separately. This does
not address floating-point evaluation of special functions.
-/

namespace OMA.S_mo_82303
noncomputable section
open Matrix

abbrev Vec := Fin 4 → ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def columnSum (T : Mat) (j : Fin 4) : ℝ := ∑ i, ‖T i j‖
def normOne (T : Mat) := Finset.univ.sup' Finset.univ_nonempty (columnSum T)
def condition (T : Mat) := normOne T * normOne T⁻¹
def balanced (T : Mat) : Mat := T * diagonal fun j => (columnSum T j : ℂ)⁻¹
def factors (T : Mat) (v : Vec) : Vec := fun j => (columnSum T j : ℂ) * v j

theorem main :
    ∀ (T : Mat) (Jx Jy Hx Hy : ℂ),
    let v : Vec := ![Jx, Jy, Hx, Hy]
    let A := T * diagonal v
    let B := balanced T
    let d := factors T v
    (A.det = 0 ↔ T.det = 0 ∨ ∃ j, v j = 0) ∧
    (A.det = 0 → ∀ u : Vec, (A * diagonal u).det = 0) ∧
    (A.det ≠ 0 →
      (∀ j, d j ≠ 0) ∧ (∀ j, columnSum B j = 1) ∧ B.det ≠ 0 ∧
      (∀ a b : Vec, A *ᵥ a = b ↔ B *ᵥ (diagonal d *ᵥ a) = b) ∧
      (∀ z b : Vec, B *ᵥ z = b ↔ A *ᵥ (diagonal (fun j => (d j)⁻¹) *ᵥ z) = b) ∧
      ∀ u : Vec, (∀ j, u j ≠ 0) → condition B ≤ condition (A * diagonal u)) := by
  sorry

end
end OMA.S_mo_82303
