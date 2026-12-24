import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum

/-!
Source: https://mathoverflow.net/questions/221122
Credit: @Kay0k1

Determine the possible Levi factor in the regular nilpotent SL2 case.
Here the Levi is the diagonal torus T and the degree-one piece of the
Lie algebra grading is zero, so only F_0 appears. The simply connected
cover is the punctured plane and the orbit its quotient by sign.
Thus the polynomial model has one copy of Sym^n for every n on the
cover and only for even n on the orbit.

We take these geometric identifications and Frobenius reciprocity as
input and solve the resulting inverse problem. In weight bases for
Sym^n and F_0, the multiplicity in induction is the dimension of the
space of torus intertwining matrices below. For an arbitrary finite
list of weights with repetitions we characterize exactly when all
these dimensions give the required multiplicities. F_0 must consist
of the trivial weight, plus on the double cover a single weight of
either sign of magnitude one. The two signs cannot be distinguished
by induction. No assertion about larger nilpotent orbits is made.
-/

namespace OMA.S_mo_221122

def torusHom {I : Type} (w : I → ℤ) (n : ℕ) :
    Submodule ℂ (I × Fin (n+1) → ℂ) where
  carrier := {M | ∀ (t : ℂ), t ≠ 0 → ∀ i j,
    t ^ w i * M (i, j) = t ^ ((n : ℤ) - 2 * (j.val : ℤ)) * M (i, j)}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN t ht i j
    simp only [Pi.add_apply, mul_add, hM t ht i j, hN t ht i j]
  smul_mem' := by
    intro a M hM t ht i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hM t ht i j, mul_left_comm]

theorem main :
    ∀ (I : Type) [Fintype I] (w : I → ℤ) (cover : Bool),
      (∀ n : ℕ, Module.finrank ℂ (torusHom w n) =
        if n % 2 = 0 ∨ cover = true then 1 else 0) ↔
      (∀ i, -1 ≤ w i ∧ w i ≤ 1) ∧
      (∃! i, w i = 0) ∧
      (if cover = true then ∃! i, w i = -1 ∨ w i = 1 else ∀ i, w i = 0) := by
  sorry

end OMA.S_mo_221122
