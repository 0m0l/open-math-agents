import Mathlib

/-!
# Homeomorphisms of Springer fibers

Source: MathOverflow question 328145, https://mathoverflow.net/questions/328145

Let `V` be a complex `n`-dimensional vector space and denote by `𝓕` its space of complete flags.
Let `g ∈ GL(V)` be unipotent and consider the Springer fiber `𝓕_g` of its fixed points in `𝓕`.
The question (1): suppose `h ∈ GL(V)` is unipotent and such that `𝓕_h` is homeomorphic to `𝓕_g`
(in the category of topological spaces, that is, a continuous map with continuous inverse). Can
we conclude that `h` is conjugate to `g` in `GL(V)`? Equivalently, are the sizes of the Jordan
blocks of `g - 1` homeomorphism invariants of `𝓕_g`?

`main` states the positive answer; a disproof exhibits two non-conjugate unipotent elements with
homeomorphic Springer fibers.

Formalization.
* `V = ℂ^n`, `GL(V)` is `Matrix.GeneralLinearGroup (Fin n) ℂ` with its topology as the units of
  the matrix ring (the usual topology of `GL_n(ℂ)`).
* `B` is the subgroup of upper triangular invertible matrices, the stabilizer of the standard
  complete flag. The flag manifold `𝓕` is `GL_n(ℂ) ⧸ B` with the quotient topology, which is the
  usual topology on the space of complete flags (`x B` corresponds to the flag `x F_std`).
* `x B` is fixed by `u` iff `u x B = x B` iff `x⁻¹ u x ∈ B`; this condition does not depend on the
  representative `x`. The Springer fiber `𝓕_u` is this set with the subspace topology.
* `u` is unipotent when `u - 1` is a nilpotent matrix.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_328145

open Matrix

def upperB (n : ℕ) : Subgroup (GeneralLinearGroup (Fin n) ℂ) where
  carrier := {g | BlockTriangular (g : Matrix (Fin n) (Fin n) ℂ) id}
  mul_mem' := by
    intro a b ha hb
    simpa using ha.mul hb
  one_mem' := by
    simpa using (blockTriangular_one : BlockTriangular (1 : Matrix (Fin n) (Fin n) ℂ) id)
  inv_mem' := by
    intro a ha
    let _ : Invertible (a : Matrix (Fin n) (Fin n) ℂ) := Units.invertible a
    simpa [Matrix.coe_units_inv] using blockTriangular_inv_of_blockTriangular ha

def SpringerFiber (n : ℕ) (u : GeneralLinearGroup (Fin n) ℂ) :
    Set (GeneralLinearGroup (Fin n) ℂ ⧸ upperB n) :=
  {p | ∀ x : GeneralLinearGroup (Fin n) ℂ,
    (x : GeneralLinearGroup (Fin n) ℂ ⧸ upperB n) = p → x⁻¹ * u * x ∈ upperB n}

def IsUnipotent {n : ℕ} (u : GeneralLinearGroup (Fin n) ℂ) : Prop :=
  IsNilpotent ((u : Matrix (Fin n) (Fin n) ℂ) - 1)

theorem main :
    ∀ (n : ℕ) (g h : GeneralLinearGroup (Fin n) ℂ), IsUnipotent g → IsUnipotent h →
      Nonempty (SpringerFiber n h ≃ₜ SpringerFiber n g) → IsConj h g := by
  sorry

end OMA.S_mo_328145
