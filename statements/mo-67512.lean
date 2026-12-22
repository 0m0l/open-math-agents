import Mathlib

/-!
# A cyclic level structure without a full level structure

Source: https://mathoverflow.net/questions/67512#comment170582_67512

The question asks why the definition of a level-`H` structure uses bases over an
étale cover. Kevin Buzzard's comments explain that an elliptic curve can have a cyclic
subgroup of order `n` without a full level-`n` structure. For `H = Γ₀(n)`, the subgroup
of `GL₂(ℤ/nℤ)` preserving the first coordinate line, a level-`H` structure is such a
cyclic subgroup.

We formalize this existence claim at `n = 2` with the curve `y² = x³ + x` over `ℝ`.
The point `(0, 0)` generates a real cyclic subgroup of order two. The real two-torsion
has no basis. The complex two-torsion has a basis after the finite étale extension
`ℂ/ℝ`. Two is invertible in both fields. A full level structure over `ℝ` would induce
an additive equivalence on real points. Over `ℂ`, the two-torsion group scheme is
finite étale, so the equivalence on complex points describes a full level structure.
-/

namespace OMA.S_mo_67512

/-- The group of field-valued points killed by multiplication by two. -/
def twoTorsion {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) :
    AddSubgroup W.toAffine.Point :=
  (nsmulAddMonoidHom 2).ker

theorem main :
    ∃ W : WeierstrassCurve ℝ, W.IsElliptic ∧
      (∃ P : W.toAffine.Point, addOrderOf P = 2) ∧
      (¬ Nonempty ((ZMod 2 × ZMod 2) ≃+ twoTorsion W)) ∧
      Module.Finite ℝ ℂ ∧ Algebra.Etale ℝ ℂ ∧
      Nonempty ((ZMod 2 × ZMod 2) ≃+ twoTorsion (W.baseChange ℂ)) := by
  sorry

end OMA.S_mo_67512
