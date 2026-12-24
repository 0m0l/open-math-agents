import Mathlib

/-!
MathOverflow 219229
Source: https://mathoverflow.net/questions/219229/double-loop-groups-and-cohomology
Credit: @asieke

Question.  Let `G` be a connected reductive group over `ℂ` with Lie algebra `𝔤`.
What is the value of `H³(𝔤((t))((s)), ℂ)`, where `𝔤((t))((s)) = 𝔤 ⊗ ℂ((t))((s))`?

Conventions.  `H³` is ordinary algebraic Lie algebra cohomology of the complex Lie
algebra `𝔤 ⊗ ℂ((t))((s))` with trivial coefficients. The source specifies the tensor product
in comment 540552, with no topology or continuity requirement. This calculation uses all
algebraic cochains. It makes no claim for continuous cohomology.
The Lie algebras of connected reductive
groups over `ℂ` are exactly the finite dimensional complex Lie algebras whose adjoint
representation is completely reducible, and the cohomology only depends on `𝔤`.

Answer. In the presence of a nonzero invariant symmetric trilinear form the cohomology
is isomorphic to the full algebraic dual of ℂ((t)), of dimension 2 ^ 𝔠. In the other
case it is a copy of ℂ for each simple ideal of 𝔤. The isomorphisms are asserted as
complex vector spaces, with no naturality claim.
-/

namespace OMA.S_mo_219229

open scoped TensorProduct

universe u

section Cohomology

variable (L : Type u) [LieRing L] [LieAlgebra ℂ L]

/-- The Chevalley-Eilenberg `n`-cochains of `L` with trivial coefficients `ℂ`: alternating
`ℂ`-multilinear forms in `n` variables. -/
abbrev Cochain (n : ℕ) : Type u := L [⋀^Fin n]→ₗ[ℂ] ℂ

/-- The Chevalley-Eilenberg 3-cocycles with trivial coefficients. -/
def Z3 : Submodule ℂ (Cochain L 3) where
  carrier := {ω | ∀ x y z w : L,
    - ω ![⁅x, y⁆, z, w] + ω ![⁅x, z⁆, y, w] - ω ![⁅x, w⁆, y, z]
      - ω ![⁅y, z⁆, x, w] + ω ![⁅y, w⁆, x, z] - ω ![⁅z, w⁆, x, y] = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b h k x y z w
    simp only [AlternatingMap.add_apply]
    linear_combination h x y z w + k x y z w
  smul_mem' := by
    intro c a h x y z w
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    linear_combination c * h x y z w

/-- The Chevalley-Eilenberg 3-coboundaries with trivial coefficients. -/
def B3 : Submodule ℂ (Cochain L 3) where
  carrier := {ω | ∃ β : Cochain L 2, ∀ x y z : L,
    ω ![x, y, z] = - β ![⁅x, y⁆, z] + β ![⁅x, z⁆, y] - β ![⁅y, z⁆, x]}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨β, h⟩ ⟨γ, k⟩
    refine ⟨β + γ, fun x y z => ?_⟩
    simp only [AlternatingMap.add_apply, h, k]
    ring
  smul_mem' := by
    rintro c a ⟨β, h⟩
    refine ⟨c • β, fun x y z => ?_⟩
    simp only [AlternatingMap.smul_apply, h, smul_eq_mul]
    ring

/-- `H³(L, ℂ)`: 3-cocycles modulo 3-coboundaries. -/
abbrev H3 : Type u := Z3 L ⧸ (B3 L).comap (Z3 L).subtype

end Cohomology

/-- The field `ℂ((t))((s))` of iterated formal Laurent series. -/
def DoubleLaurent : Type := LaurentSeries (LaurentSeries ℂ)

noncomputable instance : Field DoubleLaurent :=
  inferInstanceAs (Field (LaurentSeries (LaurentSeries ℂ)))

noncomputable instance : Algebra ℂ DoubleLaurent :=
  inferInstanceAs (Algebra ℂ (LaurentSeries (LaurentSeries ℂ)))

/-- The double loop algebra `𝔤((t))((s)) = ℂ((t))((s)) ⊗ 𝔤`, a complex Lie algebra with the
bracket `⁅a ⊗ x, b ⊗ y⁆ = a b ⊗ ⁅x, y⁆`. -/
abbrev DoubleLoop (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : Type u := DoubleLaurent ⊗[ℂ] 𝔤

/-- `𝔤` is reductive: its adjoint representation is completely reducible, that is, every ideal
has a complementary ideal. -/
abbrev IsReductive (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : Prop :=
  ComplementedLattice (LieIdeal ℂ 𝔤)

/-- `𝔤` has a nonzero `ad`-invariant symmetric trilinear form. -/
def HasCubicInvariant (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : Prop :=
  ∃ P : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] ℂ, P ≠ 0 ∧
    (∀ x y z : 𝔤, P x y z = P y x z) ∧ (∀ x y z : 𝔤, P x y z = P x z y) ∧
    ∀ u x y z : 𝔤, P ⁅u, x⁆ y z + P x ⁅u, y⁆ z + P x y ⁅u, z⁆ = 0

open Classical in
/-- The dimension and isomorphism class of ordinary third Lie algebra cohomology.
The ideals indexing the second answer are the minimal nonzero ideals. -/
theorem main : ∀ (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [IsReductive 𝔤],
    if HasCubicInvariant 𝔤 then
      Module.rank ℂ (H3 (DoubleLoop 𝔤)) = 2 ^ Cardinal.continuum ∧
      Nonempty (H3 (DoubleLoop 𝔤) ≃ₗ[ℂ] (LaurentSeries ℂ →ₗ[ℂ] ℂ))
    else
      Module.rank ℂ (H3 (DoubleLoop 𝔤)) = Cardinal.mk {I : LieIdeal ℂ 𝔤 // IsAtom I} ∧
      Nonempty (H3 (DoubleLoop 𝔤) ≃ₗ[ℂ] ({I : LieIdeal ℂ 𝔤 // IsAtom I} → ℂ)) := by
  sorry

end OMA.S_mo_219229
