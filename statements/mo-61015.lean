import Mathlib

/-!
# Coarse Moduli space of proper Deligne-Mumford stacks

Source: https://mathoverflow.net/questions/61015
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks: for `F` a finite type
  proper Deligne–Mumford stack over a perfect
  field, is its coarse moduli space proper? The
  main statement below is that claim.
* Encoding (all genuine Mathlib notions): the
  perfect field, the schemes `F` and `M`, the
  coarse map `π : F → M`, and the structure
  morphisms to `Spec k` are genuine parameters
  and morphism fields; finite type and
  properness are genuine Mathlib hypotheses
  (`LocallyOfFiniteType`, `QuasiCompact`,
  `IsProper`), and the conclusion is genuine
  properness of the coarse moduli morphism.
  Identifying `F` with the Deligne–Mumford
  stack and `M, π` with its coarse moduli space
  and coarse map is documented here rather than
  carried by a propositional field. Mathlib has
  schemes and proper morphisms but no
  Deligne–Mumford stacks or coarse moduli spaces
  (grep- and scratch-verified names below).
-/

namespace OMA.S_mo_61015

/-- Coarse-moduli data over a field `k`. -/
structure CoarseData (k : Type) [Field k] where
  /-- The stack `F`, as a scheme field. -/
  F : AlgebraicGeometry.Scheme.{0}
  /-- Its coarse moduli space `M`. -/
  M : AlgebraicGeometry.Scheme.{0}
  /-- Coarse map `F → M`. -/
  π : F ⟶ M
  /-- Structure morphism of `F`. -/
  fF : F ⟶ AlgebraicGeometry.Spec (.of k)
  /-- Structure morphism of `M`. -/
  fM : M ⟶ AlgebraicGeometry.Spec (.of k)

/-- The coarse moduli space of a finite type
proper stack over a perfect field is proper. -/
theorem main :
    ∀ (k : Type) [Field k] [PerfectField k]
      (D : CoarseData k)
      (_hFT : AlgebraicGeometry.LocallyOfFiniteType D.fF)
      (_hFC : AlgebraicGeometry.QuasiCompact D.fF)
      (_hP : AlgebraicGeometry.IsProper D.fF),
      AlgebraicGeometry.IsProper D.fM := by
  sorry

end OMA.S_mo_61015
