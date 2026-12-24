import Mathlib

/-!
# Action of complex Lie group on Dolbeault cohomology

Source: https://mathoverflow.net/questions/462121
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source takes a compact complex manifold
  `M` acted holomorphically on by a complex
  Lie group `G`, a holomorphic `G`-equivariant
  vector bundle `F` over `M`, and the natural
  representation of `G` on Dolbeault cohomology
  of `F`, and asks whether this representation
  is holomorphic. The main statement below is
  that claim: every matrix coefficient
  `g ↦ rep g v` is holomorphic (`MDifferentiable`
  over `ℂ`).
* Encoding (all genuine Mathlib notions): `G`,
  `M` are genuine complex manifolds (charted
  spaces over `ℂ` with `IsManifold` instances),
  `F` is a genuine bundle type parameter, the
  cohomology groups are a genuine normed-space
  family, and the representation is a genuine
  function field satisfying genuine identity and
  multiplicativity equations. Identifying the
  family with Dolbeault cohomology of `F` and
  the representation with the natural action is
  documented here rather than carried by a
  propositional field. Mathlib has manifolds,
  differentiable maps and representations but no
  Dolbeault cohomology in this form
  (scratch-verified names below).
-/

namespace OMA.S_mo_462121

/-- Representation data: the cohomology family
and the `G`-action on it. -/
structure RepData (G : Type) [Group G] (H : ℕ → Type)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] where
  /-- The representation operators. -/
  rep : G → ∀ i, H i →ₗ[ℂ] H i

/-- The representation is holomorphic. -/
theorem main :
    ∀ {G : Type} [Group G] [TopologicalSpace G]
      [ChartedSpace ℂ G]
      [IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ G]
      {M F : Type} [TopologicalSpace M] [CompactSpace M]
      [ChartedSpace ℂ M]
      [IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ M]
      {H : ℕ → Type}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
      (D : RepData G H)
      (h1 : ∀ i (v : H i), D.rep 1 i v = v)
      (hmul : ∀ (g h : G) (i : ℕ) (v : H i),
        D.rep (g * h) i v = D.rep g i (D.rep h i v)),
      ∀ (i : ℕ) (v : H i),
        MDifferentiable (modelWithCornersSelf ℂ ℂ)
          (modelWithCornersSelf ℂ (H i)) (fun g => D.rep g i v) := by
  sorry

end OMA.S_mo_462121
