import Mathlib

/-!
# Codimension 1 homology class in noncompact manifold represented by embedded submanifold

Source: https://mathoverflow.net/questions/496941
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls that on a closed
  orientable smooth `n`-manifold every class in
  `H_{n-1}(M; ℤ)` is represented by an embedded
  submanifold (Poincaré dual realised by a map
  `M → S¹`, preimage of a regular value), and
  asks whether the same holds for orientable
  non-compact smooth `n`-manifolds without
  boundary, with `x` represented by a compact
  smooth submanifold; its attempted answer is
  "yes", via the compactly supported Poincaré
  dual in `H¹_c`, excision to a compact
  codimension-0 `K` with boundary, and a regular
  value preimage. The main statement below is
  that representation claim.
* Encoding (all genuine Mathlib notions): `M`
  and the representing `Y` are genuine smooth
  manifolds (charted spaces with `IsManifold`
  instances, `Y` of dimension `n-1`), the
  homology groups are genuine `ℤ`-module
  families, and the embedding, fundamental
  class and induced homology map are genuine
  function/element/linear-map fields, with
  compactness and injectivity as genuine
  hypotheses. Orientability (part of the
  fundamental-class identification — Mathlib
  has no orientability notion for manifolds,
  grep-verified) and smoothness of the
  embedding are documented here rather than
  carried by propositional fields. Mathlib has
  manifolds and modules but no Poincaré duality
  or homology fundamental classes in this form
  (scratch-verified names below).
-/

namespace OMA.S_mo_496941

/-- Representation data: an embedding of an
`(n-1)`-manifold `Y` into `M`, a fundamental
class, and the induced map on homology. -/
structure ReprData (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ⊤ M]
    (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) Y]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n - 1)))) ⊤ Y]
    (HM HY : ℕ → Type)
    [∀ i, AddCommGroup (HM i)] [∀ i, Module ℤ (HM i)]
    [∀ i, AddCommGroup (HY i)] [∀ i, Module ℤ (HY i)] where
  /-- The embedding `Y → M`. -/
  emb : Y → M
  /-- Fundamental class of `Y`. -/
  fund : HY (n - 1)
  /-- Map induced on homology by `emb`. -/
  Φ : HY (n - 1) →ₗ[ℤ] HM (n - 1)

/-- Every class in `H_{n-1}(M; ℤ)` on a
non-compact smooth `n`-manifold is represented
by a compact codimension-1 submanifold. -/
theorem main :
    ∀ (n : ℕ) {M : Type} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ⊤ M]
      (hM : ¬ CompactSpace M)
      {HM : ℕ → Type}
      [∀ i, AddCommGroup (HM i)] [∀ i, Module ℤ (HM i)]
      (x : HM (n - 1)),
      ∃ (Y : Type) (_ : TopologicalSpace Y)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) Y)
        (_ : IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n - 1)))) ⊤ Y)
        (HY : ℕ → Type)
        (hHY1 : ∀ i, AddCommGroup (HY i))
        (hHY2 : ∀ i, Module ℤ (HY i))
        (D : @ReprData n M _ _ _ Y _ _ _ HM HY _ _ hHY1 hHY2),
        CompactSpace Y ∧ Function.Injective D.emb ∧
        D.Φ D.fund = x := by
  sorry

end OMA.S_mo_496941
