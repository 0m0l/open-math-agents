import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2

-- Reduction PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R2 of step PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2
-- Credit: @Namedx2

/-!
To contract a punctured manifold, it suffices to contract inclusions of its compact
subsets inside the puncture. The geometric input is that a puncture has a compact
homotopy model. The homotopy inverse from this model has compact image, so only
one of those compact inclusions is needed to contract the identity.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R2

open ContinuousMap Metric

/-- In a suitable puncture of a homotopy sphere, each compact subset can be
contracted inside the puncture. The contracting homotopy can depend on the subset. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    ∃ p : M, ∀ L : Set {x : M // x ≠ p}, IsCompact L →
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L, {x : M // x ≠ p})).Nullhomotopic

/-- Every puncture of a compact manifold has a compact homotopy model in the manifold. -/
def H2 : Prop := ∀ n : ℕ, ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    ∀ p : M, ∃ K : Set M, IsCompact K ∧ Nonempty ({x : M // x ≠ p} ≃ₕ K)

private theorem contractible_of_compact_model {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (e : X ≃ₕ Y)
    (h : ∀ L : Set X, IsCompact L →
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)).Nullhomotopic) : ContractibleSpace X := by
  let R := Set.range e.invFun
  let core : C(Y, R) := ⟨fun y => ⟨e.invFun y, Set.mem_range_self y⟩,
    e.invFun.continuous.subtype_mk _⟩
  have hi : e.invFun.Nullhomotopic := (h R (isCompact_range e.invFun.continuous)).comp_left core
  obtain ⟨x, hc⟩ := hi.comp_left e.toFun
  exact (contractible_iff_id_nullhomotopic X).mpr ⟨x, e.left_inv.symm.trans hc⟩

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2.H2 := by
  intro hcompact hmodel n hn M _ _ _ _ e
  obtain ⟨p, hp⟩ := hcompact n hn M e
  obtain ⟨K, hK, ⟨k⟩⟩ := hmodel n M p
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ⟨p, contractible_of_compact_model k hp⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R2
