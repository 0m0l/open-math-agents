import OMAStatements.S_mo_252127
import Mathlib


open AlgebraicGeometry CategoryTheory Opposite in
theorem OMA.W3008.aux.{v} : ∀ (F : OMA.S_mo_252127.ModuliPresheaf.{v}) (R K : Type v)
      [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field K] [Algebra R K] [IsFractionRing R K]
      (x : F.obj (op (Spec (CommRingCat.of K)))),
      OMA.S_mo_252127.HasFiniteModel F R K x → ¬ OMA.S_mo_252127.HasModel F (algebraMap R K) x →
        (¬ OMA.S_mo_252127.HasLift F (algebraMap R K) x) ∧
          OMA.S_mo_252127.PassesStackTest F R K x := by
  intro F R K _ _ _ _ _ _ x hfin hnm
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    apply hnm
    refine ⟨yonedaEquiv y, ?_⟩
    rw [yonedaEquiv_naturality, hy]
    simp [OMA.S_mo_252127.classifyingMap]
  · obtain ⟨L, hL, hKL, hRL, hsc, hfinL, y0, hy0⟩ := hfin
    refine ⟨L, hL, hKL, hRL, hsc, hfinL, ?_, ?_⟩
    · simp only [OMA.S_mo_252127.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
    · refine ⟨yonedaEquiv.symm y0, ?_⟩
      rw [yonedaEquiv_symm_naturality_left, hy0, OMA.S_mo_252127.classifyingMap,
        yonedaEquiv_symm_naturality_left]

theorem OMA.solution : type_of% @OMA.S_mo_252127.main := OMA.W3008.aux
