import OMAStatements.S_mo_133797

-- Reduction mo-133797.R1 of Do there exist exotic 4-tori?
-- Credit: @melhoward2025

open scoped Manifold ContDiff
open OMA.S_mo_133797

namespace OMA.R_mo_133797_R1

-- The open interior of the punctured Khovanov sphere contains an inward
-- collar copy of the compact ball that cannot embed smoothly in the sphere.
-- Insert this punctured sphere into a coordinate ball in the standard torus.
def H1 : Prop :=
  ∃ (B : Type) (bt : TopologicalSpace B),
    letI : TopologicalSpace B := bt
    ∃ bc : ChartedSpace (EuclideanSpace ℝ (Fin 4)) B,
      letI : _ := bc
      ∃ (M : Type) (mt : TopologicalSpace M),
        letI : TopologicalSpace M := mt
        ∃ mc : ChartedSpace
            (ModelProd (EuclideanSpace ℝ (Fin 1))
              (ModelProd (EuclideanSpace ℝ (Fin 1))
                (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) M,
          letI : _ := mc
          IsManifold TorusModel ∞ M ∧ Nonempty (M ≃ₜ Torus4) ∧
            IsManifold (𝓡 4) ∞ B ∧ SimplyConnectedSpace B ∧
            (∃ f : B → M, Function.Injective f ∧ IsLocalDiffeomorph (𝓡 4) TorusModel ∞ f) ∧
            ¬ ∃ g : B → EuclideanSpace ℝ (Fin 4),
              Function.Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g

-- A simply connected smooth domain embedding in the standard torus lifts
-- to its smooth universal cover. The lift is again an open smooth embedding.
def H2 : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) B],
    IsManifold (𝓡 4) ∞ B → SimplyConnectedSpace B →
    (∃ f : B → Torus4, Function.Injective f ∧ IsLocalDiffeomorph (𝓡 4) TorusModel ∞ f) →
    ∃ g : B → EuclideanSpace ℝ (Fin 4),
      Function.Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g

theorem main : H1 → H2 → type_of% @OMA.S_mo_133797.main := by
  intro h1 h2
  obtain ⟨B, bt, bc, M, mt, mc, smooth, homeo, smoothB, sc, ⟨f, inj, localDiff⟩, obstruct⟩ := h1
  letI : TopologicalSpace B := bt
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 4)) B := bc
  letI : TopologicalSpace M := mt
  letI := mc
  refine ⟨M, mt, mc, smooth, homeo, ?_⟩
  rintro ⟨d⟩
  apply obstruct
  apply h2 B smoothB sc
  refine ⟨d ∘ f, d.toEquiv.injective.comp inj, ?_⟩
  intro x
  exact IsLocalDiffeomorphAt.comp (K := TorusModel) (P := Torus4)
    (localDiff x) (d.isLocalDiffeomorph (f x))

end OMA.R_mo_133797_R1
