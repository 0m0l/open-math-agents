import OMAStatements.S_mo_203840
import Mathlib

-- Source: https://mathoverflow.net/questions/203840 (first question).
-- Credit: @xor2k (#74564), with the previous shortening in #229797.
-- Compactness determines the uniform structure, hence also the Hausdorff
-- uniform structure on closed sets, including the isolated empty set.

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_203840.main := by
  intro X d₁ d₂ h hc
  have hu : d₁.toUniformSpace = d₂.toUniformSpace :=
    @unique_uniformity_of_compact X d₁.toUniformSpace.toTopologicalSpace hc
      d₁.toUniformSpace d₂.toUniformSpace rfl h.symm
  suffices ∀ u v : UniformSpace X, u = v →
      Nonempty (@Homeomorph _ _ (@Closeds.uniformSpace X u).toTopologicalSpace
        (@Closeds.uniformSpace X v).toTopologicalSpace) from this _ _ hu
  rintro u _ rfl
  let _ := u
  exact ⟨Homeomorph.refl _⟩
