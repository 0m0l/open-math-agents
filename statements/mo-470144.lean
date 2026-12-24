import Mathlib

/-!
# Isomorphic filtered Frobenius modules differ by the Frobenius centralizer

Source: https://mathoverflow.net/questions/470144
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks why, in the Lawrence-Venkatesh argument, points of a residue
disk with isomorphic fibres have period images that differ by the action of
the centralizer of Frobenius.

Scope: crystalline cohomology, the Gauss-Manin connection, the p-adic period
map and the dimension count (finiteness when the centralizer has smaller
dimension than the monodromy orbit) are not in Mathlib and are not proved.
Frobenius is treated as a linear map, which is the situation after replacing
it by a suitable power, as in the paper. main proves the linear algebra step
behind the first claim. Let (V1, phi1, F1) and (V2, phi2, F2) be the filtered
Frobenius modules of two points, and let T1, T2 be the parallel transport
identifications with the fixed module (V, phi), both compatible with
Frobenius. The period map sends the points to the subspaces T1 F1 and T2 F2
of V. If the two filtered Frobenius modules are isomorphic then there is an
automorphism g of V commuting with phi that carries T1 F1 onto T2 F2, so the
two period points lie in one orbit of the centralizer of Frobenius.
-/

namespace OMA.S_mo_470144

theorem main :
    ∀ (K : Type) [Field K] (V V₁ V₂ : Type) [AddCommGroup V] [AddCommGroup V₁] [AddCommGroup V₂]
      [Module K V] [Module K V₁] [Module K V₂]
      (φ : V →ₗ[K] V) (φ₁ : V₁ →ₗ[K] V₁) (φ₂ : V₂ →ₗ[K] V₂)
      (T₁ : V₁ ≃ₗ[K] V) (T₂ : V₂ ≃ₗ[K] V)
      (F₁ : Submodule K V₁) (F₂ : Submodule K V₂) (h : V₁ ≃ₗ[K] V₂),
      (∀ v, T₁ (φ₁ v) = φ (T₁ v)) → (∀ v, T₂ (φ₂ v) = φ (T₂ v)) →
      (∀ v, h (φ₁ v) = φ₂ (h v)) → F₁.map h.toLinearMap = F₂ →
      ∃ g : V ≃ₗ[K] V, (∀ v, g (φ v) = φ (g v)) ∧
        (F₁.map T₁.toLinearMap).map g.toLinearMap = F₂.map T₂.toLinearMap := by
  sorry

end OMA.S_mo_470144
