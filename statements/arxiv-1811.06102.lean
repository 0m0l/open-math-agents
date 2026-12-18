import Mathlib

/-!
# Coinvariants modulo torsion and the image of averaging

Jim Bryan and Georg Oberdieck, *CHL Calabi-Yau threefolds: Curve counting,
Mathieu moonshine and Siegel modular forms*, Lemma 1.3.
https://arxiv.org/abs/1811.06102

The integral second cohomology lattice of the K3 surface is represented by
a ℤ-module embedded in a rational vector space. For a cyclic action of
period N, the image of rational averaging on the integral lattice is
canonically isomorphic to the cokernel of 1 minus the generator modulo torsion.
The statement applies to any such embedded lattice.
-/

namespace OMA.S_arxiv_1811_06102

noncomputable def averaging {M V : Type*} [AddCommGroup M] [AddCommGroup V]
    [Module ℚ V] (j : M →ₗ[ℤ] V) (g : Module.End ℤ M) (N : ℕ) : M →ₗ[ℤ] V :=
  (((N : ℚ)⁻¹ • (LinearMap.id : V →ₗ[ℚ] V)).restrictScalars ℤ).comp
    (j.comp (∑ i ∈ Finset.range N, g ^ i))

theorem main :
    ∀ {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℚ V]
      (j : M →ₗ[ℤ] V) (g : Module.End ℤ M) (N : ℕ),
      Function.Injective j → 0 < N → g ^ N = 1 →
      let C := M ⧸ LinearMap.range (1 - g)
      ∃ e : (C ⧸ Submodule.torsion ℤ C) ≃ₗ[ℤ] LinearMap.range (averaging j g N),
        ∀ x : M, (e (Submodule.Quotient.mk (Submodule.Quotient.mk x)) : V) = averaging j g N x := by
  sorry

end OMA.S_arxiv_1811_06102
