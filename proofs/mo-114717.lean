import OMAStatements.S_mo_114717
import Mathlib

namespace OMA.MO114717

open OMA.S_mo_114717

open OMA.S_mo_114717

theorem main' : 
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [AddCommGroup F] [Module ℝ F] (h : E →ₗ[ℝ] F), Function.Surjective h →
      IsCompl (LinearMap.ker h) (LinearMap.ker h)ᗮ ∧
      Function.Bijective (h.domRestrict (LinearMap.ker h)ᗮ) ∧
      ∃ s : F →ₗ[ℝ] E, h ∘ₗ s = LinearMap.id ∧ LinearMap.range s = (LinearMap.ker h)ᗮ
    := by
  intro E F _ _ _ _ _ h hsurj
  have hc : IsCompl (LinearMap.ker h) (LinearMap.ker h)ᗮ :=
    Submodule.isCompl_orthogonal _
  have hinj : Function.Injective (h.domRestrict (LinearMap.ker h)ᗮ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : (x : E) ∈ LinearMap.ker h := LinearMap.mem_ker.mpr hx
    exact Subtype.ext (Submodule.disjoint_def.mp hc.disjoint _ h1 x.2)
  have hsur : Function.Surjective (h.domRestrict (LinearMap.ker h)ᗮ) := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ LinearMap.ker h ⊔ (LinearMap.ker h)ᗮ := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨b, hb⟩, ?_⟩
    show h b = h (a + b)
    rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
  obtain ⟨e, he⟩ : ∃ e : (LinearMap.ker h)ᗮ ≃ₗ[ℝ] F, ∀ z : (LinearMap.ker h)ᗮ, e z = h z :=
    ⟨LinearEquiv.ofBijective (h.domRestrict (LinearMap.ker h)ᗮ) ⟨hinj, hsur⟩, fun z => rfl⟩
  refine ⟨hc, ⟨hinj, hsur⟩, (LinearMap.ker h)ᗮ.subtype ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · ext y
    show h ((e.symm y : (LinearMap.ker h)ᗮ) : E) = y
    rw [← he, e.apply_symm_apply]
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

end OMA.MO114717

theorem OMA.solution : type_of% @OMA.S_mo_114717.main := by
  exact OMA.MO114717.main'
