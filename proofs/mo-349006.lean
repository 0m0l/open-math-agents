import OMAStatements.S_mo_349006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349006.main := by
  intro M Γ J A S F _ _ _ _ _ _ _ _ j sym d e h P
  refine ⟨⟨fun ⟨q, hq⟩ => ⟨fun x => (q x).comp (e x).symm.toLinearMap, fun u x => by simp [hq]⟩,
    fun ⟨Q, hQ⟩ => ⟨fun x => (Q x).comp (e x).toLinearMap, fun u x => by simp [hQ]⟩⟩,
    ⟨fun ⟨q, hq⟩ => ⟨fun x => ((q x).comp (e x).symm.toLinearMap).comp (sym x), fun u x => ?_⟩,
    fun ⟨T, hT⟩ => ⟨fun x => (T x).comp (d x), fun u x => by simp [hT]⟩⟩⟩
  have := LinearMap.congr_fun (h x) (j u x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
  rw [this, hq]
  simp
