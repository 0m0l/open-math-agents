import OMAStatements.S_mo_462715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  intro p n _ _ E _ i π hi hrange hp s γ hs hγ
  letI : Module (ZMod p) E := AddCommGroup.zmodModule hp
  let πl : E →ₗ[ZMod p] (Fin n → ZMod p) := π.toZModLinearMap p
  have hsurj : LinearMap.range πl = ⊤ := LinearMap.range_eq_top.mpr (fun x => ⟨s x, hs x⟩)
  obtain ⟨σ, hσ⟩ := πl.exists_rightInverse_of_surjective hsurj
  have hσx : ∀ x, π (σ.toFun x) = x := fun x => LinearMap.congr_fun hσ x
  have hσa : ∀ x y, σ.toFun (x + y) = σ.toFun x + σ.toFun y := σ.map_add'
  have hmem : ∀ x, ∃ c, i c = s x - σ.toFun x := by
    intro x
    have : s x - σ.toFun x ∈ π.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hs, hσx, sub_self]
    rw [← hrange] at this
    exact AddMonoidHom.mem_range.mp this
  choose b hb using hmem
  refine ⟨b, fun x y => hi ?_⟩
  rw [map_sub, map_add, hb, hb, hb, hγ, hσa]
  abel
