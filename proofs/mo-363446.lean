import OMAStatements.S_mo_363446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363446.main := by
  intro E F _ _ _ _ d K p q A B r s hd hsub hmono hB hdp hK
  refine ⟨LinearMap.id - K.comp d, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [map_sub, hd]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      simp [LinearMap.mem_ker, map_sub, hd]
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      exact ⟨x, by simp [hx]⟩
  · intro n x
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    have h1 := hsub n x (K (d x))
    have h2 := hK n (d x)
    have h3 := mul_le_mul_of_nonneg_left (hdp (n+s) x) (hB n)
    have h4 := hmono n (n+s+r) (by omega) x
    nlinarith
  · intro x
    refine ⟨x - K (d x), ⟨by simp [map_sub, hd], x, by simp⟩, ?_⟩
    rintro y ⟨hy, z, rfl⟩
    simp [map_add, hy, hd]
