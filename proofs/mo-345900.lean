import OMAStatements.S_mo_345900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345900.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V W _ _ _ _ _ _ _ f hlt
    have hr := LinearMap.finrank_range_add_finrank_ker f
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
    have hne : LinearMap.range f ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hr; omega
    have hns : ¬ Function.Surjective f := fun hs ↦ hne (LinearMap.range_eq_top.mpr hs)
    exact ⟨hns, hne, by omega⟩
  · intro h0 h1 h2 heq
    exact ⟨by omega, fun _ _ ↦ by omega⟩
  · intro G Q _ _ _ H ρ
    have hle : (ρ.comp H.subtype).range ≤ ρ.range := by
      rintro y ⟨h, rfl⟩
      exact ⟨h.1, rfl⟩
    exact ⟨hle, Subgroup.card_le_of_le hle⟩
