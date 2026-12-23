import OMAStatements.S_mo_299260
import Mathlib

lemma OMA.twist_apply {H L : Type*} [Group H] [Group L] (a : L) (f : H →* L) (h : H) :
    OMA.S_mo_299260.twist a f h = a * f h * a⁻¹ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_299260.main := by
  intro H L _ _ _ G f
  refine ⟨?_, ?_⟩
  · ext g
    simp only [Set.mem_setOf_eq, Subgroup.mem_centralizer_iff, Set.forall_mem_range]
    constructor
    · intro hg h
      have := DFunLike.congr_fun hg h
      rw [OMA.twist_apply] at this
      exact (mul_inv_eq_iff_eq_mul.mp this).symm
    · intro hg; ext h; rw [OMA.twist_apply, ← hg h]; group
  · intro a b _ _
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ⟨a⁻¹ * (g:L)⁻¹ * b, ?_⟩, by group⟩
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨h, rfl⟩
      have := DFunLike.congr_fun hg h
      simp only [OMA.twist_apply] at this
      calc f h * (a⁻¹ * (g:L)⁻¹ * b) = a⁻¹ * (g:L)⁻¹ * ((g:L) * (a * f h * a⁻¹) * (g:L)⁻¹) * b := by group
        _ = a⁻¹ * (g:L)⁻¹ * b * f h := by rw [this]; group
    · rintro ⟨g, c, rfl⟩
      refine ⟨g, ?_⟩
      ext h
      have hc := Subgroup.mem_centralizer_iff.mp c.2 (f h) ⟨h, rfl⟩
      simp only [OMA.twist_apply]
      calc (g:L) * (a * f h * a⁻¹) * (g:L)⁻¹ = (g:L) * a * ((c:L) * f h) * (c:L)⁻¹ * a⁻¹ * (g:L)⁻¹ := by rw [← hc]; group
        _ = _ := by group
