import OMAStatements.S_mo_264278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264278.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G T _ _
    have hZ : Subgroup.center (G × T) = (Subgroup.center G).prod ⊤ := by
      ext ⟨g, t⟩
      simp only [Subgroup.mem_center_iff, Subgroup.mem_prod, Subgroup.mem_top, and_true]
      constructor
      · intro h a
        exact congrArg Prod.fst (h (a, 1))
      · intro h ⟨a, b⟩
        exact Prod.ext (h a) (mul_comm b t)
    refine ⟨hZ, ?_⟩
    let φ : G × T →* G ⧸ Subgroup.center G :=
      (QuotientGroup.mk' (Subgroup.center G)).comp (MonoidHom.fst G T)
    have hsurj : Function.Surjective φ :=
      (QuotientGroup.mk'_surjective _).comp (fun g ↦ ⟨(g, 1), rfl⟩)
    have hker : φ.ker = Subgroup.center (G × T) := by
      rw [hZ]
      ext ⟨g, t⟩
      simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_prod, Subgroup.mem_top,
        and_true]
      rfl
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩
  · intro G₁ G₂ _ _ f hsurj hker_le
    have hmap : (Subgroup.center G₁).map f ≤ Subgroup.center G₂ := by
      rintro y ⟨x, hx, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro b
      obtain ⟨a, rfl⟩ := hsurj b
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx a]
    refine ⟨hmap, fun hbot ↦ ?_⟩
    have hkeq : f.ker = Subgroup.center G₁ := by
      apply le_antisymm hker_le
      intro x hx
      have hmem : f x ∈ Subgroup.center G₂ := hmap ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hmem
    exact ⟨hkeq, ⟨(QuotientGroup.quotientMulEquivOfEq hkeq.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hsurj)⟩⟩
  · intro G _ z hz g
    rw [← Subgroup.mem_center_iff.mp hz g]
    exact mul_inv_cancel_right g z
