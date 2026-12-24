import OMAStatements.S_mo_415440
import Mathlib.Algebra.FiveLemma

theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    refine ⟨(QuotientGroup.subsingleton_iff (N := commutator P)).symm, ?_⟩
    intro hp A _ φ
    apply MonoidHom.ext
    intro x
    apply MonoidHom.mem_ker.mp
    apply Abelianization.commutator_subset_ker φ
    rw [hp]
    exact Subgroup.mem_top x
  · intro P G Q H _ _ _ _ i q he α
    apply MonoidHom.ext
    intro x
    have hx : i x ∈ q.ker := he ▸ (show i x ∈ i.range from ⟨x, rfl⟩)
    change α (q (i x)) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one]
  · intro P G Q _ _ _ i q hi he
    rw [← he]
    exact ⟨MonoidHom.ofInjective hi⟩
  · intro A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ _ _ _ _ _ _ _ _ _ _
      f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε
      a b c d e f s t u v ha hb hd he
    exact MonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε
      s.symm t.symm u.symm v.symm
      (MonoidHom.mulExact_iff.mpr a.symm)
      (MonoidHom.mulExact_iff.mpr b.symm)
      (MonoidHom.mulExact_iff.mpr c.symm)
      (MonoidHom.mulExact_iff.mpr d.symm)
      (MonoidHom.mulExact_iff.mpr e.symm)
      (MonoidHom.mulExact_iff.mpr f.symm)
      ha hb hd he
