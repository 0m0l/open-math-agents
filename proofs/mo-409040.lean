import OMAStatements.S_mo_409040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsur hbot
  let B := (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap
  have heq : A.range = B.ker := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (hbot x)
    · intro y hy
      have hy' : (E y).2 = 0 := LinearMap.mem_ker.mp hy
      obtain ⟨x, hx⟩ := hsur (E y).1
      exact ⟨x, E.injective (Prod.ext hx ((hbot x).trans hy'.symm))⟩
  refine ⟨heq, ?_⟩
  let F := E.symm.toLinearMap.comp (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ))
  let b := Pi.basisFun ℝ (Fin r)
  have hv : (fun i : Fin r => E.symm (Pi.single i 1, (0 : Fin s → ℝ))) = F ∘ b := by
    funext i
    simp [F, b, Pi.basisFun_apply, Function.comp_def]
  dsimp only
  rw [hv]
  refine ⟨b.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr (E.symm.injective.comp LinearMap.inl_injective)), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, heq]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (E (E.symm (x, 0))).2 = 0
    simp
  · intro y hy
    have hy' : (E y).2 = 0 := LinearMap.mem_ker.mp hy
    refine ⟨(E y).1, E.injective ?_⟩
    change E (E.symm ((E y).1, 0)) = E y
    rw [E.apply_symm_apply]
    exact Prod.ext rfl hy'.symm
