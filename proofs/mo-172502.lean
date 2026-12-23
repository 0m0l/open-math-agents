import OMAStatements.S_mo_172502
import Mathlib

-- Problem: mo-172502
-- Upstream: https://mathoverflow.net/questions/172502
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_172502

theorem OMA.solution : type_of% @OMA.S_mo_172502.main := by
  intro p hp h k _ _ a ha
  have hn : p ≠ 0 := by omega
  have hm : p - 1 ≠ 0 := by omega
  have hl : p - 1 - 1 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx (i : Fin 3) : (X i : MvPolynomial (Fin 3) k).IsHomogeneous 1 :=
      isHomogeneous_X k i
    unfold rosenlichtProj
    apply IsHomogeneous.add
    · apply IsHomogeneous.sub
      · simpa using (hx 1).pow p
      · simpa [show 1 + (p - 1) = p by omega] using (hx 0).mul ((hx 2).pow (p - 1))
    · simpa using (isHomogeneous_C (Fin 3) a).mul ((hx 0).pow p)
  · intro K _ _
    have : CharP K p := charP_of_injective_algebraMap' k p
    refine ⟨?_, ?_, ?_⟩
    · simp [rosenlichtAffine, zero_pow hn]
    · intro u v hu hv
      simp only [rosenlichtAffine, map_add, map_sub, map_mul, map_pow, eval_X, eval_C,
        Pi.add_apply, add_pow_char _ _ p] at hu hv ⊢
      linear_combination hu + hv
    · intro u
      simp [rosenlichtAffine]
  · intro y hy
    simp [rosenlichtInfChart, zero_pow hm] at hy
    apply ha (-y)
    rw [(hp.out.odd_of_ne_two (by omega)).neg_pow]
    linear_combination -hy
  · intro K _ _ α hα
    have : CharP K p := charP_of_injective_algebraMap' k p
    simp [rosenlichtInfChart, zero_pow hm, zero_pow hl,
      hα]
