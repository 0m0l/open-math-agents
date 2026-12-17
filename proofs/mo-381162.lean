import OMAStatements.S_mo_381162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381162.main := by
  refine ⟨?_, ?_⟩
  · intro L _ _ M _ reals hinj
    by_contra! hcon
    choose φ hφ using hcon
    have hφi : Function.Injective φ := by
      intro r s hrs
      apply hinj
      have h1 := (hφ s (reals s)).2 rfl
      rw [← hrs] at h1
      exact ((hφ r (reals s)).1 h1).symm
    exact Cardinal.not_countable_real (Set.countable_univ_iff.2 hφi.countable)
  · intro M _ reals hinj
    exact Cardinal.not_countable_real (Set.countable_univ_iff.2 hinj.countable)
