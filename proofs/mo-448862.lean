import OMAStatements.S_mo_448862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ ev hev e N hN hpos
  have key : ∀ m, N m = ‖ev (e.symm m)‖ * N (e 1) := by
    intro m
    have : m = (e.symm m) • e 1 := by
      rw [← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
    conv_lhs => rw [this]
    exact hN _ _
  refine ⟨⟨fun z => ‖z‖ * N (e 1), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · fun_prop
  · intro z; positivity
  · intro z
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact norm_eq_zero.1 h
      · linarith
    · rintro rfl; simp
  · intro c z; simp only [norm_mul]; ring
  · intro z w
    have := mul_le_mul_of_nonneg_right (norm_add_le z w) hpos.le
    simpa [add_mul] using this
  · intro m; exact (key m).symm
  · rintro F ⟨_, hFm⟩
    funext z
    have := hFm (e (algebraMap ℂ A z))
    rw [key, e.symm_apply_apply, AlgHom.commutes] at this
    simpa using this
  · intro m
    rw [key m]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact norm_eq_zero.1 h
      · linarith
    · intro h; rw [h]; simp
