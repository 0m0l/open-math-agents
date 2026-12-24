import OMAStatements.S_mo_81837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81837.main := by
  have h1 : ∀ N M : ℕ, N ∣ M → OMA.S_mo_81837.gamma0 M ≤ OMA.S_mo_81837.gamma0 N := by
    intro N M h g hg
    exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hg
  refine ⟨h1, fun p N M h => h1 _ _ (pow_dvd_pow p h), ?_, ?_⟩
  · intro V _ _ N M h v hv g hg
    exact hv g (h1 N M h hg)
  · intro N hN red
    have : NeZero N := ⟨by omega⟩
    refine ⟨inferInstance, ?_, inferInstance⟩
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod N) => A.1 1 0) hg
    change (N : ℤ) ∣ g.1 1 0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [red] using this
