import OMAStatements.S_mo_161226
open OMA.S_mo_161226

/-!
Pure algebra with `F * F = F` and `star F = F`; the tracial state is not needed.
With `c = comm F` one has `c (c (c z)) = c z`. Hence `z = c w` with `c z = 0` gives `z = c (c z) = 0`,
and `z = (z - c (c z)) + c (c z)` with `c (z - c (c z)) = 0`. For the inequality, with `x = c w`
and `y = x F - F x`, one checks `star y * y = star x * x`, so both norms are equal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161226.main := by
  intro _ _ _ _ _ _ _ _ F ⟨h1, h2⟩ _
  have h3 : ∀ z, comm F (comm F (comm F z)) = comm F z := by
    simp [S_mo_161226.comm, mul_sub, sub_mul, mul_assoc, h1.eq, h1.mul_self_mul]
  refine ⟨⟨Submodule.disjoint_def.2 fun z hk ⟨w, hw⟩ => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun z => ⟨_, _, ?_, ⟨comm F z, rfl⟩, sub_add_cancel z _⟩⟩,
    fun p _ _ ⟨w, hw⟩ => le_of_eq ?_⟩
  · rw [← hw, ← h3, hw, (hk : comm F z = 0), map_zero]
  · simp [h3]
  · subst hw
    unfold lpNorm
    congr 4
    simp [S_mo_161226.comm, h2.star_eq, mul_sub, sub_mul, mul_assoc, h1.eq, h1.mul_self_mul]
    abel
