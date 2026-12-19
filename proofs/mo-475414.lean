import OMAStatements.S_mo_475414

-- one divisibility lemma h for the inertia kernel, then simp/simp_all for each set inclusion.
theorem OMA.solution : type_of% @OMA.S_mo_475414.main := by
  intro F L G U _ _ _ _ v w N r s _ f _ a b c e o n t
  have h x : s (r x) = 1 ↔ ↑f ∣ (v x).toAdd := by rw [t, ← o, orderOf_dvd_iff_zpow_eq_one]
  refine ⟨Set.ext fun g => ⟨?_, fun q => ?_⟩, Set.ext h, fun x _ => by simp_all, fun q => ?_⟩
  · rintro ⟨x, _, rfl⟩
    simp_all
  · obtain ⟨x, rfl⟩ := c g
    have ⟨k, p⟩ := (h x).1 q
    have ⟨y, m⟩ := b (.ofAdd k)
    exact ⟨x / N y, by simp [← toAdd_eq_zero, n, m, p], by simp [← MonoidHom.mem_ker, e]⟩
  · have ⟨x, p⟩ := a (.ofAdd f)
    have := q ((h x).2 (by simp [p]))
    simp_all
