import OMAStatements.S_mo_366586

theorem OMA.solution : type_of% @OMA.S_mo_366586.main := by
  intro HX HN HQ _ _ _ α β δ hab hbd hda hQ
  have surj (i : ℕ) (hi : 1 ≤ i) : Function.Surjective (α i) := by
    intro y
    haveI := hQ i hi
    rw [← AddMonoidHom.mem_range, hab, AddMonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  have inj (h : Function.Surjective (α 0)) : Function.Injective (δ 0) := by
    intro x y he
    have hm := ((δ 0).sub_mem_ker_iff).mpr he
    rw [← hbd, AddMonoidHom.mem_range] at hm
    obtain ⟨z, hz⟩ := hm
    apply sub_eq_zero.mp
    rw [← hz, ← AddMonoidHom.mem_ker, ← hab, AddMonoidHom.mem_range]
    exact h z
  refine ⟨?_, fun h => ⟨inj h, surj 1 le_rfl, (hda 0).symm⟩, ?_⟩
  · intro i hi
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i =>
      refine ⟨?_, surj _ (Nat.succ_le_succ (Nat.zero_le i))⟩
      intro x y he
      have hm := ((α (i + 1)).sub_mem_ker_iff).mpr he
      rw [← hda, AddMonoidHom.mem_range] at hm
      obtain ⟨z, hz⟩ := hm
      haveI := hQ i (Nat.le_of_succ_le_succ hi)
      apply sub_eq_zero.mp
      rw [← hz, Subsingleton.elim z 0, map_zero]
  · intro h hN hnon
    refine ⟨⟨inj h, ?_⟩, ?_⟩
    · intro y
      rw [← AddMonoidHom.mem_range, hda, AddMonoidHom.mem_ker]
      exact hN.elim _ _
    · intro ha
      obtain ⟨x, y, hxy⟩ := hnon
      exact hxy (inj h (ha (hN.elim _ _)))
