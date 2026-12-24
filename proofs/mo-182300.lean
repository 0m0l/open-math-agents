import OMAStatements.S_mo_182300

open OMA.S_mo_182300

theorem OMA.solution : type_of% @OMA.S_mo_182300.main := by
  classical
  refine ⟨ℕ∞, inferInstance, ⟨.id _, .id _, fun x => if x = ⊤ then ⊤ else 0, fun x y h => ?_, fun _ => le_rfl,
    fun hc => ?_⟩, ⟨{ toFun _ := ⊤, monotone' _ _ _ := le_rfl, le_closure' _ := le_top, idempotent' _ := rfl },
    .id _, id, monotone_id, .id, fun h => ENat.top_ne_zero (le_zero_iff.1 (h 0))⟩⟩
  · dsimp only; split_ifs <;> simp_all
  · exact absurd ((hc (Set.range_nonempty _) Nat.mono_cast.directed_le.directedOn_range
      (ENat.iSup_natCast ▸ isLUB_iSup)).2 (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; simp) : _ ≤ (0 : ℕ∞)) (by simp)
