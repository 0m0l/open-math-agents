import OMAStatements.S_mo_273037

-- Counterexample on `[2]`: the complete relation is critical, but its proper
-- sub-relation `i ≤ j` is not, since the identity relation has the same rank.
-- L: a reflexive relation on Fin 2 missing a pair has rank 2 (IsLeast.csInf_eq, det ≠ 0).
open OMA.S_mo_273037 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273037.main) := fun h => by
  have L S (hr : ∀ i : Fin 2, S i i) i j (h : ¬ S i j) : rk S = 2 :=
    IsLeast.csInf_eq ⟨⟨1, by simp, fun a b hab => one_apply_ne fun e => hab (e ▸ hr a), by simp⟩, fun r ⟨M, hd, hz, e⟩ => by
      rw [← e, M.rank_of_isUnit, Fintype.card_fin]
      simp [isUnit_iff_isUnit_det, det_fin_two]
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have := (h 2 (fun _ _ => True) (· ≤ ·) ⟨fun _ => trivial, fun S ⟨hr, _, i, j, _, hij⟩ => by rw [L S hr i j hij]; exact Nat.lt_succ_of_le (le_trans (Nat.sInf_le ⟨vecMulVec 1 1, by simp, by simp, rfl⟩) (rank_vecMulVec_le _ _))⟩ (by unfold ProperSub; decide)).2 (· = ·) (by unfold ProperSub; decide)
  rw [L _ le_refl 1 0 (by decide), L _ Eq.refl 0 1 (by decide)] at this
  omega
