import OMAStatements.S_mo_74436
open OMA.S_mo_74436

-- Each row of L is x ↦ x ⬝ᵥ c with c a 0/1 vector having at most one 1 (test on basis vectors and pairs).
-- Uniqueness: the test vector k ↦ k + 1 separates all elements of P n.
theorem OMA.solution : type_of% @OMA.S_mo_74436.main := by
  refine ⟨fun m n L => ⟨fun h => ?_, fun ⟨f, ⟨_, hf⟩, _⟩ x hx i => ?_⟩, fun _ _ => rfl, fun m n k f g hg x => funext fun i => ?_⟩
  · have H i : ∃ a : P n, ∀ x, L x i = (a.map x).getD 0 := by
      obtain ⟨c, s⟩ : ∃ c, ∀ x, L x i = x ⬝ᵥ c := ⟨_, fun x => by rw [L.pi_apply_eq_sum_univ, Finset.sum_apply]; rfl⟩
      have hc j := h (Pi.single j 1) (by simp [vertex, Pi.single_apply, em']) i
      simp [s] at hc
      rcases em (∃ j, c j = 1) with ⟨j, hj⟩ | hj
      · refine ⟨some j, fun x => ?_⟩
        rw [s, dotProduct, Finset.sum_eq_single j] <;> simp [hj]
        intro k hk
        have := h (Pi.single j 1 + Pi.single k 1) (fun t => by by_cases j = t <;> by_cases k = t <;> simp_all) i
        rcases hc k with h' | h' <;> simp_all
      · exact ⟨none, fun x => by simp [s, dotProduct, fun k => (hc k).resolve_right (hj ⟨k, ·⟩)]⟩
    choose a ha using H
    refine ⟨(·.bind a), ⟨rfl, fun x => funext (ha · x)⟩, fun g hg => funext fun | none => hg.1 | some i => ?_⟩
    have := (congrFun (hg.2 fun k => k + 1) i).symm.trans (ha i _)
    revert this
    unfold pull
    cases g (some i) <;> cases h : a i <;> simp [h, Fin.ext_iff] <;> intro <;> linarith
  · rw [hf]
    unfold pull
    cases f (some i) <;> simp
    exact hx _
  · cases h : f (some i) <;> simp [pull, h, hg]
