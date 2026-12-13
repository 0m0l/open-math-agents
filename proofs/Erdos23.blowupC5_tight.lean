import FormalConjectures.ErdosProblems.«23»

/-! Adapted from the incumbent edge-disjoint pentagon construction (Formal Conjectures
and open-math-agents contributors). Simplify edge-set membership before constructing
the missing side. Recover the pentagon directly from its two endpoint labels. -/

open SimpleGraph Erdos23 Finset

theorem OMA.solution : type_of% @Erdos23.blowupC5_tight := by
  rintro n hn H _ ⟨color⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let v (p : Fin n × Fin n) (i : Fin 5) :=
    (i, ![p.1, p.2, p.1, p.2, p.1 + p.2] i)
  classical
  rw [show n ^ 2 = (univ : Finset (Fin n × Fin n)).card by simp [sq]]
  apply card_le_card_of_forall_subsingleton (fun p e => ∃ i, e = s(v p i, v p (i + 1)))
  · intro p _
    obtain ⟨i, same⟩ := (by decide : ∀ c : Fin 5 → Fin 2, ∃ i, c i = c (i + 1)) (color ∘ v p)
    refine ⟨_, mem_sdiff.2 ⟨mem_edgeFinset.2 ?_, fun h => color.valid (mem_edgeFinset.1 h) same⟩, i, rfl⟩
    exact ⟨by grind, .inl (.inl rfl)⟩
  · rintro e _ p ⟨_, i, rfl⟩ q ⟨_, j, h⟩
    simp only [Sym2.eq_iff, v, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl,x⟩,_,y⟩|_
    · fin_cases i <;> ext <;> simp_all [Fin.isValue]
    · omega
