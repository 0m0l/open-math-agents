import OMAStatements.S_mo_436347

open OMA.S_mo_436347 Finset

theorem OMA.solution : type_of% @OMA.S_mo_436347.main := by
  intro k a
  refine ⟨a.testBit, fun _ _ => rfl, ?_⟩
  intro h
  let T (n : ℕ) (w : ℕ × ℕ) : Prop := w = (n, a)
  have hp : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => T p.1 p.2) :=
    Primrec.eq.comp Primrec.snd (Primrec.fst.pair (Primrec.const a))
  have ht : IsTest T := by
    obtain ⟨d, hd⟩ := hp
    have hc : ComputablePred (fun p : ℕ × (ℕ × ℕ) => T p.1 p.2) := ⟨d, Primrec.to_comp hd⟩
    refine ⟨hc.to_re, ?_⟩
    intro n s hs
    have hsub : s ⊆ {(n, a)} := fun w hw => mem_singleton.mpr (hs w hw)
    aesop
  obtain ⟨n, hn⟩ := h T ht
  tauto
