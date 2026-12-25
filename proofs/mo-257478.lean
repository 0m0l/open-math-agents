import OMAStatements.S_mo_257478

open OMA.S_mo_257478

theorem OMA.solution : type_of% @OMA.S_mo_257478.main := by
  intro F _ n G S hSG hS
  let candidates : Set (Subgroup (Matrix.GeneralLinearGroup (Fin n) F)) :=
    {U | U ≤ G ∧ IsSplitTorus U}
  have bounds : ∀ c ⊆ candidates, IsChain (· ≤ ·) c → ∀ U ∈ c,
      ∃ V ∈ candidates, ∀ W ∈ c, W ≤ V := by
    intro c hc hchain U hU
    have hdir := hchain.directedOn
    have hne : c.Nonempty := ⟨U, hU⟩
    refine ⟨sSup c, ⟨sSup_le (fun W hW => (hc hW).1), ?_⟩,
      fun W hW => le_sSup hW⟩
    constructor
    · intro a ha b hb
      obtain ⟨A, hA, haA⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp ha
      obtain ⟨B, hB, hbB⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp hb
      obtain ⟨C, hC, hAC, hBC⟩ := hdir A hA B hB
      exact (hc hC).2.1 a (hAC haA) b (hBC hbB)
    · intro a ha
      obtain ⟨A, hA, haA⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp ha
      exact (hc hA).2.2 a haA
  obtain ⟨T, hST, hT, hmax⟩ := zorn_le_nonempty₀ candidates bounds S ⟨hSG, hS⟩
  refine ⟨T, hST, hT.1, hT.2, ?_⟩
  intro T' hT'G hT' hTT'
  exact le_antisymm (hmax (show T' ∈ candidates from ⟨hT'G, hT'⟩) hTT') hTT'
