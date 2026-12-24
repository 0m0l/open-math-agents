import OMAStatements.S_mo_47035
/-
Source: https://mathoverflow.net/questions/47035
Credit: @Kay0k1
Abstract triangulation graph reduction: given completeness and soundness of moves for sphere recognition, each finite input set admits one uniform move budget deciding recognition. Intermediate vertices unrestricted. No computable growth estimate or proof of topological premises.
-/

theorem OMA.solution : type_of% @OMA.S_mo_47035.main := by
  intro T move sphere standard h inputs
  classical
  have aux : ∀ t, ∃ b : ℕ, sphere t → ∃ p : List T, p.length ≤ b ∧ (t :: p).IsChain move ∧ (t :: p).getLast? = some standard := by
    intro t
    by_cases ht : sphere t
    · obtain ⟨p,hp⟩ := (h t).mp ht
      exact ⟨p.length, fun _ => ⟨p, le_rfl, hp⟩⟩
    · exact ⟨0, fun hs => (ht hs).elim⟩
  choose b hb using aux
  refine ⟨inputs.sup b, ?_⟩
  intro t ht
  constructor
  · intro hs
    obtain ⟨p,hp,hq⟩ := hb t hs
    exact ⟨p, hp.trans (Finset.le_sup ht), hq⟩
  · rintro ⟨p,_,hp⟩
    exact (h t).mpr ⟨p,hp⟩
