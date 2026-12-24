import OMAStatements.S_mo_458549

/-!
Source: https://mathoverflow.net/questions/458549
Credit: @Kay0k1

Conditional mod-two counting rule for a double cover. If rigid lifted triangles form a free deck involution with each downstairs triangle exactly one orbit, then six lifts give three downstairs triangles and odd count. Does not establish analytic rigidity or the pictured orbit data.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458549.main := by
  classical
  intro U D _ _ p τ hs hf ho
  have h : Fintype.card U = 2 * Fintype.card D := by
    calc
      _ = ∑ d : D, Fintype.card {u // p u = d} := (Fintype.card_congr (Equiv.sigmaFiberEquiv p)).symm.trans (by rw [Fintype.card_sigma])
      _ = ∑ _d : D, 2 := by
        apply Finset.sum_congr rfl
        intro d _
        obtain ⟨u,rfl⟩ := hs d
        rw [Fintype.card_subtype]
        have he : Finset.univ.filter (fun v => p v = p u) = {u, τ u} := by
          ext v
          simp [ho u v]
        rw [he]
        simp [Ne.symm (hf u)]
      _ = _ := by simp [mul_comm]
  exact ⟨h, fun h6 => ⟨1, by omega⟩⟩
