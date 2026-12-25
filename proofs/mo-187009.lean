import OMAStatements.S_mo_187009

open OMA.S_mo_187009

theorem OMA.solution : type_of% @OMA.S_mo_187009.main := by
  intro α _ S P ε σ hPS hAbs hMem hInv hNeg
  have hCancel : ∑ a ∈ P, ε a = 0 := by
    refine Finset.sum_involution (fun a _ => σ a) ?_ ?_ hMem hInv
    · intro a ha
      rw [hNeg a ha, add_neg_cancel]
    · intro a ha hNonzero hFixed
      have h := hNeg a ha
      rw [hFixed] at h
      exact hNonzero (by omega)
  have hSum : ∑ a ∈ S \ P, ε a = ∑ a ∈ S, ε a := by
    simpa only [hCancel, add_zero] using (Finset.sum_sdiff (f := ε) hPS)
  rw [← hSum]
  calc
    |∑ a ∈ S \ P, ε a| ≤ ∑ a ∈ S \ P, |ε a| :=
      Finset.abs_sum_le_sum_abs ε (S \ P)
    _ = ((S \ P).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun a ha => hAbs a (Finset.mem_sdiff.mp ha).1)]
      simp
