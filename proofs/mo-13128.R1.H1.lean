import OMAReductions.R_mo_13128_R1

/-! A nonempty balanced spectrum hits every residue class. The singleton
case has optimal modulus one attained by the unique spectrum [0].
Credit: @RGerhardt-Pressmind. -/
namespace JacobiSpectrumBounds

open OMA.S_mo_13128 Finset

theorem weight_pos {N : ℕ} {v : List ℕ} (hv : Valid N v) (i : Fin v.length) :
    0 < weight v i := by
  apply inv_pos.mpr
  apply Finset.prod_pos
  intro j hj
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  exact_mod_cast (hv.2.2.1.injective.ne (Finset.mem_erase.mp hj).1.symm)

theorem modulus_le {N M : ℕ} (hN : 0 < N) (hm : Feasible N M) : M ≤ N := by
  obtain ⟨v,hv,hp,hbal⟩ := hm
  let i₀ : Fin v.length := ⟨0, hv.1.symm ▸ hN⟩
  let residue (i : Fin v.length) : Fin M := ⟨v.get i % M,Nat.mod_lt _ hp⟩
  have hpos : 0 < mass v M (residue i₀) := by
    unfold mass
    apply Finset.sum_pos'
    · intro i hi
      split
      · exact (weight_pos hv i).le
      · exact le_rfl
    · exact ⟨i₀, mem_univ _, by simpa [residue] using weight_pos hv i₀⟩
  have hs : Function.Surjective residue := by
    intro r
    by_contra! h
    have hz : mass v M r = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : v.get i % M ≠ r.val := fun he => h i (Fin.ext he)
      exact if_neg hne
    exact hpos.ne' ((hbal (residue i₀) r).trans hz)
  simpa [← hv.1] using Fintype.card_le_of_surjective residue hs

end JacobiSpectrumBounds

theorem OMA.solution : OMA.R_mo_13128_R1.H1 := by
  intro N M hN hm
  exact JacobiSpectrumBounds.modulus_le hN hm
