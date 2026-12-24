import OMAStatements.S_mo_294550

/-!
Source: https://mathoverflow.net/questions/294550
Credit: @Kay0k1

Conditional isogeny test for 1109.a: if the Galois action is transitive on nonzero p-torsion, any stable kernel containing an element of exact p-power order contains the whole p-torsion. No computation of Galois images or unconditional isolation claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_294550.main := by
  intro A G _ act p K stable trans n z hz hn he y hy
  by_cases h : y = 0
  · rw [h]; exact K.zero_mem
  have hp : p • (p^n • z) = 0 := by rw [← mul_smul, ← pow_succ', he]
  obtain ⟨g,rfl⟩ := trans _ _ hn hp h hy
  exact stable g _ (K.nsmul_mem hz _)
