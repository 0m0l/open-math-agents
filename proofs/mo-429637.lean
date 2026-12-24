import OMAStatements.S_mo_429637

/-!
Source: https://mathoverflow.net/questions/429637
Credit: @Kay0k1

Mod-two bar model only: the cyclic carry cocycle squares to a cochain pairing to one on the explicit degree-four bar cycle sum [1|i|1|j]. Every coboundary pairs to zero by cyclic reindexing. No manifold realization.
-/

open OMA.S_mo_429637

theorem OMA.solution : type_of% @OMA.S_mo_429637.main := by
  skip
  refine ⟨?_, ?_, ?_⟩
  · skip
    decide
  · skip
    decide
  · intro g
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    rw [Fintype.sum_equiv (Equiv.addLeft (1 : ZMod 4))
      (fun i => ∑ j, g (1+i) 1 j) (fun i => ∑ j, g i 1 j) (fun _ => rfl),
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod 4))
      (fun i => ∑ j, g 1 (i+1) j) (fun i => ∑ j, g 1 i j) (fun _ => rfl)]
    have e (i : ZMod 4) : (∑ j, g 1 i (1+j)) = ∑ j, g 1 i j :=
      Fintype.sum_equiv (Equiv.addLeft 1) _ _ (fun _ => rfl)
    simp_rw [e]
    have two : (2 : ZMod 2) = 0 := by decide
    have four : (↑(4 : ℕ) : ZMod 2) = 0 := by decide
    simp only [four, zero_mul, Finset.sum_const_zero, add_zero]
    linear_combination ((∑ i, ∑ j, g i 1 j) + (∑ i, ∑ j, g 1 i j)) * two
