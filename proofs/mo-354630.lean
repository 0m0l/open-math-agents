import OMAStatements.S_mo_354630

namespace OMA.S_mo_354630

open Matrix MatrixGroups

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev F := ZMod 5
private abbrev SL3 := SL(3, F)
private abbrev SL4 := SL(4, F)
private abbrev PSL4 := PSL(4, F)

private theorem center3_trivial : Subgroup.center SL3 = ⊥ := by
  apply le_antisymm _ bot_le
  intro A ha
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ha
  have hr' : r ^ 3 = 1 := by simpa using hr
  have hroot : ∀ a : ZMod 5, a ^ 3 = 1 → a = 1 := by decide
  have hr1 := hroot r hr'
  subst r
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  simpa using he.symm

private theorem block_component (A : SL3) (i j : Fin 3) :
    (block A).val (blockIndex (Sum.inl i)) (blockIndex (Sum.inl j)) = A.val i j := by
  change (reindex blockIndex blockIndex (fromBlocks A.val 0 0 1))
    (blockIndex (Sum.inl i)) (blockIndex (Sum.inl j)) = A.val i j
  simp [reindex_apply]

private theorem block_last (A : SL3) :
    (block A).val (blockIndex (Sum.inr 0)) (blockIndex (Sum.inr 0)) = 1 := by
  change (reindex blockIndex blockIndex (fromBlocks A.val 0 0 1))
    (blockIndex (Sum.inr 0)) (blockIndex (Sum.inr 0)) = 1
  simp [reindex_apply]

private theorem projectiveBlock_injective : Function.Injective projectiveBlock := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hmem : block A ∈ Subgroup.center SL4 := (QuotientGroup.eq_one_iff _).mp hA
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hmem
  have hr1 : r = 1 := by
    have hdiag := congrFun (congrFun hr (blockIndex (Sum.inr 0))) (blockIndex (Sum.inr 0))
    simpa [block_last, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using hdiag
  subst r
  apply Subtype.ext
  ext i j
  have hentry := congrFun (congrFun hr (blockIndex (Sum.inl i))) (blockIndex (Sum.inl j))
  simpa [block_component, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply] using hentry.symm

private def xdiag : Fin 3 → ZMod 5 := ![1, 3, 2]
private def ydiag : Fin 3 → ZMod 5 := ![2, 2, 4]

private def x : SL3 := ⟨diagonal xdiag, by rw [det_diagonal, Fin.prod_univ_three]; decide⟩
private def y : SL3 := ⟨diagonal ydiag, by rw [det_diagonal, Fin.prod_univ_three]; decide⟩

private def scalar2 : SL4 := ⟨Matrix.scalar (Fin 4) (2 : ZMod 5), by
  change (diagonal (fun _ : Fin 4 => (2 : ZMod 5))).det = 1
  rw [det_diagonal]
  decide⟩

private def σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3

private def Q : SL4 := ⟨σ.permMatrix (ZMod 5), by
  rw [Matrix.det_permutation]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h03]⟩

private theorem projective_conjugate :
    ∃ t : MulAut PSL4, t (projectiveBlock x) = projectiveBlock y := by
  let π : SL4 →* PSL4 := QuotientGroup.mk' _
  have hz : π scalar2 = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨2, by rw [Fintype.card_fin]; decide, rfl⟩
  have he : Q * (scalar2 * block x) = block y * Q := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hp : π Q * projectiveBlock x = projectiveBlock y * π Q := by
    have h := congrArg π he
    simpa only [map_mul, hz, one_mul, projectiveBlock, MonoidHom.comp_apply] using h
  refine ⟨MulAut.conj (π Q), ?_⟩
  change π Q * projectiveBlock x * (π Q)⁻¹ = projectiveBlock y
  rw [hp, mul_assoc, mul_inv_cancel, mul_one]

private theorem x_offdiag_zero (A : SL3) (h : A * x = x * A) (i j : Fin 3) (hij : i ≠ j) :
    A.val i j = 0 := by
  have hinj : ∀ i j, xdiag i = xdiag j → i = j := by decide
  have he := congrArg (fun g : SL3 => g.val i j) h
  change (A.val * diagonal xdiag) i j = (diagonal xdiag * A.val) i j at he
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hz : A.val i j * (xdiag j - xdiag i) = 0 := by
    rw [mul_sub, mul_comm (A.val i j) (xdiag i), sub_eq_zero]
    exact he
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (fun hs => hij (hinj j i hs).symm))

private theorem commuting_x_commute (A B : SL3) (hA : A * x = x * A) (hB : B * x = x * B) :
    A * B = B * A := by
  have hdiag (U : SL3) (hU : U * x = x * U) : U.val = diagonal fun i => U.val i i := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ h, x_offdiag_zero _ hU _ _ h]
  apply Subtype.ext
  change A.val * B.val = B.val * A.val
  rw [hdiag A hA, hdiag B hB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private def U : SL3 := SpecialLinearGroup.transvection
  (by decide : (0 : Fin 3) ≠ 1) (1 : F)

private def V : SL3 := SpecialLinearGroup.transvection
  (by decide : (1 : Fin 3) ≠ 0) (1 : F)

private theorem not_automorphism_conjugate : ¬ ∃ t : MulAut SL3, t x = y := by
  rintro ⟨t, ht⟩
  have hU : U * y = y * U := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hV : V * y = y * V := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have huv : U * V ≠ V * U := by
    intro he
    have h := congrArg (fun A : SL3 => A.val 0 0) he
    exact (by decide : (U * V).val 0 0 ≠ (V * U).val 0 0) h
  have htransport (A : SL3) (hA : A * y = y * A) :
      t.symm A * x = x * t.symm A := by
    apply t.injective
    simpa [map_mul, ht] using hA
  have h := commuting_x_commute _ _ (htransport U hU) (htransport V hV)
  exact huv (by simpa [map_mul] using congrArg t h)

end OMA.S_mo_354630

open OMA.S_mo_354630 in
theorem OMA.solution : type_of% @OMA.S_mo_354630.main :=
  ⟨center3_trivial, projectiveBlock_injective, x, y, projective_conjugate, not_automorphism_conjugate⟩
