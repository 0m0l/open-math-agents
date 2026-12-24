import OMAStatements.S_mo_47819

-- Problem: mo-47819
-- Credit: @apullin

-- Orthogonality over the full dual, evaluated at the difference of two group elements.
private lemma character_kernel {A : Type*} [AddCommGroup A] [Fintype A]
    [Fintype (AddChar A ℂ)] [DecidableEq A] (x y : A) :
    (∑ χ : AddChar A ℂ, star (χ x) * χ y) =
      if y = x then (Fintype.card A : ℂ) else 0 := by
  have h := AddChar.sum_apply_eq_ite (y - x)
  simp only [sub_eq_zero] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr (by ext; simp)
  intro χ _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm]
  rfl

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_47819.main := by
  classical
  intro K L _ _ _ _ _ _ _ _ _ ζ Lfn h σ
  simp_rw [h, Finset.mul_sum _ _ (star _), ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, character_kernel]
  simp [Additive.ofMul.injective.eq_iff, ite_mul]
  rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card]
  exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _).symm
