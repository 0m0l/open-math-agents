import OMAStatements.S_mo_252545

open OMA.S_mo_252545
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_252545.main := by
  intro n φ k ⟨hk, P, hP⟩
  have rank (m : ℕ) : Module.finrank ℂ (angularWeightSpace φ (m+1)) =
      Fintype.card {j // 2*k j = m} := by
    have h0 (z : ℂˣ) : phase z ≠ 0 := by simp [phase]
    have sep (a c : ℤ) : (∀ z : ℂˣ, phase z ^ a = phase z ^ c) ↔ a = c := by
      refine ⟨fun h => ?_, by rintro rfl _; rfl⟩
      by_contra hc
      replace hc := sub_ne_zero.2 hc
      have := h (Units.mk0 _ (Complex.exp_ne_zero (Real.pi * Complex.I / (a-c : ℤ))))
      rw [← div_eq_one_iff_eq (zpow_ne_zero _ (h0 _)), ← zpow_sub₀ (h0 _)] at this
      norm_num [-Int.cast_sub, phase, Complex.norm_exp, ← Complex.exp_int_mul,
        mul_div_cancel₀, hc] at this
    let e := Matrix.toLin'OfInv (congrArg Subtype.val (mul_inv_cancel P))
      (congrArg Subtype.val (inv_mul_cancel P))
    let b := fun j : {j // 2*k j = m} => Pi.basisFun ℂ (Coordinates n) (Sum.inl j.1)
    have : (angularWeightSpace φ (m+1)).map e.toLinearMap = .span ℂ (Set.range b) := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      have he (z : ℂˣ) : (complexNormalForm k z).mulVec (e x) =
          e ((φ.onComplex z).val.mulVecLin x) := by
        change (complexNormalForm k z).mulVec ((P⁻¹ : Sp n).val.mulVec x) =
          (P⁻¹ : Sp n).val.mulVec ((φ.onComplex z).val.mulVec x)
        simp only [← hP z, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_assoc,
          mul_inv_cancel, mul_one]
      have key (i : Coordinates n) :
          (∀ z : ℂˣ, (complexNormalForm k z).mulVec (e x) i = phase z ^ (m+1) * e x i) ↔
          (e x i ≠ 0 → i ∈ Sum.inl '' {j | 2*k j = m}) := by
        have hd (z : ℂˣ) : (complexNormalForm k z).mulVec (e x) i = phase z ^
            (Sum.elim (fun j => ((2*k j+1 : ℕ) : ℤ)) (fun j => -((2*k j+1 : ℕ) : ℤ)) i) * e x i := by
          rw [complexNormalForm, Matrix.mulVec_diagonal]
          cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, zpow_natCast]
        simp only [hd, ← zpow_natCast (phase _) (m+1), mul_eq_mul_right_iff]
        by_cases hx : e x i = 0
        · simp [hx]
        · rw [forall_congr' fun z => or_iff_left hx, sep]
          cases i <;> simp [hx, -Nat.cast_add, -Nat.cast_mul, -Nat.cast_ofNat] <;> omega
      rw [Submodule.mem_map_equiv, e.symm_apply_apply,
        show Set.range b = Pi.basisFun ℂ (Coordinates n) '' (Sum.inl '' {j | 2*k j = m}) by
          rw [Set.image_image, Set.image_eq_range]; rfl,
        Module.Basis.mem_span_image]
      simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr,
        ← key, angularWeightSpace, Submodule.mem_iInf, LinearMap.mem_ker,
        LinearMap.sub_apply, sub_eq_zero]
      rw [forall_comm]
      refine forall_congr' fun z => ?_
      rw [← e.injective.eq_iff, ← he, funext_iff]
      simp
    rw [← e.finrank_map_eq, this]
    exact finrank_span_eq_card ((Pi.basisFun ℂ _).linearIndependent.comp _
      (Sum.inl_injective.comp Subtype.val_injective))
  have h (m : ℕ) : Complex.I ^ ((m+2) * Fintype.card {j // 2*k j = m}) =
      ∏ j, if 2*k j = m then (-1 : ℂ) ^ (k j+1) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, pow_mul, Fintype.card_subtype,
      ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain rfl := (Finset.mem_filter.1 hj).2
    rw [← Complex.I_sq, ← pow_mul]
    ring_nf
  simp only [rootNumber, rank, h]
  rw [finprod_prod_comm]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [finprod_eq_single _ (2*k j) fun m hm => if_neg hm.symm, if_pos rfl]
  · exact fun j _ => (Set.finite_singleton (2*k j)).subset fun m hm =>
      by_contra fun h => hm (if_neg (Ne.symm h))
