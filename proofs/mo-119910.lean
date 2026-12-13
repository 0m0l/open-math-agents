import OMAStatements.S_mo_119910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  set a : AddCircle (1:ℝ) := ((√2 : ℝ) : AddCircle (1:ℝ)) with ha_def
  have ha : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff, ha_def, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    intro q hq
    rw [div_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  let φ : ℚ →+ AddCircle (1:ℝ) := (QuotientAddGroup.mk' _).comp (Rat.castHom ℝ).toAddMonoidHom
  have hφ : ∀ q : ℚ, φ q = ((q : ℝ) : AddCircle (1:ℝ)) := fun q => rfl
  have hinfΛ : Infinite φ.range := by
    refine Set.infinite_coe_iff.mpr ?_
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => φ (1 / ((n:ℚ) + 1))) ?_ ?_
    · intro m n hmn
      have h1 : ∀ k : ℕ, addOrderOf (φ (1 / ((k:ℚ) + 1))) = k + 1 := by
        intro k
        rw [hφ]
        have := AddCircle.addOrderOf_period_div (p := (1:ℝ)) (n := k + 1) (by omega)
        push_cast at this ⊢
        exact this
      have := congrArg addOrderOf hmn
      simp only [h1] at this
      omega
    · intro n
      exact ⟨_, rfl⟩
  have htor : ∀ x ∈ φ.range, IsOfFinAddOrder x := by
    rintro x ⟨q, rfl⟩
    rw [← addOrderOf_pos_iff, hφ]
    have := AddCircle.addOrderOf_coe_rat (p := (1:ℝ)) (q := q)
    rw [mul_one] at this
    rw [this]
    exact q.den_pos
  refine ⟨AddSubgroup.zmultiples a, φ.range, ?_, ?_, ?_, ?_, ?_, hinfΛ, ⟨a, AddSubgroup.mem_zmultiples a, ha, rfl⟩, htor⟩
  · rw [AddSubgroup.coe_zmultiples, ← DenseRange]
    exact AddCircle.denseRange_zsmul_iff.mpr ha
  · rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples]
    intro b hb heq
    have hfin : IsOfFinAddOrder b := addOrderOf_pos_iff.mp (Nat.pos_of_ne_zero hb)
    have := hfin.finite_zmultiples
    rw [← heq] at this
    exact (Set.infinite_coe_iff.mp hinfΛ) this
  · have : ((AddSubgroup.zmultiples a : AddSubgroup (AddCircle (1:ℝ))) : Set (AddCircle (1:ℝ))).Countable := by
      rw [AddSubgroup.coe_zmultiples]; exact Set.countable_range _
    exact this.to_subtype
  · refine Set.infinite_coe_iff.mpr ?_
    exact infinite_zmultiples.mpr (addOrderOf_eq_zero_iff.mp ha)
  · have : ((φ.range : AddSubgroup (AddCircle (1:ℝ))) : Set (AddCircle (1:ℝ))).Countable := by
      rw [AddMonoidHom.coe_range]; exact Set.countable_range _
    exact this.to_subtype
