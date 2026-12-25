import OMAStatements.S_mo_466661

open OMA.S_mo_466661

theorem OMA.solution : type_of% @OMA.S_mo_466661.main := by
  intro X _ _ _ a ha
  refine ⟨inferInstance, ?_, QuotientAddGroup.subsingleton_quotient_top, ?_, ?_, ?_, ?_⟩
  · refine ⟨{
      toFun := fun p => (p.1, p.1 + p.2)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }, fun _ _ => rfl⟩
  · unfold shear
    fun_prop
  · intro z
    simp [shear]
  · intro f g z
    simp [shear, mul_add, add_assoc]
  · intro f g h
    ext x
    have e := congrFun h (x, 0, 0)
    simp only [shear, add_zero, Prod.mk.injEq, true_and] at e
    have h₁ : ((f x - g x : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, e.1, sub_self]
    have h₂ : ((a * (f x - g x) : ℝ) : T) = 0 := by
      rw [mul_sub, AddCircle.coe_sub, e.2, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h₁
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h₂
    simp only [zsmul_eq_mul, mul_one] at hn hm
    by_contra hne
    apply ha
    refine ⟨(m : ℚ) / n, ?_⟩
    push_cast
    rw [hn, hm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
