import OMAStatements.S_mo_466661

open OMA.S_mo_466661


theorem OMA.solution : type_of% @OMA.S_mo_466661.main := by
  intro X _ _ _ a ha
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨{
      toFun := fun p => (p.1,p.1+p.2)
      invFun := fun p => (p.1,p.2-p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ _ => rfl⟩
  · constructor
    intro x y
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      induction y using QuotientAddGroup.induction_on with
      | _ y => exact QuotientAddGroup.eq.mpr (by trivial)
  · have ev : Continuous (fun p : C(X, ℝ) × (X × T × T) => p.1 p.2.1) := by fun_prop
    have c := AddCircle.continuous_mk' (1 : ℝ)
    exact continuous_snd.fst.prodMk (((c.comp ev).add continuous_snd.snd.fst).prodMk
      ((c.comp (continuous_const.mul ev)).add continuous_snd.snd.snd))
  · intro z
    simp [shear, AddCircle.coe_zero]
  · intro f g z
    simp [shear, mul_add, AddCircle.coe_add, add_assoc]
  · intro f g h
    ext x
    have eq := congrFun h (x,0,0)
    have h1 : ((f x - g x : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact add_right_cancel (congrArg (fun z => z.2.1) eq)
    have h2 : ((a * (f x - g x) : ℝ) : T) = 0 := by
      rw [mul_sub, AddCircle.coe_sub, sub_eq_zero]
      exact add_right_cancel (congrArg (fun z => z.2.2) eq)
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
    simp only [zsmul_eq_mul, mul_one] at hn hm
    rw [← hn] at hm
    by_cases hz : n = 0
    · exact sub_eq_zero.mp (by rw [← hn, hz, Int.cast_zero])
    · exact False.elim ((ha.mul_intCast hz).ne_int m hm.symm)
