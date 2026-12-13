import OMAStatements.S_mo_385743

open DihedralGroup

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  let f : DihedralGroup 0 → DihedralGroup 0
    | r z => r (m * z)
    | sr z => sr (m * z)
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := f
      map_one' := by
        change r (m * 0) = r 0
        rw [mul_zero]
      map_mul' := by
        rintro (x | x) (y | y) <;> simp [f, mul_add, mul_sub] }
  refine ⟨φ, ?_, fun _ => rfl, fun _ => rfl⟩
  intro x y h
  cases x with
  | r x =>
    cases y with
    | r y => exact congrArg r (mul_left_cancel₀ hm (r.inj h))
    | sr y => change r (m * x) = sr (m * y) at h; cases h
  | sr x =>
    cases y with
    | r y => change sr (m * x) = r (m * y) at h; cases h
    | sr y => exact congrArg sr (mul_left_cancel₀ hm (sr.inj h))
