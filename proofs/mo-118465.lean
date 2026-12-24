import OMAStatements.S_mo_118465

-- Problem: mo-118465
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_118465.main := by
  intro K _ A B m c
  constructor
  · intro x
    constructor <;> intro h <;> linear_combination -h
  · intro x y hne hx hy
    -- Interpolate the line residual at z, using x + y + z = m².
    let z := m ^ 2 - x - y
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (z - y) * hx + (x - z) * hy
