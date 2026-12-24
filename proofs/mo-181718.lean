import OMAStatements.S_mo_181718

open OMA.S_mo_181718

theorem OMA.solution : type_of% @OMA.S_mo_181718.main := by
  intro R _ I h
  have inv : ∀ x ∈ I, (1 + x) * (1 - x) = 1 := by
    intro x hx
    calc
      _ = 1 - x * x := by ring
      _ = 1 := by rw [h x hx x hx, sub_zero]
  let f : Multiplicative I → onePlusSubgroup R I := fun x =>
    ⟨⟨1 + x.toAdd.val, 1 - x.toAdd.val, inv _ x.toAdd.property,
      by rw [mul_comm]; exact inv _ x.toAdd.property⟩, by
      change 1 + x.toAdd.val - 1 ∈ I
      rw [add_comm, add_sub_cancel_right]
      exact x.toAdd.property⟩
  let g : onePlusSubgroup R I → Multiplicative I := fun u =>
    Multiplicative.ofAdd ⟨(u.val : R) - 1, u.property⟩
  refine ⟨inv, ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
                   map_mul' := ?_ }, fun x => rfl⟩⟩
  · intro x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change 1 + x.toAdd.val - 1 = x.toAdd.val
    ring
  · intro u
    apply Subtype.ext
    apply Units.ext
    change 1 + ((u.val : R) - 1) = (u.val : R)
    ring
  · intro x y
    apply Subtype.ext
    apply Units.ext
    change 1 + (x.toAdd.val + y.toAdd.val) = (1 + x.toAdd.val) * (1 + y.toAdd.val)
    rw [add_mul, mul_add x.toAdd.val, h _ x.toAdd.property _ y.toAdd.property]
    ring
