import OMAStatements.S_mo_376294

theorem OMA.solution : type_of% @OMA.S_mo_376294.main := by
  intro L M _ _ f B h1 h2 h3 h4
  -- B 1 c = 1
  have B1 : ∀ c : M, B 1 c = 1 := by
    intro c
    have := h4 1 1 c
    simp only [mul_one, inv_one, one_mul] at this
    exact left_eq_mul.mp this
  -- the other expansion of the bracket of a product
  have T1 : ∀ a b c : M, B (a * b) c = B a (b * c * b⁻¹) * B b c := by
    intro a b c
    have := h4 b (b⁻¹ * a * b) c
    have e1 : b * (b⁻¹ * a * b) = a * b := by group
    have e2 : a * b * b⁻¹ = a := by group
    rw [e1, e2] at this
    exact this
  let act : M → L → L := fun m l => B m (f l) * l
  have f_act : ∀ m l, f (act m l) = m * f l * m⁻¹ := by
    intro m l
    show f (B m (f l) * l) = _
    rw [map_mul, h1]
    group
  have act_one : ∀ l, act 1 l = l := by
    intro l
    show B 1 (f l) * l = l
    rw [B1, one_mul]
  have act_mul : ∀ a b l, act (a * b) l = act a (act b l) := by
    intro a b l
    show B (a * b) (f l) * l = B a (f (act b l)) * act b l
    rw [f_act, T1]
    show B a (b * f l * b⁻¹) * B b (f l) * l = B a (b * f l * b⁻¹) * (B b (f l) * l)
    rw [mul_assoc]
  have act_hom : ∀ m l l', act m (l * l') = act m l * act m l' := by
    intro m l l'
    show B m (f (l * l')) * (l * l') = B m (f l) * l * (B m (f l') * l')
    rw [map_mul]
    set z := f l with hz
    set z' := f l' with hz'
    set k := B m z' with hk
    have s1 : B m (z * z') = (B (z * z') m)⁻¹ := h3 (z * z') m
    have s2 : B (z * z') m = B (z * z' * z⁻¹) (z * m * z⁻¹) * B z m := h4 z z' m
    have s3 : B (z * z' * z⁻¹) (z * m * z⁻¹) = (B (z * m * z⁻¹) (z * z' * z⁻¹))⁻¹ :=
      h3 (z * m * z⁻¹) (z * z' * z⁻¹)
    have s6 : B z m = (B m z)⁻¹ := h3 m z
    have s4 : B (z * m) z' = B (z * m * z⁻¹) (z * z' * z⁻¹) * B z z' := h4 z m z'
    have s5 : B (z * m) z' = B z (m * z' * m⁻¹) * k := T1 z m z'
    have s7 : B z (m * z' * m⁻¹) = l * (k * l') * l⁻¹ * (k * l')⁻¹ := by
      have e : m * z' * m⁻¹ = f (act m l') := by rw [f_act]
      rw [e, hz]
      exact h2 l (act m l')
    have s8 : B z z' = l * l' * l⁻¹ * l'⁻¹ := h2 l l'
    have hX : B (z * m * z⁻¹) (z * z' * z⁻¹) =
        l * (k * l') * l⁻¹ * (k * l')⁻¹ * k * (l * l' * l⁻¹ * l'⁻¹)⁻¹ := by
      rw [← s7, ← s8, ← s5, s4]
      group
    rw [s1, s2, s3, s6, hX]
    group
  let ψ : M → MulAut L := fun m =>
    { toFun := act m
      invFun := act m⁻¹
      left_inv := by
        intro l
        show act m⁻¹ (act m l) = l
        rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := by
        intro l
        show act m (act m⁻¹ l) = l
        rw [← act_mul, mul_inv_cancel, act_one]
      map_mul' := act_hom m }
  have hψ : ∀ m l, ψ m l = act m l := fun m l => rfl
  let φ : M →* MulAut L :=
    { toFun := ψ
      map_one' := by
        ext l
        rw [hψ, act_one]
        rfl
      map_mul' := by
        intro a b
        ext l
        rw [MulAut.mul_apply, hψ, hψ, hψ, act_mul] }
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro m l
    rfl
  · intro m l
    exact f_act m l
  · intro l l'
    show B (f l) (f l') * l' = l * l' * l⁻¹
    rw [h2]
    group
