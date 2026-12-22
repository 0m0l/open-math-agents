import OMAStatements.S_mo_253244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ ρ z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ⟨?_, ?_⟩⟩
      · have h1 := congrArg SemidirectProduct.left (h ⟨a, 1⟩)
        simpa using h1
      · have h1 := congrArg SemidirectProduct.left (h ⟨1, b⟩)
        simpa using h1
      · have h1 := congrArg SemidirectProduct.right (h ⟨1, b⟩)
        simpa using h1
    · rintro ⟨h1, h2⟩ g
      ext
      · simp only [SemidirectProduct.mul_left]
        rw [(h2 g.right).1, h1]
      · simp only [SemidirectProduct.mul_right]
        exact (h2 g.right).2
  · intro A B _ _ ρ
    constructor
    · rintro ⟨e⟩ b a
      have hc : ∀ x y : A ⋊[ρ] B, x * y = y * x := by
        intro x y; apply e.injective; rw [map_mul, map_mul, mul_comm]
      have h1 := congrArg SemidirectProduct.left (hc ⟨1, b⟩ ⟨a, 1⟩)
      simpa using h1
    · intro h
      exact ⟨{ toFun := fun z => (z.left, z.right)
               invFun := fun p => ⟨p.1, p.2⟩
               left_inv := fun z => rfl
               right_inv := fun p => rfl
               map_mul' := by
                 intro x y
                 simp [h] }⟩
