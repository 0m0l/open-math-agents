import OMAStatements.S_mo_340012

open OMA.S_mo_340012

theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro K inst h2 s a0 a1 b0 b1 hs
  have hp : ∀ p : K × K × K × K, fromW s (toW s p) = p := by
    rintro ⟨x0,y0,x1,y1⟩
    dsimp [fromW, toW]
    simp only [Prod.mk.injEq]
    repeat' constructor
    all_goals field_simp [h2, hs] <;> ring
  have hq : ∀ q : K × K × K × K, toW s (fromW s q) = q := by
    rintro ⟨u0,u1,v0,v1⟩
    dsimp [fromW, toW]
    simp only [Prod.mk.injEq]
    repeat' constructor
    all_goals field_simp [h2, hs] <;> ring
  have hw : ∀ q, OnW s a0 a1 b0 b1 q ↔ OnEE s a0 a1 b0 b1 (fromW s q) := by
    rintro ⟨u0,u1,v0,v1⟩
    dsimp [OnW, OnEE, fromW]
    constructor
    · rintro ⟨h0,h1⟩
      constructor
      · linear_combination h0 + s * h1
      · linear_combination h0 - s * h1
    · rintro ⟨h0,h1⟩
      constructor
      · apply (mul_right_inj' h2).mp
        linear_combination h0 + h1
      · apply (mul_right_inj' (mul_ne_zero h2 hs)).mp
        linear_combination h0 - h1
  refine ⟨hp, hq, ?_, hw, ?_, ?_⟩
  · intro p
    rw [hw, hp]
  · intro x0 y0 x1 y1
    dsimp [toW]
    simp only [Prod.mk.injEq]
    repeat' constructor
    all_goals field_simp [h2, hs] <;> ring
  · intro x0 y0 x1 y1
    dsimp [toW]
    simp only [Prod.mk.injEq]
    repeat' constructor
    all_goals field_simp [h2, hs] <;> ring
