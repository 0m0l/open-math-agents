import OMAStatements.S_mo_271260

open OMA.S_mo_271260

theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  intro H
  let G := Equiv.Perm (Fin 3)
  have reg (x x' : G) : ∃! g : G, g • x = x' := by
    refine ⟨x' * x⁻¹, ?_, ?_⟩
    · change x' * x⁻¹ * x = x'
      rw [mul_assoc, inv_mul_cancel, mul_one]
    · intro g hg
      change g * x = x' at hg
      calc
        g = (g * x) * x⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = x' * x⁻¹ := by rw [hg]
  obtain ⟨A, ha, hf⟩ := H G G G reg reg
  let r := balancingStep G G G
  letI := A
  have step (g x y : G) :
      Quot.mk r (g * x, y) = Quot.mk r (x, g * y) := by
    apply Quot.sound
    exact ⟨g, x, y, rfl, rfl⟩
  have commute (a b : G) : a * b = b * a := by
    have hq : Quot.mk r (a * b, 1) = Quot.mk r (b * a, 1) := by
      calc
        Quot.mk r (a * b, 1) = Quot.mk r (b, a) := by simpa using step a b 1
        _ = Quot.mk r (1, b * a) := by simpa using step b 1 a
        _ = Quot.mk r (b * a, 1) := by simpa using (step (b * a) 1 1).symm
    have he : (a * b) • Quot.mk r (1, 1) = (b * a) • Quot.mk r (1, 1) := by
      rw [ha, ha]
      change Quot.mk r ((a * b) * 1, 1) = Quot.mk r ((b * a) * 1, 1)
      rw [mul_one, mul_one]
      exact hq
    obtain ⟨g, hg, hu⟩ := hf (Quot.mk r (1, 1)) ((b * a) • Quot.mk r (1, 1))
    exact (hu _ he).trans (hu _ rfl).symm
  let a : G := Equiv.swap 0 1
  let b : G := Equiv.swap 1 2
  have hn : a * b ≠ b * a := by decide
  exact hn (commute a b)
