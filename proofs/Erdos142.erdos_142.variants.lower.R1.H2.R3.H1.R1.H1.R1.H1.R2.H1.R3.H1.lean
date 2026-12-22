import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R3

/-! Reduction modulo a prime above twice the interval bound preserves
cardinality and the absence of four-term arithmetic progressions. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R3.H1 := by
  intro M hM S hS hfree
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
  have bound {x : ℕ} (hx : x ∈ S) : x ≤ M := (Finset.mem_Icc.mp (hS hx)).2
  have liftEq {x y : ℕ} (hx : x < p) (hy : y < p)
      (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
    simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using
      congrArg ZMod.val h
  refine ⟨p, hp, hlo, by omega, Finset.card_image_of_injOn ?_, ?_⟩
  · intro x hx y hy h
    exact liftEq (by have := bound hx; omega) (by have := bound hy; omega) h
  · rintro ⟨a, d, hd, h⟩
    obtain ⟨x₀, h₀, e₀⟩ := Finset.mem_image.mp (h 0 (by decide))
    obtain ⟨x₁, h₁, e₁⟩ := Finset.mem_image.mp (h 1 (by decide))
    obtain ⟨x₂, h₂, e₂⟩ := Finset.mem_image.mp (h 2 (by decide))
    obtain ⟨x₃, h₃, e₃⟩ := Finset.mem_image.mp (h 3 (by decide))
    change (x₀ : ZMod p) = _ at e₀
    change (x₁ : ZMod p) = _ at e₁
    change (x₂ : ZMod p) = _ at e₂
    change (x₃ : ZMod p) = _ at e₃
    norm_num at e₀ e₁ e₂ e₃
    have midpoint {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
        (eqn : (x : ZMod p) + z = 2 * y) : x + z = 2 * y := by
      apply liftEq (by have := bound hx; have := bound hz; omega)
        (by have := bound hy; omega)
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using eqn
    have h012 := midpoint h₀ h₁ h₂ (by rw [e₀, e₁, e₂]; ring)
    have h123 := midpoint h₁ h₂ h₃ (by rw [e₁, e₂, e₃]; ring)
    have hne : x₀ ≠ x₁ := by
      rintro rfl
      exact hd (by rw [e₀] at e₁; exact add_left_cancel (show a + d = a + 0 by simpa using e₁.symm))
    have mem {k : ℕ} (hk : k = x₀ ∨ k = x₁ ∨ k = x₂ ∨ k = x₃) : k ∈ S := by
      rcases hk with rfl | rfl | rfl | rfl <;> assumption
    apply hfree
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨x₀, x₁ - x₀, by omega, ?_⟩
      intro i hi
      apply mem
      interval_cases i <;> omega
    · refine ⟨x₃, x₀ - x₁, by omega, ?_⟩
      intro i hi
      apply mem
      interval_cases i <;> omega
