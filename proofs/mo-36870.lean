import OMAStatements.S_mo_36870
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36870.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ sym hl hr hs
    have l1 : ∀ v : Kˣ, sym 1 v = 0 := by
      intro v
      have h := hl 1 1 v
      rw [one_mul] at h
      exact left_eq_add.mp h
    have r1 : ∀ u : Kˣ, sym u 1 = 0 := by
      intro u
      have h := hr u 1 1
      rw [one_mul] at h
      exact left_eq_add.mp h
    have neg : ∀ u : Kˣ, sym u (-u) = 0 := by
      intro u
      by_cases hu : u = 1
      · subst hu; exact l1 _
      have h1 : (1 : K) - u ≠ 0 := by
        intro h
        apply hu
        ext
        exact (sub_eq_zero.mp h).symm
      have h2 : (1 : K) - (u⁻¹ : Kˣ) ≠ 0 := by
        intro h
        apply hu
        have : u⁻¹ = 1 := by
          ext
          exact (sub_eq_zero.mp h).symm
        exact inv_eq_one.mp this
      set a : Kˣ := Units.mk0 _ h1 with ha
      set b : Kˣ := Units.mk0 _ h2 with hb
      have e : -u * b = a := by
        ext
        simp only [ha, hb, Units.val_mul, Units.val_neg, Units.val_mk0, Units.val_inv_eq_inv_val]
        have : (u : K) ≠ 0 := u.ne_zero
        field_simp
        ring
      have s1 : sym u a = 0 := hs u a (by simp [ha])
      have s2 : sym u⁻¹ b = 0 := hs u⁻¹ b (by simp [hb])
      have s3 : sym u b = 0 := by
        have h := hl u u⁻¹ b
        rw [mul_inv_cancel, l1, s2, add_zero] at h
        exact h.symm
      rw [← e, hr, s3, add_zero] at s1
      exact s1
    have skew : ∀ u v : Kˣ, sym u v + sym v u = 0 := by
      intro u v
      have h := neg (u * v)
      have e1 : sym u (-(u * v)) = sym u v := by
        rw [show -(u * v) = (-u) * v by rw [neg_mul], hr, neg, zero_add]
      have e2 : sym v (-(u * v)) = sym v u := by
        rw [show -(u * v) = (-v) * u by rw [neg_mul, mul_comm], hr, neg, zero_add]
      rw [hl, e1, e2] at h
      exact h
    have d : ∀ u : Kˣ, sym u u = sym u (-1) := by
      intro u
      have h : sym u ((-1) * (-u)) = sym u (-1) + sym u (-u) := hr _ _ _
      rw [neg, add_zero, neg_one_mul, neg_neg] at h
      exact h
    have two : ∀ u : Kˣ, 2 • sym u u = 0 := by
      intro u
      rw [two_nsmul]
      exact skew u u
    refine ⟨neg, skew, fun u => ⟨d u, two u, ?_⟩, ?_⟩
    · rw [← d]; exact two u
    · rw [← d]; exact two _
  · intro R _ a b c f y h1 h2
    linear_combination h1 - h2
