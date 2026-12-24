import OMAStatements.S_mo_36870
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36870.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ sym hl hr hst
    have h1l : ∀ v : Kˣ, sym 1 v = 0 := fun v ↦ by
      have h := hl 1 1 v; rw [mul_one] at h; exact left_eq_add.mp h
    have h1r : ∀ u : Kˣ, sym u 1 = 0 := fun u ↦ by
      have h := hr u 1 1; rw [mul_one] at h; exact left_eq_add.mp h
    have hinv_l : ∀ u v : Kˣ, sym u⁻¹ v = -sym u v := fun u v ↦ by
      have h := hl u⁻¹ u v; rw [inv_mul_cancel, h1l] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hinv_r : ∀ u v : Kˣ, sym u v⁻¹ = -sym u v := fun u v ↦ by
      have h := hr u v⁻¹ v; rw [inv_mul_cancel, h1r] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hneg : ∀ u : Kˣ, sym u (-u) = 0 := fun u ↦ by
      by_cases hu : (u : K) = 1
      · have : u = 1 := Units.ext hu
        subst this; exact h1l (-1)
      · have h1mu : (1 : K) - (u : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
        have h1mu_inv : (1 : K) - (u : K)⁻¹ ≠ 0 := by
          intro h0
          have hu_inv : (u : K)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact hu (by simpa using congrArg Inv.inv hu_inv)
        let w₁ : Kˣ := Units.mk0 (1 - (u : K)) h1mu
        let w₂ : Kˣ := Units.mk0 (1 - (u : K)⁻¹) h1mu_inv
        have hfact : -u = w₁ * w₂⁻¹ := by
          apply Units.ext
          change -(u : K) = (1 - (u : K)) * (1 - (u : K)⁻¹)⁻¹
          have hu0 : (u : K) ≠ 0 := u.ne_zero
          field_simp [hu0, h1mu, h1mu_inv]
          ring
        have hs1 : sym u w₁ = 0 := hst u w₁ (by change (u : K) + (1 - (u : K)) = 1; ring)
        have hs2 : sym u⁻¹ w₂ = 0 := hst u⁻¹ w₂ (by
          rw [Units.val_inv_eq_inv_val]; change (u : K)⁻¹ + (1 - (u : K)⁻¹) = 1; ring)
        rw [hfact, hr, hs1, zero_add, hinv_r, ← hinv_l, hs2]
    have hskew : ∀ u v : Kˣ, sym u v + sym v u = 0 := fun u v ↦ by
      have h0 := hneg (u * v)
      have heq : -(u * v) = (-u) * v := by apply Units.ext; simp
      have hv1 : -u = (-1) * u := by apply Units.ext; simp
      have hnv : -v = (-1) * v := by apply Units.ext; simp
      have hnu_z : sym u (-1) + sym u u = 0 := by
        have := hneg u; rwa [hv1, hr] at this
      have hnv_z : sym v (-1) + sym v v = 0 := by
        have := hneg v; rwa [hnv, hr] at this
      rw [heq, hl, hr, hr, hv1, hr, hr] at h0
      have hsum : sym u v + sym v u + (sym u (-1) + sym u u) + (sym v (-1) + sym v v) = 0 := by
        rw [← h0]; abel
      rw [hnu_z, hnv_z, add_zero, add_zero] at hsum
      exact hsum
    have hdiag : ∀ u : Kˣ, sym u u = sym u (-1) ∧ 2 • sym u u = 0 ∧ 2 • sym u (-1) = 0 := fun u ↦ by
      have h0 : sym u (-1) + sym u u = 0 := by
        have := hneg u
        have heq : -u = (-1) * u := by apply Units.ext; simp
        rwa [heq, hr] at this
      have h2m : 2 • sym u (-1) = 0 := by
        have := hr u (-1) (-1)
        have h1 : ((-1 : Kˣ) * (-1 : Kˣ)) = 1 := by apply Units.ext; simp
        rw [h1, h1r] at this
        rw [two_nsmul]; exact this.symm
      have heq_s : sym u u = sym u (-1) := by
        have h1 : sym u u = -sym u (-1) := eq_neg_of_add_eq_zero_right h0
        have h2 : -sym u (-1) = sym u (-1) := by
          have : sym u (-1) + sym u (-1) = 0 := by rwa [two_nsmul] at h2m
          exact (eq_neg_of_add_eq_zero_left this).symm
        exact h1.trans h2
      refine ⟨heq_s, ?_, h2m⟩
      rw [heq_s]; exact h2m
    exact ⟨hneg, hskew, hdiag, (hdiag (-1)).2.2⟩
  · intro R _ a b c f y h1 h2
    calc (a - y) * (a + y) = a ^ 2 - y ^ 2 := by ring
      _ = a ^ 2 - f * b ^ 2 := by rw [h2]
      _ = c := h1
