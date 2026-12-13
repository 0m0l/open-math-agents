import OMAReductions.R_mse_3099983_R1

open Finset OMA.S_mse_3099983

-- Credit: @gearashi. The translation by the least row is from the preceding proof.
-- Clear denominators in the fraction semifield of the naturals, then multiply
-- by the same denominator a second time to preserve squares.
private theorem scale (S : Finset ℚ) : ∃ (d : ℚ) (f : ℚ → ℕ), d ≠ 0 ∧
    ∀ x ∈ S, 0 ≤ x → (f x : ℚ) = d^2*x := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℕ) S Rat.toNNRat
  choose! g hg using h
  refine ⟨d.1,fun x => d.1*g x,by exact_mod_cast (nonZeroDivisors.coe_ne_zero d),?_⟩
  intro x hx hpos
  have e := congrArg ((↑) : ℚ≥0 → ℚ) (hg x hx)
  simp [nsmul_eq_mul, Rat.coe_toNNRat x hpos] at e
  push_cast
  rw [e]
  ring

theorem OMA.solution : OMA.R_mse_3099983_R1.H2 := by
  intro A B hA _ grid
  let m := A.min' hA
  let U := A.image (· - m)
  let V := B.image (· + m)
  obtain ⟨d,f,hd,h⟩ := scale (U ∪ V)
  have hf (x) (hx : x ∈ U ∪ V) := h x hx (by
    rcases mem_union.mp hx with hu | hv
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      exact sub_nonneg.mpr (A.min'_le _ ha)
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      simpa [add_comm] using (grid m (A.min'_mem hA) b hb).nonneg)
  have inj : Set.InjOn f (↑(U ∪ V) : Set ℚ) := by
    intro x hx y hy e
    exact mul_left_cancel₀ (pow_ne_zero 2 hd)
      (by simpa only [← hf x hx, ← hf y hy] using congrArg Nat.cast e)
  refine ⟨U.image f,V.image f,?_,?_,?_⟩
  · rw [card_image_of_injOn (inj.mono (by simp))]
    exact card_image_of_injective _ sub_left_injective
  · rw [card_image_of_injOn (inj.mono (by simp))]
    exact card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    apply Rat.isSquare_natCast_iff.mp
    rw [Nat.cast_add,hf x (mem_union_left _ hx),hf y (mem_union_right _ hy),← mul_add]
    apply (IsSquare.sq d).mul
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    simpa only [sub_add_add_cancel] using grid a ha b hb
