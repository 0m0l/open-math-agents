import OMAStatements.S_mo_63272

open OMA.S_mo_63272

theorem OMA.solution : type_of% @OMA.S_mo_63272.main := by
  intro C T H _ _ _ _ _ A dF wedgeF hA hB
  have key : ∀ B : T, dF B = wedgeF (B -ᵥ A) := by
    intro B
    simpa [hA] using hB A (B -ᵥ A)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext B
    simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · exact fun h => ⟨B -ᵥ A, (key B).symm.trans h, vsub_vadd B A⟩
    · rintro ⟨a, ha, rfl⟩
      simp [hB, hA, ha]
  · intro h
    ext B
    simp [key, h]
  · intro a ha hne
    rw [LinearMap.mem_ker] at ha
    exact ⟨fun _ _ e => smul_left_injective ℝ hne (vadd_right_cancel A e),
      fun t => by simp [hB, hA, ha]⟩
  · intro L V _ a x y z
    simp [cyc]
