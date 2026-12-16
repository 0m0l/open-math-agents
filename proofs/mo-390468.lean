import OMAStatements.S_mo_390468

open OMA.S_mo_390468

theorem OMA.solution : type_of% @OMA.S_mo_390468.main := by
  intro G H _ _ Z₁ Z₂ hZ₁ hZ₂ θ
  dsimp only
  let N := antiDiag hZ₁ hZ₂ θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨g, h⟩
    exact Prod.ext (Subgroup.mem_center_iff.mp (hZ₁ z.property) g)
      (Subgroup.mem_center_iff.mp ((Subgroup.center H).inv_mem (hZ₂ (θ z).property)) h)
  · intro x y hxy
    change QuotientGroup.mk' N (x, 1) = QuotientGroup.mk' N (y, 1) at hxy
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (QuotientGroup.mk'_eq_mk' N).mp hxy
    have h₂ := congrArg Prod.snd hz
    change 1 * (θ z).val⁻¹ = 1 at h₂
    have hθ : (θ z).val = 1 := by simpa using h₂
    have hz₁ : z = 1 := θ.injective (by
      apply Subtype.ext
      simpa using hθ)
    subst z
    have h₁ := congrArg Prod.fst hz
    change x * ((1 : Z₁) : G) = y at h₁
    simpa using h₁
  · intro x y hxy
    change QuotientGroup.mk' N (1, x) = QuotientGroup.mk' N (1, y) at hxy
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (QuotientGroup.mk'_eq_mk' N).mp hxy
    have h₁ := congrArg Prod.fst hz
    change 1 * z.val = 1 at h₁
    have hz₁ : z = 1 := by
      apply Subtype.ext
      simpa using h₁
    subst z
    have h₂ := congrArg Prod.snd hz
    change x * (θ (1 : Z₁)).val⁻¹ = y at h₂
    simpa using h₂
  · intro g h
    change QuotientGroup.mk' N (g, 1) * QuotientGroup.mk' N (1, h) =
      QuotientGroup.mk' N (1, h) * QuotientGroup.mk' N (g, 1)
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (by change g * 1 = 1 * g; simp) (by change 1 * h = h * 1; simp)
