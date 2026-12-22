import OMAStatements.S_mo_145576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145576.main := by
  intro G V _ _ _ ρ v
  let H : Subgroup G :=
    { carrier := {g | ∃ c : ℂˣ, ρ g v = (c : ℂ) • v}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
        refine ⟨ca * cb, ?_⟩
        simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul,
          Units.val_mul]
        rw [mul_comm]
      inv_mem' := by
        rintro a ⟨ca, ha⟩
        refine ⟨ca⁻¹, ?_⟩
        have h1 : v = ρ a⁻¹ ((ca : ℂ) • v) := by
          rw [← ha, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        rw [map_smul] at h1
        show ρ a⁻¹ v = ((ca⁻¹ : ℂˣ) : ℂ) • v
        conv_rhs => rw [h1]
        rw [smul_smul, Units.inv_mul, one_smul] }
  by_cases hv : v = 0
  · refine ⟨H, 1, fun g => ⟨fun h => h, fun h => h⟩, fun h => by simp [hv], ?_⟩
    constructor
    · intro _; exact Or.inl hv
    · intro _ c w hw
      obtain ⟨g, rfl⟩ := hw
      exact ⟨g, by simp [hv]⟩
  · have huniq : ∀ c c' : ℂˣ, (c : ℂ) • v = (c' : ℂ) • v → c = c' := by
      intro c c' h
      exact Units.ext (smul_left_injective ℂ hv h)
    let χf : H → ℂˣ := fun h => Classical.choose h.2
    have hχ : ∀ h : H, ρ h.1 v = (χf h : ℂ) • v := fun h => Classical.choose_spec h.2
    let χ : H →* ℂˣ :=
      { toFun := χf
        map_one' := by
          apply huniq
          rw [← hχ 1]; simp
        map_mul' := by
          intro a b
          apply huniq
          rw [← hχ (a * b)]
          simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hχ b, map_smul, hχ a,
            smul_smul, Units.val_mul]
          rw [mul_comm] }
    refine ⟨H, χ, fun g => Iff.rfl, hχ, ?_⟩
    constructor
    · intro hcl
      right
      intro c
      obtain ⟨g, hg⟩ := hcl c v ⟨1, by simp⟩
      refine ⟨⟨g, ⟨c, hg⟩⟩, ?_⟩
      apply huniq
      exact (hχ _).symm.trans hg
    · rintro (h0 | hs) c w ⟨g, rfl⟩
      · exact absurd h0 hv
      · obtain ⟨k, hk⟩ := hs c
        refine ⟨g * k.1, ?_⟩
        simp only [map_mul, Module.End.mul_apply, hχ k, map_smul]
        rw [show χf k = c from hk]
