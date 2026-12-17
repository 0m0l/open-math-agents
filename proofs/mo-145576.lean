import OMAStatements.S_mo_145576
import Mathlib

theorem OMA.uniq {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (hv : v ≠ 0)
    {c c' : ℂˣ} (h : (c : ℂ) • v = (c' : ℂ) • v) : c = c' := by
  apply Units.ext
  exact smul_left_injective ℂ hv h

theorem OMA.solution : type_of% @OMA.S_mo_145576.main := by
  intro G V _ _ _ ρ v
  by_cases hv : v = 0
  · subst hv
    refine ⟨⊤, 1, fun g => ?_, fun h => ?_, ?_⟩
    · simp only [Subgroup.mem_top, map_zero, smul_zero, exists_const]
    · simp
    · constructor
      · intro _; exact Or.inl rfl
      · rintro _ c w ⟨g, rfl⟩
        exact ⟨1, by simp⟩
  · let H : Subgroup G :=
      { carrier := {g | ∃ c : ℂˣ, ρ g v = (c : ℂ) • v}
        one_mem' := ⟨1, by simp⟩
        mul_mem' := by
          rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
          refine ⟨ca * cb, ?_⟩
          show ρ (a * b) v = _
          rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul]
          simp [mul_comm]
        inv_mem' := by
          rintro a ⟨ca, ha⟩
          refine ⟨ca⁻¹, ?_⟩
          calc ρ a⁻¹ v = ((ca⁻¹ : ℂˣ) : ℂ) • ((ca : ℂ) • ρ a⁻¹ v) := by
                rw [smul_smul]; simp
            _ = ((ca⁻¹ : ℂˣ) : ℂ) • v := by
                rw [← map_smul, ← ha, ← Module.End.mul_apply, ← map_mul]; simp }
    have memH : ∀ g, g ∈ H ↔ ∃ c : ℂˣ, ρ g v = (c : ℂ) • v := fun g => Iff.rfl
    have spec : ∀ h : H, ρ h.1 v = ((Classical.choose ((memH h.1).1 h.2) : ℂˣ) : ℂ) • v :=
      fun h => Classical.choose_spec ((memH h.1).1 h.2)
    let χ : H →* ℂˣ :=
      { toFun := fun h => Classical.choose ((memH h.1).1 h.2)
        map_one' := by
          apply OMA.uniq hv
          rw [← spec 1]; simp
        map_mul' := by
          intro a b
          apply OMA.uniq hv
          rw [← spec (a * b), Units.val_mul, @mul_comm ℂ _, ← smul_smul, ← spec a, ← map_smul, ← spec b,
            Subgroup.coe_mul, map_mul, Module.End.mul_apply] }
    have hχ : ∀ h : H, ρ h.1 v = (χ h : ℂ) • v := spec
    refine ⟨H, χ, memH, hχ, ?_⟩
    constructor
    · intro hc
      right
      intro c
      obtain ⟨g, hg⟩ := hc c v ⟨1, by simp⟩
      have hgH : g ∈ H := ⟨c, hg⟩
      refine ⟨⟨g, hgH⟩, ?_⟩
      apply OMA.uniq hv
      rw [← hχ]; exact hg
    · rintro (h0 | hs) c w ⟨g, rfl⟩
      · exact absurd h0 hv
      · obtain ⟨h, hh⟩ := hs c
        refine ⟨g * h.1, ?_⟩
        show ρ (g * h.1) v = _
        rw [map_mul, Module.End.mul_apply, hχ, hh, map_smul]
