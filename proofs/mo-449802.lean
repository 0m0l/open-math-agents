import OMAStatements.S_mo_449802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449802.main := by
  intro G _ x
  refine ⟨fun hc => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, hne, -⟩ hx
    rw [Subgroup.mem_center_iff] at hx
    apply hne
    have h := hx g
    calc g = x⁻¹ * (x * g) := by group
      _ = x⁻¹ * (g * x) := by rw [h]
      _ = x⁻¹ * g * x := by group
  · intro hx
    rw [Subgroup.mem_center_iff] at hx
    simp only [not_forall] at hx
    obtain ⟨g, hg⟩ := hx
    refine ⟨g, ?_, ?_⟩
    · intro h
      apply hg
      have h2 : x * g = g * x := by
        nth_rewrite 1 [h]
        group
      exact h2.symm
    · have hcg := Subgroup.mem_center_iff.mp (hc g) g
      have e : x⁻¹ * g * x = (x⁻¹ * g * x * g⁻¹) * g := by group
      rw [e]
      show g * ((x⁻¹ * g * x * g⁻¹) * g) = ((x⁻¹ * g * x * g⁻¹) * g) * g
      rw [← mul_assoc, hcg]
  · intro A _ hA ⟨a, ha⟩
    refine ⟨a, ha, ?_⟩
    have hm : x⁻¹ * (a : G) * x ∈ A := by
      have := ‹A.Normal›.conj_mem (a : G) a.2 x⁻¹
      simpa using this
    exact hA a ⟨_, hm⟩
