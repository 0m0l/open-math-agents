import OMAStatements.S_mo_490873
import Mathlib

theorem OMA.coeff_mul_fin {G : Type} [Group G] [Fintype G] (f g : MonoidAlgebra ℤ G) (x : G) :
    (f * g).coeff x = ∑ y : G, f.coeff y * g.coeff (y⁻¹ * x) := by
  rw [MonoidAlgebra.coeff_mul_apply_left]
  rw [Finsupp.sum_fintype]
  intro i; simp

theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  intro G _ _
  refine ⟨?_, ?_⟩
  · intro A f g hf hg a ha x
    rw [OMA.coeff_mul_fin, OMA.coeff_mul_fin]
    rw [← (MulEquiv.toEquiv a).sum_comp]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    show f.coeff (a z) * g.coeff ((a z)⁻¹ * a x) = _
    rw [hf a ha, ← map_inv, ← map_mul, hg a ha]
  · intro H f g hf hg h₁ hh₁ h₂ hh₂ x
    rw [OMA.coeff_mul_fin, OMA.coeff_mul_fin]
    rw [← Equiv.sum_comp (Equiv.mulLeft h₁)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    show f.coeff (h₁ * z) * g.coeff ((h₁ * z)⁻¹ * (h₁ * x * h₂)) = _
    have e1 : f.coeff (h₁ * z) = f.coeff z := by
      have := hf h₁ hh₁ 1 H.one_mem z
      simpa using this
    have e2 : (h₁ * z)⁻¹ * (h₁ * x * h₂) = 1 * (z⁻¹ * x) * h₂ := by group
    rw [e1, e2, hg 1 H.one_mem h₂ hh₂]
