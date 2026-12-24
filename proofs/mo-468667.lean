import OMAStatements.S_mo_468667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468667.main := by
  intro A B S _ _ _ V W _ _ _ _ D σ z
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun a => (Fintype.card S : ℚ)⁻¹ • ∑ s, u a s, fun b => ?_⟩
    have h : ∑ s : S, ∑ a, D b a (u a (σ b a s)) = ∑ s : S, z b :=
      Finset.sum_congr rfl (fun s _ => hu b s)
    rw [Finset.sum_comm] at h
    have h2 : ∀ a, ∑ s, D b a (u a (σ b a s)) = D b a (∑ s, u a s) := by
      intro a
      rw [map_sum]
      exact Equiv.sum_comp (σ b a) (fun s => D b a (u a s))
    simp only [h2, Finset.sum_const, Finset.card_univ] at h
    have hc : (Fintype.card S : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [map_smul]
    rw [← Finset.smul_sum, h, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨v, hv⟩
    exact ⟨fun a _ => v a, fun b _ => hv b⟩
