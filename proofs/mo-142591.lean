import OMAStatements.S_mo_142591
import Mathlib

namespace OMA.MO142591

open OMA.S_mo_142591

open OMA.S_mo_142591

theorem main' : 
    ∀ (k B G : Type) [Field k] [CommRing B] [Algebra k B]
      [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G k B],
      (Fintype.card G : k) ≠ 0 →
      ∃ R : B →ₗ[k] B,
        (∀ b : B, R b = (Fintype.card G : k)⁻¹ • ∑ g : G, g • b) ∧
        (∀ b : B, ∀ g : G, g • R b = R b) ∧
        (∀ a : B, (∀ g : G, g • a = a) → R a = a) ∧
        (∀ b : B, R (R b) = R b) ∧
        (∀ a b : B, (∀ g : G, g • a = a) → R (a * b) = a * R b)
    := by
  intro k B G _ _ _ _ _ _ _ hcard
  have hsum : ∀ (g : G) (b : B), g • (∑ h : G, h • b) = ∑ h : G, h • b := by
    intro g b
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => smul_smul g h b)
  obtain ⟨R, hR⟩ : ∃ R : B →ₗ[k] B, ∀ b : B, R b = (Fintype.card G : k)⁻¹ • ∑ g : G, g • b :=
    ⟨(Fintype.card G : k)⁻¹ • ∑ g : G, DistribSMul.toLinearMap k B g, fun b => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      rfl⟩
  have h2 : ∀ b : B, ∀ g : G, g • R b = R b := by
    intro b g
    rw [hR b, smul_comm g, hsum]
  have h3 : ∀ a : B, (∀ g : G, g • a = a) → R a = a := by
    intro a ha
    rw [hR]
    simp only [ha]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  refine ⟨R, hR, h2, h3, fun b => h3 (R b) (fun g => h2 b g), ?_⟩
  intro a b ha
  rw [hR, hR]
  simp only [smul_mul', ha]
  rw [← Finset.mul_sum, mul_smul_comm]

end OMA.MO142591

theorem OMA.solution : type_of% @OMA.S_mo_142591.main := by
  exact OMA.MO142591.main'
