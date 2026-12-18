import OMAStatements.S_mo_117631
import Mathlib

namespace OMA.MO117631

open OMA.S_mo_117631

open OMA.S_mo_117631

theorem main' : 
    (∀ (G K M : Type) [Group G] [MulAction G K] [MulAction G M] (Φ : K → M),
        (∀ (g : G) (κ : K), Φ (g • κ) = g • Φ κ) → Function.Injective Φ →
          ∀ (g : G) (κ : K), g • Φ κ = Φ κ ↔ g • κ = κ) ∧
    (∀ (G V : Type) [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
        [DistribMulAction G V] [SMulCommClass G ℝ V] (C : Set V),
        Convex ℝ C → (∀ (g : G), ∀ v ∈ C, g • v ∈ C) → ∀ κ ∈ C,
          ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, g • κ) ∈ C ∧
            ∀ h : G, h • ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, g • κ) =
              (Fintype.card G : ℝ)⁻¹ • ∑ g : G, g • κ)
    := by
  refine ⟨?_, ?_⟩
  · intro G K M _ _ _ Φ hΦ hinj g κ
    constructor
    · intro h
      apply hinj
      rw [hΦ, h]
    · intro h
      rw [← hΦ, h]
  · intro G V _ _ _ _ _ _ C hC hinv κ hκ
    have hsum : ∀ h : G, h • (∑ g : G, g • κ) = ∑ g : G, g • κ := by
      intro h
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => smul_smul h g κ)
    have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨?_, ?_⟩
    · rw [Finset.smul_sum]
      refine hC.sum_mem (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ (fun g _ => hinv g κ hκ)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]
    · intro h
      rw [smul_comm h, hsum]

end OMA.MO117631

theorem OMA.solution : type_of% @OMA.S_mo_117631.main := by
  exact OMA.MO117631.main'
