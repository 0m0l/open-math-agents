import OMAStatements.S_mo_408749
import Mathlib

namespace OMA.P_mo_408749

open OMA.S_mo_408749

end OMA.P_mo_408749

open OMA.P_mo_408749 OMA.S_mo_408749 in
theorem OMA.solution : type_of% @OMA.S_mo_408749.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n V _ _ hn
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine ⟨{ toFun := fun v => ⟨fun _ => v, fun _ => rfl⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun w => ((n : ℚ)⁻¹) • ∑ i : Fin n, w.1 i
              left_inv := fun v => by
                simp only [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℚ,
                  smul_smul, inv_mul_cancel₀ hn0, one_smul]
              right_inv := fun ⟨w, hw⟩ => Subtype.ext (funext fun i => by
                have hall : ∀ j : Fin n, w j = w i := fun j => by
                  have h' := congrFun (hw (Equiv.swap i j)) i
                  simp only [Equiv.swap_apply_left] at h'
                  exact h'
                have hsum : ∑ j : Fin n, w j = n • w i := by
                  rw [Finset.sum_congr rfl fun j _ => hall j, Finset.sum_const, Finset.card_fin]
                simp only [hsum, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
                  inv_mul_cancel₀ hn0, one_smul]) }⟩
  · intro V _ _ _
    have h1 : Module.finrank ℚ (V × ℚ) = Module.finrank ℚ V + 1 := by
      rw [Module.finrank_prod, Module.finrank_self]
    exact ⟨h1, fun h22 => by omega⟩
  · intro n V _ _ q hn hq0
    have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
    exact ⟨fun v => by simp [bbfExt, hq0], by simp [bbfExt, hq0],
      by simp only [bbfExt, hq0]; linarith, fun v t => by simp [bbfExt]⟩
  · intro L _ B c d g hB
    exact ⟨by simp [mukaiPair, hB], by simp [mukaiPair, hB]⟩
  · intro V _ _ _ φ hφ
    have hsurj : Function.Surjective φ := fun c => by
      obtain ⟨v, hv⟩ : ∃ v : V, φ v ≠ 0 := by
        by_contra h; push Not at h; exact hφ (LinearMap.ext h)
      exact ⟨(c * (φ v)⁻¹) • v, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv]⟩
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hr
    omega
