import OMAStatements.S_mo_340248
import Mathlib
-- Credit: @pankajarm
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OMA.X217w8H

open OMA.S_mo_340248

theorem cartier_integral {X : Scheme} [IsIntegral X] (G : Divisor X) (hG : IsCartier G) :
    IntegralDivisor G := by
  intro x
  obtain ⟨r, _, hr⟩ := hG x.val
  obtain ⟨m, _, _, hq, _, _⟩ := hr x (specializes_refl _)
  exact ⟨m, hq⟩

theorem smul_inv_smul {X : Scheme} [IsIntegral X] (G : Divisor X) (I : ℕ) (hI : 0 < I) :
    I • ((I : ℚ)⁻¹ • G) = G := by
  ext x
  simp only [Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul]
  have : (I : ℚ) ≠ 0 := by exact_mod_cast hI.ne'
  field_simp

end OMA.X217w8H

theorem OMA.solution : type_of% @OMA.S_mo_340248.main := by
  intro k _ _ _ X Z f hf _ _ _ _ _ _ KX Δ KZ B _ _ _ _ I hI hTrivial
  obtain ⟨G, P, hGP, hP⟩ := hTrivial
  have hM : I • (KZ + B + ((I : ℚ)⁻¹ • G - KZ - B)) = G := by
    rw [show KZ + B + ((I : ℚ)⁻¹ • G - KZ - B) = (I : ℚ)⁻¹ • G by abel]
    exact OMA.X217w8H.smul_inv_smul G I hI
  refine ⟨(I : ℚ)⁻¹ • G - KZ - B, ⟨I, P, hI, ?_, hP⟩, ?_⟩
  · rw [hM]; exact hGP
  · rw [hM]; exact OMA.X217w8H.cartier_integral G hGP.1
