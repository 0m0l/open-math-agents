import OMAStatements.S_mo_141970
import Mathlib

-- Proof: symmetry turns unit column sums into unit row sums; at a minimal coordinate of x the
-- Z-sign pattern gives (A x)_k <= x_k, so A x >= 0 forces x >= 0. Hence A is injective and A⁻¹ >= 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_141970 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_141970.main := by
  intro n A hS hZ h1
  have pos (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ (A *ᵥ x) i) (i) : 0 ≤ x i := by
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ x ⟨i, Finset.mem_univ i⟩
    have : (A *ᵥ x) k ≤ ∑ j, A k j * x k := (Finset.sum_le_sum fun j _ => by
      rcases eq_or_ne k j with rfl | hjk
      · rfl
      nlinarith [hZ k j hjk, hk j (Finset.mem_univ j)] : ∑ j, A k j * x j ≤ _)
    have e := congrFun h1 k
    simp only [vecMul, dotProduct, one_mul, hS.apply] at e
    rw [← Finset.sum_mul, e, one_mul] at this
    linarith [hx k, hk i (Finset.mem_univ i)]
  have hdu : IsUnit A.det := isUnit_iff_ne_zero.2 fun hd => by
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hd
    exact hv0 (funext fun i => le_antisymm (by simpa using pos (-v) (by simp [mulVec_neg, hv]) i)
      (pos v (by simp [hv]) i))
  refine ⟨hZ, (isUnit_iff_isUnit_det A).2 hdu, fun i j => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using pos (A⁻¹ *ᵥ Pi.single j 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv A hdu, one_mulVec]; exact fun k => by by_cases h : k = j <;> simp [h]) i
