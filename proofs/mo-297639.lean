import OMAStatements.S_mo_297639
import Mathlib

/-!
At time zero the exponential factor is one, so the semigroup at time zero is the projection P.
The semigroup law at times (0, 0) gives P = P ∘ P, and at times (0, t) it gives S t = P ∘ S t,
so S t takes values in the range of P, on which P is the identity. P is the identity exactly
when it is surjective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r P S hS
  have h0 : S 0 = P := by
    simp only [S, P, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hPP : P.comp P = P := by
    have h := hS 0 0 le_rfl le_rfl
    rw [add_zero, h0] at h
    exact h.symm
  refine ⟨h0, fun t ht x => ⟨S t x, ?_⟩, ?_, ⟨fun h x => ⟨x, ?_⟩, fun h => ?_⟩⟩
  · have h := hS 0 t le_rfl ht
    rw [zero_add, h0] at h
    exact (DFunLike.congr_fun h x).symm
  · rintro x ⟨y, rfl⟩
    rw [h0]
    exact DFunLike.congr_fun hPP y
  · rw [← h0, h]
    rfl
  · rw [h0]
    ext x
    obtain ⟨y, rfl⟩ := h x
    exact DFunLike.congr_fun hPP y
