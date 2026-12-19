import OMAStatements.S_mo_260694
import Mathlib

-- Problem: Baumslag–Solitar word from a comment on MathOverflow 260694
-- Credit: @yhay81
-- bᵏ a b⁻ᵏ = a^(2^k) by induction, so the corrected word is a⁻¹ aᴺ a a⁻ᴺ = 1; the written word
-- maps to k - 1 under the homomorphism BS12 → ℤ with a ↦ 0, b ↦ 1.

namespace OMA.S_mo_260694.Pf

open OMA.S_mo_260694

lemma hrel : b * a * b⁻¹ = a ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := ({rel} : Set (FreeGroup (Fin 2)))) rfl
  simp only [rel, map_mul, map_inv, map_pow] at h
  have h' : b * a * b⁻¹ * (a ^ 2)⁻¹ = 1 := h
  exact mul_inv_eq_one.mp h'

lemma conj_k (k : ℕ) : b ^ k * a * (b ^ k)⁻¹ = a ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
      rw [pow_succ']; group
    rw [e, ih, ← conj_pow, hrel, ← pow_mul, ← Nat.pow_succ']

lemma corrected (k : ℕ) : a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * (b ^ k)⁻¹ = 1 := by
  have e : a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * (b ^ k)⁻¹ =
      a⁻¹ * (b ^ k * a * (b ^ k)⁻¹) * a * (b ^ k * a * (b ^ k)⁻¹)⁻¹ := by group
  rw [e, conj_k]
  have hc : a⁻¹ * a ^ (2 ^ k) * a = a ^ (2 ^ k) := by
    rw [mul_assoc, ← pow_succ, pow_succ', inv_mul_cancel_left]
  rw [hc, mul_inv_cancel]

/-- The exponent sum in `b`. -/
noncomputable def bsum : BS12 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := ![1, Multiplicative.ofAdd 1]) (by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    simp [rel])

end OMA.S_mo_260694.Pf

open OMA.S_mo_260694 OMA.S_mo_260694.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_260694.main := by
  refine ⟨fun k => ⟨fun h => ?_, fun h => ?_⟩, corrected⟩
  · have h2 := congrArg (fun g => Multiplicative.toAdd (bsum g)) h
    simp [bsum, a, b, PresentedGroup.toGroup.of] at h2
    omega
  · subst h
    simpa using corrected 1
