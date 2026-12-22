import OMAStatements.S_mo_402809
import Mathlib

/-!
Proof of mo-402809. Take `B = D⁻¹` (`D` is invertible since `D Dᴴ` is positive definite); then
`B (D Dᴴ) Bᴴ = Dᴴ (Dᴴ)⁻¹ = 1`. The map `Φ(A)ᵢⱼ = sᵢ sⱼ conj(A_{r i, r j})` (`r` the order reversal,
`s` the signs, `s_{r i} = sᵢ`, `sᵢ² = 1`) is multiplicative with `Φ 1 = 1`, and `A` preserves the
conjugation exactly when `Φ A = A`. From `Φ D = D` we get `Φ(D⁻¹) D = Φ(D⁻¹ D) = 1`, so
`Φ(D⁻¹) = D⁻¹`.
-/

open OMA.S_mo_402809 Matrix
open scoped ComplexOrder

namespace OMA.P_mo_402809

variable {L : ℕ}

theorem rev_rev (i : HarmonicIndex L) : reverseOrder (reverseOrder i) = i := by
  simp [reverseOrder]

theorem sign_rev (i : HarmonicIndex L) : orderSign (reverseOrder i) = orderSign i := by
  unfold orderSign reverseOrder
  congr 1
  simp only [Fin.val_rev]
  omega

theorem sign_sq (i : HarmonicIndex L) : orderSign i * orderSign i = 1 := by
  unfold orderSign
  rw [← pow_add, ← two_mul, pow_mul]; simp

noncomputable def Φ (A : HarmonicMatrix L) : HarmonicMatrix L :=
  Matrix.of fun i j => orderSign i * orderSign j * star (A (reverseOrder i) (reverseOrder j))

theorem Φ_eq_of (A : HarmonicMatrix L) (h : PreservesConjugation A) : Φ A = A := by
  ext i j
  have := h (reverseOrder i) (reverseOrder j)
  rw [rev_rev, rev_rev, sign_rev, sign_rev] at this
  simp only [Φ, of_apply]
  rw [this]

theorem of_Φ_eq (A : HarmonicMatrix L) (h : Φ A = A) : PreservesConjugation A := by
  intro i j
  have := congrFun (congrFun h (reverseOrder i)) (reverseOrder j)
  simp only [Φ, of_apply, rev_rev, sign_rev] at this
  exact this.symm

theorem Φ_mul (A B : HarmonicMatrix L) : Φ (A * B) = Φ A * Φ B := by
  ext i j
  simp only [Φ, of_apply, mul_apply, star_sum, star_mul', Finset.mul_sum]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ rev_rev)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
  linear_combination (-(orderSign i * orderSign j * (star (A (reverseOrder i) (reverseOrder k)) *
      star (B (reverseOrder k) (reverseOrder j))))) * sign_sq k

theorem Φ_one : Φ (1 : HarmonicMatrix L) = 1 := by
  ext i j
  simp only [Φ, of_apply, one_apply]
  by_cases h : i = j
  · subst h; simp [sign_sq]
  · have : reverseOrder i ≠ reverseOrder j := fun e => h (by rw [← rev_rev i, e, rev_rev])
    simp [h, this]

end OMA.P_mo_402809

open OMA.P_mo_402809 in
theorem OMA.solution : type_of% @OMA.S_mo_402809.main := by
  intro L D hD hpos
  have hdet : IsUnit D.det := by simpa [Matrix.isUnit_iff_isUnit_det] using hpos.isUnit
  refine ⟨D⁻¹, ?_, ?_⟩
  · rw [← mul_assoc, nonsing_inv_mul _ hdet, one_mul, conjTranspose_nonsing_inv,
      mul_nonsing_inv _ (by rw [det_conjTranspose]; exact hdet.star)]
  · apply of_Φ_eq
    have h1 : Φ D⁻¹ * Φ D = 1 := by rw [← Φ_mul, nonsing_inv_mul _ hdet, Φ_one]
    rw [Φ_eq_of D hD] at h1
    exact (inv_eq_left_inv h1).symm
