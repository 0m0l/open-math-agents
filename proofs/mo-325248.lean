import OMAStatements.S_mo_325248
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325248.main := by
  refine ⟨?_, ?_⟩
  · intro K _ a b d hd
    dsimp only
    refine ⟨by ring, fun hne ↦ ?_⟩
    have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd
    have hnum : 1728 * (4 * (d ^ 2 * a) ^ 3) = d ^ 6 * (1728 * (4 * a ^ 3)) := by ring
    have hden : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 = d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hd6]
  · intro p hp a b d _ hd
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    have hcast : ∀ z : ZMod p, ((z.val : ℤ) : ZMod p) = z := fun z ↦ by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hleg_eq : ∀ u v : ZMod p, u = v → legendreSym p (u.val : ℤ) = legendreSym p (v.val : ℤ) :=
      fun _ _ h ↦ by rw [h]
    have hbij : ∑ x : ZMod p, legendreSym p ((x ^ 3 + (d ^ 2 * a) * x + d ^ 3 * b).val : ℤ) =
        ∑ t : ZMod p, legendreSym p (((d * t) ^ 3 + (d ^ 2 * a) * (d * t) + d ^ 3 * b).val : ℤ) := by
      let e : ZMod p ≃ ZMod p :=
        { toFun := fun t ↦ d * t
          invFun := fun x ↦ d⁻¹ * x
          left_inv := fun t ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
          right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul] }
      exact (Equiv.sum_comp e (fun x : ZMod p ↦ legendreSym p ((x ^ 3 + (d ^ 2 * a) * x + d ^ 3 * b).val : ℤ))).symm
    rw [hbij, mul_neg, neg_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpoly : (d * t) ^ 3 + (d ^ 2 * a) * (d * t) + d ^ 3 * b = d ^ 3 * (t ^ 3 + a * t + b) := by ring
    rw [hpoly]
    have hcong : ∀ z w : ZMod p, (z : ZMod p) = (w : ZMod p) → legendreSym p (z.val : ℤ) = legendreSym p (w.val : ℤ) :=
      fun _ _ h ↦ by rw [h]
    have hmul_leg : ∀ u v : ZMod p, legendreSym p ((u * v).val : ℤ) =
        legendreSym p (u.val : ℤ) * legendreSym p (v.val : ℤ) := by
      intro u v
      rw [← legendreSym.mul]
      have hzmod : (((u * v).val : ℤ) : ZMod p) = (((u.val : ℤ) * (v.val : ℤ)) : ZMod p) := by
        push_cast; simp [ZMod.natCast_zmod_val]
      simp only [legendreSym, quadraticCharFun]
      rw [hzmod]; push_cast; rfl
    rw [hmul_leg (d ^ 3) (t ^ 3 + a * t + b)]
    have hd3 : legendreSym p (((d ^ 3).val : ℤ)) = legendreSym p (d.val : ℤ) := by
      rw [show d ^ 3 = d * (d * d) by ring, hmul_leg, hmul_leg]
      have hd_ne : ((d.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast]
      have hsq : legendreSym p (d.val : ℤ) * legendreSym p (d.val : ℤ) = 1 := by
        rcases legendreSym.eq_one_or_neg_one p hd_ne with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hsq, mul_one]
    rw [hd3]
