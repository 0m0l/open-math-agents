import OMAStatements.S_mo_309781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  refine MonoidHom.ext fun g => MulEquiv.ext fun x => ?_
  have key (f : MulAut (Multiplicative ℤ)) (x : Multiplicative ℤ) :
      f x = x ^ (f (.ofAdd 1)).toAdd := by
    rw [show f x = f (Multiplicative.ofAdd 1 ^ x.toAdd) from
      congrArg f (Multiplicative.toAdd.injective (by simp)), map_zpow]
    exact Multiplicative.toAdd.injective (by simp [mul_comm])
  have it (f : MulAut (Multiplicative ℤ)) (n : ℕ) :
      ∀ x, (f ^ n) x = x ^ ((f (.ofAdd 1)).toAdd ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ, MulAut.mul_apply, ih, key f x, ← zpow_mul, pow_succ, mul_comm]
  have h1 := it (φ g) N (.ofAdd 1)
  rw [← map_pow, show g ^ N = 1 from Multiplicative.toAdd.injective (by simp), map_one] at h1
  have h2 : (φ g (.ofAdd 1)).toAdd ^ N = 1 := by simpa using congrArg Multiplicative.toAdd h1.symm
  rcases Int.isUnit_iff.1 (IsUnit.of_pow_eq_one h2 hN.pos.ne') with h | h
  · rw [key, h]; simp
  · rw [h, hN.neg_one_pow] at h2; omega
