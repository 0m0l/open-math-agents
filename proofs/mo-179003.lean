import OMAStatements.S_mo_179003
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179003.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A _ ι h a
    refine ⟨?_, fun e => by rw [e, sub_self]⟩
    rw [map_sub, h, neg_sub]
  · intro M _ c h
    rw [two_nsmul]
    nth_rewrite 2 [h]
    exact add_neg_cancel c
  · intro V _ _ c h
    have h2 : (2 : ℚ) • c = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel c
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro g hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
    have h6 : 6 * Nat.choose (2 * (2 + k)) 3 = (2*k+4) * (2*k+3) * (2*k+2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (2 * (2 + k)) 3
      have e : 2 * (2 + k) = 2*k+1+1+1+1 := by ring
      rw [e] at this ⊢
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      rw [← this]
      have a : 2*k+1+1+1+1 - 2 = 2*k+2 := by omega
      ring_nf
    have key : 3 * Nat.choose (2 * (2 + k)) 3 = 3 * (2 * (2+k)) + 2 * (2+k) * k * (2 * (2+k) + 1) := by
      have : 2 * (3 * Nat.choose (2 * (2 + k)) 3) = 2 * (3 * (2 * (2+k)) + 2 * (2+k) * k * (2 * (2+k) + 1)) := by
        rw [← mul_assoc]
        norm_num only
        rw [h6]
        ring
      omega
    have hk : 2 + k - 2 = k := by omega
    have le : 2 * (2 + k) ≤ Nat.choose (2 * (2 + k)) 3 := by omega
    refine ⟨le, ?_, ?_, ?_, ?_⟩
    · rw [hk]; omega
    · intro h
      have : k = 0 := by omega
      subst this
      decide
    · intro h
      have : k = 1 := by omega
      subst this
      decide
    · intro h
      have : 0 < 2 * (2+k) * k * (2 * (2+k) + 1) := by
        have : 0 < k := by omega
        positivity
      omega
  · intro m
    constructor
    · rw [pow_succ, pow_mul]; simp
    · rw [pow_mul]; simp
