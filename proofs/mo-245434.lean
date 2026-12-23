import OMAStatements.S_mo_245434
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_245434.main := by
  have key : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]
      (P : Ideal R), P.IsPrime → P * P = P := by
    intro R _ p hp _ _ P hP
    refine le_antisymm Ideal.mul_le_right fun x hx => ?_
    set y := (frobeniusEquiv R p).symm x
    have hy : y ^ p = x := frobeniusEquiv_symm_pow_p R p x
    have hp2 : 2 ≤ p := hp.out.two_le
    have hyP : y ∈ P := hP.mem_of_pow_mem p (hy ▸ hx)
    have : x = y * y ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hy]
    rw [this]
    exact Ideal.mul_mem_mul hyP (Ideal.pow_mem_of_mem P hyP _ (by omega))
  refine ⟨?_, key, ?_⟩
  · intro R _ _ I hI h
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) I hI
      (le_of_eq (h.trans (Ideal.smul_eq_mul _ _).symm)) ?_
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  · intro R _ _ p _ _ _ P hP
    refine le_antisymm Ideal.mul_le_right ?_
    calc P = P * P := (key R p P hP).symm
      _ ≤ IsLocalRing.maximalIdeal R * P :=
        Ideal.mul_mono_left (IsLocalRing.le_maximalIdeal hP.ne_top)

