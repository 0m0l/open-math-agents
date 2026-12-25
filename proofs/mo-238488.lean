import OMAStatements.S_mo_238488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238488.main := by
  refine ⟨fun r_alg r_an h ↦ ⟨fun h0 ↦ by omega, fun h1 hge ↦ by omega⟩, ?_, ?_, ?_⟩
  · intro L g r hg hL hg1
    have hLfun : L = fun s : ℂ ↦ (s - 1) ^ r * g s := funext hL
    rw [hLfun]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have ht : r = k + (r - k) := by omega
      obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := k) (t := r - k) (z₀ := (1 : ℂ)) hg
        (R := fun s : ℂ ↦ (s - 1) ^ r * g s) (fun z ↦ by rw [← ht])
      have hval := hR₂ 1
      have hpos : r - k ≠ 0 := by omega
      rw [hval, sub_self, zero_pow hpos, zero_mul]
    · obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := r) (t := 0) (z₀ := (1 : ℂ)) hg
        (fun z ↦ by simpa using hL z)
      have hval := hR₂ 1
      simp only [pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self,
        zero_mul] at hval
      rwa [hLfun] at hval
    · obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := r) (t := 0) (z₀ := (1 : ℂ)) hg
        (fun z ↦ by simpa using hL z)
      have hval := hR₂ 1
      simp only [pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self,
        zero_mul] at hval
      rw [hLfun] at hval
      rw [hval]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) hg1
  · intro S _ l _ htriv x k
    induction k generalizing x with
    | zero => simp
    | succ m ih =>
      intro h
      rw [pow_succ, mul_comm, mul_smul] at h
      exact ih x (htriv _ h)
  · intro A _ _ x
    exact card_nsmul_eq_zero
