import OMAStatements.S_arxiv_1801_01942
import Mathlib

open OMA.S_arxiv_1801_01942

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01942.main := by
  intro V _ _ _ p X l hp hXp hcop
  set N := cyclicNorm p X with hN
  have hNX : (X - 1) * N = 0 := by simp only [hN, cyclicNorm]; rw [mul_geom_sum, hXp, sub_self]
  have hXN : N * (X - 1) = 0 := by simp only [hN, cyclicNorm]; rw [geom_sum_mul, hXp, sub_self]
  obtain ⟨a, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp
  have hYa : (X ^ l) ^ a = X := by
    rw [← pow_mul, ← Nat.div_add_mod (l * a) p, ha.2, pow_add, pow_mul, hXp, one_pow, one_mul, pow_one]
  have hk : ∀ (A : Module.End ℂ V) (n : ℕ), LinearMap.ker (A - 1) ≤ LinearMap.ker (A ^ n - 1) := by
    intro A n
    rw [← geom_sum_mul, Module.End.mul_eq_comp]
    exact LinearMap.ker_le_ker_comp _ _
  have hr : ∀ (A : Module.End ℂ V) (n : ℕ), LinearMap.range (A ^ n - 1) ≤ LinearMap.range (A - 1) := by
    intro A n
    rw [← mul_geom_sum, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  have kerYX : LinearMap.ker (X ^ l - 1) = LinearMap.ker (X - 1) := by
    apply le_antisymm
    · have := hk (X ^ l) a; rwa [hYa] at this
    · exact hk X l
  have rangeYX : LinearMap.range (X ^ l - 1) = LinearMap.range (X - 1) := by
    apply le_antisymm
    · exact hr X l
    · have := hr (X ^ l) a; rwa [hYa] at this
  have rangeN : LinearMap.range N = LinearMap.ker (X - 1) := by
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, hNX, LinearMap.zero_apply]
    · intro v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
      have hpow : ∀ r : ℕ, (X ^ r) v = v := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ, Module.End.mul_apply, hv, ih]
      have hNv : N v = (p : ℂ) • v := by
        simp only [hN, cyclicNorm, LinearMap.sum_apply, hpow, Finset.sum_const,
          Finset.card_range]
        rw [Nat.cast_smul_eq_nsmul]
      refine ⟨(p : ℂ)⁻¹ • v, ?_⟩
      rw [map_smul, hNv, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (show p ≠ 0 by omega)),
        one_smul]
  have kerN : LinearMap.range (X - 1) = LinearMap.ker N := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro v ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, hXN, LinearMap.zero_apply]
    · have h1 := LinearMap.finrank_range_add_finrank_ker (X - 1)
      have h2 := LinearMap.finrank_range_add_finrank_ker N
      rw [rangeN] at h2
      omega
  exact ⟨rangeN.trans kerYX.symm, rangeYX.trans kerN⟩
