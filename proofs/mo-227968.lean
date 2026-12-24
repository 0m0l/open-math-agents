import OMAStatements.S_mo_227968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227968.main := by
  intro p n hp hn
  constructor
  · rintro ⟨r, hr⟩
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨m, hm⟩ := h
    have hm1 : n - 1 = 2*(m-1) + 1 := by omega
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have : IsSquare (p:ℚ) := by
      refine ⟨r / (p:ℚ)^(m-1), ?_⟩
      rw [div_mul_div_comm, ← sq, hr, hm1, pow_succ, pow_mul, sq, mul_pow]
      field_simp
    rw [Rat.isSquare_natCast_iff] at this
    exact hp.prime.not_isSquare this
  · rintro ⟨m, hm⟩
    refine ⟨(p:ℚ)^m, ?_⟩
    rw [← pow_mul]
    congr 1
    omega
