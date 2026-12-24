import OMAStatements.S_mo_71086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_71086.main := by
  intro p hp k _ _
  have h1 : ∀ (A : Type) [AddCommGroup A] (ψ : AddChar A k) (a : A) (n : ℕ),
      ψ (p ^ n • a) = 1 → ψ a = 1 := by
    intro A _ ψ a n h
    rw [AddChar.map_nsmul_eq_pow] at h
    haveI : ExpChar k p := ExpChar.prime hp.out
    apply (iterateFrobenius k p n).injective
    rw [iterateFrobenius_def, h, map_one]
  refine ⟨h1, ?_, ?_⟩
  · intro F _ _ ψ
    ext x
    have := h1 F ψ x 1 (by
      rw [pow_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one])
    simpa using this
  · rintro ψ ⟨m, hm⟩
    ext x
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hp0 : (0:ℝ) < (p:ℝ)⁻¹ := by positivity
    have hx : 0 < ‖x‖ + 1 := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos hp0 m) hx) (inv_lt_one_of_one_lt₀ hp1)
    have h2 := h1 ℚ_[p] ψ x n (by
      apply hm
      rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p]
      rw [lt_div_iff₀ hx] at hn
      have := pow_pos hp0 n
      nlinarith)
    simpa using h2
