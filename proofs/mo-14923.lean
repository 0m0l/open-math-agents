import OMAStatements.S_mo_14923

open Polynomial OMA.S_mo_14923

theorem OMA.solution : type_of% @OMA.S_mo_14923.main := by
  intro k _ p hp _
  have stable (g : k[X]) : Stable (Ideal.span {g}) ↔ derivative g = 0 := by
    constructor
    · intro h
      have hd := Ideal.mem_span_singleton.mp (h g (Ideal.mem_span_singleton_self g))
      by_contra hn
      have hg : g ≠ 0 := by rintro rfl; simp at hn
      exact (degree_derivative_lt hg).not_ge (degree_le_of_dvd hd hn)
    · intro h f hf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [derivative_mul, h, zero_mul, zero_add]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have simple (I : Ideal k[X]) (h : FullStable I) : I = ⊥ ∨ I = ⊤ := by
    by_cases hi : I = ⊥
    · exact Or.inl hi
    obtain ⟨g, hg, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    have hm := h g hg g.natDegree
    rw [hasseDeriv_natDegree_eq_C] at hm
    exact Or.inr (I.eq_top_of_isUnit_mem hm (isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn))))
  refine ⟨?_, simple, ?_⟩
  · intro g
    rw [stable]
    constructor
    · intro h n hn
      cases n with
      | zero => exact dvd_zero _
      | succ n =>
        have he := coeff_derivative g n
        rw [h, coeff_zero, eq_comm, mul_eq_zero, ← Nat.cast_succ,
          CharP.cast_eq_zero_iff k p] at he
        exact he.resolve_left hn
    · intro h
      ext n
      rw [coeff_derivative, coeff_zero, mul_eq_zero, ← Nat.cast_succ,
        CharP.cast_eq_zero_iff k p]
      exact or_iff_not_imp_left.mpr (h _)
  · intro J
    constructor
    · apply (stable _).mpr
      rw [derivative_X_pow, CharP.cast_eq_zero k p, map_zero, zero_mul]
    · intro h
      rcases simple J h with h₀ | h₁
      · exact (pow_ne_zero p X_ne_zero) (Ideal.span_singleton_eq_bot.mp h₀)
      · have hd : (X : k[X]) ^ p ∣ 1 := Ideal.mem_span_singleton.mp
          (show (1 : k[X]) ∈ J by rw [h₁]; trivial)
        have := natDegree_le_of_dvd hd one_ne_zero
        simp [hp.out.ne_zero] at this
