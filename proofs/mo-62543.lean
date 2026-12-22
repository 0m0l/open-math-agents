import OMAStatements.S_mo_62543

open OMA.S_mo_62543

theorem OMA.solution : type_of% @OMA.S_mo_62543.main := by
  have hI : ∀ f : R, f ∈ vanishingIdeal ↔ ∀ p ∈ deltoid, MvPolynomial.eval p f = 0 := fun f => by
    simp [vanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker]
  have hD : ∀ p, p ∈ deltoid ↔ MvPolynomial.eval p quartic = 0 := fun p => by
    constructor
    · rintro ⟨a, b, hab, hx, hy⟩
      simp only [quartic, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, hx, hy]
      have hb : (2 * b - 2 * a * b) ^ 2 = 4 * (1 - a) ^ 2 * (1 - a ^ 2) := by
        linear_combination 4 * (1 - a) ^ 2 * hab
      rw [hb]; ring
    · intro hq
      simp only [quartic, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at hq
      set x := p 0; set y := p 1; set t := x ^ 2 + y ^ 2 + 12 * x + 9
      have he : 4 * (2 * x + 3) ^ 3 = t ^ 2 := by linear_combination -hq
      have h0 : 0 ≤ 2 * x + 3 := by by_contra h; nlinarith [sq_pos_of_neg (lt_of_not_ge h), sq_nonneg t]
      set u := if 0 ≤ t then √(2 * x + 3) else -√(2 * x + 3)
      have hu2 : u ^ 2 = 2 * x + 3 := by dsimp [u]; split_ifs <;> simp [Real.sq_sqrt h0]
      have hu3 : 2 * u ^ 3 = t := by
        have hs : (2 * u ^ 3) ^ 2 = t ^ 2 := by linear_combination 4 * (u ^ 4 + u ^ 2 * (2 * x + 3) + (2 * x + 3) ^ 2) * hu2 + he
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
        · exact h
        · dsimp [u] at h ⊢
          have := pow_nonneg (Real.sqrt_nonneg (2 * x + 3)) 3
          split_ifs at h ⊢ <;> linarith [show (-√(2 * x + 3)) ^ 3 = -(√(2 * x + 3) ^ 3) by ring]
      set a := (u - 1) / 2
      have hx : p 0 = 2 * a + 2 * a ^ 2 - 1 := by change x = _; linear_combination -hu2 / 2
      have hy : 4 * (1 - a) ^ 2 * (1 - a ^ 2) = y ^ 2 := by
        linear_combination -(18 + u ^ 2 + 2 * x + 3) / 4 * hu2 + hu3
      by_cases ha : a = 1
      · refine ⟨1, 0, by norm_num, by rw [hx, ha], ?_⟩
        rw [ha] at hy; change y = _; nlinarith
      · have hne : 2 * (1 - a) ≠ 0 := fun h => ha (by linarith)
        refine ⟨a, y / (2 * (1 - a)), ?_, hx, ?_⟩
        · have : (y / (2 * (1 - a))) ^ 2 = 1 - a ^ 2 := by
            rw [div_pow, div_eq_iff (pow_ne_zero 2 hne)]; linarith
          linarith
        · change y = _; field_simp [hne]
  refine ⟨hI, hD, (hI _).mpr fun p hp => (hD p).mp hp, ?_, ?_⟩
  · intro h0; have := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h0; simp only [quartic, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, map_zero, Pi.zero_apply] at this; norm_num at this
  · intro hT
    have h1 := (hI 1).mp (hT ▸ Submodule.mem_top) (fun i => if i = 0 then 3 else 0)
      ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    simp at h1
