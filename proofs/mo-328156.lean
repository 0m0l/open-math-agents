import OMAStatements.S_mo_328156

theorem OMA.solution : type_of% @OMA.S_mo_328156.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K _ f hf
    exact ⟨hf.1, Or.inr (Or.inr hf.2)⟩
  · intro K _ _
    have h1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    refine ⟨⟨rfl, Or.inl h1⟩, ?_, ⟨rfl, Or.inr (Or.inl h1)⟩, ?_⟩
    · rintro ⟨_, h0⟩
      exact h0 rfl
    · rintro ⟨_, h0⟩
      exact h0 rfl
  · intro A _ _ f hf _ g
    refine ⟨(g %ₘ f, g /ₘ f), ⟨(Polynomial.modByMonic_add_div g f).symm,
      Polynomial.degree_modByMonic_lt g hf⟩, ?_⟩
    rintro ⟨r, q⟩ ⟨hrq, hdeg⟩
    have huniq := Polynomial.div_modByMonic_unique q r hf ⟨hrq.symm, hdeg⟩
    exact Prod.ext huniq.2.symm huniq.1.symm
  · intro R _ n hn p nInv pInv hnInv hpInv
    refine ⟨Polynomial.C pInv * Polynomial.C nInv * Polynomial.X, -Polynomial.C pInv, ?_⟩
    simp only [OMA.S_mo_328156.eisensteinDerivPoly, OMA.S_mo_328156.eisensteinPoly]
    have hpow : Polynomial.X * (Polynomial.X ^ (n - 1) : Polynomial R) = Polynomial.X ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_add, pow_one, mul_comm]
    calc
      Polynomial.C pInv * Polynomial.C nInv * Polynomial.X *
          (Polynomial.C (n : R) * Polynomial.X ^ (n - 1)) +
          -Polynomial.C pInv * (Polynomial.X ^ n - Polynomial.C p)
        = Polynomial.C pInv * (Polynomial.C (nInv * (n : R)) *
            (Polynomial.X * Polynomial.X ^ (n - 1))) -
          Polynomial.C pInv * Polynomial.X ^ n + Polynomial.C (pInv * p) := by
          simp only [map_mul]
          ring
      _ = Polynomial.C pInv * (1 * Polynomial.X ^ n) - Polynomial.C pInv * Polynomial.X ^ n + 1 := by
          rw [hnInv, hpInv, hpow, map_one]
      _ = 1 := by ring
  · intro K _ n hn
    refine ⟨?_, ?_, ?_⟩
    · intro x
      left
      exact neg_ne_zero.mpr one_ne_zero
    · simp only [OMA.S_mo_328156.branchJacobian]
      have hne : n - 1 ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
    · intro hn0 x
      simp only [OMA.S_mo_328156.branchJacobian, hn0, zero_mul]
