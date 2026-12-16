import OMAStatements.S_arxiv_2203_11422
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11422.main := by
  intro p t m _ hp hm
  have := charP_of_injective_ringHom (C_injective (R := ZMod p)) p
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.2 (Nat.not_dvd_of_pos_of_lt two_pos hp)
  have ho : (OMA.S_arxiv_2203_11422.reducedAlexander p (p ^ t * m)).order = ↑(p ^ t) := by
    rw [OMA.S_arxiv_2203_11422.reducedAlexander, order_neg, order_mul, order_zero_of_unit
      (f := (2 + X)⁻¹) (isUnit_iff_constantCoeff.2 (by simp [map_ofNat constantCoeff, h2])), pow_mul', ← sub_add_cancel ((1 + X) ^ m) 1,
      add_pow_char_pow, one_pow, add_sub_cancel_right, order_pow, (order_eq_nat (n := 1)).2 ⟨?_, ?_⟩]
    · simp
    · simpa [coeff_one_pow, coeff_one, coeff_one_X] using (ZMod.natCast_eq_zero_iff m p).not.2 hm
    · intro i hi; simp [show i = 0 by omega]
  exact ⟨fun h => ENat.top_ne_natCast _ (by rwa [h, order_zero] at ho), ho⟩
