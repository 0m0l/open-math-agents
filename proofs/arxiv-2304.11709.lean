import OMAStatements.S_arxiv_2304_11709

open Polynomial

lemma OMA.aux_desc (p : ℕ) (m : ℕ) : ∀ k : ℕ,
    (((m * p + k).descFactorial k : ℕ) : ZMod p) = (k.factorial : ZMod p)
  | 0 => by simp
  | k + 1 => by
    rw [show m * p + (k + 1) = (m * p + k) + 1 by omega, Nat.succ_descFactorial_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, OMA.aux_desc p m k]
    congr 1
    push_cast
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p hp f
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp1 : 1 ≤ p := hp.out.one_le
  rw [← ZMod.expand_card]
  ext n
  rw [coeff_expand hp.out.pos, coeff_neg, coeff_iterate_derivative]
  unfold OMA.S_arxiv_2304_11709.cartier
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_divX, coeff_contract hp0, Nat.mul_div_cancel_left _ hp.out.pos]
    rw [show (j + 1) * p = (j * p + (p - 1)) + 1 by
      rw [Nat.add_mul]; omega, coeff_X_mul, nsmul_eq_mul]
    rw [show p * j + (p - 1) = j * p + (p - 1) by ring, OMA.aux_desc p j (p - 1),
      ZMod.wilsons_lemma]
    ring
  · have key : p ∣ (n + (p - 1)).descFactorial (p - 1) := by
      have h1 : (n + (p - 1)).descFactorial p = n * (n + (p - 1)).descFactorial (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        rw [Nat.descFactorial_succ]
        congr 1
        omega
      have h2 : p ∣ (n + (p - 1)).descFactorial p := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Dvd.dvd.mul_right (Nat.dvd_factorial hp.out.pos le_rfl) _
      rw [h1] at h2
      exact ((Nat.Prime.dvd_mul hp.out).mp h2).resolve_left h
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr key]
    simp
