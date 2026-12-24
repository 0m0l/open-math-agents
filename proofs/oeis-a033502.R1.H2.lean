import OMAReductions.R_oeis_a033502_R1

private lemma powerBound (T : ℕ) (hT : 2000 ≤ T) : (4 * T)^5 < 2^(T / 25) := by
  have aux (q : ℕ) (hq : 16 ≤ q) : 500 * (q + 1) < 2^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q _ ih => rw [pow_succ]; omega
  have h : 4 * T < 2^(T / 125) :=
    lt_of_le_of_lt (by omega) (aux (T / 125) (by omega))
  calc
    (4 * T)^5 < (2^(T / 125))^5 := Nat.pow_lt_pow_left h (by decide)
    _ = 2^((T / 125) * 5) := (pow_mul ..).symm
    _ ≤ 2^(T / 25) := Nat.pow_le_pow_right (by decide) (by omega)

theorem OMA.solution : OMA.R_oeis_a033502_R1.H2 := by
  classical
  refine ⟨2000, fun T hT => ?_⟩
  let box := (Finset.range (4 * T) ×ˢ Finset.range (T / 25)) ×ˢ Finset.range 3
  let decode (a : (ℕ × ℕ) × ℕ) := a.1.1 ^ a.1.2 / (84 * (a.2 + 1))
  refine (Nat.mul_le_mul_left 2 ((Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := box) (f := decode)))).trans ?_
  · intro n hn
    obtain ⟨hr, p, e, hp, he, hform⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp hr
    have hpow : p^e < (4 * T)^5 := by
      rw [mul_pow]
      rcases hform with h | h | h <;> omega
    have hp' : p < 4 * T := (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
      ((Nat.pow_le_pow_right (by omega : 0 < p) he).trans_lt hpow)
    have he' : e < T / 25 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp e).trans_lt (hpow.trans (powerBound T hT)))
    have cover (i : ℕ) (hi : i < 3) (hd : p^e / (84 * (i + 1)) = n) :
        n ∈ box.image decode := Finset.mem_image.mpr
      ⟨((p, e), i), by simp [box, hp', he', hi], hd⟩
    rcases hform with h | h | h
    · exact cover 0 (by decide) (by omega)
    · exact cover 1 (by decide) (by omega)
    · exact cover 2 (by decide) (by omega)
  · simp only [box, Finset.card_product, Finset.card_range]
    nlinarith only [Nat.mul_le_mul_left T (show 24 * (T / 25) ≤ T by omega)]
