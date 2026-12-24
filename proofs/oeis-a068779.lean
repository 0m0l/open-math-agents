import OMAStatements.S_oeis_a068779

open OMA.S_oeis_a068779

-- Harvey P. Dale's conjecture. First Lean proof: justusklocke-cloud (#27681).
-- A nonzero units digit becomes the leading digit after reversal.
private lemma quotient_lt_ten (a : ℕ) (ha : 0 < a) (hmod : a % 10 ≠ 0) :
    a / digitReversal a < 10 := by
  have digits := Nat.digits_def' (b := 10) (by decide) ha
  have short := Nat.lt_base_pow_length_digits (b := 10) (m := a) (by decide)
  rw [digits, List.length_cons, pow_succ] at short
  have bound : 10 ^ (Nat.digits 10 (a / 10)).length ≤ digitReversal a := by
    rw [digitReversal, digits, Nat.ofDigits_reverse_cons]
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hmod)).trans (Nat.le_add_left _ _)
  exact Nat.div_lt_of_lt_mul (short.trans_le (Nat.mul_le_mul_right 10 bound))

-- A witness for each quotient from 5 through 9, in order.
private def candidate (n : ℕ) : ℕ := ([120, 350, 230, 450, 890][n - 5]?).getD 0

set_option maxRecDepth 10000 in
private theorem checked : ∀ n : Fin 10, 5 ≤ n.val →
    let c := candidate n
    0 < c ∧ c / digitReversal c = n ∧
      ∀ a ≤ c, a / digitReversal a = n → 10 ∣ a := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a068779.main := by
  rintro n a hn ⟨⟨ha, hq⟩, least⟩
  by_contra hd
  have hi : n < 10 :=
    hq ▸ quotient_lt_ten a ha (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨pos, quotient, verified⟩ := checked ⟨n, hi⟩ hn
  exact hd (verified a (least ⟨pos, quotient⟩) hq)
