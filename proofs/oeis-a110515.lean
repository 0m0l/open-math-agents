import OMAStatements.S_oeis_a110515

-- Credit: @vavo. Multiply the periodic series by the denominator directly.

open PowerSeries OMA.S_oeis_a110515

theorem OMA.solution : type_of% @OMA.S_oeis_a110515.main := by
  let f (n : ℕ) : ℚ := if n % 4 = 1 then -1 else 1
  have hF : mk f = G := by
    rw [G, eq_mul_inv_iff_mul_eq (by simp), mul_sub, mul_one]
    ext (_ | _ | _ | _ | m) <;>
      simp (disch := omega) [f, coeff_mul_X_pow', coeff_X_pow, coeff_X,
        show ∀ q : ℕ, (q + 1 + 1 + 1 + 1) % 4 = q % 4 by omega]
  have jv (m : ℕ) : jacobiSym ((2 : ℤ) ^ m) (2 * m + 1) = if m % 4 = 1 then -1 else 1 := by
    rw [jacobiSym.pow_left, jacobiSym.at_two ⟨m, rfl⟩, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]
    split <;> simp [neg_one_pow_eq_ite, Nat.even_iff] <;> (repeat first | split | omega)
  intro n k
  by_cases hm : (n - k) % 4 = 1 <;> simp [T, ← hF, jv, f, hm]
