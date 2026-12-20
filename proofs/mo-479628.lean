import OMAStatements.S_mo_479628

open PowerSeries

private noncomputable def H (G : PowerSeries (Polynomial ℕ)) : ℕ → PowerSeries (Polynomial ℕ)
  | 0 => 1 + X * G
  | 1 => G
  | c + 2 => G * rescale (Polynomial.X ^ 2) (H G c)

private lemma q3 (a r : Polynomial ℕ) : rescale a (C r) = C r := by
  apply PowerSeries.ext; intro k
  simp only [coeff_rescale, coeff_C]; split_ifs with h
  · subst h; simp
  · simp

private lemma q4 (a : Polynomial ℕ) : rescale a (X : PowerSeries (Polynomial ℕ)) = C a * X := by
  apply PowerSeries.ext; intro k
  simp only [coeff_rescale, coeff_C_mul, coeff_X]; split_ifs with h
  · subst h; simp
  · simp

private lemma q0 (G : PowerSeries (Polynomial ℕ)) (hG0 : coeff 0 G = 1) : ∀ c : ℕ, coeff 0 (H G c) = 1
  | 0 => by rw [H, coeff_zero_eq_constantCoeff]; simp [constantCoeff_X]
  | 1 => hG0
  | c + 2 => by
    rw [H, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
      coeff_rescale, pow_zero, one_mul, hG0, q0 G hG0 c, one_mul]

private lemma hrec (G : PowerSeries (Polynomial ℕ))
    (hG : G = 1 + X * G + C (Polynomial.X : Polynomial ℕ) * X * rescale (Polynomial.X ^ 2) G * G) :
    ∀ c : ℕ, 1 ≤ c → H G c = H G (c - 1) + C ((Polynomial.X : Polynomial ℕ) ^ c) * X * H G (c + 1 + c % 2)
  | 0, hc => by omega
  | 1, _ => by rw [show 1 + 1 + 1 % 2 = 3 from rfl]; simp only [Nat.sub_self, H, pow_one]; conv_lhs => rw [hG]; rw [mul_assoc, mul_comm (rescale (Polynomial.X ^ 2) G) G]
  | 2, _ => by rw [show 2 + 1 + 2 % 2 = 3 from rfl]; simp only [Nat.add_one_sub_one, H]; rw [map_add, map_one, map_mul, q4, mul_add, mul_one]; ring
  | k + 3, _ => by
    have ih := hrec G hG (k + 1) (by omega)
    rw [Nat.add_sub_cancel k 1, show k + 1 + 1 + (k + 1) % 2 = k + 2 + (k + 1) % 2 by omega] at ih
    rw [show (k + 3) - 1 = k + 2 from rfl, show k + 3 + 1 + (k + 3) % 2 = (k + 2 + (k + 1) % 2) + 2 by omega]
    simp only [H]; conv_lhs => rw [ih]
    rw [map_add, map_mul, map_mul, q3, q4, mul_add,
      show (Polynomial.X : Polynomial ℕ) ^ (k + 3) = (Polynomial.X : Polynomial ℕ) ^ (k + 1) * (Polynomial.X : Polynomial ℕ) ^ 2 by ring, map_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_479628.main := fun G hG n => by
  have q2 : coeff 0 G = 1 := by
    rw [coeff_zero_eq_constantCoeff]; conv_lhs => rw [hG]; simp [constantCoeff_X]
  have q1 : ∀ k c : ℕ, OMA.S_mo_479628.P (c + k) k = coeff k (H G c) := fun k => by
    induction k with
    | zero => intro c; rw [add_zero, OMA.S_mo_479628.P]; exact (q0 G q2 c).symm
    | succ k ih =>
      intro c; induction c with
      | zero =>
        rw [zero_add, OMA.S_mo_479628.P, if_neg (Nat.lt_irrefl _)]
        have h1 := ih 1; rw [add_comm 1 k] at h1
        rw [Nat.add_sub_cancel k 1, show OMA.S_mo_479628.P k (k + 1) = 0 by rw [OMA.S_mo_479628.P, if_pos (Nat.lt_succ_self k)],
          zero_add, Nat.sub_self, pow_zero, one_mul, Nat.zero_mod, add_zero, h1,
          H, H, map_add, coeff_one, if_neg (Nat.succ_ne_zero k), zero_add, coeff_succ_X_mul]
      | succ c' ihc' =>
        rw [OMA.S_mo_479628.P, if_neg (by omega), show c' + 1 + (k + 1) - 1 = c' + (k + 1) by omega,
          show c' + 1 + (k + 1) - (k + 1) = c' + 1 by omega,
          show c' + 1 + (k + 1) + (c' + 1) % 2 = (c' + 1 + 1 + (c' + 1) % 2) + k by omega,
          ihc', ih (c' + 1 + 1 + (c' + 1) % 2)]
        conv_rhs => rw [hrec G hG (c' + 1) (by omega)]
        simp only [Nat.add_one_sub_one, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  have h := q1 (n + 1) 0
  rwa [zero_add, H, map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul] at h
