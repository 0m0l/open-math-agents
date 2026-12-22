import OMAStatements.S_oeis_a085928

open OMA.S_oeis_a085928 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085928.main) := by
  intro finite
  obtain ⟨B, upper⟩ := finite.bddAbove
  have z (n : ℕ) (hn : B < n) : a n = 0 := by
    by_contra h
    exact hn.not_ge (upper ⟨by omega, h⟩)
  have r (x : ℕ) (hx : x ≠ 0) : rev10 (concat10 x 0) < concat10 x 0 := by
    rw [show concat10 x 0 = 10 * x by simp [concat10, digits10, hx, Nat.ofDigits_cons, Nat.ofDigits_digits], rev10, digits10, if_neg (by positivity : 10 * x ≠ 0),
      Nat.digits_base_mul (by decide) (by omega), Nat.ofDigits_reverse_zero_cons]
    have h : Nat.ofDigits 10 (Nat.digits 10 x).reverse < 10 ^ (Nat.digits 10 x).reverse.length :=
      Nat.ofDigits_lt_base_pow_length (by decide) (fun _ hd =>
        Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
    rw [List.length_reverse] at h
    exact h.trans_le (Nat.base_pow_length_digits_le 10 x (by decide) hx)
  have P (n : ℕ) : a (n + 1) = 0 → a (n + 2) = 0 → False := by
    induction n with
    | zero => decide
    | succ n ih =>
      intro h1 h2
      have h := r (a (n + 1)) (fun h => ih h h1)
      simp only [a, h1] at h2
      omega
  exact P B (z _ (by omega)) (z _ (by omega))

