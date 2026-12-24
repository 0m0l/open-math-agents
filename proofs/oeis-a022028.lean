import OMAStatements.S_oeis_a022028

-- Problem: A022028: Define the sequence T(a(0),a(1)) by a(n+2) is the greatest integer such that a(n+2)/a(n+1) < a(n+1)/a(n) for n >= 0. This is T(2,32).
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Proof idea (@agchua): let b be the linear sequence 2, 32, 511, b(n+3) = 16 b(n+2) - 8 b(n), and
-- D(n) = b(n+1)^2 - b(n) b(n+2). Then D(n+3) = 128 D(n+1) + 64 D(n) (a polynomial identity), and
-- D(0), D(1), D(2) = 2, 1, 256, so D(n) > 0; with b(n+1) >= 15 b(n) an induction gives D(n) <= b(n).
-- But 0 < D(n) <= b(n) says exactly that b(n+2) = ceiling(b(n+1)^2/b(n)) - 1, so a = b. The g.f.
-- follows by comparing coefficients.

open OMA.S_oeis_a022028 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a022028.main := by
  obtain ⟨b, hb0, hb1, hb2, hbr⟩ : ∃ b : ℕ → ℤ, b 0 = 2 ∧ b 1 = 32 ∧ b 2 = 511 ∧
      ∀ n, b (n + 3) = 16 * b (n + 2) - 8 * b n :=
    ⟨fun n => (Nat.rec (motive := fun _ => ℤ × ℤ × ℤ) ((2, 32, 511) : ℤ × ℤ × ℤ)
      (fun _ p => (p.2.1, p.2.2, 16 * p.2.2 - 8 * p.1)) n).1, rfl, rfl, rfl, fun _ => rfl⟩
  have inv : ∀ n, 0 < b n ∧ 15 * b n ≤ b (n + 1) ∧ 15 * b (n + 1) ≤ b (n + 2) ∧
      0 < b (n + 1) ^ 2 - b n * b (n + 2) ∧ b (n + 1) ^ 2 - b n * b (n + 2) ≤ b n ∧
      0 < b (n + 2) ^ 2 - b (n + 1) * b (n + 3) ∧
      b (n + 2) ^ 2 - b (n + 1) * b (n + 3) ≤ b (n + 1) ∧
      0 < b (n + 3) ^ 2 - b (n + 2) * b (n + 4) ∧
      b (n + 3) ^ 2 - b (n + 2) * b (n + 4) ≤ b (n + 2) := by
    intro n
    induction n with
    | zero => norm_num [hbr 1, hbr 0, hb0, hb1, hb2]
    | succ k ih =>
      have hD : b (k + 4) ^ 2 - b (k + 3) * b (k + 5) =
          128 * (b (k + 2) ^ 2 - b (k + 1) * b (k + 3)) + 64 * (b (k + 1) ^ 2 - b k * b (k + 2)) := by
        rw [hbr (k + 2), hbr (k + 1), hbr k]
        ring
      have := hbr k
      simp only [add_assoc, Nat.reduceAdd] at *
      refine ⟨by linarith, ih.2.2.1, by linarith, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1,
        ih.2.2.2.2.2.2.2.2, by linarith, by linarith⟩
  have ha : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hb0.symm, hb1.symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨p0, -, -, q0, q0', -⟩ := inv k
      have hy : (0 : ℚ) < b k := by exact_mod_cast p0
      show ⌈((a (k + 1) : ℚ) ^ 2 / (a k : ℚ))⌉ - 1 = b (k + 2)
      rw [ih.1, ih.2, sub_eq_iff_eq_add, Int.ceil_eq_iff, lt_div_iff₀ hy, div_le_iff₀ hy]
      constructor <;> norm_cast <;> linarith
  have R : ∀ m, a (m + 3) = 16 * a (m + 2) - 8 * a m := fun m => by
    rw [(ha (m + 3)).1, (ha (m + 2)).1, (ha m).1, hbr]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact R m
  · rw [show (8 : ℚ⟦X⟧) = C 8 from (map_ofNat C 8).symm, show (16 : ℚ⟦X⟧) = C 16 from (map_ofNat C 16).symm,
      show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]
    ext (_|_|_|k) <;> simp [mul_sub, mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_X_pow,
      coeff_succ_mul_X, R, (ha 2).1, hb2, a.eq_1, a.eq_2] <;> ring
