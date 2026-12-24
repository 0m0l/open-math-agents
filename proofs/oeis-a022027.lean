import OMAStatements.S_oeis_a022027

open PowerSeries (C X coeff_C coeff_mk mk)

-- Problem: A022027: Define the sequence T(a(0),a(1)) by a(n+2) is the greatest integer such that a(n+2)/a(n+1) < a(n+1)/a(n) for n >= 0. This is T(2,16).
-- Upstream: formal-conjectures statements/oeis-a022027.lean:0 (declaration OMA.S_oeis_a022027.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: let b be the linear sequence 2, 16, 127, b(n+3) = 8 b(n+2) - 4 b(n), and
-- D(n) = b(n+1)^2 - b(n) b(n+2). Then D(n+3) = 32 D(n+1) + 16 D(n) (a polynomial identity), and
-- D(0), D(1), D(2) = 2, 1, 64, so D(n) > 0; with b(n+1) >= 7 b(n) an induction gives D(n) <= b(n).
-- But 0 < D(n) <= b(n) says exactly that b(n+2) = ceiling(b(n+1)^2/b(n)) - 1, so a = b. The g.f.
-- follows by comparing coefficients.

open OMA.S_oeis_a022027 in
theorem OMA.solution : type_of% @OMA.S_oeis_a022027.main := by
  obtain ⟨b, hb0, hb1, hb2, hbr⟩ : ∃ b : ℕ → ℤ, b 0 = 2 ∧ b 1 = 16 ∧ b 2 = 127 ∧
      ∀ n, b (n + 3) = 8 * b (n + 2) - 4 * b n :=
    ⟨fun n => (Nat.rec (motive := fun _ => ℤ × ℤ × ℤ) ((2, 16, 127) : ℤ × ℤ × ℤ)
      (fun _ p => (p.2.1, p.2.2, 8 * p.2.2 - 4 * p.1)) n).1, rfl, rfl, rfl, fun _ => rfl⟩
  have inv : ∀ n, 0 < b n ∧ 7 * b n ≤ b (n + 1) ∧ 7 * b (n + 1) ≤ b (n + 2) ∧
      0 < b (n + 1) ^ 2 - b n * b (n + 2) ∧ b (n + 1) ^ 2 - b n * b (n + 2) ≤ b n ∧
      0 < b (n + 2) ^ 2 - b (n + 1) * b (n + 3) ∧
      b (n + 2) ^ 2 - b (n + 1) * b (n + 3) ≤ b (n + 1) ∧
      0 < b (n + 3) ^ 2 - b (n + 2) * b (n + 4) ∧
      b (n + 3) ^ 2 - b (n + 2) * b (n + 4) ≤ b (n + 2) := by
    intro n
    induction n with
    | zero => norm_num [hbr, hb0, hb1, hb2]
    | succ k ih =>
      obtain ⟨p0, p1, p2, q0, q0', q1, q1', q2, q2'⟩ := ih
      have hD : b (k + 4) ^ 2 - b (k + 3) * b (k + 5) =
          32 * (b (k + 2) ^ 2 - b (k + 1) * b (k + 3)) + 16 * (b (k + 1) ^ 2 - b k * b (k + 2)) := by
        simp only [hbr]
        ring
      have := hbr k
      simp only [add_assoc, Nat.reduceAdd] at *
      exact ⟨by linarith, p2, by linarith, q1, q1', q2, q2', by linarith, by linarith⟩
  have ha : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => simp [a, hb0, hb1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨p0, -, -, q0, q0', -⟩ := inv k
      have : (0 : ℚ) < b k := by exact_mod_cast p0
      rw [a, ih.1, ih.2, sub_eq_iff_eq_add, Int.ceil_eq_iff, lt_div_iff₀ this, div_le_iff₀ this]
      constructor <;> norm_cast <;> linarith
  have hb n : a n = b n := (ha n).1
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simpa [hb] using hbr m
  · rw [show (4 : PowerSeries ℚ) = C 4 from (map_ofNat C 4).symm,
      show (8 : PowerSeries ℚ) = C 8 from (map_ofNat C 8).symm,
      show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm]
    ext (_ | _ | _ | k) <;> simp [mul_add, mul_sub, ← mul_assoc, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, hb, hb0, hb1, hb2, hbr] <;> ring
