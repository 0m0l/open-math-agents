import OMAReductions.R_oeis_a276464_R1_H1_R1

-- Step oeis-a276464.R1.H1.R1.H1
-- Credit: @shingokmg
-- Method: descent. Writing y = x + 2t, the pair (x - t, 3t - x) is a smaller solution;
-- by strong induction x = F(2k) and y = 2 F(2k+1) - F(2k).

namespace OMA.P_oeis_a276464_R1_H1_R1_H1

lemma parity (x y : ℤ) (h : y ^ 2 = 5 * x ^ 2 + 4) : ∃ t : ℤ, y = x + 2 * t := by
  have hev : Even ((y - x) * ((y - x) + 2 * x)) := by
    have : (y - x) * ((y - x) + 2 * x) = 2 * (2 * x ^ 2 + 2) := by nlinarith
    rw [this]; exact even_two_mul _
  rcases Int.even_mul.mp hev with he | he
  · obtain ⟨t, ht⟩ := he; exact ⟨t, by linarith⟩
  · have : Even (y - x) := by
      have h2 : Even (2 * x) := even_two_mul x
      have := (Int.even_add.mp he).mpr h2
      exact this
    obtain ⟨t, ht⟩ := this; exact ⟨t, by linarith⟩

lemma main_aux : ∀ x : ℕ, ∀ y : ℤ, 0 ≤ y → y ^ 2 = 5 * (x : ℤ) ^ 2 + 4 →
    ∃ k : ℕ, (x : ℤ) = Nat.fib (2 * k) ∧ y = 2 * (Nat.fib (2 * k + 1) : ℤ) - Nat.fib (2 * k) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hy0 h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · refine ⟨0, by simp, ?_⟩
      have h4 : y ^ 2 = 4 := by simpa using h
      have : y = 2 := by nlinarith [sq_nonneg (y - 2), sq_nonneg (y + 2)]
      simp [this]
    · obtain ⟨t, ht⟩ := parity (x : ℤ) y h
      have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx
      have htx : t ≤ x := by nlinarith
      have ht0 : 0 < t := by nlinarith
      have h3t : (x : ℤ) ≤ 3 * t := by nlinarith
      have hlt : (x - t).toNat < x := by omega
      have hcast : (((x - t).toNat : ℕ) : ℤ) = x - t := Int.toNat_of_nonneg (by linarith)
      obtain ⟨k, hk1, hk2⟩ := ih _ hlt (3 * t - x) (by linarith) (by rw [hcast]; nlinarith)
      rw [hcast] at hk1
      refine ⟨k + 1, ?_, ?_⟩
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, Nat.fib_add_two]; push_cast; linarith
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        have f2 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
        have f3 : Nat.fib (2 * k + 2 + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) :=
          Nat.fib_add_two
        rw [e, f3, f2]; push_cast; linarith

end OMA.P_oeis_a276464_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a276464_R1_H1_R1.H1 := by
  intro x y h
  obtain ⟨k, hk, _⟩ := OMA.P_oeis_a276464_R1_H1_R1_H1.main_aux x |y| (abs_nonneg y)
    (by rw [sq_abs]; exact h)
  exact ⟨k, by exact_mod_cast hk⟩
