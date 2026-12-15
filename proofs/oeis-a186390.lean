import OMAStatements.S_oeis_a186390
import Mathlib.Tactic

/-!
# Proof of `oeis-a186390`

`a n = n + (g n - 1) / 6`. For the recurrence write `n = 12 q + r + 8`: in each residue class every
term is an explicit quadratic in `q`, and `omega` checks the identity. The generating function
follows coefficientwise: the first eight coefficients are computed, the others vanish by the
recurrence.
-/

open OMA.S_oeis_a186390 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a186390.main := by
  have ha (n : ℕ) : a n = n + ((g n - 1) / 6 : ℕ) := by
    rw [a, ← Nat.add_sub_cancel ((g n - 1) / 6) 1, ← Nat.card_Icc]
    congr; ext; unfold f; simp; omega
  have hr (n : ℕ) (hn : 7 < n) : a n = 2 * a (n - 1) - 2 * a (n - 2) + 3 * a (n - 3) -
      3 * a (n - 4) + 2 * a (n - 5) - 2 * a (n - 6) + a (n - 7) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12 * q + r + 8 :=
      ⟨(n - 8) / 12, (n - 8) % 12, by omega, by omega⟩
    interval_cases r <;> simp only [ha, g, Nat.reduceSubDiff] <;> ring_nf <;> omega
  refine ⟨hr, ?_⟩
  ext k
  rw [show ((X - 1) ^ 3 * (X ^ 2 + 1) * (X ^ 2 + X + 1) * mk a : ℤ⟦X⟧) = mk a * X ^ 7 -
      (2 : ℤ) • (mk a * X ^ 6) + (2 : ℤ) • (mk a * X ^ 5) - (3 : ℤ) • (mk a * X ^ 4) +
      (3 : ℤ) • (mk a * X ^ 3) - (2 : ℤ) • (mk a * X ^ 2) + (2 : ℤ) • (mk a * X) - mk a by
    simp only [zsmul_eq_mul]; ring, show (X * (X ^ 6 - X ^ 2 - 1) : ℤ⟦X⟧) = X ^ 7 - X ^ 3 - X by ring]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, -zsmul_eq_mul]
  all_goals try (simp [ha, g]; done)
  have := hr (k + 8) (by omega)
  simp at this ⊢
  linarith
