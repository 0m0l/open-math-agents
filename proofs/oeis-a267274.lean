import OMAStatements.S_oeis_a267274
-- Credit: @LordMike. Shortened from the proof by @0xeriic.

open OMA.S_oeis_a267274 PowerSeries

def P (r t : ℕ) (x : ℤ) : Bool :=
  if t = 0 then (if x = 0 then true else false)
  else if t = 1 ∧ r = 117 then (if x = -1 then false else true)
  else if t % 2 = 0 then (if x = -t ∨ x = 1 - t then true else false)
  else (if x = -t ∨ x = 1 - t then false else true)

theorem S (r : ℕ) (hr : r = 117 ∨ r = 81) (t : ℕ) : ∀ x, state r t x = P r t x := by
  induction t with
  | zero => grind [state, P]
  | succ t ih => intro x; simp only [state, step, ih, P]; rcases hr with rfl | rfl <;> grind

theorem L (n i : ℕ) (hn : 2 ≤ n) (hi : i < 2 * n + 1) :
    (P 117 n (n - i)).toNat = if i < 2 * n - 1 then n % 2 else 1 - n % 2 := by
  grind [P]

theorem V (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = ((-4) ^ n + (-1) ^ n + 2 ^ (2 * n + 1) - 1) / 2 := by
  have e : a n = ∑ i ∈ Finset.range (2 * n - 1), n % 2 * 2 ^ i + (1 - n % 2) * (2 ^ (2 * n - 1) + 2 ^ (2 * n)) := by
    simp only [a, rowValue, S 117 (by norm_num)]
    rw [show 2 * n + 1 = 2 * n - 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl fun i hi => by rw [L n i hn (by simp at hi; omega), if_pos (by simp at hi; omega)],
      L n _ hn (by omega), L n _ hn (by omega), if_neg (by omega), if_neg (by omega),
      show 2 * n - 1 + 1 = 2 * n by omega]
    ring
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := ⟨(n - 2) / 2, by omega⟩ <;>
  rw [e] <;> simp [Nat.add_mod, pow_succ, pow_mul, geom_sum_eq, show 2 * (2 * k + 2) - 1 = 4 * k + 3 by omega, show 2 * (2 * k + 3) - 1 = 4 * k + 5 by omega] <;> ring

theorem R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 17 * a (n - 2) - 16 * a (n - 4) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 6 := ⟨n - 6, by omega⟩
  have h : (a (p + 6) : ℚ) = 17 * a (p + 4) - 16 * a (p + 2) := by
    rw [V _ (by omega), V _ (by omega), V _ (by omega)]; ring
  rw [show p + 6 - 2 = p + 4 by omega, show p + 6 - 4 = p + 2 by omega]
  exact_mod_cast h

theorem G : A = (1 + 3 * X + 7 * X ^ 2 - 20 * X ^ 3 - 8 * X ^ 4 + 32 * X ^ 5) *
      ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) = (1 - 17 * X ^ 2 + 16 * X ^ 4 : ℚ⟦X⟧) by ring]
  ext n
  simp [mul_sub, mul_add, ← map_ofNat (C (R := ℚ)), coeff_C_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, A]
  rcases (show n < 6 ∨ 6 ≤ n by omega) with h | h
  · interval_cases n <;> norm_num [V, show a 0 = 1 from rfl, show a 1 = 3 by decide]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have := R (m + 6) (by omega)
    simp at this ⊢
    qify at this
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267274.main := by
  refine ⟨V, fun n hn => ?_, R, G⟩
  simp [a, b, rowValue, S 117 (by norm_num), S 81 (by norm_num), P, show n ≠ 0 by omega, show n ≠ 1 by omega]
