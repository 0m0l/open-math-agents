import OMAStatements.S_oeis_a111002

/- Colin Barker's recurrence. The common quadratic factor is from first proof #10477;
#176484 and #203772 are earlier replacements. The Euclidean calculation below works
for every odd constant c in the pair of quadratic cofactors. -/

open OMA.S_oeis_a111002

private theorem cofactor (n c : ℕ) (hc : Odd c) :
    let B := n * (n - 1) + c
    let m := 2 * n + 1
    B.gcd (B + 2 * m) = (4 * c + 3).gcd m := by
  intro B m
  have hB : (2 : ℕ).Coprime B := ((Nat.even_mul_pred_self n).add_odd hc).coprime_two_left
  have hm : (2 : ℕ).Coprime m := (show Odd m from ⟨n, rfl⟩).coprime_two_left
  have h4 : (4 : ℕ).Coprime m := hm.pow_left 2
  have he : 4 * B + 4 * m = (4 * c + 3) + m * m := by
    dsimp [B, m]
    cases n <;> simp
    all_goals ring
  calc
    B.gcd (B + 2 * m) = B.gcd m := by rw [Nat.gcd_self_add_right, hB.gcd_mul_left_cancel_right]
    _ = (4 * B + 4 * m).gcd m := by rw [Nat.gcd_add_mul_right_left, h4.gcd_mul_left_cancel]
    _ = _ := by rw [he, Nat.gcd_add_mul_right_left]

private theorem formula (n : ℕ) :
    a n = (n ^ 2 + n + 1) * (7 : ℕ).gcd (2 * n + 1) := by
  let B := n * (n - 1) + 1
  have h : f n = (n ^ 2 + n + 1) * B ∧
      f (n + 1) = (n ^ 2 + n + 1) * (B + 2 * (2 * n + 1)) := by
    cases n <;> constructor <;> simp [f, B] <;> ring
  unfold a
  rw [h.1, h.2, Nat.gcd_mul_left, cofactor n 1 (by decide)]

theorem OMA.solution : type_of% @OMA.S_oeis_a111002.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 21 := ⟨n - 21, by omega⟩
  have period (k : ℕ) : (7 : ℕ).gcd (2 * (k + 7) + 1) = (7 : ℕ).gcd (2 * k + 1) := by
    rw [show 2 * (k + 7) + 1 = (2 * k + 1) + 2 * 7 by ring, Nat.gcd_add_mul_right_right]
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, formula]
  rw [period (m + 14), period (m + 7), period m]
  push_cast
  ring
