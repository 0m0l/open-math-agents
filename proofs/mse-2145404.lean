import OMAStatements.S_mse_2145404
import Mathlib

-- Credit: Based on the shorter proof by @justusklocke-cloud (PR #183602).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae2bd8e8f3b97831ffc2121018012c455dbc266a/proofs/mse-2145404.lean
-- Credit: Original proof by @caa1982 (PR #21777).

private def U (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => a * U a b (k + 1) + b * U a b k

theorem OMA.solution : type_of% @OMA.S_mse_2145404.main := by
  intro a b _ _ hab F h0 _ hF m n
  have scale (k : ℕ) : F k = F 1 * U a b k := by
    induction k using Nat.twoStepInduction with
    | zero => simp [h0, U]
    | one => simp [U]
    | more k ih ih' =>
      rw [hF, U, ih, ih']
      ring

  -- U (k + 1) is coprime to both b and U k.
  have cop (k : ℕ) : Nat.Coprime (U a b (k + 1)) (b * U a b k) := by
    induction k with
    | zero => simp [U]
    | succ k ih =>
      rw [U, Nat.coprime_mul_iff_right, Nat.coprime_add_mul_left_left,
        Nat.coprime_mul_right_add_left]
      exact ⟨hab.mul_left ih.coprime_mul_right_right, ih.symm⟩

  -- Leave the multiple of U i visible for GCD cancellation.
  have add (i j : ℕ) :
      U a b (i + j + 1) = U a b (i + 1) * U a b (j + 1) + U a b i * (b * U a b j) := by
    induction j generalizing i with
    | zero => simp [U]
    | succ j ih =>
      rw [← Nat.add_assoc i, Nat.add_right_comm i, ih, U, U]
      ring

  -- A shift by i preserves the GCD, so we can reduce the index modulo i.
  have period (i : ℕ) : Function.Periodic (fun j => Nat.gcd (U a b j) (U a b i)) i := by
    rintro (_ | j)
    · simp [U]
    · dsimp only
      rw [Nat.add_comm, ← Nat.add_assoc, add, Nat.gcd_add_mul_left_left]
      exact (cop i).coprime_mul_left_right.gcd_mul_left_cancel _

  rw [scale, scale n, scale m, Nat.gcd_mul_left]
  congr 1
  induction m, n using Nat.gcd.induction with
  | H0 => simp [U]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec, ih, Nat.gcd_comm]
    exact (period m).map_mod_nat n
