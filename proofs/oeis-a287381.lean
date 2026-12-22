import OMAStatements.S_oeis_a287381
import Mathlib

open OMA.S_oeis_a287381

namespace OMA.P_oeis_a287381

/-- A list of blocks `1 0^(k+1)` (`k < 3`) written out as a word. -/
def R : List (Fin 3) → List Bool
  | [] => []
  | k :: r => true :: (List.replicate (k + 1) false ++ R r)

/-- The rewriting acts on blocks as a substitution. -/
def φ : Fin 3 → List (Fin 3)
  | 0 => [1]
  | 1 => [2, 0]
  | 2 => [2, 1]

theorem rw_R (bs : List (Fin 3)) :
    rewrite (R bs) = R (bs.flatMap φ) ∧ rewrite (false :: R bs) = false :: R (bs.flatMap φ) := by
  induction bs with
  | nil => simp [R, rewrite]
  | cons k r ih => fin_cases k <;> simp [R, φ, rewrite, ih, List.replicate]

/-- The block weights `(2, 3, 4)` satisfy `T³ + 1 = T² + 2T` under the substitution. -/
theorem len_rec (bs : List (Fin 3)) :
    (R (((bs.flatMap φ).flatMap φ).flatMap φ)).length + (R bs).length =
      (R ((bs.flatMap φ).flatMap φ)).length + 2 * (R (bs.flatMap φ)).length := by
  induction bs with
  | nil => simp [R]
  | cons k r ih => fin_cases k <;> simp [R, φ] <;> omega

/-- The blocks of `word (n + 1)` after its leading `00`. -/
def B : ℕ → List (Fin 3)
  | 0 => [0]
  | n + 1 => 0 :: (B n).flatMap φ

theorem word_succ (n : ℕ) : word (n + 1) = false :: false :: R (B n) := by
  induction n with
  | zero => simp [word, rewrite, B, R]
  | succ n ih => rw [word, ih]; simp [rewrite, (rw_R _).1, B, R]

theorem a_eq (n : ℕ) :
    reference (n + 1) = 2 + (R (B n)).length ∧ reference (n + 2) = 2 + (R (B (n + 1))).length ∧
      reference (n + 3) = 2 + (R (B (n + 2))).length := by
  induction n with
  | zero => simp [reference, B, R, φ]
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have h := len_rec (B n)
    show reference (n + 1 + 3) = 2 + ((R (B (n + 3))).length : ℤ)
    rw [reference, ih.1, ih.2.1, ih.2.2]
    simp [B, R, φ] at h ⊢
    omega

end OMA.P_oeis_a287381

open OMA.P_oeis_a287381 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287381.main := by
  intro n
  cases n with
  | zero => simp [word, reference]
  | succ n => rw [word_succ, (a_eq n).1]; simp; ring
