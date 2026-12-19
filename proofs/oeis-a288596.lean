import OMAStatements.S_oeis_a288596
import Mathlib

open OMA.S_oeis_a288596

namespace OMA.P_oeis_a288596

/-- Block `i` is `1 0^(e i)`: the blocks are `1`, `10`, `1000`, `10000`. -/
def e : Fin 4 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4

/-- A list of blocks written out as a word. -/
def R : List (Fin 4) → List Bool
  | [] => []
  | k :: r => true :: (List.replicate (e k) false ++ R r)

/-- The mapping acts on blocks as a substitution. -/
def φ : Fin 4 → List (Fin 4)
  | 0 => [0]
  | 1 => [2]
  | 2 => [3, 1, 0]
  | 3 => [3, 1, 1]

theorem step_R (bs : List (Fin 4)) :
    step (R bs) = R (bs.flatMap φ) ∧ step (false :: R bs) = false :: R (bs.flatMap φ) ∧
      step (true :: R bs) = true :: R (bs.flatMap φ) := by
  induction bs with
  | nil => simp [R, step]
  | cons k r ih => fin_cases k <;> simp [R, e, φ, step, ih, List.replicate]

/-- The substitution matrix has characteristic polynomial `t^4 - 2 t^3 + 1`. -/
theorem len_rec (bs : List (Fin 4)) :
    (R ((((bs.flatMap φ).flatMap φ).flatMap φ).flatMap φ)).length + (R bs).length =
      2 * (R (((bs.flatMap φ).flatMap φ).flatMap φ)).length := by
  induction bs with
  | nil => simp [R]
  | cons k r ih => fin_cases k <;> simp [R, e, φ] <;> omega

/-- The blocks of `w (n + 1)` after its leading `0`. -/
def B : ℕ → List (Fin 4)
  | 0 => [1, 0]
  | n + 1 => (B n).flatMap φ

theorem w_succ (n : ℕ) : w (n + 1) = false :: R (B n) := by
  induction n with
  | zero => simp [w, B, R, e, step]
  | succ n ih => rw [w, ih, (step_R _).2.1, B]

theorem a_eq (n : ℕ) :
    A288599 (n + 1) = 1 + (R (B n)).length ∧ A288599 (n + 2) = 1 + (R (B (n + 1))).length ∧
      A288599 (n + 3) = 1 + (R (B (n + 2))).length ∧
      A288599 (n + 4) = 1 + (R (B (n + 3))).length := by
  induction n with
  | zero => simp [A288599, B, R, e, φ]
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2, ?_⟩
    have h : (R (B (n + 4))).length + (R (B n)).length = 2 * (R (B (n + 3))).length :=
      len_rec (B n)
    show A288599 (n + 5) = 1 + ((R (B (n + 4))).length : ℤ)
    rw [A288599, ih.1, ih.2.2.2]
    omega

end OMA.P_oeis_a288596

open OMA.P_oeis_a288596 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288596.main := by
  intro n
  cases n with
  | zero => simp [w, A288599]
  | succ n => rw [w_succ, (a_eq n).1]; simp [add_comm]
