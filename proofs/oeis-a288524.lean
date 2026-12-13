import OMAStatements.S_oeis_a288524
import Mathlib

open OMA.S_oeis_a288524

namespace OMA.P_oeis_a288524

/-- Block `i` is `1 0^(e i)`: the blocks are `10`, `100`, `1000`. -/
def e : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3

/-- A list of blocks written out as a word, followed by the tail `101`. -/
def F : List (Fin 3) → List Bool
  | [] => [true, false, true]
  | k :: r => true :: (List.replicate (e k) false ++ F r)

/-- The mapping acts on blocks as a substitution (and emits one `0` in front). -/
def μ : Fin 3 → List (Fin 3)
  | 0 => [1]
  | 1 => [2]
  | 2 => [1, 0, 0]

theorem step_F (ts : List (Fin 3)) :
    step (F ts) = false :: F (ts.flatMap μ) ∧
      step (false :: F ts) = false :: false :: F (ts.flatMap μ) := by
  induction ts with
  | nil => simp [F, step]
  | cons k r ih => fin_cases k <;> simp [F, e, μ, step, ih, List.replicate]

/-- The substitution matrix has characteristic polynomial `t^3 - t - 2`. -/
theorem len_rec (ts : List (Fin 3)) :
    (F (((ts.flatMap μ).flatMap μ).flatMap μ)).length + 6 =
      (F (ts.flatMap μ)).length + 2 * (F ts).length := by
  induction ts with
  | nil => simp [F]
  | cons k r ih => fin_cases k <;> simp [F, e, μ] <;> omega

/-- The blocks of `w (2 m + 1)` between its leading `0` and the tail. -/
def C : ℕ → List (Fin 3)
  | 0 => []
  | m + 1 => 0 :: 0 :: ((C m).flatMap μ).flatMap μ

theorem w_eq (m : ℕ) :
    w (2 * m + 1) = false :: F (C m) ∧ w (2 * m + 2) = false :: false :: F ((C m).flatMap μ) := by
  induction m with
  | zero => simp [w, step, F, C]
  | succ m ih =>
    have h : w (2 * m + 3) = false :: F (C (m + 1)) := by
      rw [w, ih.2]; simp [step, (step_F _).1, C, F, e]
    exact ⟨h, by rw [show 2 * (m + 1) + 2 = 2 * m + 3 + 1 from rfl, w, h, (step_F _).2]⟩

theorem a_eq (m : ℕ) :
    A288523 (2 * m + 1) = 1 + (F (C m)).length ∧
      A288523 (2 * m + 2) = 2 + (F ((C m).flatMap μ)).length ∧
      A288523 (2 * m + 3) = 1 + (F (C (m + 1))).length ∧
      A288523 (2 * m + 4) = 2 + (F ((C (m + 1)).flatMap μ)).length := by
  induction m with
  | zero => simp [A288523, C, F, e, μ]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have x := len_rec (C m)
    have y := len_rec ((C m).flatMap μ)
    have z := len_rec (C (m + 1))
    refine ⟨h3, h4, ?_, ?_⟩
    · show A288523 (2 * m + 5) = 1 + ((F (C (m + 2))).length : ℤ)
      rw [A288523, h4, h3, h2, h1]
      simp [C, F, e, μ] at x y z h3 h4 ⊢
      omega
    · show A288523 (2 * m + 1 + 5) = 2 + ((F ((C (m + 2)).flatMap μ)).length : ℤ)
      rw [A288523, show 2 * m + 1 + 4 = 2 * m + 5 from rfl, A288523, h4, h3, h2, h1]
      simp [C, F, e, μ] at x y z h3 h4 ⊢
      omega

end OMA.P_oeis_a288524

open OMA.P_oeis_a288524 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288524.main := by
  intro n
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 1 ∨ n = 2 * m := ⟨n / 2, by omega⟩
  · rw [(w_eq m).1, (a_eq m).1]; simp [add_comm]
  · cases m with
    | zero => simp [w, A288523]
    | succ m => rw [show 2 * (m + 1) = 2 * m + 2 from rfl, (w_eq m).2, (a_eq m).2.1]; simp; ring
