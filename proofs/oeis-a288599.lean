import OMAStatements.S_oeis_a288599
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a288599 List Function

def f (i : Fin 4) := true :: replicate (i + i / 2 : ℕ) false

def g : Fin 4 → List (Fin 4) := ![[0], [2], [3, 1, 0], [3, 1, 1]]

theorem OMA.solution : type_of% @OMA.S_oeis_a288599.main := by
  have A l : rewrite (flatMap f l) = (flatMap g l).flatMap f ∧
      ∀ b, rewrite (b :: flatMap f l) = b :: (flatMap g l).flatMap f := by
    induction l with
    | nil => simp [rewrite]
    | cons x r ih =>
      refine ⟨?_, fun b => ?_⟩ <;> fin_cases x <;> (try cases b) <;> simp_all [f, g, rewrite, replicate]
  have K n : word (n+1) = false :: ((flatMap g)^[n] [1,0]).flatMap f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [word, ih, (A _).2, iterate_succ_apply']
  have B l : ((flatMap g)^[4] l |>.flatMap f).length + (flatMap f l).length
      = 2 * ((flatMap g)^[3] l |>.flatMap f).length := by
    induction l with
    | nil => rfl
    | cons x r ih => fin_cases x <;> simp_all [f, g, iterate_succ, replicate] <;> omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _|_|_|_|_|n <;> try rfl
    have := B ((flatMap g)^[n] [1,0])
    rw [reference, ← ih (n+4) (by omega), ← ih (n+1) (by omega), K, K, K]
    simp only [length_cons, iterate_succ_apply', iterate_zero_apply] at this ⊢
    omega
