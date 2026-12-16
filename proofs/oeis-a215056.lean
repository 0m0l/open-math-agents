import OMAStatements.S_oeis_a215056
open Finset

namespace OMA.P

open OMA.S_oeis_a215056

/-- The all-ones vector. -/
def o : Fin 50 → ℤ := fun _ => 1

/-- Plus on the first 25 coordinates. -/
def s : Fin 50 → Bool := fun i => decide (i.val < 25)

/-- Plus on the coordinates 1 to 25. -/
def t : Fin 50 → Bool := fun i => decide (0 < i.val ∧ i.val < 26)

lemma u : IsZeroOf s o := by
  have a : (univ.filter (fun i : Fin 50 => s i = true)).card = 25 := by decide
  have b : (univ.filter (fun i : Fin 50 => ¬ s i = true)).card = 25 := by decide
  unfold IsZeroOf form
  simp only [o, one_pow, mul_one]
  rw [sum_ite, sum_const, sum_const, a, b]
  norm_num

lemma v : IsZeroOf t o := by
  have a : (univ.filter (fun i : Fin 50 => t i = true)).card = 25 := by decide
  have b : (univ.filter (fun i : Fin 50 => ¬ t i = true)).card = 25 := by decide
  unfold IsZeroOf form
  simp only [o, one_pow, mul_one]
  rw [sum_ite, sum_const, sum_const, a, b]
  norm_num

end OMA.P

open OMA.S_oeis_a215056 OMA.P in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215056.main) := by
  intro h
  rcases h o (fun _ => one_ne_zero) s t u v with e | e
  · have := congrFun e 0
    simp [s, t] at this
  · have := congrFun e 1
    simp [s, t, OMA.S_oeis_a215056.compl] at this
