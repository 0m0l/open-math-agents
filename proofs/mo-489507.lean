import OMAStatements.S_mo_489507
import Mathlib
namespace OMA_H_O
open OMA.S_mo_489507
theorem geo (q : ℕ) : (x - y) * row q = x^(q+1) - y^(q+1) := by
  induction q with
  | zero => simp [row]
  | succ q ih =>
    rw [row]
    linear_combination y * ih
theorem key (t : ℕ) (T : Poly) (q : ℕ) : ∀ R S : ℕ, S ≤ R → t ≤ S →
    Positive t T (x^R * y^S * row q * T) := by
  induction q with
  | zero =>
    intro R S h1 h2
    have := Positive.dom (T := T) R S h1 h2
    simpa [row] using this
  | succ q ih =>
    intro R S h1 h2
    rcases Nat.lt_or_ge S R with h | h
    · have e : x^R * y^S * row (q+1) * T
          = x^(R+q+1) * y^S * T + x^R * y^(S+1) * row q * T := by
        rw [row]; ring
      rw [e]
      exact Positive.add (Positive.dom _ _ (by omega) h2) (ih R (S+1) h (by omega))
    · obtain rfl : R = S := le_antisymm h h1
      refine Positive.diff (R+q+2) R _ (by omega) h2 ?_
      linear_combination x^R * y^R * T * geo (q+1)
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_489507.main := by
  intro m c r s b q p _ h1 h2
  have := OMA_H_O.key (c 0) (OMA.S_mo_489507.tailMon m c) q (r+p+b) (s+p+b) (by omega) (by omega)
  convert this using 1
  ring
