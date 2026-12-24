import OMAStatements.S_oeis_a245094
import Mathlib

/- Uses the recurrence and the standard power-series coefficient lemmas directly.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/cf99bea2301236d80efa2033e2e8246cffbb5274/proofs/oeis-a245094.lean -/

-- Problem: oeis-a245094, squares count in the n-th generation of a Pythagoras tree variation
-- Upstream: formal-conjectures statements/oeis-a245094.lean:0 (declaration OMA.S_oeis_a245094.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
--
-- Status of the mathematics: the statement defines a(n) by the recursion of the PARI program of
-- the OEIS entry (a(n) = a(n-1) + 3 or 6 by parity from n = 7 on). With that definition the
-- formulas that the entry lists as conjectures of C. Barker (2014) and the remark of A. Friedlich
-- (2015) are routine consequences. This does not prove that the geometric construction of the
-- entry follows the program; nothing new is claimed.
--
-- Proof idea. One induction gives the linear closed form a(n) + 3((n+1) mod 2) = 9(n div 2) for
-- n >= 6, which omega understands; the recurrence, the interlaced polynomials and the closed
-- form follow from it, and the generating function identity is the recurrence read
-- coefficientwise plus nine initial values.

namespace OMA.A245094
open OMA.S_oeis_a245094

theorem closedForm (n : ℕ) (h : 6 ≤ n) : a n + 3 * ((n + 1) % 2) = 9 * (n / 2) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [a]
    split_ifs <;> omega

end OMA.A245094

open OMA.S_oeis_a245094 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a245094.main := by
  have h := OMA.A245094.closedForm
  have recur (n : ℕ) (hn : 8 < n) : (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) := by
    have := h n (by omega)
    have := h (n - 1) (by omega)
    have := h (n - 2) (by omega)
    have := h (n - 3) (by omega)
    omega
  refine ⟨fun n hn => ?_, recur, ?_, fun m hm => ?_⟩
  · have := h n (by omega)
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [eq_div_iff (by norm_num), show (a (2 * k) : ℚ) = 9 * k - 3 by
        rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : a (2 * k) + 3 = 9 * k), pow_mul]
      norm_num
      ring
    · rw [show a (2 * k + 1) = 9 * k by omega, pow_succ, pow_mul]
      push_cast
      norm_num
      ring
  · set g := mk (fun n => (a n : ℤ))
    have hL : g * ((X - 1) ^ 2 * (X + 1)) = X ^ 3 * g - X ^ 2 * g - X ^ 1 * g + g := by ring
    rw [hL]
    simp only [← map_ofNat C]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', g, coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    by_cases hn : n < 9
    · interval_cases n <;> simp [a]
    · have := recur n (by omega)
      simp (disch := omega) [if_pos, if_neg]
      omega
  · have := h (2 * m) (by omega)
    have := h (2 * m + 1) (by omega)
    omega
