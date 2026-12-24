import OMAStatements.S_oeis_a382605
import Mathlib

-- Keep the explicit fold points of the earlier construction.
-- Modulo four, a difference of two squares cannot be two.

namespace A382605

open OMA.S_oeis_a382605

lemma two_total (n : ℕ) : 2 * total n = n * (n + 1) := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    rw [total, mul_add, ih]
    ring

private lemma square (x : ℕ) : x^2 % 4 ≤ 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases x % 4 <;> decide

private lemma build (n : ℕ) (hn : 0 < n) (h : Even (total n)) :
    folds n ∧ inA154708 n := by
  obtain ⟨r,hr⟩ := h
  have div : n*(n+1)%4 = 0 := by rw [← two_total]; omega
  rw [Nat.mul_mod] at div
  have c : n = 4*(n/4) ∨ n = 4*(n/4)+3 := by
    by_contra! bad
    rcases (by omega : n%4=1 ∨ n%4=2) with e | e <;>
      rw [e, show (n+1)%4 = n%4+1 by omega, e] at div <;> contradiction
  generalize n/4 = m at c
  rcases c with rfl|rfl
  · refine ⟨⟨m,3*m,by omega,by omega,?_⟩,⟨3*m+1,5*m+1,by omega,by omega,by ring⟩⟩
    nlinarith only [two_total m, two_total (3*m), two_total (4*m)]
  · refine ⟨⟨m,3*m+2,by omega,by omega,?_⟩,⟨3*m+2,5*m+4,by omega,by omega,by ring⟩⟩
    nlinarith only [two_total m, two_total (3*m+2), two_total (4*m+3)]

end A382605

open A382605 OMA.S_oeis_a382605 in
theorem OMA.solution : type_of% @OMA.S_oeis_a382605.main := by
  intro n hn
  have e : folds n ↔ Even (total n) := by
    refine ⟨?_,fun h => (build n hn h).1⟩
    rintro ⟨i,j,_,_,h⟩
    exact ⟨total j - total i, by omega⟩
  refine ⟨e,e.trans ⟨fun h => (build n hn h).2,?_⟩⟩
  rintro ⟨b,c,_,_,h⟩
  rw [← two_total] at h
  have := square b
  have := square c
  exact ⟨total n / 2, by omega⟩
