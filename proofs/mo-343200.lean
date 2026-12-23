import OMAStatements.S_mo_343200
import Mathlib
open scoped BigOperators
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_343200.main := by
  classical
  intro A _ _ d r c u integral h hr hc htop hrr
  let a : ℕ → ℚ := fun j => integral (u * c ^ j) / (j.factorial : ℚ)
  let p : ℚ[X] := ∑ j ∈ Finset.range (d+1), monomial j (a j)
  have hd : p.coeff d = a d := by
    simp [p, coeff_sum, coeff_monomial]
  have ha : a d ≠ 0 := by
    dsimp [a]
    rw [htop]
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hr)) (ne_of_gt hc)) (by exact_mod_cast Nat.factorial_ne_zero d)
  have hp : p ≠ 0 := by
    intro hz
    have := hd
    rw [hz, coeff_zero] at this
    exact ha this.symm
  have heval (n : ℕ) : p.eval (n : ℚ) = ∑ k ∈ Finset.range (d+1), (-1 : ℚ)^k * h n k := by
    rw [hrr]
    simp [p, a, eval_finset_sum, map_sum, map_smul, smul_eq_mul, eval_monomial]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  obtain ⟨b, hb⟩ := p.roots.toFinset.finite_toSet.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, ?_⟩
  intro n hn hz
  have hroot : (n : ℚ) ∈ p.roots := (Polynomial.mem_roots hp).mpr (by change p.eval (n : ℚ) = 0; rw [heval]; exact hz)
  have hle : (n : ℚ) ≤ b := hb (by simpa using hroot)
  have : (N : ℚ) ≤ n := by exact_mod_cast hn
  linarith
