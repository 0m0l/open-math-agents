import OMAStatements.S_oeis_a122399
import Mathlib

/- Peter Bala's periodicity conjecture for Vladeta Jovovic's A122399.
First Lean proof in PR #18693. Here the weighted Stirling numbers are
forward differences, so Fermat's identity passes directly to every coefficient. -/
open Finset OMA.S_oeis_a122399

namespace A122399
variable {R : Type*} [CommRing R]

private abbrev D (k : ℕ) (f : R → R) := (fwdDiff (1 : R))^[k] f

private lemma step (k : ℕ) (f : R → R) (x : R) :
    D (k+1) f x = D k f (x+1) - D k f x := by
  rw [D, Function.iterate_succ_apply']
  rfl

private lemma mul_var (k : ℕ) (f : R → R) (x : R) :
    D (k+1) (fun y => y * f y) x =
      (x+k+1) * D (k+1) f x + (k+1 : R) * D k f x := by
  induction k generalizing x with
  | zero => simp [D, fwdDiff]; ring
  | succ k ih =>
    rw [step (k+1) _ x, ih, ih, step (k+1) f x, step k f x]
    push_cast
    ring

private lemma coeff (n k : ℕ) :
    (k.factorial : R) * (stirling2 n k : R) = D k (fun x : R => x^n) 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [D, stirling2]
    | succ k =>
      rw [D, fwdDiff_iter_pow_eq_zero_of_lt (Nat.zero_lt_succ k)]
      simp [stirling2]
  | succ n ih =>
    cases k with
    | zero => simp [D, stirling2]
    | succ k =>
      simp_rw [pow_succ' _ n]
      rw [mul_var, ← ih, ← ih, stirling2, Nat.factorial_succ]
      push_cast
      ring

private lemma expand (p n b : ℕ) (h : n ≤ b) :
    (a n : ZMod p) = ∑ j ∈ range (b+1),
      (j : ZMod p)^n * D j (fun x : ZMod p => x^n) 0 := by
  unfold a
  push_cast
  simp_rw [mul_assoc, coeff]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  rw [D, fwdDiff_iter_pow_eq_zero_of_lt (show n < j by simp at hj; omega)]
  simp

end A122399

open A122399 in
theorem OMA.solution : type_of% @OMA.S_oeis_a122399.main := by
  intro p n hp hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have he : m+1+(p-1) = m+p := by have := hp.two_le; omega
  have power : (fun x : ZMod p => x^(m+p)) = (fun x => x^(m+1)) := by
    funext x
    rw [pow_add, ZMod.pow_card, pow_succ]
  rw [he, ← ZMod.natCast_eq_natCast_iff, expand p (m+p) (m+p) le_rfl,
    expand p (m+1) (m+p) (by omega), power]
  exact sum_congr rfl fun j _ => congrArg (· * _) (congrFun power (j : ZMod p))
