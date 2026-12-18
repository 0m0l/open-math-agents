import OMAStatements.S_arxiv_2005_03128
import Mathlib

open Polynomial

lemma OMA.key_2005_03128 (r : ℤ) (k : ℕ) :
    ((k+1).factorial : ℤ) * Ring.choose r (k+1) = r * ((k.factorial : ℤ) * Ring.choose (r-1) k) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (k+1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (r-1) k
  rw [nsmul_eq_mul] at h1 h2
  rw [← h1, ← h2, descPochhammer_succ_left]
  rw [← Polynomial.eval_eq_smeval, ← Polynomial.eval_eq_smeval]; simp [Polynomial.eval_comp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := by
  intro a ℓ k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hk := OMA.key_2005_03128 ((ℓ:ℤ) + (k+1:ℕ) + a - 1) k
    push_cast at hk ⊢
    rw [hk]
    unfold OMA.S_arxiv_2005_03128.dM OMA.S_arxiv_2005_03128.d
    rw [derivative_C_mul_X_pow]
    cases h : ℓ + k with
    | zero =>
      have : ℓ = 0 ∧ k = 0 := by omega
      obtain ⟨rfl, rfl⟩ := this
      simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [show ℓ + (k+1) = n + 2 by omega]
      have : ((ℓ:ℤ) + k) = (n:ℤ) + 1 := by exact_mod_cast h
      simp only [map_mul, map_add, map_sub, map_natCast, map_one]
      push_cast
      ring_nf
      have hc : ((n:ℤ[X]) + 1) = (ℓ:ℤ[X]) + k := by exact_mod_cast h.symm
      linear_combination (X ^ 2 * X ^ n * (k.factorial:ℤ[X]) * C (Ring.choose (-1 + (ℓ:ℤ) + k + a) k)) * hc
