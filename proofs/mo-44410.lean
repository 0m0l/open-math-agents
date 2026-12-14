import OMAStatements.S_mo_44410

-- Problem: a polynomial vanishing at more points than its degree is zero (MathOverflow 44410)
-- Upstream: formal-conjectures statements/mo-44410.lean (declaration OMA.S_mo_44410.main)
-- Credit: @yhay81
-- The polynomial p = ∑ cₘ Xᵐ has natDegree ≤ n and more than n roots, so p = 0 (it has at most
-- natDegree many roots), and its coefficients are the cₘ.

namespace OMA.P44410

open Polynomial

theorem fin_case (F : Type) [Field F] (n : ℕ) (c : Fin (n + 1) → F) (s : Finset F)
    (hs : n < s.card) (h : ∀ x ∈ s, ∑ m, c m * x ^ (m : ℕ) = 0) : ∀ m, c m = 0 := by
  classical
  let p : F[X] := ∑ m : Fin (n + 1), C (c m) * X ^ (m : ℕ)
  have hdeg : p.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have heval : ∀ x ∈ s, p.eval x = 0 := by
    intro x hx
    simp only [p, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact h x hx
  have hp : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s heval
    (by omega)
  intro m
  have hc := congrArg (fun q : F[X] => q.coeff (m : ℕ)) hp
  simp only [p, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single m] at hc
  · simpa using hc
  · intro b _ hb
    rw [if_neg]
    intro hmb
    exact hb (Fin.ext hmb.symm)
  · intro hm
    exact absurd (Finset.mem_univ m) hm

end OMA.P44410

open OMA.P44410 in
theorem OMA.solution : type_of% @OMA.S_mo_44410.main := by
  refine ⟨fin_case, ?_⟩
  intro F _ _ n c h
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F (n + 1)
  exact fin_case F n c s (by omega) fun x _ => h x
