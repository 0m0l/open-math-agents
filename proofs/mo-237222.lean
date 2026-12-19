import OMAStatements.S_mo_237222
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `OMA.S_mo_237222.main` (MathOverflow 237222).
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_237222.main := by
  intro n k f
  dsimp only
  constructor
  · have hV : {x : Fin n → ℝ | ∀ i : Fin k, 0 ≤ MvPolynomial.eval x (f i)} =
        ⋂ i : Fin k, (fun x : Fin n → ℝ => MvPolynomial.eval x (f i)) ⁻¹' Set.Ici 0 := by
      ext x
      simp
    rw [hV]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (MvPolynomial.continuous_eval (f i))
  · intro haff x hx y hy s t hs ht hst i
    obtain ⟨c, a, hfi⟩ := haff i
    have hx' := hx i
    have hy' := hy i
    simp only [hfi, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx' hy' ⊢
    have hlin : c + ∑ j : Fin n, a j * (s * x j + t * y j) =
        s * (c + ∑ j : Fin n, a j * x j) + t * (c + ∑ j : Fin n, a j * y j) := by
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hsum : ∑ j : Fin n, a j * (s * x j + t * y j) =
          (∑ j : Fin n, s * (a j * x j)) + (∑ j : Fin n, t * (a j * y j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum]
      have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      linarith
    rw [hlin]
    exact add_nonneg (mul_nonneg hs hx') (mul_nonneg ht hy')
