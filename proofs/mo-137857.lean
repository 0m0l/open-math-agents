import OMAStatements.S_mo_137857
import Mathlib

open OMA.S_mo_137857 OMA.S_mo_137857.Lines137857 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_137857.main := by
  intro k _ _
  refine ⟨2, le_rfl, X 0, ⟨X_ne_zero _, isHomogeneous_X _ _, ?_⟩, ?_⟩
  · intro x _ _
    exact ⟨0, by simp⟩
  · intro p H u v huv hon
    have hu0 : u 0 = 0 := by simpa using hon 1 0
    have hv0 : v 0 = 0 := by simpa using hon 0 1
    let w : Coord 2 × Coord 2 → AlgebraicClosure k :=
      minors (![0, 1, 0] : Coord 2 → AlgebraicClosure k) ![0, 0, 1]
    have key : minors u v = fun ij => (u 1 * v 2 - u 2 * v 1) * w ij := by
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [minors, w, hu0, hv0]
    have hq : ∀ (t : AlgebraicClosure k) (r : MvPolynomial (Coord 2 × Coord 2) (AlgebraicClosure k)),
        (aeval (fun ij => Polynomial.C (w ij) * Polynomial.X) r).eval t
          = eval (fun ij => t * w ij) r := by
      intro t r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, Polynomial.eval_mul, ha, aeval_X, eval_X, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
    let q : Polynomial (AlgebraicClosure k) :=
      aeval (fun ij => Polynomial.C (w ij) * Polynomial.X) p
    have hzero : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem
        (f := fun m : ℕ => ((m : AlgebraicClosure k) + 1))
      · intro a b hab
        exact_mod_cast (add_left_inj 1).mp hab
      · intro m
        change Polynomial.IsRoot q _
        rw [Polynomial.IsRoot, hq]
        have h1 := H (![0, ((m : k) + 1), 0]) ![0, 0, 1] ?_ ?_
        · have he : (fun ij => ((m : AlgebraicClosure k) + 1) * w ij) =
              (algebraMap k (AlgebraicClosure k)) ∘ minors (![0, ((m : k) + 1), 0] : Coord 2 → k) ![0, 0, 1] := by
            funext ⟨i, j⟩
            fin_cases i <;> fin_cases j <;> simp [minors, w]
          rw [he]
          exact h1
        · intro h
          have := congrFun h (1, 2)
          simp [minors] at this
          exact absurd this (by exact_mod_cast Nat.succ_ne_zero m)
        · intro a b
          simp
    rw [key, ← hq, show (aeval fun ij => Polynomial.C (w ij) * Polynomial.X) p = q from rfl, hzero]
    simp
