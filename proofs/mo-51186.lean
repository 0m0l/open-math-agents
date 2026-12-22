import OMAStatements.S_mo_51186

-- Counterexample a = (X, 1 + X^2 - X, 0, ...): T(i,j) is X, 1 + X^2, or X + B [i,1] [j,1] where
-- B [m+2,1] = 1 + X^2 [m,1] + X^(m+3); simp closes nonnegativity with the closure lemmas K.
open Polynomial OMA.S_mo_51186 in
theorem OMA.solution : type_of% @OMA.S_mo_51186.main := fun h => by
  have K {p q} (a : CoeffNonneg p) (b : CoeffNonneg q) : CoeffNonneg (p + q) ∧ CoeffNonneg (p * q) :=
    ⟨fun k => by simp [add_nonneg (a k) (b k)], fun k => by rw [coeff_mul]; exact Finset.sum_nonneg fun i _ => mul_nonneg (a _) (b _)⟩
  have E (d) : CoeffNonneg (X ^ d) := fun k => by simp [coeff_X_pow]; positivity
  have hX : CoeffNonneg X := by simpa using E 1
  have h1 : CoeffNonneg 1 := by simpa using E 0
  have G (i) : gauss (i + 1) 1 = 1 + X * gauss i 1 := by cases i <;> simp [gauss]
  have N (i) : CoeffNonneg (gauss i 1) := Nat.rec (fun k => by simp [gauss]) (fun i ih => by simp [G, K, ih, hX, h1]) i
  have P (m) : (1 + X^2 - X) * gauss (m+2) 1 = 1 + X^2 * gauss m 1 + X^(m+3) := by
    induction m with
    | zero => simp [gauss]; ring
    | succ m ih => simp only [G] at ih ⊢; linear_combination X * ih
  have := (h fun s => [X, 1 + X^2 - X].getD s 0).2 ?_ 1 1
  · norm_num [coeff_one] at this
  rintro (_ | _ | i) (_ | _ | j) <;> simp (maxDischargeDepth := 6) [T, Finset.sum_range_succ', gauss.eq_1, gauss.eq_2, G 0, K, E, P, N, hX, h1]
