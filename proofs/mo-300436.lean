import OMAStatements.S_mo_300436

open OMA.S_mo_300436
open MvPolynomial

namespace OMA.P_mo_300436

noncomputable def f (k : ℕ) (i : ℕ) : MvPolynomial (Fin k) ℤ :=
  if h : i < k then X ⟨i, h⟩ else 0

lemma torus_pair (k s : ℕ) : torus k (2*s) (2*s+1) = f k s := by
  have h1 : (2*s)/2 = s := by omega
  have h2 : (2*s+1)/2 = s := by omega
  unfold torus f
  by_cases hs : s < k
  · rw [dif_pos (by omega), dif_pos hs, if_pos (by omega), if_pos (by omega)]
    congr 1
    exact Fin.ext h1
  · rw [dif_neg (by omega), dif_neg hs]

lemma torus_zero (k s t : ℕ) (ht : 2*s+2 ≤ t) : torus k (2*s) t = 0 := by
  unfold torus
  split_ifs <;> first | rfl | omega

lemma key (k : ℕ) : ∀ m s : ℕ,
    pf (torus k) m (List.range' (2*s) (2*m)) = ∏ i ∈ Finset.range m, f k (s+i)
  | 0, s => by simp [pf]
  | m+1, s => by
    have hl : List.range' (2*s) (2*(m+1)) =
        2*s :: (2*s+1) :: List.range' (2*(s+1)) (2*m) := by
      rw [show 2*(m+1) = (2*m)+1+1 by ring, List.range'_succ, List.range'_succ,
        show 2*s+1+1 = 2*(s+1) by ring]
    rw [hl, pf]
    refine Eq.trans (Fin.sum_univ_succ (n := (List.range' (2*(s+1)) (2*m)).length) _) ?_
    rw [Finset.sum_eq_zero]
    · simp only [Fin.val_zero, pow_zero, one_mul, add_zero, List.get_eq_getElem,
        List.getElem_cons_zero, List.eraseIdx_cons_zero, torus_pair,
        Finset.prod_range_succ', add_zero]
      rw [mul_comm]
      congr 1
      rw [key k m (s+1)]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      ring
    · intro j _
      rw [torus_zero k s _ ?_, mul_zero, zero_mul]
      simp only [Fin.val_succ, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_range']
      omega

end OMA.P_mo_300436

theorem OMA.solution : type_of% @OMA.S_mo_300436.main := by
  intro k
  unfold eulerClassPolynomial
  rw [List.range_eq_range', show (0:ℕ) = 2*0 by rfl, OMA.P_mo_300436.key k k 0,
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  unfold OMA.P_mo_300436.f
  rw [zero_add, dif_pos i.isLt]
