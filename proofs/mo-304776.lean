import OMAStatements.S_mo_304776
import Mathlib

open OMA.S_mo_304776 in
theorem OMA.mo304776_pow' (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (n : ℕ) : ∀ u v : V, (adjMat adj ^ n) u v =
      ∑ w : Fin (n + 1) → V, if w 0 = u ∧ w (Fin.last n) = v then
        ∏ k : Fin n, adjMat adj (w k.castSucc) (w k.succ) else 0 := by
  induction n with
  | zero =>
    intro u v
    rw [pow_zero, Matrix.one_apply]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _
      (fun x : V => if x = u ∧ x = v then 1 else 0) (fun w => by simp)]
    by_cases h : u = v
    · subst h
      simp
    · have : ∀ x : V, ¬ (x = u ∧ x = v) := fun x hx => h (hx.1.symm.trans hx.2)
      simp [this, h]
  | succ n ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun x _ => by rw [ih x v])]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => V)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_succ, ← Fin.succ_last, ← Fin.succ_castSucc]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hc : w (Fin.last n) = v
    · simp [hc]
    · simp [hc]

theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ adj _ n
  classical
  rw [OMA.S_mo_304776.closedWalks, Finset.card_filter, Matrix.trace]
  simp only [Matrix.diag_apply, OMA.mo304776_pow']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have hprod : ∏ k : Fin n, OMA.S_mo_304776.adjMat adj (w k.castSucc) (w k.succ)
      = if ∀ k : Fin n, adj (w k.castSucc) (w k.succ) then 1 else 0 := by
    simp only [OMA.S_mo_304776.adjMat]
    rw [Fintype.prod_boole]
    split_ifs <;> rfl
  rw [hprod]
  by_cases h0 : w 0 = w (Fin.last n)
  · by_cases h1 : ∀ k : Fin n, adj (w k.castSucc) (w k.succ)
    · simp [h0, h1]
    · simp [h0, h1]
  · have : ∀ u : V, ¬ (w 0 = u ∧ w (Fin.last n) = u) := fun u hu => h0 (hu.1.trans hu.2.symm)
    simp [h0, this]
