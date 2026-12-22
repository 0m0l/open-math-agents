import OMAStatements.S_mo_304776
import Mathlib

open OMA.S_mo_304776

private lemma splitSum {V : Type} [Fintype V] (n : ℕ) (f : (Fin (n+1) → V) → ℕ) :
    ∑ w, f w = ∑ x, ∑ t, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type (fun p : V × (Fin n → V) => f (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => V)) _ _ (fun _ => rfl)).symm

private def valid {V : Type} (a : V → V → Prop) {n : ℕ} (w : Fin (n+1) → V) (j : V) :=
  j = w (Fin.last n) ∧ ∀ t : Fin n, a (w t.castSucc) (w t.succ)

private lemma stepV {V : Type} (a : V → V → Prop) {n : ℕ} (x : V) (t : Fin (n+1) → V) (j : V) :
    valid a (Fin.cons x t) j ↔ a x (t 0) ∧ valid a t j := by
  simp only [valid, Fin.forall_fin_succ, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc]
  tauto

private lemma countV {V : Type} [Fintype V] [DecidableEq V] (a : V → V → Prop) [DecidableRel a] (n : ℕ) (i j : V) :
    (adjMat a ^ n) i j = ∑ t : Fin n → V, @ite ℕ (valid a (Fin.cons i t) j) (Classical.propDecidable _) 1 0 := by
  classical
  induction n generalizing i with
  | zero => simp [valid, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, splitSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih]
    by_cases h : a i k <;> simp [adjMat, h, stepV]

theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ a _ n
  classical
  unfold Matrix.trace closedWalks
  rw [Finset.card_filter, splitSum]
  apply Finset.sum_congr rfl
  intro i _
  change (adjMat a ^ n) i i = _
  rw [countV a n i i]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
