import OMAStatements.S_mo_347257
import Mathlib

open OMA.S_mo_347257

theorem aux347257 (r k m : ℕ) : ∀ (t : ℕ) (counts : Fin r → ℕ),
    (Finset.univ.filter (fun w : Fin t → Fin r =>
      reached k m (fun i => counts i + frequency w i))).card = successfulWords k m t counts := by
  intro t
  induction t with
  | zero =>
    intro counts
    have h : ∀ w : Fin 0 → Fin r, (fun i => counts i + frequency w i) = counts := by
      intro w; funext i; simp [frequency]
    simp_rw [h]
    simp only [successfulWords]
    split_ifs with h2 <;> simp [h2]
  | succ t ih =>
    intro counts
    rw [Finset.card_filter]
    have e := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t+1) => Fin r))
      (fun p : Fin r × (Fin t → Fin r) =>
        if reached k m (fun i => counts i + frequency (Fin.cons p.1 p.2 : Fin (t+1) → Fin r) i) then 1 else 0)
      (fun w : Fin (t+1) → Fin r => if reached k m (fun i => counts i + frequency w i) then 1 else 0)
      (by intro p; rfl)
    rw [← e, Fintype.sum_prod_type]
    simp only [successfulWords]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← ih (update counts i), Finset.card_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have : (fun j => counts j + frequency (Fin.cons i w : Fin (t+1) → Fin r) j)
        = (fun j => update counts i j + frequency w j) := by
      funext j
      simp only [frequency, update, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [this]

theorem OMA.solution : type_of% @OMA.S_mo_347257.main := by
  intro r k m t hr hk
  have h := aux347257 r k m t 0
  simp only [Pi.zero_apply, zero_add] at h
  rw [← h]
