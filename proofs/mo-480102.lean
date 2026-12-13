import OMAStatements.S_mo_480102
import Mathlib

open Finset

theorem OMA.approx_eq (k N M : ℕ) (X : ℝ) (label : Fin N → Fin M) (upper : Fin M → ℝ) (w : Fin k → Fin N → ℝ) :
  (∑ b : Fin k → Fin M,
      if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0) = ∑ a : Fin k → Fin N, if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 := by
  have key : ∀ b : Fin k → Fin M, (if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0) = ∑ a : Fin k → Fin N, if (fun i => label (a i)) = b then
        (if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0) else 0 := by
    intro b
    rw [Fintype.prod_sum]
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro a _
      by_cases hab : (fun i => label (a i)) = b
      · subst hab
        simp [h]
      · rw [if_neg hab]
        obtain ⟨i, hi⟩ : ∃ i, label (a i) ≠ b i := by
          by_contra hc
          exact hab (funext (fun i => not_not.mp (fun h' => hc ⟨i, h'⟩)))
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    · symm
      apply Finset.sum_eq_zero
      intro a _
      split_ifs with h1 h2
      · subst h1; exact absurd h2 h
      · rfl
      · rfl
  rw [Finset.sum_congr rfl (fun b _ => key b), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w hc hup x approx
  show |(∑ a : Fin k → Fin N, if (∏ i, ((a i).val + 1 : ℝ)) ≤ X then ∏ i, w i (a i) else 0) - (∑ b : Fin k → Fin M,
      if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0)| ≤
      ∑ a : Fin k → Fin N, if X < c ^ k * (∏ i, ((a i).val + 1 : ℝ)) ∧ (∏ i, ((a i).val + 1 : ℝ)) ≤ X then |∏ i, w i (a i)| else 0
  rw [OMA.approx_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro a _
  have h1 : (∏ i, ((a i).val + 1 : ℝ)) ≤ ∏ i, upper (label (a i)) :=
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hup (a i)).1)
  have h2 : (∏ i, upper (label (a i))) ≤ c ^ k * ∏ i, ((a i).val + 1 : ℝ) := by
    calc (∏ i, upper (label (a i))) ≤ ∏ i, (c * ((a i).val + 1 : ℝ)) :=
          Finset.prod_le_prod (fun i _ => by
            have := (hup (a i)).1
            have : (0:ℝ) ≤ (a i).val + 1 := by positivity
            linarith) (fun i _ => (hup (a i)).2)
      _ = c ^ k * ∏ i, ((a i).val + 1 : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  all_goals first
    | (exfalso; linarith)
    | (rename_i hh; exfalso; exact hh ⟨by linarith, by assumption⟩)
    | simp
