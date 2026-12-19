import OMAStatements.S_mo_251389
import Mathlib.Tactic.Linarith

/-!
Proof of `OMA.S_mo_251389.main` (MathOverflow 251389).
Credit: @yhay81
-/

open OMA.S_mo_251389

theorem OMA.solution : type_of% @OMA.S_mo_251389.main := by
  intro n p q hp hq hsp hsq
  have hterm : ∀ i : Fin n, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have hqp : 0 < q i / p i := div_pos (hq i) (hp i)
    have hlog := Real.log_le_sub_one_of_pos hqp
    have hmul : p i * Real.log (q i / p i) ≤ p i * (q i / p i - 1) :=
      mul_le_mul_of_nonneg_left hlog (hp i).le
    have hrhs : p i * (q i / p i - 1) = q i - p i := by
      rw [mul_sub, mul_div_cancel₀ _ (hp i).ne', mul_one]
    have hneg : Real.log (q i / p i) = -Real.log (p i / q i) := by
      rw [← Real.log_inv, inv_div]
    rw [hrhs, hneg, mul_neg] at hmul
    linarith
  have hdiff : klDiv p q = ∑ i : Fin n, (p i * Real.log (p i / q i) - (p i - q i)) := by
    simp only [klDiv, Finset.sum_sub_distrib, hsp, hsq, sub_self, sub_zero]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ p i * Real.log (p i / q i) - (p i - q i) := fun i _ => sub_nonneg.mpr (hterm i)
  constructor
  · rw [hdiff]
    exact Finset.sum_nonneg hnonneg
  · constructor
    · intro hzero
      rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hzero
      funext i
      have hi := hzero i (Finset.mem_univ i)
      by_contra hne
      have hqp_pos : 0 < q i / p i := div_pos (hq i) (hp i)
      have hqp_ne : q i / p i ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq (hp i).ne').mp h1).symm
      have hlt := Real.log_lt_sub_one_of_pos hqp_pos hqp_ne
      have hmul : p i * Real.log (q i / p i) < p i * (q i / p i - 1) :=
        mul_lt_mul_of_pos_left hlt (hp i)
      have hrhs : p i * (q i / p i - 1) = q i - p i := by
        rw [mul_sub, mul_div_cancel₀ _ (hp i).ne', mul_one]
      have hneg : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [← Real.log_inv, inv_div]
      rw [hrhs, hneg, mul_neg] at hmul
      linarith
    · intro hpq
      subst hpq
      simp only [klDiv]
      exact Finset.sum_eq_zero fun i _ => by rw [div_self (hp i).ne', Real.log_one, mul_zero]
