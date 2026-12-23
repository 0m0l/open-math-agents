import OMAReductions.R_arxiv_2310_05248_R2
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2310_05248_R2.H2 := by
  intro m n N U C B D L size budget h
  obtain ⟨low,leaf⟩ := h
  let w (x : Fin m) : ℕ := if D x = 1 then 2 else 1
  have dbl : (∑ x ∈ U, D x * w x) = ∑ y ∈ C, ((B y).card + L y) := by
    calc
      _ = ∑ x ∈ U, ∑ y ∈ C, if x ∈ B y then w x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        have eq : U.filter (fun x => x ∈ B y) = B y := by
          ext x
          simp [B, and_left_comm, and_comm, and_assoc]
        rw [← sum_filter,eq]
        change _ = (B y).card + ((B y).filter (fun x => D x = 1)).card
        calc
          _ = ∑ x ∈ B y, (1 + if D x = 1 then 1 else 0) := by
            apply sum_congr rfl
            intro x _
            simp only [w]
            split <;> rfl
          _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  have vl : ∀ x ∈ U, 2 ≤ D x * w x := by
    intro x hx
    specialize low x hx
    unfold w
    split <;> omega
  have er : ∀ y ∈ C, (B y).card + L y ≤ 2*((B y).card-1) := by
    intro y hy
    specialize size y hy
    specialize leaf y hy
    omega
  have l := sum_le_sum vl
  have r := sum_le_sum er
  have ll : (∑ x ∈ U, 2) = 2*U.card := by simp [mul_comm]
  have rr : (∑ y ∈ C, 2*((B y).card-1)) = 2 * ∑ y ∈ C, ((B y).card-1) := by
    rw [mul_sum]
  have lv := (sum_eq_sum_iff_of_le vl).mp (by omega)
  have re := (sum_eq_sum_iff_of_le er).mp (by omega)
  constructor
  · intro x hx
    specialize lv x hx
    unfold w at lv
    split at lv <;> omega
  · intro y hy
    specialize re y hy
    specialize size y hy
    omega
