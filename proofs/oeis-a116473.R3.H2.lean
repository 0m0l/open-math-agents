import OMAReductions.R_oeis_a116473_R3
import Mathlib
open YoungDiagram Finset

private theorem intervalMoment (a w : ℕ) (h : a ≤ w) :
    2 * (∑ j ∈ Icc a w, j) + a^2 = w*(w+1) + a := by
  have eq : Icc a w = Ico a (w+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [eq]
  have sp := sum_range_add_sum_Ico (fun j : ℕ => j) (show a ≤ w+1 by omega)
  have f (k : ℕ) : (∑ j ∈ range k, j)*2 + k = k^2 := by
    rw [sum_range_id_mul_two]
    cases k <;> simp
    ring
  nlinarith only [sp,f a,f (w+1)]

theorem OMA.solution : OMA.R_oeis_a116473_R3.H2 := by
  intro F G w hw dist
  constructor
  · have eq := dist (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, Nat.card_Icc] at eq
    rw [eq,← sum_add_distrib]
    calc
      _ = ∑ _ν ∈ F, (w+1) := sum_congr rfl fun ν hν => by
        have := hw ν hν
        omega
      _ = _ := by simp
  · rw [dist (fun j => j),mul_sum,← sum_add_distrib]
    calc
      _ = ∑ ν ∈ F, (w*(w+1) + ν.rowLen 0) :=
        sum_congr rfl fun ν hν => intervalMoment _ _ (hw ν hν)
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_assoc]
