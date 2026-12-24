import OMAStatements.S_arxiv_2205_05951
import Mathlib

open Finset

namespace OMA.P2205

lemma Icc_to_range (r : ℕ) (f : ℕ → ℚ) : ∏ i ∈ Icc 1 r, f i = ∏ j ∈ range r, f (j + 1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← ih, prod_Icc_succ_top (by omega)]

lemma part1 (r ℓ : ℕ) :
    ∏ i ∈ Icc 1 r, ((((r : ℚ) + 1) + 1) * ℓ - ((r : ℚ) + 1) + (i : ℚ))
      = ∏ i ∈ Icc 1 r, ((((r : ℚ) + 1) + 1) * ℓ - (i : ℚ)) := by
  rw [Icc_to_range, Icc_to_range, ← prod_range_reflect]
  refine prod_congr rfl (fun j hj => ?_)
  have hj' : j < r := mem_range.mp hj
  have : ((r - 1 - j : ℕ) : ℚ) = (r : ℚ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  push_cast [this]
  ring

lemma part2 (r ℓ : ℕ) (hℓ : 0 < ℓ) :
    (1 / ((r + 1).factorial : ℚ)) * ∏ i ∈ Icc 1 r, ((((r : ℚ) + 1) + 1) * ℓ - (i : ℚ))
      = (1 / ((((r : ℚ) + 1) + 1) * ℓ)) * ((Nat.choose ((r + 1 + 1) * ℓ) (r + 1) : ℕ) : ℚ) := by
  set N := (r + 1 + 1) * ℓ with hN
  have hNr : r + 1 < N := by rw [hN]; nlinarith
  have hd := Nat.descFactorial_eq_factorial_mul_choose N (r + 1)
  rw [Nat.descFactorial_eq_prod_range, prod_range_succ'] at hd
  have hq : ((((∏ j ∈ range r, (N - (j + 1))) * (N - 0)) : ℕ) : ℚ)
      = (((r + 1).factorial * N.choose (r + 1) : ℕ) : ℚ) := by rw [hd]
  push_cast at hq
  have hc : ∀ j ∈ range r, ((N - (j + 1) : ℕ) : ℚ) = (N : ℚ) - ((j : ℚ) + 1) := by
    intro j hj
    have := mem_range.mp hj
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [prod_congr rfl hc] at hq
  rw [Icc_to_range]
  have hNq : (N : ℚ) = (((r : ℚ) + 1) + 1) * ℓ := by rw [hN]; push_cast; ring
  rw [← hNq]
  have hN0 : (N : ℚ) ≠ 0 := by
    have : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
    exact this.ne'
  have hf : ((r + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
  simp only [Nat.cast_add, Nat.cast_one, Nat.sub_zero] at hq ⊢
  linear_combination hq

end OMA.P2205

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_05951.main := by
  intro r ℓ hℓ
  refine ⟨by rw [OMA.P2205.part1], OMA.P2205.part2 r ℓ hℓ⟩
