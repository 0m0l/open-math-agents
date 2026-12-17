import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R1

open Finset

namespace OMA.E1210H1

theorem sum_div_eq (s : Finset ℕ) (hs : ∀ b ∈ s, b ≠ 0) :
    (((∑ b ∈ s, (∏ c ∈ s, c) / b : ℕ)) : ℚ) = (∏ c ∈ s, (c : ℚ)) * ∑ b ∈ s, (1 : ℚ) / b := by
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Nat.cast_div (Finset.dvd_prod_of_mem _ hb) (by exact_mod_cast hs b hb), Nat.cast_prod]
  ring

end OMA.E1210H1

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1_H2_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun n B hB hcop => ?_⟩
  have h := hC n B hB hcop
  simp only at h
  have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb => by have := (hB b hb).1; omega
  have hS0 : ∀ p ∈ (range n).filter Nat.Prime, p ≠ 0 := fun p hp =>
    (Finset.mem_filter.mp hp).2.ne_zero
  have h' : ((∏ p ∈ (range n).filter Nat.Prime, p : ℕ) : ℚ) *
      (((∑ b ∈ B, (∏ c ∈ B, c) / b : ℕ)) : ℚ) ≤
      ((∏ c ∈ B, c : ℕ) : ℚ) * (((∑ p ∈ (range n).filter Nat.Prime,
        (∏ q ∈ (range n).filter Nat.Prime, q) / p : ℕ)) : ℚ) +
      (C : ℚ) * ((∏ c ∈ B, c : ℕ) : ℚ) * ((∏ p ∈ (range n).filter Nat.Prime, p : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [OMA.E1210H1.sum_div_eq B hB0, OMA.E1210H1.sum_div_eq _ hS0, Nat.cast_prod,
    Nat.cast_prod] at h'
  have hP : (0 : ℚ) < ∏ c ∈ B, (c : ℚ) :=
    Finset.prod_pos fun c hc => by have := (hB c hc).1; positivity
  have hQ : (0 : ℚ) < ∏ p ∈ (range n).filter Nat.Prime, (p : ℚ) :=
    Finset.prod_pos fun p hp => by have := (Finset.mem_filter.mp hp).2.pos; positivity
  have hPQ := mul_pos hP hQ
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_left hc hPQ
  nlinarith
