import OMAReductions.R_oeis_a361190_R1
import Mathlib

-- Step oeis-a361190.R1.H1: every excursion of length 4n has tilted weight 2^(-6n).

open OMA.S_oeis_a361190

theorem oeis_a361190_R1_H1_weight {n : ℕ} (w : Fin (4 * n) → Fin 3) (h : pos w (4 * n) = (0, 0)) :
    ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i) = 1 / (2 : ℝ) ^ (6 * n) := by
  have he : ∀ c : Fin 3, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) c =
      (1 / 2 : ℝ) ^ ((![2, 2, 1] : Fin 3 → ℕ) c) := by
    intro c; fin_cases c <;> norm_num
  have hs : ∀ c : Fin 3, 2 * (((![2, 2, 1] : Fin 3 → ℕ) c : ℕ) : ℤ) = 3 + (step c).1 := by
    intro c; fin_cases c <;> simp [step]
  have hpos : pos w (4 * n) = ∑ i, step (w i) := by
    unfold pos
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt]
  have hsum : ∑ i, ((![2, 2, 1] : Fin 3 → ℕ) (w i)) = 6 * n := by
    have h1 : (∑ i, step (w i)).1 = 0 := by rw [← hpos, h]
    rw [Prod.fst_sum] at h1
    have h2 : (2 : ℤ) * ∑ i, (((![2, 2, 1] : Fin 3 → ℕ) (w i) : ℕ) : ℤ) =
        ∑ i, (3 + (step (w i)).1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hs (w i))
    rw [Finset.sum_add_distrib, h1] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      add_zero] at h2
    have h3 : (2 : ℤ) * ((∑ i, ((![2, 2, 1] : Fin 3 → ℕ) (w i)) : ℕ) : ℤ) = 2 * (6 * n) := by
      push_cast at h2 ⊢
      rw [h2]; ring
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h3)
  simp_rw [he]
  rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [div_pow, one_pow]

theorem OMA.solution : OMA.R_oeis_a361190_R1.H1 := by
  intro n
  rw [Finset.sum_congr rfl (fun w hw => oeis_a361190_R1_H1_weight w (Finset.mem_filter.mp hw).2.2)]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [a]
  ring
