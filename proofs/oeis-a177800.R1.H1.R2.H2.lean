import OMAReductions.R_oeis_a177800_R1_H1_R2
-- Step oeis-a177800.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a177800.R1.H1.R2
-- Credit: @lennyRug

open Finset
open scoped Classical
open ArithmeticFunction

namespace OMA.P_oeis_a177800_R1_H1_R2_H2

lemma aux_primesLE_eq (X : ℕ) : Nat.primesLE X = (Icc 1 X).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, h1⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩

lemma aux_psi_theta (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) :
    ‖(∑ n ∈ Icc 1 X, ((vonMangoldt n : ℝ) : ℂ) * f n)
        - ∑ p ∈ Nat.primesLE X, ((Real.log p : ℝ) : ℂ) * f p‖
      ≤ 2 * √(X:ℝ) * Real.log X := by
  have h1 : (∑ n ∈ Icc 1 X, ((vonMangoldt n : ℝ) : ℂ) * f n)
        - ∑ p ∈ Nat.primesLE X, ((Real.log p : ℝ) : ℂ) * f p
      = ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), ((vonMangoldt n : ℝ) : ℂ) * f n := by
    rw [aux_primesLE_eq, ← Finset.sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime
      (fun n => ((vonMangoldt n : ℝ) : ℂ) * f n)]
    have : ∑ p ∈ (Icc 1 X).filter Nat.Prime, ((vonMangoldt p : ℝ) : ℂ) * f p
        = ∑ p ∈ (Icc 1 X).filter Nat.Prime, ((Real.log p : ℝ) : ℂ) * f p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
    rw [this]; ring
  rw [h1]
  calc ‖∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), ((vonMangoldt n : ℝ) : ℂ) * f n‖
      ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), ‖((vonMangoldt n : ℝ) : ℂ) * f n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (hf n)
    _ = Chebyshev.psi X - Chebyshev.theta X := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        simp only [mem_filter, mem_Icc, mem_Ioc]
        constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩
    _ ≤ 2 * √(X:ℝ) * Real.log X := Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)


end OMA.P_oeis_a177800_R1_H1_R2_H2

open OMA.P_oeis_a177800_R1_H1_R2_H2 in
theorem OMA.solution : OMA.R_oeis_a177800_R1_H1_R2.H2 := by
  refine ⟨8, by norm_num, fun a ha X hX => ?_⟩
  refine (aux_psi_theta a ha X (by omega)).trans ?_
  have hx : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hxpos : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlog : Real.log X ≤ (X:ℝ) ^ ((1:ℝ)/4) / (1/4) := Real.log_le_rpow_div hx (by norm_num)
  have hsq : √(X:ℝ) = (X:ℝ) ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow _
  have hmul : (X:ℝ) ^ ((1:ℝ)/2) * (X:ℝ) ^ ((1:ℝ)/4) = (X:ℝ) ^ ((3:ℝ)/4) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have h0 : (0:ℝ) ≤ (X:ℝ) ^ ((1:ℝ)/2) := Real.rpow_nonneg hx _
  calc 2 * √(X:ℝ) * Real.log X
      ≤ 2 * (X:ℝ) ^ ((1:ℝ)/2) * ((X:ℝ) ^ ((1:ℝ)/4) / (1/4)) := by
        rw [hsq]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 8 * ((X:ℝ) ^ ((1:ℝ)/2) * (X:ℝ) ^ ((1:ℝ)/4)) := by ring
    _ = 8 * (X:ℝ) ^ ((3:ℝ)/4) := by rw [hmul]
