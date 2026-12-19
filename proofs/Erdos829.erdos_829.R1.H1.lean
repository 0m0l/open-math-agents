import OMAReductions.R_Erdos829_erdos_829_R1
import Mathlib

namespace OMA.Aux_Erdos829_erdos_829_R1_H1

open AdditiveCombinatorics Asymptotics Filter

/-- The number of ordered pairs of cubes summing to `n` is at most the number of
`a ≤ n` with `a ^ 3 + b ^ 3 = n` for some `b`. -/
lemma sumRep_le (n : ℕ) (T : Finset ℕ)
    (hT : ∀ a : ℕ, a ∈ T ↔ a < n + 1 ∧ ∃ b : ℕ, a ^ 3 + b ^ 3 = n) :
    sumRep Erdos829.cubes n ≤ T.card := by
  rw [sumRep_def]
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (s := T) (f := fun a => (a ^ 3, n - a ^ 3)))
  rintro ⟨x, y⟩ hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨hsum, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
  subst ha
  subst hb
  rw [Finset.mem_image]
  have h1 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have hsum : a ^ 3 + b ^ 3 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
  refine ⟨a, (hT a).2 ⟨by omega, b, hsum⟩, ?_⟩
  refine Prod.ext rfl ?_
  simp only
  omega

end OMA.Aux_Erdos829_erdos_829_R1_H1

open AdditiveCombinatorics Asymptotics Filter in
theorem OMA.solution : OMA.R_Erdos829_erdos_829_R1.H1 := by
  rintro ⟨C, K, N, h⟩
  refine ⟨C, ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound ((K : ℝ) / (Real.log 2) ^ C) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hb := h n hN
  have hs : sumRep Erdos829.cubes n ≤ K * (Nat.log 2 n) ^ C := by
    refine le_trans (OMA.Aux_Erdos829_erdos_829_R1_H1.sumRep_le n _ (fun a => ?_)) hb
    simp only [Finset.mem_filter, Finset.mem_range]
  have hle : (sumRep Erdos829.cubes n : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ^ C := by
    exact_mod_cast hs
  have hlogn : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  have hnl : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
    have := Real.natLog_le_logb n 2
    simpa [Real.logb] using this
  have hpow : ((Nat.log 2 n : ℕ) : ℝ) ^ C ≤ (Real.log n / Real.log 2) ^ C :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hnl C
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlogn C)]
  calc (sumRep Erdos829.cubes n : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ^ C := hle
    _ ≤ (K : ℝ) * (Real.log n / Real.log 2) ^ C :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (K : ℝ) / (Real.log 2) ^ C * Real.log n ^ C := by
        rw [div_pow]; ring
