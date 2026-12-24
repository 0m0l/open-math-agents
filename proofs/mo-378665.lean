import OMAStatements.S_mo_378665
import Mathlib

-- Credit: @yhay81 for pointing out the sign obstruction in the statement notes.
open OMA.S_mo_378665

private theorem firstTerm (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ li2 x := by
  have hs : Summable (fun r : ℕ => 1 / ((r:ℝ)+1)^2) := by
    simpa [Function.comp_def] using (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
      (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  have h : Summable (fun r : ℕ => x^(r+1) / ((r:ℝ)+1)^2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => div_le_div_of_nonneg_right (pow_le_one₀ hx hx') (sq_nonneg _)) hs
  simpa [li2] using h.le_tsum 0 (fun _ _ => by positivity)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378665.main) := by
  intro h
  have hu : (∑' r : ℕ, (riemannZeta (r + 2 : ℂ)).re / ((r + 2 : ℝ) ^ 2)) ≤
      -Real.eulerMascheroniConstant := by
    apply le_of_tendsto h
    filter_upwards with n
    have hb : (harmonic n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, li2 (1 / (k : ℝ)) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      apply Finset.sum_le_sum
      intro k hk
      rw [← one_div]
      have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact firstTerm _ (by positivity) (one_div_le_one_div_of_le (by norm_num) hk' |>.trans (by norm_num))
    linarith
  have hn : 0 ≤ (∑' r : ℕ, (riemannZeta (r + 2 : ℂ)).re / ((r + 2 : ℝ) ^ 2)) := by
    apply tsum_nonneg
    intro r
    apply div_nonneg _ (sq_nonneg _)
    simpa using (riemannZeta_re_pos_of_one_lt (x := (r:ℝ)+2) (by linarith [(Nat.cast_nonneg (α := ℝ) r)])).le
  linarith [Real.one_half_lt_eulerMascheroniConstant]

