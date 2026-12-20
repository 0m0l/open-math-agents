-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos954_erdos_954_R1
/-! Count the pairs with first index zero under a putative deficit, then compare powers. -/

open Erdos954 Filter Finset

private theorem stage_stable {i t u : ℕ} (hi : i ≤ t + 1) (htu : t ≤ u) :
    rosenAux u i = rosenAux t i := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih => simpa [rosenAux, show i ≠ u + 2 by omega] using ih

private theorem stage_value {i t : ℕ} (hi : i ≤ t + 1) : rosenAux t i = rosen i := by
  rcases le_total i t with h | h
  · exact stage_stable (by omega) h
  · exact (stage_stable hi h).symm

private theorem count_lower (x : ℕ) : x ≤ solutionCount x := by
  by_contra! deficit
  have small (j : ℕ) (hj : j ≤ x) : rosen j ≤ x := by
    match j with
    | 0 => simp [rosen_zero]
    | 1 => simpa [rosen_one] using hj
    | k + 2 =>
      have hc : pairCount (rosenAux k) (k+1) x ≤ solutionCount x := by
        apply card_le_card
        intro v hv
        simp only [mem_filter, mem_product, mem_range] at hv ⊢
        obtain ⟨⟨hi, hj'⟩, hle, hpos, hsum⟩ := hv
        rw [stage_value (by omega), stage_value (by omega)] at hsum
        exact ⟨⟨by omega, by omega⟩, hle, hpos, hsum⟩
      rw [← stage_value (t := k+1) (by omega)]
      simp only [rosenAux]
      exact Nat.sInf_le (show pairCount (rosenAux k) (k+1) x < x from hc.trans_lt deficit)
  apply deficit.not_ge
  rw [← Finset.card_range x]
  apply card_le_card_of_injOn (fun i => (0, i+1))
  · intro i hi
    have hi' := mem_range.mp hi
    have hs := small (i+1) (by omega)
    simp [rosen_zero, hs, hi']
  · intro i _ j _ hij
    exact Nat.succ.inj (congrArg Prod.snd hij)

theorem OMA.solution : OMA.R_Erdos954_erdos_954_R1.H1 := by
  intro h ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let m := n + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 n
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hεm : 1 / (m : ℝ) ≤ ε := by simpa [m] using hn.le
  obtain ⟨C, N, hN⟩ := h m hm
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) + 1)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with x hx hx'
  have hxr : 1 ≤ (x : ℝ) := by exact_mod_cast hx'
  have hsub := Nat.cast_sub (R := ℝ) (count_lower x)
  have hnon : 0 ≤ (solutionCount x : ℝ) - x := hsub ▸ Nat.cast_nonneg _
  have bound : ((solutionCount x : ℝ) - x) ^ (4*m) ≤ (C : ℝ) * (x : ℝ) ^ (m+4) := by
    rw [← hsub]
    exact_mod_cast hN x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg hnon, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _)]
  apply (pow_le_pow_iff_left₀ hnon (by positivity) (show 4*m ≠ 0 by omega)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
  apply bound.trans
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · calc
      (C : ℝ) ≤ C + 1 := by linarith
      _ = ((C : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ (C : ℝ) + 1) (by omega)
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hxr
    push_cast
    have := (div_le_iff₀ hm').mp hεm
    nlinarith
