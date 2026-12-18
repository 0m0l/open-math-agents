import OMAStatements.S_mo_413518
import Mathlib.Tactic.Linarith

open OMA.S_mo_413518
open scoped InnerProductSpace

private lemma rankOne_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v x : H) : rankOne u v x = ⟪v, x⟫_ℂ • u :=
  rfl

private lemma rankOne_mul_rankOne {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₁ v₁ u₂ v₂ : H) :
    rankOne u₁ v₁ * rankOne u₂ v₂ = ⟪v₁, u₂⟫_ℂ • rankOne u₁ v₂ := by
  ext x
  simp [rankOne_apply, smul_smul, mul_comm]

private lemma proj_opNorm_le_one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) (he : Orthonormal ℂ e) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, rankOne (e n) (e n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  set P : H →L[ℂ] H := ∑ n ∈ Finset.range N, rankOne (e n) (e n)
  have hPx : P x = ∑ n ∈ Finset.range N, ⟪e n, x⟫_ℂ • e n := by
    simp [P, rankOne_apply]
  have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
    rw [hPx, sum_inner]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [inner_smul_left, inner_sub_right, inner_sum]
    have hsum : ∑ m ∈ Finset.range N, ⟪e n, ⟪e m, x⟫_ℂ • e m⟫_ℂ = ⟪e n, x⟫_ℂ := by
      rw [Finset.sum_eq_single n]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 n]
        simp
      · intro m _ hmn
        rw [inner_smul_right, he.2 hmn.symm, mul_zero]
      · intro h; exact absurd hn h
    rw [hsum, sub_self, mul_zero]
  have hpyth : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
    have hx : x = P x + (x - P x) := by abel
    conv_lhs => rw [hx]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero]
    ring
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have : 0 ≤ ‖x - P x‖ ^ 2 := sq_nonneg _
    linarith
  nlinarith [norm_nonneg (P x), norm_nonneg x]

theorem OMA.solution : type_of% @OMA.S_mo_413518.main := by
  intro H _ _ e he τ C hbdd htr n m
  by_cases hnm : n = m
  · subst hnm
    have hconst : ∀ k : ℕ, τ (rankOne (e k) (e k)) = τ (rankOne (e 0) (e 0)) := fun k => by
      have h1 : rankOne (e k) (e 0) * rankOne (e 0) (e k) = rankOne (e k) (e k) := by
        rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, he.1 0]
        simp
      have h2 : rankOne (e 0) (e k) * rankOne (e k) (e 0) = rankOne (e 0) (e 0) := by
        rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, he.1 k]
        simp
      rw [← h1, htr, h2]
    rw [hconst n]
    by_contra hne
    have hpos : 0 < ‖τ (rankOne (e 0) (e 0))‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / ‖τ (rankOne (e 0) (e 0))‖)
    have hsum : τ (∑ k ∈ Finset.range N, rankOne (e k) (e k)) =
        (N : ℂ) * τ (rankOne (e 0) (e 0)) := by
      rw [map_sum]
      simp_rw [hconst]
      simp
    have hle1 : (N : ℝ) * ‖τ (rankOne (e 0) (e 0))‖ ≤ C * ‖∑ k ∈ Finset.range N, rankOne (e k) (e k)‖ := by
      have hnorm : ‖τ (∑ k ∈ Finset.range N, rankOne (e k) (e k))‖ =
          (N : ℝ) * ‖τ (rankOne (e 0) (e 0))‖ := by
        rw [hsum, norm_mul, Complex.norm_natCast]
      rw [← hnorm]
      exact hbdd _
    have hle2 : C * ‖∑ k ∈ Finset.range N, rankOne (e k) (e k)‖ ≤ max C 0 := by
      calc C * ‖∑ k ∈ Finset.range N, rankOne (e k) (e k)‖
          ≤ max C 0 * ‖∑ k ∈ Finset.range N, rankOne (e k) (e k)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
        _ ≤ max C 0 * 1 :=
            mul_le_mul_of_nonneg_left (proj_opNorm_le_one e he N) (le_max_right C 0)
        _ = max C 0 := mul_one _
    have hgt : max C 0 < (N : ℝ) * ‖τ (rankOne (e 0) (e 0))‖ :=
      (div_lt_iff₀ hpos).mp hN
    linarith
  · have h1 : rankOne (e n) (e n) * rankOne (e n) (e m) = rankOne (e n) (e m) := by
      rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, he.1 n]
      simp
    have h2 : rankOne (e n) (e m) * rankOne (e n) (e n) = 0 := by
      rw [rankOne_mul_rankOne, he.2 (Ne.symm hnm), zero_smul]
    rw [← h1, htr, h2, map_zero]
