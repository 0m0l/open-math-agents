import OMAStatements.S_mo_439591
import Mathlib.Analysis.MeanInequalities

theorem OMA.solution : type_of% @OMA.S_mo_439591.main := by
  intro n p₀ p₁ p θ hp₀ hp₁ hp hθ0 hθ1 hinv f
  have h1mθ : 0 < 1 - θ := by linarith
  let q₀ : ℝ := p₀ / (p * (1 - θ))
  let q₁ : ℝ := p₁ / (p * θ)
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₁_pos : 0 < q₁ := by positivity
  have hinv_q : q₀⁻¹ + q₁⁻¹ = 1 := by
    have hmul : p * ((1 - θ) / p₀ + θ / p₁) = 1 := by
      rw [← hinv]
      field_simp [hp.ne']
    have heq : q₀⁻¹ + q₁⁻¹ = p * ((1 - θ) / p₀ + θ / p₁) := by
      dsimp only [q₀, q₁]
      field_simp [hp₀.ne', hp₁.ne', hp.ne', h1mθ.ne', hθ0.ne']
    rw [heq, hmul]
  have hq₀_gt1 : 1 < q₀ := by
    have hq₁_inv_pos : 0 < q₁⁻¹ := inv_pos.mpr hq₁_pos
    have hq₀_inv_lt1 : q₀⁻¹ < 1 := by linarith
    exact (inv_lt_one_iff₀.mp hq₀_inv_lt1).resolve_left (not_le_of_gt hq₀_pos)
  have hq₁_gt1 : 1 < q₁ := by
    have hq₀_inv_pos : 0 < q₀⁻¹ := inv_pos.mpr hq₀_pos
    have hq₁_inv_lt1 : q₁⁻¹ < 1 := by linarith
    exact (inv_lt_one_iff₀.mp hq₁_inv_lt1).resolve_left (not_le_of_gt hq₁_pos)
  have hconj : Real.HolderConjugate q₀ q₁ := Real.holderConjugate_iff.mpr ⟨hq₀_gt1, hinv_q⟩
  have hsplit : ∑ i : Fin n, |f i| ^ p =
      ∑ i : Fin n, |f i| ^ (p * (1 - θ)) * |f i| ^ (p * θ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hfi : |f i| = 0
    · rw [hfi, Real.zero_rpow hp.ne', Real.zero_rpow (mul_pos hp h1mθ).ne',
        Real.zero_rpow (mul_pos hp hθ0).ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hfi))]
      congr 1
      ring
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun i : Fin n => |f i| ^ (p * (1 - θ)))
    (fun i : Fin n => |f i| ^ (p * θ)) hconj
  have hsum_le : ∑ i : Fin n, |f i| ^ p ≤
      (∑ i : Fin n, |f i| ^ p₀) ^ (1 / q₀) * (∑ i : Fin n, |f i| ^ p₁) ^ (1 / q₁) := by
    rw [hsplit]
    have h1 : ∀ i : Fin n,
        (|f i| ^ (p * (1 - θ))) ^ q₀ = |f i| ^ p₀ := fun i => by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      dsimp only [q₀]
      field_simp [hp.ne', h1mθ.ne']
    have h2 : ∀ i : Fin n,
        (|f i| ^ (p * θ)) ^ q₁ = |f i| ^ p₁ := fun i => by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      dsimp only [q₁]
      field_simp [hp.ne', hθ0.ne']
    have h3 : ∀ i : Fin n, |(|f i| ^ (p * (1 - θ)))| = |f i| ^ (p * (1 - θ)) := fun i =>
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    have h4 : ∀ i : Fin n, |(|f i| ^ (p * θ))| = |f i| ^ (p * θ) := fun i =>
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    simpa only [h3, h4, h1, h2] using hholder
  have hs_nonneg : 0 ≤ ∑ i : Fin n, |f i| ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hs0_nonneg : 0 ≤ ∑ i : Fin n, |f i| ^ p₀ :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hs1_nonneg : 0 ≤ ∑ i : Fin n, |f i| ^ p₁ :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  calc (∑ i : Fin n, |f i| ^ p) ^ (1 / p)
      ≤ ((∑ i : Fin n, |f i| ^ p₀) ^ (1 / q₀) *
          (∑ i : Fin n, |f i| ^ p₁) ^ (1 / q₁)) ^ (1 / p) :=
        Real.rpow_le_rpow hs_nonneg hsum_le (by positivity)
    _ = ((∑ i : Fin n, |f i| ^ p₀) ^ (1 / q₀)) ^ (1 / p) *
        ((∑ i : Fin n, |f i| ^ p₁) ^ (1 / q₁)) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hs0_nonneg _) (Real.rpow_nonneg hs1_nonneg _)
    _ = ((∑ i : Fin n, |f i| ^ p₀) ^ (1 / p₀)) ^ (1 - θ) *
        ((∑ i : Fin n, |f i| ^ p₁) ^ (1 / p₁)) ^ θ := by
        rw [← Real.rpow_mul hs0_nonneg, ← Real.rpow_mul hs1_nonneg,
          ← Real.rpow_mul hs0_nonneg, ← Real.rpow_mul hs1_nonneg]
        congr 2
        · dsimp only [q₀]; field_simp [hp₀.ne', hp.ne', h1mθ.ne']
        · dsimp only [q₁]; field_simp [hp₁.ne', hp.ne', hθ0.ne']
