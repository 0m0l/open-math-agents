import OMAStatements.S_mo_382695
import Mathlib

open OMA.S_mo_382695 Filter Topology

namespace OMA.mo382695

theorem contr {S : Type*} [Fintype S] (α : ℝ) (hα0 : 0 ≤ α) (r : S → ℝ) (Q : S → S → ℝ)
    (hQ0 : ∀ s s', 0 ≤ Q s s') (hQ1 : ∀ s, ∑ s', Q s s' ≤ 1) (u w : S → ℝ) :
    ‖(fun s => r s + α * ∑ s', Q s s' * u s') - (fun s => r s + α * ∑ s', Q s s' * w s')‖ ≤
      α * ‖u - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun s => ?_)
  simp only [Pi.sub_apply, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα0]
  refine mul_le_mul_of_nonneg_left ?_ hα0
  calc |∑ s', Q s s' * (u s' - w s')| ≤ ∑ s', |Q s s' * (u s' - w s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', Q s s' * ‖u - w‖ := by
        refine Finset.sum_le_sum (fun s' _ => ?_)
        rw [abs_mul, abs_of_nonneg (hQ0 s s')]
        refine mul_le_mul_of_nonneg_left ?_ (hQ0 s s')
        have := norm_le_pi_norm (u - w) s'
        rwa [Real.norm_eq_abs, Pi.sub_apply] at this
    _ = (∑ s', Q s s') * ‖u - w‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖u - w‖ := mul_le_mul_of_nonneg_right (hQ1 s) (norm_nonneg _)
    _ = ‖u - w‖ := one_mul _

theorem lip {S : Type*} [Fintype S] (α : ℝ) (hα0 : 0 ≤ α) (r : ℕ → S → ℝ) (Q : ℕ → S → S → ℝ)
    (hQ0 : ∀ t s s', 0 ≤ Q t s s') (hQ1 : ∀ t s, ∑ s', Q t s s' ≤ 1) :
    ∀ (N start : ℕ) (u w : S → ℝ),
      ‖finiteHorizonFrom α r Q start N u - finiteHorizonFrom α r Q start N w‖ ≤ α ^ N * ‖u - w‖ := by
  intro N
  induction N with
  | zero => intro start u w; simp [finiteHorizonFrom]
  | succ N ih =>
    intro start u w
    simp only [finiteHorizonFrom, Ht]
    calc _ ≤ α * ‖finiteHorizonFrom α r Q (start + 1) N u - finiteHorizonFrom α r Q (start + 1) N w‖ :=
          contr α hα0 (r start) (Q start) (hQ0 start) (hQ1 start) _ _
      _ ≤ α * (α ^ N * ‖u - w‖) := mul_le_mul_of_nonneg_left (ih _ _ _) hα0
      _ = α ^ (N + 1) * ‖u - w‖ := by ring

theorem stepb {S : Type*} [Fintype S] (α : ℝ) (hα0 : 0 ≤ α) (r : ℕ → S → ℝ) (Q : ℕ → S → S → ℝ)
    (hQ0 : ∀ t s s', 0 ≤ Q t s s') (hQ1 : ∀ t s, ∑ s', Q t s s' ≤ 1) (v : S → ℝ) (K : ℝ)
    (hK : ∀ t, ‖Ht α r Q t v - v‖ ≤ K) :
    ∀ (N start : ℕ),
      ‖finiteHorizonFrom α r Q start (N + 1) v - finiteHorizonFrom α r Q start N v‖ ≤ α ^ N * K := by
  intro N
  induction N with
  | zero => intro start; simpa [finiteHorizonFrom] using hK start
  | succ N ih =>
    intro start
    have e1 : finiteHorizonFrom α r Q start (N + 1 + 1) v =
        Ht α r Q start (finiteHorizonFrom α r Q (start + 1) (N + 1) v) := rfl
    have e2 : finiteHorizonFrom α r Q start (N + 1) v =
        Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N v) := rfl
    rw [e1, e2]
    calc _ ≤ α * ‖finiteHorizonFrom α r Q (start + 1) (N + 1) v - finiteHorizonFrom α r Q (start + 1) N v‖ :=
          contr α hα0 (r start) (Q start) (hQ0 start) (hQ1 start) _ _
      _ ≤ α * (α ^ N * K) := mul_le_mul_of_nonneg_left (ih _) hα0
      _ = α ^ (N + 1) * K := by ring

end OMA.mo382695

open OMA.mo382695 in
theorem OMA.solution : type_of% @OMA.S_mo_382695.main := by
  intro S _ _ α hα0 hα1 r Q hQ0 hQ1 hr v
  refine ⟨?_, fun r0 Q0 hQ00 hQ01 => ?_⟩
  · obtain ⟨B, hB⟩ := hr
    -- bound on one step
    have hK : ∀ t, ‖Ht α r Q t v - v‖ ≤ B + α * ‖v‖ + ‖v‖ := by
      intro t
      have h0 := contr α hα0 (r t) (Q t) (hQ0 t) (hQ1 t) v 0
      have hr0 : ‖(fun s => r t s + α * ∑ s', Q t s s' * (0 : S → ℝ) s')‖ ≤ B := by
        refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (hB 0 (Classical.arbitrary S)))).mpr
          (fun s => ?_)
        simpa using hB t s
      have : Ht α r Q t v = (fun s => r t s + α * ∑ s', Q t s s' * v s') := rfl
      rw [this]
      calc ‖(fun s => r t s + α * ∑ s', Q t s s' * v s') - v‖
          ≤ ‖(fun s => r t s + α * ∑ s', Q t s s' * v s') -
              (fun s => r t s + α * ∑ s', Q t s s' * (0 : S → ℝ) s')‖ +
            ‖(fun s => r t s + α * ∑ s', Q t s s' * (0 : S → ℝ) s')‖ + ‖v‖ := by
            have := norm_sub_le_norm_sub_add_norm_sub
              ((fun s => r t s + α * ∑ s', Q t s s' * v s'))
              ((fun s => r t s + α * ∑ s', Q t s s' * (0 : S → ℝ) s')) v
            have h2 := norm_sub_le ((fun s => r t s + α * ∑ s', Q t s s' * (0 : S → ℝ) s')) v
            linarith
        _ ≤ α * ‖v - 0‖ + B + ‖v‖ := by linarith
        _ = B + α * ‖v‖ + ‖v‖ := by rw [sub_zero]; ring
    have hcau : CauchySeq (fun N => finiteHorizon α r Q N v) := by
      refine cauchySeq_of_le_geometric α (B + α * ‖v‖ + ‖v‖) hα1 (fun N => ?_)
      rw [dist_eq_norm, norm_sub_rev, mul_comm]
      exact stepb α hα0 r Q hQ0 hQ1 v _ hK N 0
    obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨V, hV, fun w => ?_⟩
    have hdiff : Tendsto (fun N => finiteHorizon α r Q N w - finiteHorizon α r Q N v) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => lip α hα0 r Q hQ0 hQ1 N 0 w v) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const ‖w - v‖
    have := hdiff.add hV
    simpa using this
  · let f : (S → ℝ) → (S → ℝ) := H α r0 Q0
    have hf : ContractingWith ⟨α, hα0⟩ f := by
      refine ⟨hα1, LipschitzWith.of_dist_le_mul (fun u w => ?_)⟩
      rw [dist_eq_norm, dist_eq_norm]
      exact contr α hα0 r0 Q0 hQ00 hQ01 u w
    refine ⟨ContractingWith.fixedPoint f hf, ContractingWith.fixedPoint_isFixedPt hf, fun W hW => ?_⟩
    exact hf.fixedPoint_unique hW
