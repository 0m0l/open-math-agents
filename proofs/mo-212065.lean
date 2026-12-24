import OMAStatements.S_mo_212065
import Mathlib
-- Credit: @mjkang-estrella (Codex)

open OMA.S_mo_212065

-- Use the same weighted Cauchy–Schwarz estimate on each finite set
-- both for absolute summability and for the bound on the weak pairing.
theorem OMA.solution : type_of% @OMA.S_mo_212065.main := by
  intro e he
  have bound (u v : ℕ → ℝ) (hu : HasOrder e (1/2) u) (hv : HasOrder e (1/2) v) :
      Summable (fun k => |Real.sqrt (e k) * (u k * v k)|) ∧
      |weakRootPair e u v| ≤ orderNorm e (1/2) u * orderNorm e (1/2) v := by
    let W (w : ℕ → ℝ) (k : ℕ) := Real.sqrt (1 + e k) * w k ^ 2
    have wp (w : ℕ → ℝ) (k : ℕ) : 0 ≤ W w k :=
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have su : Summable (W u) := by simpa only [W, HasOrder, Real.sqrt_eq_rpow] using hu
    have sv : Summable (W v) := by simpa only [W, HasOrder, Real.sqrt_eq_rpow] using hv
    have fin (s : Finset ℕ) :
        ∑ k ∈ s, |Real.sqrt (e k) * (u k * v k)| ≤
          orderNorm e (1/2) u * orderNorm e (1/2) v := by
      calc
        _ ≤ ∑ k ∈ s, Real.sqrt (W u k) * Real.sqrt (W v k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
          unfold W
          rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _),
            Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, mul_mul_mul_comm, ← sq,
            Real.sq_sqrt (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
        _ ≤ Real.sqrt (∑ k ∈ s, W u k) * Real.sqrt (∑ k ∈ s, W v k) :=
          Real.sum_sqrt_mul_sqrt_le _ (wp u) (wp v)
        _ ≤ Real.sqrt (∑' k, W u k) * Real.sqrt (∑' k, W v k) := by
          gcongr
          · exact su.sum_le_tsum _ (fun k _ => wp _ _)
          · exact sv.sum_le_tsum _ (fun k _ => wp _ _)
        _ = _ := by simp only [W, orderNorm, Real.sqrt_eq_rpow]
    have hs := summable_of_sum_le (fun k => abs_nonneg _) fin
    refine ⟨hs, ?_⟩
    have hsn : Summable (fun k => ‖Real.sqrt (e k) * (u k * v k)‖) := hs
    exact (norm_tsum_le_tsum_norm hsn).trans (hs.tsum_le_of_sum_le fin)
  refine ⟨?_,bound,?_⟩
  · intro u hu
    simp only [rootImage, mul_pow, Real.sq_sqrt (he _), HasOrder, Real.rpow_one,
      add_mul, one_mul]
    constructor
    · exact fun h => hu.add h
    · intro h
      simpa only [Pi.sub_apply, add_sub_cancel_left] using h.sub hu
  · intro u v hu hv
    have hu' : HasOrder e (1/2) u := by
      unfold HasOrder at *
      simp only [Real.rpow_one] at hu
      simp only [← Real.sqrt_eq_rpow]
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hu
      have h := he k
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + e k by linarith)]
    simpa only [rootImage, weakRootPair, mul_assoc, and_true] using (bound u v hu' hv).1

