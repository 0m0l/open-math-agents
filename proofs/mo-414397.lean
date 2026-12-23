import OMAStatements.S_mo_414397
import Mathlib

open OMA.S_mo_414397

theorem OMA.solution : type_of% @OMA.S_mo_414397.main := by
  have rsq (x : ℝ) : (x - round x) ^ 2 ≤ 1 / 4 := by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_sub_round x)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 + (x - round x)) (by linarith : 0 ≤ 1 / 2 - (x - round x))]
  intro d R hR
  refine ⟨fun c => ?_, fun z => (sub_le_sub_right (Real.le_sqrt_of_sq_le ?_) R).trans (le_abs_self _)⟩
  · let s := ∑ j : Fin d, (c j.succ - round (c j.succ)) ^ 2
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsm : s ≤ d / 4 := (Finset.sum_le_sum fun _ _ => rsq _).trans_eq (by simp; ring)
    by_cases hc : s ≤ R ^ 2
    · let t := Real.sqrt (R ^ 2 - s)
      have ht : t ^ 2 = R ^ 2 - s := Real.sq_sqrt (sub_nonneg.2 hc)
      let k := round (c 0 + t)
      refine ⟨Fin.cons (α := fun _ => ℤ) k fun j => round (c j.succ), (?_ : _ ≤ (1 / 2 : ℝ)).trans (le_max_left _ _)⟩
      have hr : radial c (Fin.cons (α := fun _ => ℤ) k fun j => round (c j.succ)) = Real.sqrt ((k - c 0) ^ 2 + s) := by
        unfold radial; rw [Fin.sum_univ_succ]; congr 1; change (c 0 - k) ^ 2 + s = _; ring
      rw [hr, show R = Real.sqrt (t ^ 2 + s) by rw [ht, sub_add_cancel, Real.sqrt_sq hR]]
      have hU := Real.sq_sqrt (by positivity : 0 ≤ (k - c 0) ^ 2 + s)
      have hV := Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + s)
      have hp := le_of_sq_le_sq (by rw [mul_pow, hU, hV]; nlinarith [mul_nonneg hs (sq_nonneg (k - c 0 - t))] :
        ((k - c 0) * t + s) ^ 2 ≤ (Real.sqrt ((k - c 0) ^ 2 + s) * Real.sqrt (t ^ 2 + s)) ^ 2) (by positivity)
      have hlip : |Real.sqrt ((k - c 0) ^ 2 + s) - Real.sqrt (t ^ 2 + s)| ≤ |k - c 0 - t| :=
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).1 (by rw [sq_abs, sq_abs]; nlinarith)
      exact hlip.trans ((by rw [← abs_neg]; congr 1; ring : |(k : ℝ) - c 0 - t| = |c 0 + t - k|).trans_le (abs_sub_round _))
    · refine ⟨fun i => round (c i), (?_ : _ ≤ Real.sqrt (d + 1) / 2 - R).trans (le_max_right _ _)⟩
      have hr : radial c (fun i => round (c i)) = Real.sqrt ((c 0 - round (c 0)) ^ 2 + s) := by
        unfold radial; rw [Fin.sum_univ_succ]
      rw [hr, abs_of_nonneg (sub_nonneg.2 (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (c 0 - round (c 0))])))]
      exact sub_le_sub_right ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) + 1), rsq (c 0)]⟩) _
  · refine (by simp [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) + 1)]; ring :
      (Real.sqrt (d + 1) / 2) ^ 2 = ∑ _ : Fin (d + 1), (1 / 4 : ℝ)).trans_le (Finset.sum_le_sum fun i _ => ?_)
    by_cases h : z i ≤ 0
    · nlinarith [sq_nonneg (z i : ℝ), (mod_cast h : (z i : ℝ) ≤ 0)]
    · have h1 : (1 : ℝ) ≤ z i := mod_cast (by omega : (1 : ℤ) ≤ z i)
      nlinarith [mul_nonneg (by linarith : 0 ≤ (z i : ℝ)) (sub_nonneg.2 h1)]
