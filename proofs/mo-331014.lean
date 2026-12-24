import OMAStatements.S_mo_331014
import Mathlib

open Filter Topology
open OMA.S_mo_331014

theorem OMA.solution : type_of% @OMA.S_mo_331014.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · show ∀ c : WCurve2, wDisc2 c ≠ 0 → ∃ r ∈ repCurves2, ∃ g, wAct2 g r = c
    intro c hc
    have hdec : (repCurves2.any fun r ↦ decide (∃ g : ZMod 2 × ZMod 2 × ZMod 2, wAct2 g r = c)) = true := by
      revert c hc; decide
    obtain ⟨r, hr, hg⟩ := List.any_eq_true.mp hdec
    exact ⟨r, hr, of_decide_eq_true hg⟩
  · decide
  · have h := (show repCurves2.map (fun c ↦ (wPts2 c, wAut2 c)) = [(3, 2), (5, 4), (1, 4), (4, 2), (2, 2)] by decide)
    have h1 := congrArg (fun l : List (ℕ × ℕ) ↦ (l.map fun p ↦ (1 : ℚ) / (p.2 : ℚ)).sum) h
    simpa [List.map_map, Function.comp_def] using (by norm_num at h1; exact h1)
  · have h := (show repCurves2.map (fun c ↦ (wPts2 c, wAut2 c)) = [(3, 2), (5, 4), (1, 4), (4, 2), (2, 2)] by decide)
    have h1 := congrArg (fun l : List (ℕ × ℕ) ↦ (l.map fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)).sum) h
    simpa [List.map_map, Function.comp_def] using (by norm_num at h1; exact h1)
  · have h := (show repCurves2.map (fun c ↦ (wPts2 c, wAut2 c)) = [(3, 2), (5, 4), (1, 4), (4, 2), (2, 2)] by decide)
    have h1 := congrArg (fun l : List (ℕ × ℕ) ↦ (l.map fun p ↦ (1 : ℚ) / ((p.1 : ℚ) * (p.2 : ℚ))).sum) h
    simpa [List.map_map, Function.comp_def] using (by norm_num at h1; exact h1)
  · have h := (show repCurves2.map (fun c ↦ (wPts2 c, wAut2 c)) = [(3, 2), (5, 4), (1, 4), (4, 2), (2, 2)] by decide)
    have h1 := congrArg (fun l : List (ℕ × ℕ) ↦ (l.map fun p ↦ (1 : ℚ) / ((p.1 : ℚ) * (p.2 : ℚ))).sum) h
    have hs : (repCurves2.map fun c ↦ (1 : ℚ) / ((wPts2 c : ℚ) * (wAut2 c : ℚ))).sum = 101 / 120 := by
      simpa [List.map_map, Function.comp_def] using (by norm_num at h1; exact h1)
    rw [hs]; norm_num
  · intro p hp
    refine ⟨by ring, ?_, ?_⟩
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hd : (6 : ℝ) ≤ (p : ℝ) ^ 3 - (p : ℝ) := by
        rw [show (p : ℝ) ^ 3 - (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) + 1) by ring]
        have h12 : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
        nlinarith
      have h1 : 1 / ((p : ℝ) ^ 3 - (p : ℝ)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hd
      linarith
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hd : 0 < (p : ℝ) ^ 3 - (p : ℝ) := by
        rw [show (p : ℝ) ^ 3 - (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) + 1) by ring]
        have h1 : 0 < (p : ℝ) - 1 := by linarith
        positivity
      linarith [div_pos one_pos hd]
  · have hden : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ 3 - (p : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max 2 (Nat.ceil (max B 0) + 1), fun p hp ↦ ?_⟩
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_max_le_left hp
      have hpB : max B 0 + 1 ≤ (p : ℝ) := by
        have h1 : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil (max B 0) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_max_le_right hp
        push_cast at h2; linarith
      rw [show (p : ℝ) ^ 3 - (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) + 1) by ring]
      have h12 : (1 : ℝ) ≤ ((p : ℝ) - 1) * ((p : ℝ) + 1) := by nlinarith
      nlinarith [le_max_left B 0]
    have hinv : Tendsto (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) ^ 3 - (p : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  · intro p t hp hdel
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    let r : ℝ := (Real.sqrt p)⁻¹
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ (by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp_gt1)
    have hgeom : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (2 * r) * r ^ k) := by
      have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr_nn])
        |>.congr fun k ↦ by simp
      have h2 : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr_nn hr_lt1
      refine ((h1.add (h2.mul_left 2)).mul_left (2 * r)).congr fun k ↦ ?_
      push_cast; ring
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos (k + 1))]
    have hratio : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (p : ℝ) ^ (k + 1) = r * r ^ k := by
      rw [show (p : ℝ) ^ (k + 1) = (p : ℝ) ^ ((k + 1 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_sub hp_pos,
        show ((k + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) = -(1 / 2) * ((k + 1 : ℕ) : ℝ) by ring,
        Real.rpow_mul hp_pos.le, Real.rpow_natCast,
        show (p : ℝ) ^ (-(1 / 2 : ℝ)) = r by
          simp only [r]; rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]]
      ring
    calc |t k| / (p : ℝ) ^ (k + 1)
        ≤ (((k + 2 : ℕ) : ℝ) * 2 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) / (p : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_right (hdel k) (by positivity)
      _ = ((k + 2 : ℕ) : ℝ) * 2 * ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (p : ℝ) ^ (k + 1)) := by ring
      _ = ((k + 2 : ℕ) : ℝ) * (2 * r) * r ^ k := by rw [hratio]; ring
