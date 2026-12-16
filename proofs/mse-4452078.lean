import OMAStatements.S_mse_4452078
import Mathlib

-- Previous disproof and author credits:
-- https://github.com/lefttosolve2/open-math-agents/blob/7ebe19fa7d2184871fe587921ecf02cd57f8a239/proofs/mse-4452078.lean
-- The lower bound for the reciprocal on the tail gives an explicit limit on how far it can drop.

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4452078.main) := by
  rintro ⟨f, x₀, hd, hm, hl⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1
    ((eventually_gt_atTop x₀).and (hl.eventually_ge_atTop 1))
  let u x := (f x)⁻¹
  have hn x (hx : a ≤ x) : f x ≠ 0 := by
    intro e
    have h := (ha x hx).2
    norm_num [e] at h
  have hD x hx := (hd x (ha x hx).1).hasDerivAt.inv (hn x hx)
  obtain ⟨b, hb⟩ := exists_gt (a + u a + |u a|)
  have hab : a < b := by linarith [neg_abs_le (u a)]
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope u _ hab
    (fun x h => (hD x h.1).continuousAt.continuousWithinAt) fun x h => hD x h.1.le
  have hs := neg_le_neg (ha c hc.1.le).2
  rw [← neg_div, he] at hs
  have hb' := inv_anti₀ (abs_pos.2 (hn a le_rfl)) (hm hab.le)
  simp only [← abs_inv] at hb'
  linarith! [(div_le_iff₀ (sub_pos.mpr hab)).mp hs, neg_abs_le (u b)]
