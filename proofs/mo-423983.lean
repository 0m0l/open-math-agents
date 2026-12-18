import OMAStatements.S_mo_423983
import Mathlib
open OMA.S_mo_423983
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423983.main) := by
  intro h
  obtain ⟨c, hc, hd⟩ := h (fun p => (p.2 ^ 2, 0)) (fun p => (0, p.1 ^ 2)) (by fun_prop) (by fun_prop)
    (fun p => ⟨fun t => (p.1 + t * p.2 ^ 2, p.2), by simp, fun t => by simpa using (((hasDerivAt_id t).mul_const (p.2 ^ 2)).const_add p.1).prodMk (hasDerivAt_const t p.2)⟩)
    (fun p => ⟨fun t => (p.1, p.2 + t * p.1 ^ 2), by simp, fun t => by simpa using (hasDerivAt_const t p.1).prodMk (((hasDerivAt_id t).mul_const (p.1 ^ 2)).const_add p.2)⟩) (1, 1)
  have dx (t : ℝ) : HasDerivAt (fun s => (c s).1) ((c t).2 ^ 2) t := by simpa using (hd t).hasFDerivAt.fst.hasDerivAt
  have dy (t : ℝ) : HasDerivAt (fun s => (c s).2) ((c t).1 ^ 2) t := by simpa using (hd t).hasFDerivAt.snd.hasDerivAt
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < (c t).1 + (c t).2 := by
    have a := monotone_of_deriv_nonneg (fun t => (dx t).differentiableAt) (fun t => by rw [(dx t).deriv]; positivity) ht
    have b := monotone_of_deriv_nonneg (fun t => (dy t).differentiableAt) (fun t => by rw [(dy t).deriv]; positivity) ht
    simp [hc] at a b
    linarith
  have df (t : ℝ) (ht : 0 ≤ t) := (((dx t).add (dy t)).inv (pos t ht).ne').add ((hasDerivAt_id t).div_const 2)
  have := antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t ht => (df t ht).continuousAt.continuousWithinAt) (fun t ht => (df t (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt) (fun t ht => by
    have ht : 0 < t := by simpa using ht
    rw [(df t ht.le).deriv]
    have hp := pos t ht.le
    have : (1:ℝ)/2 ≤ ((c t).2 ^ 2 + (c t).1 ^ 2) / ((c t).1 + (c t).2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((c t).1 - (c t).2)]
    simp only [Pi.add_apply, neg_div]
    linarith) Set.self_mem_Ici (show (3:ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num : (0:ℝ) ≤ 3)
  norm_num [hc] at this
  linarith [inv_pos.2 (pos 3 (by norm_num))]
