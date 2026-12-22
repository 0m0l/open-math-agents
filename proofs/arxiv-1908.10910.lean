import OMAStatements.S_arxiv_1908_10910
import Mathlib

open OMA.S_arxiv_1908_10910 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910.main := by
  intro p q s hp hq hs1 hs2
  set r := Real.sqrt (1 - s ^ 2) with hrdef
  have hpos : 0 < 1 - s ^ 2 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr0 : r ≠ 0 := hr.ne'
  have hr2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
  have hd : HasDerivAt (sprayQ p q) (q - p * s / r) s := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_sub 1
    have h2 := (h1.sqrt hpos.ne').const_mul p
    have h3 := (hasDerivAt_id s).const_mul q
    have h4 := h2.add h3
    refine h4.congr_deriv ?_
    rw [← hrdef]
    field_simp
    ring
  have hD : deriv (sprayQ p q) s = q - p * s / r := hd.deriv
  have hQ : sprayQ p q s = p * r + q * s := rfl
  have h3 : p * s / r * r = p * s := div_mul_cancel₀ _ hr0
  have hA : sprayQ p q s - s * deriv (sprayQ p q) s = p / r := by
    rw [hD, hQ, eq_div_iff hr0]
    linear_combination s * h3 + p * hr2
  have hB : 1 + s * sprayQ p q s + (1 - s ^ 2) * deriv (sprayQ p q) s = 1 + q := by
    rw [hD, hQ]
    linear_combination (p * s / r) * hr2 - r * h3
  refine ⟨?_, ?_⟩
  · unfold sprayTheta
    rw [hA, hB, div_div, mul_comm r]
  · rw [hA, hD, div_div_eq_mul_div]
    field_simp
    ring
