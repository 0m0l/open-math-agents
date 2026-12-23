import OMAStatements.S_arxiv_2512_19421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro l u a b q hl hlb hba hau
  rcases hba.eq_or_lt with rfl | h
  · simp
  have hd (x : ℝ) (hx : b ≤ x) : HasDerivAt (fun t : ℝ => t ^ q) (q * x ^ (q-1)) x := Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith)))
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (f := fun t : ℝ => t ^ q) (f' := fun t => q * t ^ (q-1)) h (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) (fun t ht => hd t ht.1.le)
  have hxl : l ≤ x := hlb.trans hx.1.le
  have hxu : x ≤ u := hx.2.le.trans hau
  have xp : 0 < x := hl.trans_le hxl
  have up : 0 < u := xp.trans_le hxu
  have he' : a^q-b^q = q * x^(q-1) * (a-b) := ((eq_div_iff (by linarith : a-b ≠ 0)).mp he).symm
  rw [he']
  constructor
  · intro hq
    rw [Real.rpow_sub xp, Real.rpow_one]
    have hq' : 0 ≤ q := by linarith
    constructor <;> gcongr
  · intro hq hq1
    have hpow : x ^ (q-1) = x / x ^ (2-q) := by
      calc x ^ (q-1) = x ^ (1-(2-q)) := by congr 1 <;> ring
           _ = x ^ (1:ℝ) / x ^ (2-q) := Real.rpow_sub xp 1 (2-q)
           _ = x / x ^ (2-q) := by rw [Real.rpow_one]
    rw [hpow]
    have hp : 0 ≤ 2-q := by linarith
    constructor <;> gcongr
