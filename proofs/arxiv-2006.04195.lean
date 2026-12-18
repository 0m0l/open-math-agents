import OMAStatements.S_arxiv_2006_04195
open OMA.S_arxiv_2006_04195

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04195.main := by
  intro n hn
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  set x := (n:ℝ) with hxdef
  set a := 3 * (x - 1) * (2 * x ^ 2 - x + 1) with ha
  set b := -(2 * (2 * x ^ 2 - x - 1) * ((3 * x ^ 2 - x + 2) / x)) with hb
  set c := (x + 1) * (2 * x ^ 2 - x - 1) with hc
  have hapos : 0 < a := by
    have : 0 < 2 * x ^ 2 - x + 1 := by nlinarith
    have : 0 < x - 1 := by linarith
    positivity
  have hk : 0 < 2 * x ^ 2 - x - 1 := by nlinarith
  have hcpos : 0 < c := by
    have : 0 < x + 1 := by linarith
    positivity
  have hbneg : b < 0 := by
    have : 0 < 3 * x ^ 2 - x + 2 := by nlinarith
    have : 0 < (3 * x ^ 2 - x + 2) / x := by positivity
    have : 0 < 2 * (2 * x ^ 2 - x - 1) * ((3 * x ^ 2 - x + 2) / x) := by positivity
    linarith
  set D := b ^ 2 - 4 * a * c with hD
  have hDpos : 0 < D := by
    have hm : 0 ≤ x - 2 := by linarith
    have he : 0 < (2 * x ^ 2 - x - 1) * (3 * x ^ 2 - x + 2) ^ 2
        - 3 * x ^ 2 * (x - 1) * (x + 1) * (2 * x ^ 2 - x + 1) := by
      have : (2 * x ^ 2 - x - 1) * (3 * x ^ 2 - x + 2) ^ 2
          - 3 * x ^ 2 * (x - 1) * (x + 1) * (2 * x ^ 2 - x + 1)
          = 468 + 1488 * (x - 2) + 1958 * (x - 2) ^ 2 + 1390 * (x - 2) ^ 3
            + 566 * (x - 2) ^ 4 + 126 * (x - 2) ^ 5 + 12 * (x - 2) ^ 6 := by ring
      rw [this]; positivity
    have hDe : D = 4 * (2 * x ^ 2 - x - 1) / x ^ 2 * ((2 * x ^ 2 - x - 1) * (3 * x ^ 2 - x + 2) ^ 2
        - 3 * x ^ 2 * (x - 1) * (x + 1) * (2 * x ^ 2 - x + 1)) := by
      rw [hD, hb, ha, hc]; field_simp; ring
    rw [hDe]; positivity
  set s := Real.sqrt D with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hDpos
  have hss : s * s = D := Real.mul_self_sqrt hDpos.le
  have hsb : s < -b := by
    have : s ^ 2 < (-b) ^ 2 := by nlinarith [mul_pos hapos hcpos]
    nlinarith
  have hroot : ∀ t, (2 * a * t + b) ^ 2 = s * s → P n t = 0 := by
    intro t ht
    simp only [P, hb, hc, hxdef]
    exact (mul_eq_zero.1 (by nlinarith [ht, hss])).resolve_left (by positivity)
  refine ⟨(-b - s) / (2 * a), (-b + s) / (2 * a), ?_, ?_, ?_, ?_⟩
  · apply div_pos <;> linarith
  · apply div_lt_div_of_pos_right _ (by linarith); linarith
  · apply hroot; field_simp; ring
  · apply hroot; field_simp; ring
