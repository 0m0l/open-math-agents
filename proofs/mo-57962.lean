import OMAStatements.S_mo_57962

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  have htpos : 0 < Real.sqrt (b * c / (d * a)) := Real.sqrt_pos.2 (by positivity)
  have ht2 : Real.sqrt (b * c / (d * a)) ^ 2 = b * c / (d * a) := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (b * c / (d * a)) = t at htpos ht2 ⊢
  have ht2' : t ^ 2 * (d * a) = b * c := by rw [ht2]; field_simp
  have h1t : 0 < 1 + t := by linarith
  constructor
  · refine ⟨1 / (2 * (1 + t)) / a, t / (2 * (1 + t)) / c, 1, t * a / b, by positivity, by positivity,
      one_pos, by positivity, ?_⟩
    unfold OMA.S_mo_57962.Balanced
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp; nlinarith [ht2']
    · field_simp
    · field_simp; nlinarith [ht2']
  · intro l m α β hl hm hα hβ ⟨h1, h2, h3, h4⟩
    have hy : l * β * b = m * α * c := by linarith
    have hx : l * α * a = m * β * d := by linarith
    have key : (l * α * a) * (m * β * d) * (b * c) = (l * β * b) * (m * α * c) * (d * a) := by ring
    rw [← hx, ← hy] at key
    have hxp : 0 < l * α * a := by positivity
    have hyp : 0 < l * β * b := by positivity
    have e0 : ((l * β * b - t * (l * α * a)) * (l * β * b + t * (l * α * a))) * (d * a) = 0 := by
      linear_combination (-1) * key - (l * α * a) ^ 2 * ht2'
    have e : (l * β * b - t * (l * α * a)) * (l * β * b + t * (l * α * a)) = 0 := by
      rcases mul_eq_zero.1 e0 with h | h
      · exact h
      · exact absurd h (by positivity)
    have hpos : 0 < l * β * b + t * (l * α * a) := by positivity
    have hyt : l * β * b = t * (l * α * a) := by
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · linarith
    refine ⟨?_, hy, hx⟩
    rw [eq_div_iff (by positivity)]
    nlinarith [hyt, h1]
