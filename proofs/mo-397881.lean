import OMAStatements.S_mo_397881

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hS
  constructor
  · intro hc x hx y hy
    have h1 := hc hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have h2 := hS 2 (by norm_num) _ h1
    rwa [smul_add, smul_smul, smul_smul, show (2:ℝ) * (1/2) = 1 by norm_num, one_smul, one_smul] at h2
  · intro h x hx y hy a b ha hb _
    exact h _ (hS a ha x hx) _ (hS b hb y hy)
