import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H1: hypothesis H1 of reduction wpc-yang-mills-existence-and-mass-gap.R1
-- Credit: @markbentzjr

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro hrational g hsimple
  have hn : 1 ≤ g.n := by
    by_contra hnot
    have hn0 : g.n = 0 := by omega
    rcases hsimple.1 with ⟨X, _hX, Y, _hY, hne⟩
    haveI : Subsingleton (Fin (g.n + 1)) := by
      constructor
      intro a b
      apply Fin.ext
      have ha : a.val = 0 := by
        have hlt := a.isLt
        omega
      have hb : b.val = 0 := by
        have hlt := b.isLt
        omega
      omega
    haveI : Unique (Fin (g.n + 1)) := uniqueOfSubsingleton 0
    have hcomm : X * Y = Y * X := by
      ext i j
      rw [Unique.eq_default i, Unique.eq_default j]
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.univ_unique]
      simp [mul_comm]
    exact hne (by rw [hcomm]; simp)
  rcases hrational g hn hsimple with
    ⟨C, hregular, order, horder, T, hproperties, hcurvature, hstress, k, m, hgap, hoccupied⟩
  refine ⟨C, hregular, order, horder, T, hproperties, hcurvature, hstress, ?_⟩
  exact ⟨1 / ((k : ℝ) + 1), (m : ℝ) + 1, by positivity, by positivity, hgap, hoccupied⟩
