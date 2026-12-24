import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1

/-!
Map `g` to a real polynomial `P`. It has the same positive degree and a positive leading
coefficient, so `P.eval x → ∞` as `x → ∞` (`Polynomial.tendsto_atTop_of_leadingCoeff_nonneg`).
Along the natural numbers this gives `P.eval a > 0` eventually, and `P.eval a` is the integer
`g.eval a` cast to `ℝ`.
-/

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro g hdeg hlc
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hPdeg : 0 < (g.map (Int.castRingHom ℝ)).degree := by
    rw [Polynomial.degree_map_eq_of_injective hinj]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
  have hPlc : 0 ≤ (g.map (Int.castRingHom ℝ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj, eq_intCast]
    exact_mod_cast hlc.le
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hPdeg hPlc).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 0] with a ha
  change 0 < (g.map (Int.castRingHom ℝ)).eval (a : ℝ) at ha
  rw [Polynomial.eval_natCast_map, eq_intCast] at ha
  exact_mod_cast ha
