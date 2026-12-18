import OMAStatements.S_mo_503829
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

open OMA.S_mo_503829 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_503829.main := by
  refine ⟨?_, ?_⟩
  · intro M _ γ hray
    have hanti : ∀ (x : M) {s t : ℝ}, 0 ≤ s → s ≤ t → dist x (γ t) - t ≤ dist x (γ s) - s := by
      intro x s t hs hst
      have htri : dist x (γ t) ≤ dist x (γ s) + dist (γ s) (γ t) := dist_triangle x (γ s) (γ t)
      have hst' : dist (γ s) (γ t) = t - s := by
        rw [hray s t hs (le_trans hs hst), abs_of_nonneg (sub_nonneg.mpr hst)]
      linarith
    have hbdd : ∀ (x : M) {t : ℝ}, 0 ≤ t → -dist x (γ 0) ≤ dist x (γ t) - t := by
      intro x t ht
      have htri : dist (γ 0) (γ t) ≤ dist (γ 0) x + dist x (γ t) := dist_triangle (γ 0) x (γ t)
      have h0t : dist (γ 0) (γ t) = t := by
        rw [hray 0 t le_rfl ht, sub_zero, abs_of_nonneg ht]
      rw [dist_comm (γ 0) x] at htri
      linarith
    have htend : ∀ x : M, Tendsto (fun t : ℝ => dist x (γ t) - t) atTop (𝓝 (busemann γ x)) := by
      intro x
      have hBddBelow : BddBelow (Set.range fun t : Set.Ici (0 : ℝ) => dist x (γ t) - t) :=
        ⟨-dist x (γ 0), by rintro _ ⟨t, rfl⟩; exact hbdd x t.2⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlt : busemann γ x < busemann γ x + ε := by linarith
      obtain ⟨T, hT⟩ := exists_lt_of_ciInf_lt hlt
      refine ⟨T.1, fun t ht => ?_⟩
      have ht0 : 0 ≤ t := le_trans T.2 ht
      have hle1 : busemann γ x ≤ dist x (γ t) - t :=
        ciInf_le hBddBelow ⟨t, ht0⟩
      have hle2 : dist x (γ t) - t ≤ dist x (γ T.1) - T.1 := hanti x T.2 ht
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
      linarith
    refine ⟨htend, ?_, ?_⟩
    · intro x y
      have hsub : Tendsto (fun t : ℝ => |(dist x (γ t) - t) - (dist y (γ t) - t)|)
          atTop (𝓝 |busemann γ x - busemann γ y|) :=
        ((htend x).sub (htend y)).abs
      refine le_of_tendsto hsub ?_
      filter_upwards with t
      have heq : (dist x (γ t) - t) - (dist y (γ t) - t) = dist x (γ t) - dist y (γ t) := by ring
      rw [heq]
      exact abs_dist_sub_le x y (γ t)
    · intro x
      have h1 : Tendsto (fun t : ℝ => t - dist x (γ 0)) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ h1
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hbdd x ht]
  · intro n K hK
    dsimp only
    set c : ℝ := Real.sqrt (-K)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (neg_pos.mpr hK)
    have hcoth : Tendsto
        (fun r : ℝ => ((n - 1 : ℕ) : ℝ) * c * (Real.cosh (c * r) / Real.sinh (c * r)))
        atTop (𝓝 (((n - 1 : ℕ) : ℝ) * c)) := by
      have hexp_zero : Tendsto (fun r : ℝ => Real.exp (-(2 * c * r))) atTop (𝓝 0) := by
        have hmul : Tendsto (fun r : ℝ => (2 * c) * r) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        have hneg : Tendsto (fun r : ℝ => -((2 * c) * r)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hmul
        simpa [Function.comp_def, mul_assoc] using Real.tendsto_exp_atBot.comp hneg
      have hratio : Tendsto
          (fun r : ℝ => (1 + Real.exp (-(2 * c * r))) / (1 - Real.exp (-(2 * c * r))))
          atTop (𝓝 1) := by
        have hnum : Tendsto (fun r : ℝ => 1 + Real.exp (-(2 * c * r))) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hexp_zero
        have hden : Tendsto (fun r : ℝ => 1 - Real.exp (-(2 * c * r))) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hexp_zero
        have hdiv := hnum.div hden (by norm_num)
        simpa [add_zero, sub_zero, div_one] using (show Tendsto
          (fun r : ℝ => (1 + Real.exp (-(2 * c * r))) / (1 - Real.exp (-(2 * c * r))))
          atTop (𝓝 ((1 + 0) / (1 - 0))) from hdiv)
      have hconst : Tendsto
          (fun r : ℝ => ((n - 1 : ℕ) : ℝ) * c *
            ((1 + Real.exp (-(2 * c * r))) / (1 - Real.exp (-(2 * c * r)))))
          atTop (𝓝 (((n - 1 : ℕ) : ℝ) * c)) := by
        simpa using tendsto_const_nhds.mul hratio
      refine hconst.congr fun r => ?_
      congr 1
      rw [Real.cosh_eq, Real.sinh_eq]
      have hpos : Real.exp (c * r) ≠ 0 := Real.exp_ne_zero _
      have h1 : Real.exp (c * r) + Real.exp (-(c * r)) =
          Real.exp (c * r) * (1 + Real.exp (-(2 * c * r))) := by
        rw [mul_add, mul_one, ← Real.exp_add]
        congr 2
        ring
      have h2 : Real.exp (c * r) - Real.exp (-(c * r)) =
          Real.exp (c * r) * (1 - Real.exp (-(2 * c * r))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2
        ring
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), h1, h2,
        mul_div_mul_left _ _ hpos]
    refine ⟨hcoth, ?_, ?_⟩
    · simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := ((n - 1 : ℕ) : ℝ))).mul tendsto_inv_atTop_zero
    · intro I r L C hI hr hle
      have hR : Tendsto
          (fun t : ℝ =>
            ((n - 1 : ℕ) : ℝ) * c * (Real.cosh (c * r t) / Real.sinh (c * r t)) * C)
          atTop (𝓝 (((n - 1 : ℕ) : ℝ) * c * C)) :=
        (hcoth.comp hr).mul tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hI hR hle
