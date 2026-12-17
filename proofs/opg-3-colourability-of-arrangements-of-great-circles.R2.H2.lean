import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R2
import Mathlib

-- Step opg-3-colourability-of-arrangements-of-great-circles.R2.H2: take z i c = floor (v i c * N): floor (a N) / N tends to a, so each scaled integer triple product tends to the real one and keeps its sign for large N; finitely many triples share one N
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.H2 := by
  show ∀ k (v : Fin k → Fin 3 → ℝ), (∀ i j l, i ≠ j → i ≠ l → j ≠ l → dotProduct (v l) (crossProduct (v i) (v j)) ≠ 0) → ∃ z : Fin k → Fin 3 → ℤ, ∀ i j l, i ≠ j → i ≠ l → j ≠ l → 0 < (dotProduct (v l) (crossProduct (v i) (v j))) * ((dotProduct (z l) (crossProduct (z i) (z j)) : ℤ) : ℝ)
  intro k v hv
  -- the triple product as an explicit polynomial, over the reals and over the integers
  have hR : ∀ a b c : Fin 3 → ℝ, dotProduct c (crossProduct a b)
      = c 0 * (a 1 * b 2 - a 2 * b 1) + c 1 * (a 2 * b 0 - a 0 * b 2)
        + c 2 * (a 0 * b 1 - a 1 * b 0) := by
    intro a b c
    rw [cross_apply, Matrix.vec3_dotProduct]
    simp only [Matrix.cons_val]
  have hZ : ∀ a b c : Fin 3 → ℤ, dotProduct c (crossProduct a b)
      = c 0 * (a 1 * b 2 - a 2 * b 1) + c 1 * (a 2 * b 0 - a 0 * b 2)
        + c 2 * (a 0 * b 1 - a 1 * b 0) := by
    intro a b c
    rw [cross_apply, Matrix.vec3_dotProduct]
    simp only [Matrix.cons_val]
  -- floor (a N) / N tends to a
  have hfl : ∀ a : ℝ, Filter.Tendsto
      (fun N : ℕ => ((Int.floor (a * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ)) Filter.atTop (nhds a) := by
    intro a
    have h0 : Filter.Tendsto (fun N : ℕ => a - 1 / (N : ℝ)) Filter.atTop (nhds (a - 0)) :=
      Filter.Tendsto.sub tendsto_const_nhds tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Filter.Tendsto (fun N : ℕ => a - 1 / (N : ℝ)) Filter.atTop (nhds a) := by
      rw [sub_zero] at h0
      exact h0
    have h2 : Filter.Tendsto (fun _ : ℕ => a) Filter.atTop (nhds a) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      show a - 1 / (N : ℝ) ≤ ((Int.floor (a * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']
      exact (Int.lt_floor_add_one _).le
    · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      show ((Int.floor (a * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ) ≤ a
      rw [div_le_iff₀ hN']
      exact Int.floor_le _
  -- one triple: for large N the integer triple product has the sign of the real one
  have hmain : ∀ a b c : Fin 3 → ℝ, dotProduct c (crossProduct a b) ≠ 0 →
      ∀ᶠ N : ℕ in Filter.atTop, 0 < dotProduct c (crossProduct a b) *
        ((dotProduct (fun t => Int.floor (c t * (N : ℝ)))
          (crossProduct (fun t => Int.floor (a t * (N : ℝ)))
            (fun t => Int.floor (b t * (N : ℝ)))) : ℤ) : ℝ) := by
    intro a b c hne
    have hT : Filter.Tendsto (fun N : ℕ =>
        dotProduct (fun t => ((Int.floor (c t * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ))
          (crossProduct (fun t => ((Int.floor (a t * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ))
            (fun t => ((Int.floor (b t * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ))))
        Filter.atTop (nhds (dotProduct c (crossProduct a b))) := by
      simp only [hR]
      exact (((hfl _).mul (((hfl _).mul (hfl _)).sub ((hfl _).mul (hfl _)))).add
        ((hfl _).mul (((hfl _).mul (hfl _)).sub ((hfl _).mul (hfl _))))).add
        ((hfl _).mul (((hfl _).mul (hfl _)).sub ((hfl _).mul (hfl _))))
    have hE := Filter.Tendsto.eventually_const_lt (mul_self_pos.2 hne) (hT.const_mul _)
    filter_upwards [hE, Filter.eventually_gt_atTop 0] with N hN hpos
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
    have hNne : (N : ℝ) ≠ 0 := hN0.ne'
    have key : ((dotProduct (fun t => Int.floor (c t * (N : ℝ)))
          (crossProduct (fun t => Int.floor (a t * (N : ℝ)))
            (fun t => Int.floor (b t * (N : ℝ)))) : ℤ) : ℝ)
        = (N : ℝ) ^ 3 * dotProduct (fun t => ((Int.floor (c t * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ))
          (crossProduct (fun t => ((Int.floor (a t * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ))
            (fun t => ((Int.floor (b t * (N : ℝ)) : ℤ) : ℝ) / (N : ℝ))) := by
      rw [hZ, hR]
      push_cast
      field_simp
    rw [key, mul_left_comm]
    exact mul_pos (pow_pos hN0 3) hN
  -- all triples at once
  have hall : ∀ᶠ N : ℕ in Filter.atTop, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      0 < dotProduct (v l) (crossProduct (v i) (v j)) *
        ((dotProduct (fun t => Int.floor (v l t * (N : ℝ)))
          (crossProduct (fun t => Int.floor (v i t * (N : ℝ)))
            (fun t => Int.floor (v j t * (N : ℝ)))) : ℤ) : ℝ) := by
    refine Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (fun j =>
      Filter.eventually_all.2 (fun l => ?_)))
    by_cases hc : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · filter_upwards [hmain (v i) (v j) (v l) (hv i j l hc.1 hc.2.1 hc.2.2)] with N hN _ _ _
      exact hN
    · exact Filter.Eventually.of_forall (fun N h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc)
  obtain ⟨N, hN⟩ := hall.exists
  exact ⟨fun i t => Int.floor (v i t * (N : ℝ)), hN⟩
