import OMAStatements.S_mo_306278

open OMA.S_mo_306278

theorem OMA.solution : type_of% @OMA.S_mo_306278.main := by
  intro h
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hs2 : Real.sqrt 2 < 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2pi : 0 < 2 * Real.pi := by linarith
  have hex : ∀ c : ℝ, -1 ≤ c → c ≤ 1 → ∃ a : ℝ, Real.cos (2 * Real.pi * a) = c := by
    intro c h1 h2
    refine ⟨Real.arccos c / (2 * Real.pi), ?_⟩
    rw [mul_div_cancel₀ _ (ne_of_gt h2pi)]
    exact Real.cos_arccos h1 h2
  obtain ⟨a, ha⟩ := hex (-1 / (2 * Real.pi))
    (by rw [le_div_iff₀ h2pi]; linarith) (by rw [div_le_iff₀ h2pi]; linarith)
  obtain ⟨b, hb⟩ := hex (-Real.sqrt 2 / (2 * Real.pi))
    (by rw [le_div_iff₀ h2pi]; linarith) (by rw [div_le_iff₀ h2pi]; linarith)
  have hper : ∀ (t : ℝ) (m : ℤ), Real.cos (2 * Real.pi * (t + m)) = Real.cos (2 * Real.pi * t) := by
    intro t m
    rw [show 2 * Real.pi * (t + m) = 2 * Real.pi * t + (m : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ m
  have hg : ∀ k : ℕ, gradF (a + ((-⌊Real.sqrt 2 * k⌋ : ℤ) : ℝ), b + ((k : ℤ) : ℝ)) = 0 := by
    intro k
    simp only [gradF]
    rw [hper a, hper b, ha, hb]
    have hne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi
    refine Prod.ext ?_ ?_
    · show 1 + 2 * Real.pi * (-1 / (2 * Real.pi)) = 0
      field_simp; ring
    · show Real.sqrt 2 + 2 * Real.pi * (-Real.sqrt 2 / (2 * Real.pi)) = 0
      field_simp; ring
  have hbd := h (fun k : ℕ => (a + ((-⌊Real.sqrt 2 * k⌋ : ℤ) : ℝ), b + ((k : ℤ) : ℝ)))
    ⟨|a| + |Real.sqrt 2 * b| + 3, by
      intro k
      simp only [F]
      have f1 := Int.floor_le (Real.sqrt 2 * k)
      have f2 := Int.lt_floor_add_one (Real.sqrt 2 * k)
      have s1 := Real.neg_one_le_sin (2 * Real.pi * (a + ((-⌊Real.sqrt 2 * k⌋ : ℤ) : ℝ)))
      have s2 := Real.sin_le_one (2 * Real.pi * (a + ((-⌊Real.sqrt 2 * k⌋ : ℤ) : ℝ)))
      have s3 := Real.neg_one_le_sin (2 * Real.pi * (b + ((k : ℤ) : ℝ)))
      have s4 := Real.sin_le_one (2 * Real.pi * (b + ((k : ℤ) : ℝ)))
      have a1 := neg_abs_le a
      have a2 := le_abs_self a
      have b1 := neg_abs_le (Real.sqrt 2 * b)
      have b2 := le_abs_self (Real.sqrt 2 * b)
      have e : Real.sqrt 2 * (b + ((k : ℤ) : ℝ)) = Real.sqrt 2 * b + Real.sqrt 2 * k := by
        push_cast; ring
      rw [abs_le]
      push_cast at s1 s2 s3 s4 e ⊢
      constructor <;> nlinarith⟩
    (by
      have : (fun n : ℕ => gradF (a + ((-⌊Real.sqrt 2 * n⌋ : ℤ) : ℝ), b + ((n : ℤ) : ℝ)))
          = fun _ => 0 := funext hg
      rw [this]
      exact tendsto_const_nhds)
  obtain ⟨φ, hφ, y, hy⟩ := hbd
  have h2 : Filter.Tendsto (fun n : ℕ => b + ((φ n : ℤ) : ℝ)) Filter.atTop (nhds y.2) :=
    (continuous_snd.tendsto y).comp hy
  have h3 : Filter.Tendsto (fun n : ℕ => b + ((φ n : ℤ) : ℝ)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_left
    have : Filter.Tendsto (fun n : ℕ => ((φ n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    simpa using this
  exact not_tendsto_nhds_of_tendsto_atTop h3 _ h2
