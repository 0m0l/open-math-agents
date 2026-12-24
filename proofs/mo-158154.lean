import OMAStatements.S_mo_158154

/-! The shifted Wronskian argument replaces the maximum argument. The reduction from localization
to the free recurrence and the square-summability bound follow the accepted proof in PR #170824. -/

open Filter MeasureTheory OMA.S_mo_158154
open scoped Topology NNReal

/-- A one-periodic sequence on the integers is constant, so its cofinite limit gives every value. -/
private lemma periodic_zero {f : ℤ → ℂ} (h : Function.Periodic f 1)
    (hl : Tendsto f cofinite (𝓝 0)) (i : ℤ) : f i = 0 := by
  have hc : f = fun _ ↦ f 0 := funext fun k ↦ by simpa using h.int_mul_eq k
  rw [hc] at hl
  exact (congrFun hc i).trans (tendsto_nhds_unique tendsto_const_nhds hl)

private lemma free_eq_zero (u : ℤ → ℂ) (hu : Tendsto u cofinite (𝓝 0))
    (e : ℂ) (he : ∀ n : ℤ, u (n + 1) + u (n - 1) = e * u n) (n : ℤ) : u n = 0 := by
  have shift (a : ℤ) : Tendsto (fun k : ℤ ↦ u (k + a)) cofinite (𝓝 0) :=
    hu.comp (Function.Injective.tendsto_cofinite (f := fun k : ℤ ↦ k + a) (by intro i j; simp))
  -- The Wronskian of a solution with each of its translates is constant and tends to zero.
  have det (x y : ℤ) : u x * u (y + 1) = u (x + 1) * u y := by
    let a := x - y
    let w (k : ℤ) := u (k + a) * u (k + 1) - u (k + a + 1) * u k
    have hp : Function.Periodic w 1 := by
      intro k
      have h := he (k + 1)
      have ha := he (k + a + 1)
      simp only [add_sub_cancel_right] at h ha
      dsimp [w]
      rw [show k + 1 + a = k + a + 1 by omega]
      linear_combination u (k + a + 1) * h - u (k + 1) * ha
    have hl : Tendsto w cofinite (𝓝 0) := by
      simpa [w, add_assoc] using ((shift a).mul (shift 1)).sub ((shift (a + 1)).mul hu)
    have hy : y + a = x := by dsimp [a]; omega
    simpa [w, hy] using sub_eq_zero.mp (periodic_zero hp hl y)
  -- Sliding the two indices apart preserves their product; the product also tends to zero.
  let f (k : ℤ) := u (n + k) * u (n - k)
  have hp : Function.Periodic f 1 := by
    intro k
    have h := (det (n + k) (n - (k + 1))).symm
    rwa [show n - (k + 1) + 1 = n - k by omega, add_assoc] at h
  have hm : Tendsto (fun k : ℤ ↦ u (n - k)) cofinite (𝓝 0) :=
    hu.comp (Function.Injective.tendsto_cofinite (f := fun k : ℤ ↦ n - k) (by intro i j; simp))
  have hl : Tendsto f cofinite (𝓝 0) := by simpa [f, add_comm] using (shift n).mul hm
  simpa [f] using periodic_zero hp hl 0

private theorem lp_vanish (u : lp (fun _ : ℤ => ℂ) 2) : Tendsto (fun n => u n) cofinite (𝓝 0) := by
  have h : Summable (fun n => ‖u n‖ ^ (2 : ℕ)) := by
    simpa using Memℓp.summable (p := 2) (by norm_num) (lp.memℓp u)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp h.tendsto_cofinite_zero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158154.main) := by
  intro h
  obtain ⟨ω, hd⟩ := (h (1/2) (by norm_num) (by norm_num) (by norm_num) 1 (by decide) (fun _ => 0)).exists
  have hs : eigenspan (fun _ => 0) = ⊥ := by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    intro u hu
    obtain ⟨e, he⟩ := hu
    apply (Submodule.mem_bot ℂ).mpr
    apply lp.ext
    funext n
    exact free_eq_zero u (lp_vanish u) e (by simpa using he) n
  change Dense (eigenspan (fun _ => 0) : Set (lp (fun _ : ℤ => ℂ) 2)) at hd
  rw [hs] at hd
  change Dense ({0} : Set (lp (fun _ : ℤ => ℂ) 2)) at hd
  have hh := hd (lp.single (E := fun _ : ℤ => ℂ) 2 0 1)
  rw [closure_singleton] at hh
  have heq : lp.single (E := fun _ : ℤ => ℂ) 2 0 1 = 0 := hh
  have := congrArg (fun v : lp (fun _ : ℤ => ℂ) 2 => v 0) heq
  simp [lp.single_apply] at this
