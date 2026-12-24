import OMAStatements.S_mo_510530

private lemma hasDerivAt_testFn (x : ℝ) :
    HasDerivAt (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2)
      (1 + (1 / 2 : ℝ) * Real.sin x * Real.cos x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 2) (2 * (Real.sin x) ^ 1 * Real.cos x) x :=
    (Real.hasDerivAt_sin x).pow 2
  have h3 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * (Real.sin t) ^ 2)
      ((1 / 4 : ℝ) * (2 * (Real.sin x) ^ 1 * Real.cos x)) x :=
    h2.const_mul (1 / 4 : ℝ)
  have h4 : HasDerivAt (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2)
      (1 + (1 / 4 : ℝ) * (2 * (Real.sin x) ^ 1 * Real.cos x)) x := h1.add h3
  convert h4 using 1
  ring

private lemma deriv_testFn (x : ℝ) :
    deriv (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2) x =
      1 + (1 / 2 : ℝ) * Real.sin x * Real.cos x :=
  (hasDerivAt_testFn x).deriv

private lemma deriv_testFn_pos (x : ℝ) :
    (1 / 2 : ℝ) ≤ deriv (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2) x := by
  rw [deriv_testFn]
  have hs : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have hprod : -(1 : ℝ) ≤ Real.sin x * Real.cos x := by
    have h1 : |Real.sin x * Real.cos x| ≤ 1 := by
      rw [abs_mul]
      calc |Real.sin x| * |Real.cos x| ≤ 1 * 1 :=
            mul_le_mul hs hc (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    exact (abs_le.mp h1).1
  linarith

private lemma testFn_strictMono :
    StrictMono (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2) := by
  apply strictMono_of_deriv_pos
  intro x
  linarith [deriv_testFn_pos x]

private lemma testFn_bijective :
    Function.Bijective (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2) := by
  refine ⟨testFn_strictMono.injective, ?_⟩
  intro y
  have hcont : Continuous (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2) := by
    fun_prop
  have hle : (y - 1) + (1 / 4 : ℝ) * (Real.sin (y - 1)) ^ 2 ≤ y := by
    have h1 : (Real.sin (y - 1)) ^ 2 ≤ 1 := Real.sin_sq_le_one (y - 1)
    linarith
  have hge : y ≤ y + (1 / 4 : ℝ) * (Real.sin y) ^ 2 := by
    have h1 : 0 ≤ (Real.sin y) ^ 2 := sq_nonneg _
    linarith
  have hmem : y ∈ Set.Icc ((y - 1) + (1 / 4 : ℝ) * (Real.sin (y - 1)) ^ 2)
      (y + (1 / 4 : ℝ) * (Real.sin y) ^ 2) := ⟨hle, hge⟩
  have hsub := intermediate_value_Icc (by linarith : y - 1 ≤ y) hcont.continuousOn hmem
  rcases hsub with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private lemma deriv2_testFn_zero :
    deriv (deriv (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2)) 0 = 1 / 2 := by
  have heq : deriv (fun t : ℝ => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2) =
      fun x => 1 + (1 / 2 : ℝ) * Real.sin x * Real.cos x := by
    ext x
    exact deriv_testFn x
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.sin x) ((1 / 2 : ℝ) * Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).const_mul (1 / 2 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.sin x * Real.cos x)
      ((1 / 2 : ℝ) * Real.cos 0 * Real.cos 0 + (1 / 2 : ℝ) * Real.sin 0 * (-Real.sin 0)) 0 :=
    h2.mul (Real.hasDerivAt_cos 0)
  have h4 : HasDerivAt (fun x : ℝ => 1 + (1 / 2 : ℝ) * Real.sin x * Real.cos x)
      (0 + ((1 / 2 : ℝ) * Real.cos 0 * Real.cos 0 + (1 / 2 : ℝ) * Real.sin 0 * (-Real.sin 0))) 0 :=
    h1.add h3
  rw [h4.deriv]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_510530.main := by
  rintro ⟨s, hs⟩
  let f : ℝ → ℝ := fun t => t + (1 / 4 : ℝ) * (Real.sin t) ^ 2
  have hf_smooth : ContDiff ℝ 2 f := by
    have h1 : ContDiff ℝ 2 (fun t : ℝ => t) := contDiff_id
    have h2 : ContDiff ℝ 2 (fun t : ℝ => (Real.sin t) ^ 2) :=
      (Real.contDiff_sin (n := 2)).pow 2
    exact h1.add (contDiff_const.mul h2)
  have hf_bij : Function.Bijective f := testFn_bijective
  have hf_ne : ∀ x, deriv f x ≠ 0 := by
    intro x
    linarith [deriv_testFn_pos x]
  have hspec := hs f hf_smooth hf_bij hf_ne 0 1 1
  have hf0 : f 0 = 0 := by simp [f]
  have hdf0 : deriv f 0 = 1 := by
    rw [deriv_testFn]
    simp
  have hddf0 : deriv (deriv f) 0 = 1 / 2 := deriv2_testFn_zero
  rw [hf0, hdf0, hddf0] at hspec
  linarith
