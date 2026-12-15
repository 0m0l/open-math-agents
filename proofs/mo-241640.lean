import OMAStatements.S_mo_241640

open OMA.S_mo_241640 MvPolynomial

theorem inv_form (g : Matˣ) (r a b : ℝ) (hr : 0 < r)
    (h : (g : Mat) = !![r, 0, a; 0, r, b; 0, 0, 1]) :
    ((g⁻¹ : Matˣ) : Mat) = !![r⁻¹, 0, -a / r; 0, r⁻¹, -b / r; 0, 0, 1] := by
  have hr' : r ≠ 0 := hr.ne'
  have h1 : (g : Mat) * !![r⁻¹, 0, -a / r; 0, r⁻¹, -b / r; 0, 0, 1] = 1 := by
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  calc ((g⁻¹ : Matˣ) : Mat) = ((g⁻¹ : Matˣ) : Mat) * ((g : Mat) * !![r⁻¹, 0, -a / r; 0, r⁻¹, -b / r; 0, 0, 1]) := by
        rw [h1, Matrix.mul_one]
    _ = (((g⁻¹ : Matˣ) : Mat) * (g : Mat)) * !![r⁻¹, 0, -a / r; 0, r⁻¹, -b / r; 0, 0, 1] := by
        rw [Matrix.mul_assoc]
    _ = !![r⁻¹, 0, -a / r; 0, r⁻¹, -b / r; 0, 0, 1] := by
        rw [Units.inv_mul, Matrix.one_mul]

theorem coAct_form (g : Matˣ) (r a b : ℝ) (hr : 0 < r)
    (h : (g : Mat) = !![r, 0, a; 0, r, b; 0, 0, 1]) (p : Fin 3 → ℝ) :
    coAct g p 0 = p 0 + (a * p 1 + b * p 2) / r ∧ coAct g p 1 = p 1 / r ∧ coAct g p 2 = p 2 / r := by
  have hr' : r ≠ 0 := hr.ne'
  have hi := inv_form g r a b hr h
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [coAct, coord, basisE, Fin.sum_univ_three, Matrix.mul_apply, h, hi]
    try field_simp
    try ring

theorem exists_G (r a b : ℝ) (hr : 0 < r) : ∃ g : Matˣ, IsG g ∧ (g : Mat) = !![r, 0, a; 0, r, b; 0, 0, 1] := by
  have hr' : r ≠ 0 := hr.ne'
  refine ⟨⟨!![r, 0, a; 0, r, b; 0, 0, 1], !![r⁻¹, 0, -a / r; 0, r⁻¹, -b / r; 0, 0, 1], ?_, ?_⟩,
    ⟨r, a, b, hr, rfl⟩, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

theorem scaling_limit (f : MvPolynomial (Fin 3) ℝ)
    (hf : ∀ g : Matˣ, IsG g → ∀ p : Fin 3 → ℝ, p 1 ≠ 0 → eval (coAct g p) f = eval p f)
    (p : Fin 3 → ℝ) (hp : p 1 ≠ 0) : eval p f = eval ![p 0, 0, 0] f := by
  have key : ∀ t : ℝ, 0 < t → eval ![p 0, t * p 1, t * p 2] f = eval p f := by
    intro t ht
    obtain ⟨g, hg, hgm⟩ := exists_G t⁻¹ 0 0 (inv_pos.mpr ht)
    have h := hf g hg p hp
    have hc := coAct_form g t⁻¹ 0 0 (inv_pos.mpr ht) hgm p
    have e : coAct g p = ![p 0, t * p 1, t * p 2] := by
      funext i
      fin_cases i
      · simpa using hc.1
      · simpa [div_eq_mul_inv, mul_comm] using hc.2.1
      · simpa [div_eq_mul_inv, mul_comm] using hc.2.2
    rw [e] at h
    exact h
  have hcont : Continuous fun t : ℝ => eval ![p 0, t * p 1, t * p 2] f := by
    refine (MvPolynomial.continuous_eval f).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hlim : Filter.Tendsto (fun t : ℝ => eval ![p 0, t * p 1, t * p 2] f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval ![p 0, 0 * p 1, 0 * p 2] f)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hconst : Filter.Tendsto (fun t : ℝ => eval ![p 0, t * p 1, t * p 2] f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval p f)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (key t ht).symm
  have := tendsto_nhds_unique hconst hlim
  simpa using this

theorem part1 (f : MvPolynomial (Fin 3) ℝ)
    (hf : ∀ g : Matˣ, IsG g → ∀ p : Fin 3 → ℝ, p 1 ≠ 0 → eval (coAct g p) f = eval p f) :
    ∃ c : ℝ, ∀ p : Fin 3 → ℝ, p 1 ≠ 0 → eval p f = c := by
  refine ⟨eval ![0, 1, 0] f, fun p hp => ?_⟩
  have h1 := scaling_limit f hf p hp
  have h2 : ∀ x : ℝ, eval ![x, 1, 0] f = eval ![x, 0, 0] f := by
    intro x
    have := scaling_limit f hf ![x, 1, 0] (by simp)
    simpa using this
  have h3 : ∀ x : ℝ, eval ![x, 1, 0] f = eval ![0, 1, 0] f := by
    intro x
    obtain ⟨g, hg, hgm⟩ := exists_G 1 x 0 one_pos
    have h := hf g hg ![0, 1, 0] (by simp)
    have hc := coAct_form g 1 x 0 one_pos hgm ![0, 1, 0]
    have e : coAct g ![0, 1, 0] = ![x, 1, 0] := by
      funext i
      fin_cases i
      · simpa using hc.1
      · simpa using hc.2.1
      · simpa using hc.2.2
    rw [e] at h
    exact h
  rw [h1, ← h2, h3]

theorem part2 : ∃ h : (Fin 3 → ℝ) → ℝ,
      (∀ g : Matˣ, IsG g → ∀ p : Fin 3 → ℝ, p 1 ≠ 0 → h (coAct g p) = h p) ∧
      ∀ p : Fin 3 → ℝ, p 1 ≠ 0 →
        ∃ φ : (Fin 3 → ℝ) →L[ℝ] ℝ, φ ≠ 0 ∧ HasFDerivAt h φ p := by
  refine ⟨fun p => p 2 / p 1, ?_, ?_⟩
  · rintro g ⟨r, a, b, hr, hg⟩ p hp
    have hc := coAct_form g r a b hr hg p
    simp only [hc.2.1, hc.2.2]
    have hr' : r ≠ 0 := hr.ne'
    field_simp
  · intro p hp
    have d1 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2) (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
    have d2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 1) (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
    have d3 : HasFDerivAt (fun q : Fin 3 → ℝ => (q 1)⁻¹) _ p :=
      (hasDerivAt_inv hp).comp_hasFDerivAt p d2
    have d4 := d1.mul d3
    refine ⟨_, ?_, d4⟩
    intro h0
    have := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single 2 1)) h0
    simp at this
    exact hp this

theorem OMA.solution : type_of% @OMA.S_mo_241640.main :=
  ⟨part1, part2⟩
