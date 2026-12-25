import OMAStatements.S_mo_434533

open OMA.S_mo_434533

private def lifts : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![![![1, 0], ![0, 1]], ![![0, -1], ![1, 0]],
    ![![1, 1], ![0, 1]], ![![1, 0], ![1, 1]],
    ![![0, -1], ![1, 1]], ![![1, -1], ![1, 0]]]

private theorem liftDet : ∀ k, (lifts k).det = 1 := by decide

private theorem liftMod (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (h : M.det = 1) :
    ∃ k, ∀ i j : Fin 2, (lifts k i j : ZMod 2) = M i j := by
  have finite : ∀ a b c d : ZMod 2,
      a * d - b * c = 1 → ∃ k, ∀ i j : Fin 2,
        (lifts k i j : ZMod 2) = (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> intro h
    all_goals first
      | exfalso; revert h; decide
      | refine ⟨0, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> decide
      | refine ⟨1, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> decide
      | refine ⟨2, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> decide
      | refine ⟨3, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> decide
      | refine ⟨4, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> decide
      | refine ⟨5, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> decide
  have he : (!![M 0 0, M 0 1; M 1 0, M 1 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [he] using finite (M 0 0) (M 0 1) (M 1 0) (M 1 1) (by simpa [Matrix.det_fin_two] using h)

private theorem modSum (a b c d : ℤ) :
    (a * b + c * d) % 2 = ((a % 2 * (b % 2)) % 2 + (c % 2 * (d % 2)) % 2) % 2 := by
  rw [Int.add_emod]
  simp only [← Int.mul_emod]

private theorem closedGamma (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : inGamma2 A) (hB : inGamma2 B) :
    inGamma2 (A * B) ∧
      inGamma2 (Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]) := by
  obtain ⟨ha, ha00, ha01, ha10, ha11⟩ := hA
  obtain ⟨hb, hb00, hb01, hb10, hb11⟩ := hB
  constructor
  · refine ⟨by rw [Matrix.det_mul, ha, hb, mul_one], ?_, ?_, ?_, ?_⟩
    all_goals
      rw [Matrix.mul_apply, Fin.sum_univ_two, modSum]
      norm_num [ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11]
  · refine ⟨?_, ha11, ?_, ?_, ha00⟩
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, neg_mul_neg]
      rw [mul_comm (A 1 1)]
      simpa only [Matrix.det_fin_two] using ha
    · change (-A 0 1) % 2 = 0
      omega
    · change (-A 1 0) % 2 = 0
      omega

private theorem cycleSpec (N : ℕ) (hN : 3 ≤ N) :
    let f : ℤ → ℝ := fun j => Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ))
    let lam := 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2
    (∀ j : ℤ, f (j + (N : ℤ)) = f j) ∧ f 0 = 1 ∧
      (∀ j : ℤ, cycLap f j = lam * f j) ∧ 0 < lam ∧
        lam ≤ 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  let x := Real.pi / (N : ℝ)
  have hx : 0 < x := div_pos Real.pi_pos hn
  have hxpi : x < Real.pi := by
    apply (div_lt_iff₀ hn).2
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx hxpi
  have hle := Real.sin_le hx.le
  dsimp
  refine ⟨?_, by simp, ?_, by positivity, ?_⟩
  · intro j
    push_cast
    rw [show 2 * Real.pi * ((j : ℝ) + (N : ℝ)) / (N : ℝ) =
      2 * Real.pi * (j : ℝ) / (N : ℝ) + 2 * Real.pi by field_simp]
    exact Real.cos_add_two_pi _
  · intro j
    unfold cycLap
    push_cast
    let y := 2 * Real.pi * (j : ℝ) / (N : ℝ)
    rw [show 2 * Real.pi * ((j : ℝ) + 1) / (N : ℝ) = y + 2 * x by dsimp [x, y]; ring,
      show 2 * Real.pi * ((j : ℝ) - 1) / (N : ℝ) = y - 2 * x by dsimp [x, y]; ring,
      Real.cos_add, Real.cos_sub, Real.cos_two_mul]
    change 2 * Real.cos y - (Real.cos y * (2 * Real.cos x ^ 2 - 1) -
      Real.sin y * Real.sin (2 * x)) - (Real.cos y * (2 * Real.cos x ^ 2 - 1) +
      Real.sin y * Real.sin (2 * x)) = 4 * Real.sin x ^ 2 * Real.cos y
    nlinarith [congrArg (fun t => t * Real.cos y) (Real.sin_sq_add_cos_sq x)]
  · calc
      4 * Real.sin x ^ 2 ≤ 4 * x ^ 2 := by
        gcongr
      _ = _ := by simp [x, div_pow, mul_div_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_434533.main := by
  refine ⟨⟨by unfold inGamma2; decide, by unfold inGamma2; decide,
      by unfold inGamma2; decide, by unfold inGamma2; decide, by decide, closedGamma⟩,
    ?_, by decide, cycleSpec, ?_⟩
  · intro M hM
    obtain ⟨k, hk⟩ := liftMod M hM
    exact ⟨lifts k, liftDet k, hk⟩
  · have hr : Filter.Tendsto (fun N : ℕ => Real.pi / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul (((Real.continuous_sin.tendsto 0).comp hr).pow 2)
