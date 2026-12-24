import OMAStatements.S_mo_363757

private def prismP : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

private def tileIso (idx : ℤ × ℤ × ℤ × Bool) : (Fin 3 → ℝ) ≃ᵢ (Fin 3 → ℝ) :=
  match idx with
  | (a, b, c, false) =>
    { toFun := fun x => ![x 0 + (a : ℝ), x 1 + (b : ℝ), x 2 + (c : ℝ)]
      invFun := fun x => ![x 0 - (a : ℝ), x 1 - (b : ℝ), x 2 - (c : ℝ)]
      left_inv := by
        intro x; ext i; fin_cases i <;> simp
      right_inv := by
        intro x; ext i; fin_cases i <;> simp
      isometry_toFun := by
        refine Isometry.of_dist_eq (fun x y => ?_)
        simp only [dist_pi_def]
        refine congrArg NNReal.toReal (Finset.sup_congr rfl fun i _ => NNReal.coe_injective ?_)
        fin_cases i <;> simp [coe_nndist, Real.dist_eq] }
  | (a, b, c, true) =>
    { toFun := fun x => ![1 - x 0 + (a : ℝ), 1 - x 1 + (b : ℝ), x 2 + (c : ℝ)]
      invFun := fun x => ![1 + (a : ℝ) - x 0, 1 + (b : ℝ) - x 1, x 2 - (c : ℝ)]
      left_inv := by
        intro x; ext i; fin_cases i <;> simp
      right_inv := by
        intro x; ext i; fin_cases i <;> simp <;> ring
      isometry_toFun := by
        refine Isometry.of_dist_eq (fun x y => ?_)
        simp only [dist_pi_def]
        refine congrArg NNReal.toReal (Finset.sup_congr rfl fun i _ => NNReal.coe_injective ?_)
        fin_cases i <;> simp [coe_nndist, Real.dist_eq, abs_sub_comm] }

private lemma interior_prismP_subset :
    interior prismP ⊆ {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 ∧ 0 < x 2 ∧ x 2 < 1} := by
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  rcases hx with ⟨ε, hε, hball⟩
  have hε2 : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have hmem : ∀ y : Fin 3 → ℝ, (∀ i, |y i - x i| < ε) → y ∈ prismP := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simpa [Real.dist_eq] using hy i
  have h0 := hmem ![x 0 - ε / 2, x 1, x 2] (by
    intro i; fin_cases i <;> simp [hε, hε2])
  have h1 := hmem ![x 0, x 1 - ε / 2, x 2] (by
    intro i; fin_cases i <;> simp [hε, hε2])
  have h01 := hmem ![x 0 + ε / 2, x 1, x 2] (by
    intro i; fin_cases i <;> simp [hε, hε2])
  have h2l := hmem ![x 0, x 1, x 2 - ε / 2] (by
    intro i; fin_cases i <;> simp [hε, hε2])
  have h2u := hmem ![x 0, x 1, x 2 + ε / 2] (by
    intro i; fin_cases i <;> simp [hε, hε2])
  simp [prismP] at h0 h1 h01 h2l h2u
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_363757.main := by
  refine ⟨prismP, tileIso, ?_, ?_, ?_, ?_, ?_⟩
  · -- Convex
    intro x hx y hy u v hu hv huv
    rcases hx with ⟨hx0, hx1, hx01, hx2l, hx2u⟩
    rcases hy with ⟨hy0, hy1, hy01, hy2l, hy2u⟩
    simp only [prismP, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · -- IsCompact
    have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hsub : prismP ⊆ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
      intro x hx i _
      rcases hx with ⟨hx0, hx1, hx01, hx2l, hx2u⟩
      fin_cases i <;> dsimp
      · exact ⟨hx0, by linarith⟩
      · exact ⟨hx1, by linarith⟩
      · exact ⟨hx2l, hx2u⟩
    have hclosed : IsClosed prismP := by
      have h1 : IsClosed {x : Fin 3 → ℝ | 0 ≤ x 0} :=
        isClosed_le continuous_const (continuous_apply 0)
      have h2 : IsClosed {x : Fin 3 → ℝ | 0 ≤ x 1} :=
        isClosed_le continuous_const (continuous_apply 1)
      have h3 : IsClosed {x : Fin 3 → ℝ | x 0 + x 1 ≤ 1} :=
        isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const
      have h4 : IsClosed {x : Fin 3 → ℝ | 0 ≤ x 2} :=
        isClosed_le continuous_const (continuous_apply 2)
      have h5 : IsClosed {x : Fin 3 → ℝ | x 2 ≤ 1} :=
        isClosed_le (continuous_apply 2) continuous_const
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    exact hbox.of_isClosed_subset hclosed hsub
  · -- Not centrally symmetric
    rintro ⟨c, hc⟩
    have h00 : (![0, 0, 0] : Fin 3 → ℝ) ∈ prismP := by
      simp [prismP]
    have h10 : (![1, 0, 0] : Fin 3 → ℝ) ∈ prismP := by
      simp [prismP]
    have h01 : (![0, 1, 0] : Fin 3 → ℝ) ∈ prismP := by
      simp [prismP]
    have hc00 := (hc _).mp h00
    have hc10 := (hc _).mp h10
    have hc01 := (hc _).mp h01
    simp only [prismP, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hc00 hc10 hc01
    linarith
  · -- Covers univ
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    set a := ⌊y 0⌋
    set b := ⌊y 1⌋
    set c := ⌊y 2⌋
    have ha0 : 0 ≤ y 0 - a := sub_nonneg.mpr (Int.floor_le (y 0))
    have ha1 : y 0 - a < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y 0))
    have hb0 : 0 ≤ y 1 - b := sub_nonneg.mpr (Int.floor_le (y 1))
    have hb1 : y 1 - b < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y 1))
    have hc0 : 0 ≤ y 2 - c := sub_nonneg.mpr (Int.floor_le (y 2))
    have hc1 : y 2 - c < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y 2))
    by_cases hsum : (y 0 - a) + (y 1 - b) ≤ 1
    · refine ⟨(a, b, c, false), ![y 0 - a, y 1 - b, y 2 - c], ?_, ?_⟩
      · simp only [prismP, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        exact ⟨ha0, hb0, hsum, hc0, le_of_lt hc1⟩
      · ext i; fin_cases i <;> simp [tileIso]
    · refine ⟨(a, b, c, true), ![1 - (y 0 - a), 1 - (y 1 - b), y 2 - c], ?_, ?_⟩
      · simp only [prismP, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        exact ⟨by linarith, by linarith, by linarith, hc0, le_of_lt hc1⟩
      · ext i; fin_cases i <;> simp [tileIso]
  · -- Pairwise disjoint interiors
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    change y ∈ interior ((tileIso i).toHomeomorph '' prismP) at hyi
    change y ∈ interior ((tileIso j).toHomeomorph '' prismP) at hyj
    rw [← (tileIso i).toHomeomorph.image_interior] at hyi
    rw [← (tileIso j).toHomeomorph.image_interior] at hyj
    rcases hyi with ⟨xi, hxi, rfl⟩
    rcases hyj with ⟨xj, hxj, heq⟩
    have hxi' := interior_prismP_subset hxi
    have hxj' := interior_prismP_subset hxj
    rcases i with ⟨ai, bi, ci, fi⟩
    rcases j with ⟨aj, bj, cj, fj⟩
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    have h2 := congr_fun heq 2
    have hfloor : ∀ (z : ℤ) (t : ℝ), 0 < t → t < 1 → ⌊t + (z : ℝ)⌋ = z := by
      intro z t ht0 ht1
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    cases fi <;> cases fj <;> simp [tileIso] at h0 h1 h2
    · have ha : ai = aj := by
        have hi := hfloor ai (xi 0) hxi'.1 (by linarith [hxi'.2.1, hxi'.2.2.1])
        have hj := hfloor aj (xj 0) hxj'.1 (by linarith [hxj'.2.1, hxj'.2.2.1])
        rw [← hi, ← hj, h0]
      have hb : bi = bj := by
        have hi := hfloor bi (xi 1) hxi'.2.1 (by linarith [hxi'.1, hxi'.2.2.1])
        have hj := hfloor bj (xj 1) hxj'.2.1 (by linarith [hxj'.1, hxj'.2.2.1])
        rw [← hi, ← hj, h1]
      have hc : ci = cj := by
        have hi := hfloor ci (xi 2) hxi'.2.2.2.1 hxi'.2.2.2.2
        have hj := hfloor cj (xj 2) hxj'.2.2.2.1 hxj'.2.2.2.2
        rw [← hi, ← hj, h2]
      exact hij (by rw [ha, hb, hc])
    · have ha : ai = aj := by
        have hi := hfloor ai (xi 0) hxi'.1 (by linarith [hxi'.2.1, hxi'.2.2.1])
        have hj := hfloor aj (1 - xj 0) (by linarith [hxj'.2.1, hxj'.2.2.1]) (by linarith [hxj'.1])
        rw [← hi, ← hj, h0]
      have hb : bi = bj := by
        have hi := hfloor bi (xi 1) hxi'.2.1 (by linarith [hxi'.1, hxi'.2.2.1])
        have hj := hfloor bj (1 - xj 1) (by linarith [hxj'.1, hxj'.2.2.1]) (by linarith [hxj'.2.1])
        rw [← hi, ← hj, h1]
      subst ha; subst hb
      linarith [hxi'.2.2.1, hxj'.2.2.1]
    · have ha : ai = aj := by
        have hi := hfloor ai (1 - xi 0) (by linarith [hxi'.2.1, hxi'.2.2.1]) (by linarith [hxi'.1])
        have hj := hfloor aj (xj 0) hxj'.1 (by linarith [hxj'.2.1, hxj'.2.2.1])
        rw [← hi, ← hj, h0]
      have hb : bi = bj := by
        have hi := hfloor bi (1 - xi 1) (by linarith [hxi'.1, hxi'.2.2.1]) (by linarith [hxi'.2.1])
        have hj := hfloor bj (xj 1) hxj'.2.1 (by linarith [hxj'.1, hxj'.2.2.1])
        rw [← hi, ← hj, h1]
      subst ha; subst hb
      linarith [hxi'.2.2.1, hxj'.2.2.1]
    · have ha : ai = aj := by
        have hi := hfloor ai (1 - xi 0) (by linarith [hxi'.2.1, hxi'.2.2.1]) (by linarith [hxi'.1])
        have hj := hfloor aj (1 - xj 0) (by linarith [hxj'.2.1, hxj'.2.2.1]) (by linarith [hxj'.1])
        rw [← hi, ← hj, h0]
      have hb : bi = bj := by
        have hi := hfloor bi (1 - xi 1) (by linarith [hxi'.1, hxi'.2.2.1]) (by linarith [hxi'.2.1])
        have hj := hfloor bj (1 - xj 1) (by linarith [hxj'.1, hxj'.2.2.1]) (by linarith [hxj'.2.1])
        rw [← hi, ← hj, h1]
      have hc : ci = cj := by
        have hi := hfloor ci (xi 2) hxi'.2.2.2.1 hxi'.2.2.2.2
        have hj := hfloor cj (xj 2) hxj'.2.2.2.1 hxj'.2.2.2.2
        rw [← hi, ← hj, h2]
      exact hij (by rw [ha, hb, hc])
