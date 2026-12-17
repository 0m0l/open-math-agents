import OMAStatements.S_mo_316975

open OMA.S_mo_316975

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8abfbfce30c704334a626ea10bfa4ae26697574/proofs/mo-314303.lean#L19-L22 (via LTS Wiki)
private lemma norm_lt_one_of_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x = 0) : ‖x‖ < 1 := by
  have hm : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := hx
  rw [PadicInt.ker_toZMod] at hm
  exact PadicInt.mem_nonunits.mp hm

private lemma padic2_norm_le_half_of_lt_one (z : ℚ_[2]) (hz : ‖z‖ < 1) :
    ‖z‖ ≤ (1 / 2 : ℝ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hz0 : z = 0
  · subst hz0; norm_num
  · rw [Padic.norm_eq_zpow_neg_valuation hz0] at hz ⊢
    have hlt : -z.valuation < 0 := by
      by_contra hge
      push_neg at hge
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-z.valuation) := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
      have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [h2] at hz
      linarith
    have hle : -z.valuation ≤ -1 := by omega
    calc (2 : ℝ) ^ (-z.valuation)
        ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      _ = 1 / 2 := by norm_num

private lemma padic2_dichotomy (z : ℚ_[2]) (hz : ‖z‖ ≤ 1) :
    ‖z‖ ≤ (1 / 2 : ℝ) ∨ ‖z - 1‖ ≤ (1 / 2 : ℝ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let y : ℤ_[2] := ⟨z, hz⟩
  have hmod : PadicInt.toZMod y = 0 ∨ PadicInt.toZMod y = 1 := by
    generalize PadicInt.toZMod y = m
    fin_cases m
    · left; rfl
    · right; rfl
  rcases hmod with h0 | h1
  · left
    exact padic2_norm_le_half_of_lt_one z (norm_lt_one_of_toZMod_eq_zero h0)
  · right
    have hsub : PadicInt.toZMod (y - 1) = 0 := by
      simp [map_sub, h1]
    exact padic2_norm_le_half_of_lt_one (z - 1) (norm_lt_one_of_toZMod_eq_zero hsub)

private lemma padic2_norm_sub_le_max (x y : ℚ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [sub_eq_add_neg, norm_neg] using Padic.nonarchimedean (p := 2) x (-y)

private lemma mem_box_iff (c : Fin 3 → ℚ_[2]) (hc : ∀ i, c i ≠ 0) (v : Fin 3 → ℚ_[2]) :
    v ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c ↔ ∀ i, ‖v i‖ ≤ ‖c i‖ := by
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]
      calc ‖x i * c i‖ = ‖x i‖ * ‖c i‖ := norm_mul _ _
        _ ≤ 1 * ‖c i‖ := mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)
        _ = ‖c i‖ := one_mul _
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro hv
    refine ⟨fun i => v i / c i, fun i => ?_, ?_⟩
    · rw [norm_div, div_le_one (norm_pos_iff.mpr (hc i))]
      exact hv i
    · ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [div_mul_cancel₀ _ (hc i)]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316975.main) := by
  intro hmain
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hmain 2 ℚ_[2] 3 (by norm_num)
  let e : Module.Basis (Fin 3) ℚ_[2] (Fin 3 → ℚ_[2]) := Pi.basisFun ℚ_[2] (Fin 3)
  let c : Fin 3 → ℚ_[2] := ![4, (1 / 2 : ℚ_[2]), (1 / 2 : ℚ_[2])]
  let c' : Fin 3 → ℚ_[2] := ![2, 2, (1 / 4 : ℚ_[2])]
  let X : Set (Fin 3 → ℚ_[2]) := box e 1
  let Y : Set (Fin 3 → ℚ_[2]) := box e c
  let Y' : Set (Fin 3 → ℚ_[2]) := box e c'
  have hc : ∀ i, c i ≠ 0 := by intro i; fin_cases i <;> norm_num [c]
  have hc' : ∀ i, c' i ≠ 0 := by intro i; fin_cases i <;> norm_num [c']
  have hn2 : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
    have h2 : (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) := by norm_num
    rw [h2, Padic.norm_p]; norm_num
  have hn4 : ‖(4 : ℚ_[2])‖ = 1 / 4 := by
    have : (4 : ℚ_[2]) = 2 * 2 := by norm_num
    rw [this, norm_mul, hn2]; norm_num
  have hnhalf : ‖(1 / 2 : ℚ_[2])‖ = 2 := by
    rw [one_div, norm_inv, hn2]; norm_num
  have hnquarter : ‖(1 / 4 : ℚ_[2])‖ = 4 := by
    rw [one_div, norm_inv, hn4]; norm_num
  have hST_XY : SameType X Y := by
    refine ⟨e, c, hc, rfl, rfl, 1, one_ne_zero, ?_⟩
    have hprod : (∏ i : Fin 3, c i) = 1 := by
      simp [Fin.prod_univ_three, c]; norm_num
    simp [hprod]
  have hST_XX : SameType X X := by
    refine ⟨e, 1, fun _ => one_ne_zero, rfl, rfl, 1, one_ne_zero, ?_⟩
    simp
  have hST_XY' : SameType X Y' := by
    refine ⟨e, c', hc', rfl, rfl, 1, one_ne_zero, ?_⟩
    have hprod : (∏ i : Fin 3, c' i) = 1 := by
      simp [Fin.prod_univ_three, c']; norm_num
    simp [hprod]
  have hdist : ∃ r : ℝ, SqDist X Y r ∧ SqDist X Y' r := by
    have hc0 : ‖c 0‖ = 1 / 4 := hn4
    have hc1 : ‖c 1‖ = 2 := hnhalf
    have hc2 : ‖c 2‖ = 2 := hnhalf
    have hc'0 : ‖c' 0‖ = 1 / 2 := hn2
    have hc'1 : ‖c' 1‖ = 1 / 2 := hn2
    have hc'2 : ‖c' 2‖ = 4 := hnquarter
    refine ⟨6 * (Real.log 2) ^ 2, ?_, ?_⟩
    · refine ⟨e, c, hc, rfl, rfl, ?_⟩
      simp only [Fin.sum_univ_three]
      rw [hc0, hc1, hc2]
      have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; norm_num
      rw [hlog4]
      norm_num
      ring
    · refine ⟨e, c', hc', rfl, rfl, ?_⟩
      simp only [Fin.sum_univ_three]
      rw [hc'0, hc'1, hc'2]
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hloghalf, hlog4]
      norm_num
      ring
  obtain ⟨g, a, b, ha, hb, hX, hY⟩ := h X Y X Y' hST_XY hST_XX hST_XY' hdist
  let M : Matrix (Fin 3) (Fin 3) ℚ_[2] := (g : Matrix (Fin 3) (Fin 3) ℚ_[2])
  let Minv : Matrix (Fin 3) (Fin 3) ℚ_[2] := ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ_[2]) : Matrix (Fin 3) (Fin 3) ℚ_[2])
  have hMinv : Minv * M = 1 := by
    change ((g⁻¹ * g : Matrix.SpecialLinearGroup (Fin 3) ℚ_[2]) : Matrix (Fin 3) (Fin 3) ℚ_[2]) = 1
    simp
  have hM_inj : Function.Injective M.mulVec := by
    intro v₁ v₂ hv
    have := congr_arg Minv.mulVec hv
    simpa [Matrix.mulVec_mulVec, hMinv] using this
  let hfun : (Fin 3 → ℚ_[2]) →ₗ[ℚ_[2]] (Fin 3 → ℚ_[2]) := a⁻¹ • M.mulVecLin
  have hh_inj : Function.Injective hfun := by
    intro v₁ v₂ hv
    have hv' : a⁻¹ • M.mulVec v₁ = a⁻¹ • M.mulVec v₂ := hv
    have hM' : M.mulVec v₁ = M.mulVec v₂ := smul_right_injective (Fin 3 → ℚ_[2]) (inv_ne_zero ha) hv'
    exact hM_inj hM'
  have hhX : hfun '' X = X := by
    ext w
    simp only [Set.mem_image, hfun, LinearMap.smul_apply, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv1 : M.mulVec v ∈ M.mulVec '' X := ⟨v, hv, rfl⟩
      rw [hX] at hv1
      rcases hv1 with ⟨v', hv', hv'eq⟩
      rw [← hv'eq, inv_smul_smul₀ ha]
      exact hv'
    · intro hw
      have hw1 : a • w ∈ (fun v => a • v) '' X := ⟨w, hw, rfl⟩
      rw [← hX] at hw1
      rcases hw1 with ⟨v, hv, hveq⟩
      refine ⟨v, hv, ?_⟩
      rw [hveq, inv_smul_smul₀ ha]
  let u : ℚ_[2] := a⁻¹ * b
  have hu_ne : u ≠ 0 := mul_ne_zero (inv_ne_zero ha) hb
  have hhY : hfun '' Y = (fun v => u • v) '' Y' := by
    ext w
    simp only [Set.mem_image, hfun, LinearMap.smul_apply, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv1 : M.mulVec v ∈ M.mulVec '' Y := ⟨v, hv, rfl⟩
      rw [hY] at hv1
      rcases hv1 with ⟨v', hv', hv'eq⟩
      refine ⟨v', hv', ?_⟩
      rw [← hv'eq, smul_smul]
    · rintro ⟨v', hv', rfl⟩
      have hv1 : b • v' ∈ (fun v => b • v) '' Y' := ⟨v', hv', rfl⟩
      rw [← hY] at hv1
      rcases hv1 with ⟨v, hv, hveq⟩
      refine ⟨v, hv, ?_⟩
      rw [hveq, smul_smul]
  have hX_iff : ∀ v, v ∈ X ↔ ∀ i, ‖v i‖ ≤ 1 := by
    intro v
    simpa [X, e] using mem_box_iff 1 (fun _ => one_ne_zero) v
  have hY_iff : ∀ v, v ∈ Y ↔ ∀ i, ‖v i‖ ≤ ‖c i‖ := fun v => mem_box_iff c hc v
  have huY'_iff : ∀ w, w ∈ (fun v => u • v) '' Y' ↔ ∀ i, ‖w i‖ ≤ ‖u * c' i‖ := by
    intro w
    constructor
    · rintro ⟨v, hv, rfl⟩ i
      have hv' := (mem_box_iff c' hc' v).mp hv i
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hv' (norm_nonneg u)
    · intro hw
      refine ⟨u⁻¹ • w, (mem_box_iff c' hc' (u⁻¹ • w)).mpr (fun i => ?_), smul_inv_smul₀ hu_ne w⟩
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hu_ne)]
      simpa [norm_mul] using hw i
  have h_scale_inv : ∀ (m : ℚ_[2]), m ≠ 0 → ∀ v, (∀ i, ‖(hfun v) i‖ ≤ ‖m‖) ↔ (∀ i, ‖v i‖ ≤ ‖m‖) := by
    intro m hm v
    have hiff : ∀ w : Fin 3 → ℚ_[2], (∀ i, ‖w i‖ ≤ ‖m‖) ↔ m⁻¹ • w ∈ X := by
      intro w
      rw [hX_iff]
      constructor
      · intro hw i
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
        rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hm), mul_one]
        exact hw i
      · intro hw i
        have := hw i
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv] at this
        rwa [inv_mul_le_iff₀ (norm_pos_iff.mpr hm), mul_one] at this
    rw [hiff (hfun v), hiff v, ← map_smul]
    constructor
    · intro hmem
      rw [← hhX] at hmem
      rcases hmem with ⟨v', hv', hv'eq⟩
      rwa [← hh_inj hv'eq]
    · intro hmem
      rw [← hhX]
      exact ⟨m⁻¹ • v, hmem, rfl⟩
  -- Step 1: 1/2 ≤ ‖u‖
  have hu_ge : (1 / 2 : ℝ) ≤ ‖u‖ := by
    let v₀ : Fin 3 → ℚ_[2] := ![0, (1 / 2 : ℚ_[2]), 0]
    have hv₀Y : v₀ ∈ Y := by
      rw [hY_iff]
      intro i
      fin_cases i
      · change ‖(0 : ℚ_[2])‖ ≤ _; rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
      · change ‖(0 : ℚ_[2])‖ ≤ _; rw [norm_zero]; exact norm_nonneg _
    have hhv₀ : hfun v₀ ∈ (fun v => u • v) '' Y' := by
      rw [← hhY]; exact ⟨v₀, hv₀Y, rfl⟩
    rw [huY'_iff] at hhv₀
    have hbound : ∀ i, ‖(hfun v₀) i‖ ≤ ‖u * (1 / 4 : ℚ_[2])‖ := by
      intro i
      have h1 := hhv₀ i
      have hc'le : ‖c' i‖ ≤ ‖(1 / 4 : ℚ_[2])‖ := by
        fin_cases i
        · change ‖(2 : ℚ_[2])‖ ≤ _; rw [hn2, hnquarter]; norm_num
        · change ‖(2 : ℚ_[2])‖ ≤ _; rw [hn2, hnquarter]; norm_num
        · exact le_rfl
      calc ‖(hfun v₀) i‖ ≤ ‖u * c' i‖ := h1
        _ = ‖u‖ * ‖c' i‖ := norm_mul _ _
        _ ≤ ‖u‖ * ‖(1 / 4 : ℚ_[2])‖ := mul_le_mul_of_nonneg_left hc'le (norm_nonneg u)
        _ = ‖u * (1 / 4 : ℚ_[2])‖ := (norm_mul _ _).symm
    have h4u : u * (1 / 4 : ℚ_[2]) ≠ 0 := mul_ne_zero hu_ne (by norm_num)
    rw [h_scale_inv (u * (1 / 4 : ℚ_[2])) h4u v₀] at hbound
    have h1 := hbound 1
    have hv01 : v₀ 1 = (1 / 2 : ℚ_[2]) := rfl
    rw [hv01, hnhalf, norm_mul, hnquarter] at h1
    linarith
  -- Step 2: ‖u‖ ≤ 1/2
  have hu_le : ‖u‖ ≤ (1 / 2 : ℝ) := by
    let w₀ : Fin 3 → ℚ_[2] := u • ![0, 0, (1 / 4 : ℚ_[2])]
    have hw₀ : w₀ ∈ (fun v => u • v) '' Y' := by
      refine ⟨![0, 0, (1 / 4 : ℚ_[2])], (mem_box_iff c' hc' _).mpr ?_, rfl⟩
      intro i
      fin_cases i
      · change ‖(0 : ℚ_[2])‖ ≤ _; rw [norm_zero]; exact norm_nonneg _
      · change ‖(0 : ℚ_[2])‖ ≤ _; rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    rw [← hhY] at hw₀
    rcases hw₀ with ⟨v₁, hv₁Y, hv₁eq⟩
    rw [hY_iff] at hv₁Y
    have hbound : ∀ i, ‖v₁ i‖ ≤ ‖(1 / 2 : ℚ_[2])‖ := by
      intro i
      have h1 := hv₁Y i
      have hcle : ‖c i‖ ≤ ‖(1 / 2 : ℚ_[2])‖ := by
        fin_cases i
        · change ‖(4 : ℚ_[2])‖ ≤ _; rw [hn4, hnhalf]; norm_num
        · exact le_rfl
        · exact le_rfl
      exact le_trans h1 hcle
    rw [← h_scale_inv (1 / 2 : ℚ_[2]) (by norm_num) v₁, hv₁eq] at hbound
    have h2 := hbound 2
    have hw02 : w₀ 2 = u * (1 / 4 : ℚ_[2]) := rfl
    rw [hw02, norm_mul, hnhalf, hnquarter] at h2
    linarith
  have hu_norm : ‖u‖ = 1 / 2 := le_antisymm hu_le hu_ge
  -- Step 3: Consider w 0, w 1, w 2
  let w : Fin 3 → (Fin 3 → ℚ_[2]) :=
    ![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  have hw_bound : ∀ k : Fin 3,
      ‖(hfun (w k)) 0‖ ≤ 1 / 8 ∧ ‖(hfun (w k)) 1‖ ≤ 1 / 8 ∧ ‖(hfun (w k)) 2‖ ≤ 1 := by
    intro k
    have hmem : (1 / 2 : ℚ_[2]) • w k ∈ Y := by
      rw [hY_iff]
      intro i
      fin_cases k <;> fin_cases i <;>
        dsimp [w, c] <;>
        first | (rw [mul_zero, norm_zero]; exact norm_nonneg _) | rw [mul_one]
    have hhmem : hfun ((1 / 2 : ℚ_[2]) • w k) ∈ (fun v => u • v) '' Y' := by
      rw [← hhY]; exact ⟨_, hmem, rfl⟩
    rw [huY'_iff] at hhmem
    have hstep : ∀ i, 2 * ‖(hfun (w k)) i‖ ≤ 1 / 2 * ‖c' i‖ := by
      intro i
      have hi := hhmem i
      rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hnhalf, norm_mul, hu_norm] at hi
      exact hi
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hstep 0; have hc0 : c' 0 = 2 := rfl; rw [hc0, hn2] at h0; linarith
    · have h1 := hstep 1; have hc1 : c' 1 = 2 := rfl; rw [hc1, hn2] at h1; linarith
    · have h2 := hstep 2; have hc2 : c' 2 = 1 / 4 := rfl; rw [hc2, hnquarter] at h2; linarith
  have hcontra : ∃ i j : Fin 3, i ≠ j ∧ ∀ l : Fin 3, ‖(hfun (w i - w j)) l‖ ≤ 1 / 2 := by
    have hclose : ∀ i j : Fin 3,
        (‖(hfun (w i)) 2‖ ≤ 1 / 2 ∧ ‖(hfun (w j)) 2‖ ≤ 1 / 2) ∨
        (‖(hfun (w i)) 2 - 1‖ ≤ 1 / 2 ∧ ‖(hfun (w j)) 2 - 1‖ ≤ 1 / 2) →
        ∀ l : Fin 3, ‖(hfun (w i - w j)) l‖ ≤ 1 / 2 := by
      intro i j hij l
      rw [map_sub, Pi.sub_apply]
      fin_cases l
      · change ‖(hfun (w i)) 0 - (hfun (w j)) 0‖ ≤ 1 / 2
        calc ‖(hfun (w i)) 0 - (hfun (w j)) 0‖
            ≤ max ‖(hfun (w i)) 0‖ ‖(hfun (w j)) 0‖ := padic2_norm_sub_le_max _ _
          _ ≤ 1 / 8 := max_le (hw_bound i).1 (hw_bound j).1
          _ ≤ 1 / 2 := by norm_num
      · change ‖(hfun (w i)) 1 - (hfun (w j)) 1‖ ≤ 1 / 2
        calc ‖(hfun (w i)) 1 - (hfun (w j)) 1‖
            ≤ max ‖(hfun (w i)) 1‖ ‖(hfun (w j)) 1‖ := padic2_norm_sub_le_max _ _
          _ ≤ 1 / 8 := max_le (hw_bound i).2.1 (hw_bound j).2.1
          _ ≤ 1 / 2 := by norm_num
      · change ‖(hfun (w i)) 2 - (hfun (w j)) 2‖ ≤ 1 / 2
        rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · calc ‖(hfun (w i)) 2 - (hfun (w j)) 2‖
              ≤ max ‖(hfun (w i)) 2‖ ‖(hfun (w j)) 2‖ := padic2_norm_sub_le_max _ _
            _ ≤ 1 / 2 := max_le hi hj
        · have heq : (hfun (w i)) 2 - (hfun (w j)) 2 =
              ((hfun (w i)) 2 - 1) - ((hfun (w j)) 2 - 1) := by ring
          rw [heq]
          calc ‖((hfun (w i)) 2 - 1) - ((hfun (w j)) 2 - 1)‖
              ≤ max ‖(hfun (w i)) 2 - 1‖ ‖(hfun (w j)) 2 - 1‖ := padic2_norm_sub_le_max _ _
            _ ≤ 1 / 2 := max_le hi hj
    rcases padic2_dichotomy ((hfun (w 0)) 2) (hw_bound 0).2.2 with h0a | h0b <;>
      rcases padic2_dichotomy ((hfun (w 1)) 2) (hw_bound 1).2.2 with h1a | h1b <;>
      rcases padic2_dichotomy ((hfun (w 2)) 2) (hw_bound 2).2.2 with h2a | h2b
    · exact ⟨0, 1, by decide, hclose 0 1 (Or.inl ⟨h0a, h1a⟩)⟩
    · exact ⟨0, 1, by decide, hclose 0 1 (Or.inl ⟨h0a, h1a⟩)⟩
    · exact ⟨0, 2, by decide, hclose 0 2 (Or.inl ⟨h0a, h2a⟩)⟩
    · exact ⟨1, 2, by decide, hclose 1 2 (Or.inr ⟨h1b, h2b⟩)⟩
    · exact ⟨1, 2, by decide, hclose 1 2 (Or.inl ⟨h1a, h2a⟩)⟩
    · exact ⟨0, 2, by decide, hclose 0 2 (Or.inr ⟨h0b, h2b⟩)⟩
    · exact ⟨0, 1, by decide, hclose 0 1 (Or.inr ⟨h0b, h1b⟩)⟩
    · exact ⟨0, 1, by decide, hclose 0 1 (Or.inr ⟨h0b, h1b⟩)⟩
  rcases hcontra with ⟨i, j, hij, hle⟩
  have hle' : ∀ l : Fin 3, ‖(hfun (w i - w j)) l‖ ≤ ‖(2 : ℚ_[2])‖ := by
    intro l; rw [hn2]; exact hle l
  rw [h_scale_inv 2 (by norm_num) (w i - w j)] at hle'
  have hw_diff : ∀ a b : Fin 3, a ≠ b → ∃ l : Fin 3, ‖(w a - w b) l‖ = 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact ⟨1, by simp [w]⟩
    · exact ⟨2, by simp [w]⟩
    · exact ⟨1, by simp [w]⟩
    · exact ⟨1, by simp [w]⟩
    · exact ⟨2, by simp [w]⟩
    · exact ⟨1, by simp [w]⟩
  rcases hw_diff i j hij with ⟨l, hl⟩
  have hl2 := hle' l
  rw [hl, hn2] at hl2
  linarith
