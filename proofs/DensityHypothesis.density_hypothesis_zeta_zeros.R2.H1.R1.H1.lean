import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `DensityHypothesis.density_hypothesis_zeta_zeros.R2.H1.R1.H1`

Decomposes `{s | σ ≤ Re s ≤ 1, 0 < Im s ≤ 2 ^ m}` into the base rectangle `(0, 1]` plus the
disjoint dyadic blocks `(2 ^ j, 2 ^ (j + 1)]` for `j < m` using `finsum_mem_union'`, bounds any
`T ≥ 2` by `2 ^ (⌊log₂ ⌊T⌋₊⌋ + 1)`, and sums the resulting geometric series `∑_{j ≤ K} (2 ^ α) ^ j`.
-/

private lemma geom_sum_le_div {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ r ^ n / (r - 1) := by
  have hgeom : (r - 1) * ∑ j ∈ Finset.range n, r ^ j = r ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hpos : 0 < r - 1 := by linarith
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

theorem OMA.solution :
    OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1.H1 := by
  intro w σ α C₀ hα hC₀ hfin hblk
  let R : ℝ → Set ℂ := fun T => {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}
  let B : ℕ → Set ℂ := fun j =>
    {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)}
  have hfinR : ∀ T : ℝ, (R T ∩ Function.support w).Finite := fun T =>
    (hfin T).subset fun s hs => ⟨hs.1.1, hs.1.2.1, hs.1.2.2.1, hs.1.2.2.2, hs.2⟩
  have hfinB : ∀ j : ℕ, (B j ∩ Function.support w).Finite := fun j =>
    (hfinR ((2 : ℝ) ^ (j + 1))).subset fun s hs =>
      ⟨⟨hs.1.1, hs.1.2.1, lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) hs.1.2.2.1,
        hs.1.2.2.2⟩, hs.2⟩
  have hmono : ∀ T₁ T₂ : ℝ, T₁ ≤ T₂ → ∑ᶠ s ∈ R T₁, w s ≤ ∑ᶠ s ∈ R T₂, w s := by
    intro T₁ T₂ hT
    have hsub : R T₁ ⊆ R T₂ := fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans hT⟩
    have hunion : R T₂ = R T₁ ∪ (R T₂ \ R T₁) := by
      ext s
      by_cases hs : s ∈ R T₁
      · simp [hs, hsub hs]
      · simp [hs]
    have hdisj : Disjoint (R T₁) (R T₂ \ R T₁) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
    have hfinDiff : ((R T₂ \ R T₁) ∩ Function.support w).Finite :=
      (hfinR T₂).subset fun _ hs => ⟨hs.1.1, hs.2⟩
    rw [hunion, finsum_mem_union' hdisj (hfinR T₁) hfinDiff]
    exact Nat.le_add_right _ _
  have hdecomp : ∀ m : ℕ,
      ∑ᶠ s ∈ R ((2 : ℝ) ^ m), w s = (∑ᶠ s ∈ R 1, w s) + ∑ j ∈ Finset.range m, ∑ᶠ s ∈ B j, w s := by
    intro m
    induction m with
    | zero => simp [R]
    | succ m ih =>
      have hunion : R ((2 : ℝ) ^ (m + 1)) = R ((2 : ℝ) ^ m) ∪ B m := by
        ext s
        simp only [R, B, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hm : s.im ≤ (2 : ℝ) ^ m
          · exact Or.inl ⟨h1, h2, h3, hm⟩
          · exact Or.inr ⟨h1, h2, lt_of_not_ge hm, h4⟩
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
          · refine ⟨h1, h2, h3, h4.trans ?_⟩
            rw [pow_succ]
            linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
          · exact ⟨h1, h2, lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) h3, h4⟩
      have hdisj : Disjoint (R ((2 : ℝ) ^ m)) (B m) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2.2.2 h2.2.2.1
      rw [hunion, finsum_mem_union' hdisj (hfinR _) (hfinB _), ih, Finset.sum_range_succ,
        add_assoc]
  let r : ℝ := (2 : ℝ) ^ α
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hα
  have hr_sub : 0 < r - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hpow : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ α = r ^ j := fun j => by
    dsimp [r]
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (j : ℝ) α, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  let C : ℝ := (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) + C₀ * (r / (r - 1)) + 1
  have hC : 0 < C := by
    have hbase : (0 : ℝ) ≤ (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hterm : 0 < C₀ * (r / (r - 1)) := by positivity
    dsimp [C]
    linarith
  refine ⟨C, hC, fun T hT => ?_⟩
  let K : ℕ := Nat.log 2 ⌊T⌋₊
  have hfloor2 : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h2K_le : (2 : ℝ) ^ K ≤ T := by
    have h1 : 2 ^ K ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h1r : (2 : ℝ) ^ K ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast h1
    exact h1r.trans (Nat.floor_le (by linarith))
  have hT_le : T ≤ (2 : ℝ) ^ (K + 1) := by
    have h1 : ⌊T⌋₊ + 1 ≤ 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega) ⌊T⌋₊
    have h1r : (⌊T⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one T]
  have hle_nat : ∑ᶠ s ∈ R T, w s ≤
      (∑ᶠ s ∈ R 1, w s) + ∑ j ∈ Finset.range (K + 1), ∑ᶠ s ∈ B j, w s := by
    rw [← hdecomp (K + 1)]
    exact hmono T ((2 : ℝ) ^ (K + 1)) hT_le
  have hle_real : (((∑ᶠ s ∈ R T, w s) : ℕ) : ℝ) ≤
      (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) + ∑ j ∈ Finset.range (K + 1), (((∑ᶠ s ∈ B j, w s) : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  have hsum_blk : ∑ j ∈ Finset.range (K + 1), (((∑ᶠ s ∈ B j, w s) : ℕ) : ℝ) ≤
      C₀ * (r / (r - 1)) * r ^ K := by
    calc ∑ j ∈ Finset.range (K + 1), (((∑ᶠ s ∈ B j, w s) : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range (K + 1), C₀ * r ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← hpow j]
          exact hblk j
    _ = C₀ * ∑ j ∈ Finset.range (K + 1), r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * (r ^ (K + 1) / (r - 1)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_div hr1 (K + 1)) hC₀.le
    _ = C₀ * (r / (r - 1)) * r ^ K := by
          rw [pow_succ]
          ring
  have hrK_le : r ^ K ≤ T ^ α := by
    rw [← hpow K]
    exact Real.rpow_le_rpow (by positivity) h2K_le hα.le
  have h1_le : (1 : ℝ) ≤ T ^ α := Real.one_le_rpow (by linarith) hα.le
  have hbase_le : (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) ≤ (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) * T ^ α := by
    nlinarith [show (0 : ℝ) ≤ (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) from Nat.cast_nonneg _]
  have hblk_le : C₀ * (r / (r - 1)) * r ^ K ≤ C₀ * (r / (r - 1)) * T ^ α :=
    mul_le_mul_of_nonneg_left hrK_le (by positivity)
  have h1_nonneg : (0 : ℝ) ≤ T ^ α := by linarith
  calc (((∑ᶠ s ∈ R T, w s) : ℕ) : ℝ)
      ≤ (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) + C₀ * (r / (r - 1)) * r ^ K := by linarith [hle_real, hsum_blk]
  _ ≤ (((∑ᶠ s ∈ R 1, w s) : ℕ) : ℝ) * T ^ α + C₀ * (r / (r - 1)) * T ^ α + 1 * T ^ α := by linarith
  _ = C * T ^ α := by dsimp [C]; ring
