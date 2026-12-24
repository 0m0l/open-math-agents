import OMAStatements.S_mo_300686

namespace OMA.S_mo_300686_Proof

open OMA.S_mo_300686

private abbrev G := GL2Qp 2

private lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

/-! ### Section 1: Two distinct smooth complex characters `χ₁ ≠ χ₂` of `ℚ_2ˣ` -/

private noncomputable def normHom : ℚ_[2]ˣ →* ℂˣ where
  toFun a := Units.mk0 ((‖(a : ℚ_[2])‖ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero))
  map_one' := by
    ext
    simp
  map_mul' a b := by
    ext
    simp [Complex.ofReal_mul]

private lemma norm_eq_one_iff_between (a : ℚ_[2]ˣ) :
    ‖(a : ℚ_[2])‖ = 1 ↔ (2 : ℝ)⁻¹ < ‖(a : ℚ_[2])‖ ∧ ‖(a : ℚ_[2])‖ < 2 := by
  constructor
  · intro h
    rw [h]
    norm_num
  · rintro ⟨h1, h2⟩
    have hv := Padic.norm_eq_zpow_neg_valuation a.ne_zero
    rw [hv] at h1 h2 ⊢
    simp only [Nat.cast_ofNat] at h1 h2 ⊢
    have hlt1 : (-1 : ℤ) < -(a : ℚ_[2]).valuation := by
      have : ((2 : ℝ) ^ (-1 : ℤ)) < (2 : ℝ) ^ (-(a : ℚ_[2]).valuation) := by
        simpa using h1
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    have hlt2 : -(a : ℚ_[2]).valuation < (1 : ℤ) := by
      have : (2 : ℝ) ^ (-(a : ℚ_[2]).valuation) < (2 : ℝ) ^ (1 : ℤ) := by
        simpa using h2
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    have hzero : -(a : ℚ_[2]).valuation = 0 := by omega
    rw [hzero, zpow_zero]

private lemma isOpen_normHom_ker : IsOpen (normHom.ker : Set ℚ_[2]ˣ) := by
  have hset : (normHom.ker : Set ℚ_[2]ˣ) =
      (fun a : ℚ_[2]ˣ => ‖(a : ℚ_[2])‖) ⁻¹' Set.Ioi ((2 : ℝ)⁻¹) ∩
      (fun a : ℚ_[2]ˣ => ‖(a : ℚ_[2])‖) ⁻¹' Set.Iio (2 : ℝ) := by
    ext a
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ioi, Set.mem_Iio, ← norm_eq_one_iff_between]
    constructor
    · intro h
      have hv : ((‖(a : ℚ_[2])‖ : ℝ) : ℂ) = 1 := congrArg Units.val h
      exact Complex.ofReal_injective (by simpa using hv)
    · intro h
      ext
      simp [normHom, h]
  rw [hset]
  have hcont : Continuous (fun a : ℚ_[2]ˣ => ‖(a : ℚ_[2])‖) :=
    continuous_norm.comp Units.continuous_val
  exact (isOpen_Ioi.preimage hcont).inter (isOpen_Iio.preimage hcont)

private noncomputable def χ₁ : SmoothChar 2 where
  toFun := normHom
  isOpen_ker := isOpen_normHom_ker

private noncomputable def invNormHom : ℚ_[2]ˣ →* ℂˣ where
  toFun a := (normHom a)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

private noncomputable def χ₂ : SmoothChar 2 where
  toFun := invNormHom
  isOpen_ker := by
    have hker : (invNormHom.ker : Set ℚ_[2]ˣ) = (normHom.ker : Set ℚ_[2]ˣ) := by
      ext a
      simp [invNormHom, inv_eq_one]
    rw [hker]
    exact isOpen_normHom_ker

private lemma chi1_val (a : ℚ_[2]ˣ) : (χ₁.toFun a : ℂ) = (‖(a : ℚ_[2])‖ : ℝ) := rfl

private lemma chi2_val (a : ℚ_[2]ˣ) : (χ₂.toFun a : ℂ) = ((‖(a : ℚ_[2])‖ : ℝ) : ℂ)⁻¹ := by
  change ((normHom a)⁻¹ : ℂˣ).val = _
  rw [Units.val_inv_eq_inv_val]
  rfl

private lemma chi1_ne_chi2 : χ₁ ≠ χ₂ := by
  intro h
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  let u2 : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) h2ne
  have heq : (χ₁.toFun u2 : ℂ) = (χ₂.toFun u2 : ℂ) := by rw [h]
  rw [chi1_val, chi2_val] at heq
  have hn : ‖(u2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := norm_two_padic
  rw [hn] at heq
  norm_num at heq

/-! ### Section 2: Principal congruence subgroups `Kn n` of `GL₂(ℚ_2)` -/

private def inKn (n : ℕ) (g : G) : Prop :=
  ∀ i j : Fin 2, ‖g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ ≤ (2 : ℝ)⁻¹ ^ n

private lemma padic_norm_le_pow_iff_lt (x : ℚ_[2]) {n : ℕ} (hn : 1 ≤ n) :
    ‖x‖ ≤ (2 : ℝ)⁻¹ ^ n ↔ ‖x‖ < (2 : ℝ)⁻¹ ^ (n - 1) := by
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero]
    constructor
    · intro _; positivity
    · intro _; positivity
  · rw [Padic.norm_eq_zpow_neg_valuation hx]
    simp only [Nat.cast_ofNat]
    have hpow : ∀ k : ℕ, ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ) ^ (-(k : ℤ)) := by
      intro k
      rw [inv_pow, ← zpow_natCast, zpow_neg]
    rw [hpow n, hpow (n - 1)]
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2),
        zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    omega

private lemma inKn_one (n : ℕ) : inKn n 1 := by
  intro i j
  simp only [Units.val_one, sub_self, norm_zero]
  positivity

private lemma inKn_mono {m n : ℕ} (h : m ≤ n) {g : G} (hg : inKn n g) : inKn m g := by
  intro i j
  exact (hg i j).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) h)

private lemma padic_norm_eq_one_of_sub_one {x : ℚ_[2]} {n : ℕ} (hn : 1 ≤ n)
    (hx : ‖x - 1‖ ≤ (2 : ℝ)⁻¹ ^ n) : ‖x‖ = 1 := by
  have hlt : ‖x - 1‖ < ‖(1 : ℚ_[2])‖ := by
    rw [norm_one]
    exact hx.trans_lt (pow_lt_one₀ (by positivity) (by norm_num) (by omega))
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := (1 : ℚ_[2]))
    (ne_of_lt hlt)
  simp only [sub_add_cancel, norm_one] at h
  rw [h, max_eq_right (le_of_lt (by simpa using hlt))]

private lemma inKn_entry_norm_le_one {n : ℕ} (hn : 1 ≤ n) {g : G} (hg : inKn n g)
    (i j : Fin 2) : ‖g.1 i j‖ ≤ 1 := by
  have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  by_cases hij : i = j
  · subst hij
    have h1 : ‖g.1 i i - 1‖ ≤ (2 : ℝ)⁻¹ ^ n := by simpa using hg i i
    rw [padic_norm_eq_one_of_sub_one hn h1]
  · have h0 : (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j = 0 := Matrix.one_apply_ne hij
    have h1 := hg i j
    rw [h0, sub_zero] at h1
    exact h1.trans hpow

private lemma inKn_mul {n : ℕ} (hn : 1 ≤ n) {g h : G} (hg : inKn n g) (hh : inKn n h) :
    inKn n (g * h) := by
  intro i j
  have hdiff : (g * h).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j =
      ((g.1 i 0 - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i 0) * h.1 0 j +
       (g.1 i 1 - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i 1) * h.1 1 j) +
      (h.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j) := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring
  rw [hdiff]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hh i j))
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul (hg i 0) (inKn_entry_norm_le_one hn hh 0 j) (norm_nonneg _)
      (by positivity)).trans (by simp)
  · rw [norm_mul]
    exact (mul_le_mul (hg i 1) (inKn_entry_norm_le_one hn hh 1 j) (norm_nonneg _)
      (by positivity)).trans (by simp)

private lemma inKn_det_sub_one {n : ℕ} (hn : 1 ≤ n) {g : G} (hg : inKn n g) :
    ‖g.1.det - 1‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hdet : g.1.det - 1 =
      (g.1 0 0 - 1) * g.1 1 1 + (g.1 1 1 - 1) + (-(g.1 0 1 * g.1 1 0)) := by
    rw [Matrix.det_fin_two]
    ring
  rw [hdet]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have h00 : ‖g.1 0 0 - 1‖ ≤ (2 : ℝ)⁻¹ ^ n := by simpa using hg 0 0
      exact (mul_le_mul h00 (inKn_entry_norm_le_one hn hg 1 1) (norm_nonneg _)
        (by positivity)).trans (by simp)
    · simpa using hg 1 1
  · rw [norm_neg, norm_mul]
    have h01 : ‖g.1 0 1‖ ≤ (2 : ℝ)⁻¹ ^ n := by simpa using hg 0 1
    have h10 : ‖g.1 1 0‖ ≤ (2 : ℝ)⁻¹ ^ n := by simpa using hg 1 0
    exact (mul_le_mul h01 (h10.trans hpow) (norm_nonneg _) (by positivity)).trans (by simp)

private lemma inKn_det_norm {n : ℕ} (hn : 1 ≤ n) {g : G} (hg : inKn n g) : ‖g.1.det‖ = 1 :=
  padic_norm_eq_one_of_sub_one hn (inKn_det_sub_one hn hg)

private lemma gl2_inv_entry (g : G) :
    g⁻¹.1 = (g.1.det)⁻¹ • !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  have hdet : g.1.det ≠ 0 := by
    intro h0
    have h1 : (g.1 * g⁻¹.1).det = 1 := by simp
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  let B : Matrix (Fin 2) (Fin 2) ℚ_[2] :=
    (g.1.det)⁻¹ • !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0]
  have h1 : g.1 * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    · rw [← sub_eq_add_neg]
      exact inv_mul_cancel₀ (by simpa [Matrix.det_fin_two] using hdet)
    · right; ring
    · right; ring
    · have h : -(g.1 1 0 * g.1 0 1) + g.1 1 1 * g.1 0 0 =
          g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by ring
      rw [h]
      exact inv_mul_cancel₀ (by simpa [Matrix.det_fin_two] using hdet)
  have hleft : g⁻¹.1 * g.1 = 1 := by
    change (g⁻¹ * g).1 = 1
    simp
  calc
    g⁻¹.1 = g⁻¹.1 * 1 := (Matrix.mul_one _).symm
    _ = g⁻¹.1 * (g.1 * B) := by rw [h1]
    _ = (g⁻¹.1 * g.1) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [hleft, Matrix.one_mul]

private lemma inKn_inv {n : ℕ} (hn : 1 ≤ n) {g : G} (hg : inKn n g) : inKn n g⁻¹ := by
  have hdet1 : ‖g.1.det‖ = 1 := inKn_det_norm hn hg
  have hdetSub : ‖g.1.det - 1‖ ≤ (2 : ℝ)⁻¹ ^ n := inKn_det_sub_one hn hg
  have hinv := gl2_inv_entry g
  have hdetne : g.1.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdet1; exact zero_ne_one hdet1
  intro i j
  rw [hinv]
  fin_cases i <;> fin_cases j
  · change ‖(g.1.det)⁻¹ * g.1 1 1 - 1‖ ≤ (2 : ℝ)⁻¹ ^ n
    have hval : (g.1.det)⁻¹ * g.1 1 1 - 1 = (g.1.det)⁻¹ * ((g.1 1 1 - 1) + -(g.1.det - 1)) := by
      field_simp [hdetne]; ring
    rw [hval, norm_mul, norm_inv, hdet1, inv_one, one_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simpa using hg 1 1
    · rw [norm_neg]; exact hdetSub
  · change ‖(g.1.det)⁻¹ * (-g.1 0 1) - 0‖ ≤ (2 : ℝ)⁻¹ ^ n
    rw [sub_zero, norm_mul, norm_inv, hdet1, inv_one, one_mul, norm_neg]
    simpa using hg 0 1
  · change ‖(g.1.det)⁻¹ * (-g.1 1 0) - 0‖ ≤ (2 : ℝ)⁻¹ ^ n
    rw [sub_zero, norm_mul, norm_inv, hdet1, inv_one, one_mul, norm_neg]
    simpa using hg 1 0
  · change ‖(g.1.det)⁻¹ * g.1 0 0 - 1‖ ≤ (2 : ℝ)⁻¹ ^ n
    have hval : (g.1.det)⁻¹ * g.1 0 0 - 1 = (g.1.det)⁻¹ * ((g.1 0 0 - 1) + -(g.1.det - 1)) := by
      field_simp [hdetne]; ring
    rw [hval, norm_mul, norm_inv, hdet1, inv_one, one_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simpa using hg 0 0
    · rw [norm_neg]; exact hdetSub

private def KnSubgroup (n : ℕ) (hn : 1 ≤ n) : Subgroup G where
  carrier := { g | inKn n g }
  mul_mem' := inKn_mul hn
  one_mem' := inKn_one n
  inv_mem' := inKn_inv hn

private lemma isOpen_Kn (n : ℕ) (hn : 1 ≤ n) : IsOpen (KnSubgroup n hn : Set G) := by
  have hset : (KnSubgroup n hn : Set G) =
      ⋂ (i : Fin 2) (j : Fin 2),
        (fun g : G => ‖g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖) ⁻¹'
          Set.Iio ((2 : ℝ)⁻¹ ^ (n - 1)) := by
    ext g
    simp only [SetLike.mem_coe, KnSubgroup, Subgroup.mem_mk, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iio, inKn]
    constructor
    · intro h i j
      exact (padic_norm_le_pow_iff_lt _ hn).mp (h i j)
    · intro h i j
      exact (padic_norm_le_pow_iff_lt _ hn).mpr (h i j)
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have hcont : Continuous (fun g : G => ‖g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖) := by
    have h1 : Continuous (fun g : G => g.1) := Units.continuous_val
    have h2 : Continuous (fun g : G => g.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp h1)
    exact continuous_norm.comp (h2.sub continuous_const)
  exact isOpen_Iio.preimage hcont

private lemma exists_Kn_le_of_isOpen {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ g, inKn n g → g ∈ U := by
  have h1 : (1 : G) ∈ (U : Set G) := U.one_mem
  have hnhds : (U : Set G) ∈ nhds (1 : G) := hU.mem_nhds h1
  have hind : Topology.IsInducing (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℚ_[2])) :=
    Units.isInducing_embedProduct
  rw [hind.nhds_eq_comap] at hnhds
  rcases Filter.mem_comap.mp hnhds with ⟨V, hV, hVU⟩
  rw [Units.embedProduct_apply, Units.val_one, inv_one, Units.val_one,
      nhds_prod_eq, Filter.mem_prod_iff] at hV
  rcases hV with ⟨V₁, hV₁, V₂, hV₂, hV12⟩
  have hball_of_nhds : ∀ W ∈ nhds (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]),
      ∃ ε : ℝ, 0 < ε ∧ ∀ M : Matrix (Fin 2) (Fin 2) ℚ_[2],
        (∀ i j, ‖M i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < ε) → M ∈ W := by
    intro W hW
    let W' : Set (Fin 2 → Fin 2 → ℚ_[2]) := W
    have hW' : W' ∈ nhds (fun i j => (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j) := hW
    rw [nhds_pi, Filter.mem_pi'] at hW'
    rcases hW' with ⟨_I, t, ht, htsub⟩
    have hrow : ∀ i : Fin 2, ∃ ε : ℝ, 0 < ε ∧ ∀ r : Fin 2 → ℚ_[2],
        (∀ j, ‖r j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < ε) → r ∈ t i := by
      intro i
      have hti := ht i
      rw [nhds_pi, Filter.mem_pi'] at hti
      rcases hti with ⟨_J, s, hs, hssub⟩
      have hentry : ∀ j : Fin 2, ∃ ε : ℝ, 0 < ε ∧
          Metric.ball ((1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j) ε ⊆ s j := fun j =>
        Metric.mem_nhds_iff.mp (hs j)
      choose εs hεs_pos hεs_sub using hentry
      refine ⟨min (εs 0) (εs 1), lt_min (hεs_pos 0) (hεs_pos 1), fun r hr => hssub fun j _ => ?_⟩
      apply hεs_sub j
      rw [Metric.mem_ball, dist_eq_norm]
      fin_cases j
      · exact (hr 0).trans_le (min_le_left _ _)
      · exact (hr 1).trans_le (min_le_right _ _)
    choose εr hεr_pos hεr_sub using hrow
    refine ⟨min (εr 0) (εr 1), lt_min (hεr_pos 0) (hεr_pos 1), fun M hM => htsub fun i _ => ?_⟩
    apply hεr_sub i
    intro j
    fin_cases i
    · exact (hM 0 j).trans_le (min_le_left _ _)
    · exact (hM 1 j).trans_le (min_le_right _ _)
  rcases hball_of_nhds V₁ hV₁ with ⟨ε₁, hε₁, hball₁⟩
  have hV₂' : MulOpposite.op ⁻¹' V₂ ∈ nhds (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hV₂
  rcases hball_of_nhds _ hV₂' with ⟨ε₂, hε₂, hball₂⟩
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have htend : Filter.Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹ ^ n)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
  refine ⟨max N 1, le_max_right N 1, fun g hg => ?_⟩
  have hpow_lt : (2 : ℝ)⁻¹ ^ max N 1 < ε := by
    have h := hN (max N 1) (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hg' : inKn (max N 1) g⁻¹ := inKn_inv (le_max_right N 1) hg
  apply hVU
  apply hV12
  refine ⟨hball₁ g.1 fun i j => (hg i j).trans_lt (hpow_lt.trans_le (min_le_left _ _)),
          hball₂ g⁻¹.1 fun i j => (hg' i j).trans_lt (hpow_lt.trans_le (min_le_right _ _))⟩

/-! ### Section 3: Explicit elementary matrices and p-adic congruence helpers -/

private noncomputable def lowMat (x : ℚ_[2]) : G where
  val := !![1, 0; x, 1]
  inv := !![1, 0; -x, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def highMat (y : ℚ_[2]) : G where
  val := !![0, 1; 1, 2 * y]
  inv := !![-(2 * y), 1; 1, 0]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def weylMat : G where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def a0Mat : G where
  val := !![(2 : ℚ_[2]), 0; 0, 1]
  inv := !![(2 : ℚ_[2])⁻¹, 0; 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def diagMat (a d : ℚ_[2]ˣ) : G := borelMat 2 a d 0

private noncomputable def scalarMat (z : ℚ_[2]ˣ) : G := borelMat 2 z z 0

private lemma lowMat_mul (x y : ℚ_[2]) : lowMat x * lowMat y = lowMat (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma lowMat_inKn {n : ℕ} {x : ℚ_[2]} (hx : ‖x‖ ≤ (2 : ℝ)⁻¹ ^ n) :
    inKn n (lowMat x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowMat]
  simpa [inv_pow] using hx

private lemma lowMat_eq_of_norm_sub {n : ℕ} {f : G → ℂ}
    (hf : ∀ g k, inKn n k → f (g * k) = f g) {x y : ℚ_[2]}
    (hxy : ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n) : f (lowMat x) = f (lowMat y) := by
  have h : lowMat x = lowMat y * lowMat (x - y) := by
    rw [lowMat_mul, add_sub_cancel]
  rw [h]
  exact hf (lowMat y) (lowMat (x - y)) (lowMat_inKn hxy)

private lemma highMat_eq_of_norm_sub {n : ℕ} (hn : 1 ≤ n) {f : G → ℂ}
    (hf : ∀ g k, inKn n k → f (g * k) = f g) {x y : ℚ_[2]}
    (hxy : ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ (n - 1)) : f (highMat x) = f (highMat y) := by
  let k : G := borelMat 2 1 1 (2 * (x - y))
  have hmul : highMat x = highMat y * k := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [highMat, k, borelMat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hk : inKn n k := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [k, borelMat]
    rw [norm_two_padic, ← inv_pow]
    have hpow : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) = (2 : ℝ)⁻¹ ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left hxy (by positivity)
  rw [hmul]
  exact hf (highMat y) k hk

private lemma padic_norm_natCast_sub_of_mod_eq {k a b : ℕ}
    (h : (a : ZMod (2 ^ k)) = (b : ZMod (2 ^ k))) :
    ‖(a : ℚ_[2]) - (b : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ k := by
  have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h
  rcases hdvd with ⟨q, hq⟩
  have hcast : (a : ℚ_[2]) - (b : ℚ_[2]) = (2 : ℚ_[2]) ^ k * (q : ℚ_[2]) := by
    have hq' : ((a : ℤ) - (b : ℤ) : ℚ_[2]) = (((2 ^ k : ℕ) : ℤ) * q : ℚ_[2]) := by
      exact_mod_cast hq
    push_cast at hq'
    exact hq'
  rw [hcast, norm_mul, norm_pow, norm_two_padic]
  have hqle : ‖(q : ℚ_[2])‖ ≤ 1 := Padic.norm_int_le_one q
  exact (mul_le_mul_of_nonneg_left hqle (by positivity)).trans (by simp)

private lemma padic_norm_int_sub_toZModPow (k : ℕ) (s : ℤ_[2]) :
    ‖(s : ℚ_[2]) - ((PadicInt.toZModPow k s).val : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ k := by
  let m : ℕ := (PadicInt.toZModPow k s).val
  have hker : s - (m : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow] at hker
  have hnorm : ‖s - (m : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (s - (m : ℤ_[2])) k).mpr hker
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow] at hnorm
  have hcoe : ((s - (m : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) = (s : ℚ_[2]) - (m : ℚ_[2]) := by
    push_cast; rfl
  rw [PadicInt.norm_def, hcoe] at hnorm
  exact hnorm

private lemma padic_norm_nat_le_one (a : ℕ) : ‖(a : ℚ_[2])‖ ≤ 1 := by
  simpa using (Padic.norm_int_le_one (p := 2) (a : ℤ))

private lemma padic_norm_odd_eq_one {a : ℕ} (ha : a % 2 = 1) : ‖(a : ℚ_[2])‖ = 1 := by
  have h1 : (a : ℚ_[2]) = (2 : ℚ_[2]) * ((a / 2 : ℕ) : ℚ_[2]) + 1 := by
    have hnat : a = 2 * (a / 2) + 1 := by omega
    exact_mod_cast hnat
  rw [h1]
  have hlt : ‖(2 : ℚ_[2]) * ((a / 2 : ℕ) : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
    rw [norm_mul, norm_two_padic, norm_one]
    have hle := padic_norm_nat_le_one (a / 2)
    linarith
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
  rw [h, max_eq_right (le_of_lt hlt), norm_one]

/-! ### Section 4: The finite-sum functional `lambdaN` and its well-defined limit `Λ` -/

private noncomputable def lambdaN (n : ℕ) (f : G → ℂ) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ *
    ((∑ x : ZMod (2 ^ n), f (lowMat (x.val : ℚ_[2]))) +
     (∑ y : ZMod (2 ^ (n - 1)), f (highMat (y.val : ℚ_[2]))))

private def IsRightKnInv (n : ℕ) (f : G → ℂ) : Prop :=
  ∀ g k, inKn n k → f (g * k) = f g

private lemma sum_zmod_eq_range (m : ℕ) [NeZero m] (F : ℕ → ℂ) :
    (∑ x : ZMod m, F x.val) = ∑ i ∈ Finset.range m, F i := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_bij (fun (x : ZMod m) _ => ⟨x.val, x.val_lt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ h => ZMod.val_injective m (congrArg Fin.val h))
    (fun i _ => ⟨(i.val : ZMod m), Finset.mem_univ _, by
      ext; exact ZMod.val_natCast_of_lt i.isLt⟩)
    (fun _ _ => rfl)

private lemma sum_zmod_double (k : ℕ) (F : ℕ → ℂ)
    (hF : ∀ a b : ℕ, (a : ZMod (2 ^ k)) = (b : ZMod (2 ^ k)) → F a = F b) :
    (∑ x : ZMod (2 ^ (k + 1)), F x.val) = 2 * ∑ x : ZMod (2 ^ k), F x.val := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [sum_zmod_eq_range (2 ^ (k + 1)),
      sum_zmod_eq_range (2 ^ k),
      hpow, Finset.sum_range_add, two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  apply hF
  rw [Nat.cast_add, ZMod.natCast_self, zero_add]

private lemma lambdaN_succ {n : ℕ} (hn : 1 ≤ n) {f : G → ℂ} (hf : IsRightKnInv n f) :
    lambdaN (n + 1) f = lambdaN n f := by
  unfold lambdaN
  have h1 : (∑ x : ZMod (2 ^ (n + 1)), f (lowMat (x.val : ℚ_[2]))) =
      2 * ∑ x : ZMod (2 ^ n), f (lowMat (x.val : ℚ_[2])) :=
    sum_zmod_double n (fun a => f (lowMat (a : ℚ_[2]))) fun a b hab =>
      lowMat_eq_of_norm_sub hf (padic_norm_natCast_sub_of_mod_eq hab)
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  have h2 : (∑ y : ZMod (2 ^ (n + 1 - 1)), f (highMat (y.val : ℚ_[2]))) =
      2 * ∑ y : ZMod (2 ^ (n - 1)), f (highMat (y.val : ℚ_[2])) := by
    rw [hsub]
    exact sum_zmod_double (n - 1) (fun a => f (highMat (a : ℚ_[2]))) fun a b hab =>
      highMat_eq_of_norm_sub hn hf (padic_norm_natCast_sub_of_mod_eq hab)
  rw [h1, h2]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [h2ne]
  ring

private lemma lambdaN_eq_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {f : G → ℂ}
    (hf : IsRightKnInv n f) : lambdaN m f = lambdaN n f := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [lambdaN_succ (hn.trans hnk) (fun g u hu => hf g u (inKn_mono hnk hu)), ih]

private lemma exists_Kn_inv {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    ∃ n : ℕ, 1 ≤ n ∧ IsRightKnInv n f := by
  rcases hf.2 with ⟨U, hUo, hU⟩
  rcases exists_Kn_le_of_isOpen hUo with ⟨n, hn, hKn⟩
  exact ⟨n, hn, fun g k hk => hU g k (hKn k hk)⟩

private noncomputable def Λ (f : G → ℂ) (hf : f ∈ ParabolicInd 2 χ₁ χ₂) : ℂ :=
  lambdaN (Classical.choose (exists_Kn_inv hf)) f

private lemma Λ_eq_lambdaN {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂)
    {n : ℕ} (hn : 1 ≤ n) (hinv : IsRightKnInv n f) : Λ f hf = lambdaN n f := by
  unfold Λ
  set m := Classical.choose (exists_Kn_inv hf)
  have hm : 1 ≤ m ∧ IsRightKnInv m f := Classical.choose_spec (exists_Kn_inv hf)
  have hmax1 := lambdaN_eq_of_le hm.1 (le_max_left m n) hm.2
  have hmax2 := lambdaN_eq_of_le hn (le_max_right m n) hinv
  exact hmax1.symm.trans hmax2

private lemma Λ_add {f₁ f₂ : G → ℂ}
    (hf₁ : f₁ ∈ ParabolicInd 2 χ₁ χ₂) (hf₂ : f₂ ∈ ParabolicInd 2 χ₁ χ₂) :
    Λ (f₁ + f₂) (Submodule.add_mem _ hf₁ hf₂) = Λ f₁ hf₁ + Λ f₂ hf₂ := by
  rcases exists_Kn_inv hf₁ with ⟨n₁, hn₁, hinv₁⟩
  rcases exists_Kn_inv hf₂ with ⟨n₂, hn₂, hinv₂⟩
  set N := max n₁ n₂
  have hN : 1 ≤ N := hn₁.trans (le_max_left n₁ n₂)
  have h1 : IsRightKnInv N f₁ := fun g k hk => hinv₁ g k (inKn_mono (le_max_left n₁ n₂) hk)
  have h2 : IsRightKnInv N f₂ := fun g k hk => hinv₂ g k (inKn_mono (le_max_right n₁ n₂) hk)
  have h12 : IsRightKnInv N (f₁ + f₂) := fun g k hk => by
    simp [Pi.add_apply, h1 g k hk, h2 g k hk]
  rw [Λ_eq_lambdaN _ hN h12, Λ_eq_lambdaN _ hN h1, Λ_eq_lambdaN _ hN h2]
  unfold lambdaN
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  ring

private lemma Λ_smul (c : ℂ) {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    Λ (c • f) (Submodule.smul_mem _ c hf) = c * Λ f hf := by
  rcases exists_Kn_inv hf with ⟨n, hn, hinv⟩
  have hcf : IsRightKnInv n (c • f) := fun g k hk => by
    simp [Pi.smul_apply, hinv g k hk]
  rw [Λ_eq_lambdaN _ hn hcf, Λ_eq_lambdaN _ hn hinv]
  unfold lambdaN
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma rightAction_mem (g : G) (f : G → ℂ) (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    (fun x => f (x * g)) ∈ ParabolicInd 2 χ₁ χ₂ := by
  rcases hf with ⟨hborel, U, hUo, hU⟩
  refine ⟨fun a d u x => ?_, ?_⟩
  · dsimp only
    rw [mul_assoc]
    exact hborel a d u (x * g)
  · let V : Subgroup G :=
      { carrier := { v | g⁻¹ * v * g ∈ U }
        mul_mem' := fun {v₁ v₂} hv₁ hv₂ => by
          have h : g⁻¹ * (v₁ * v₂) * g = (g⁻¹ * v₁ * g) * (g⁻¹ * v₂ * g) := by group
          change g⁻¹ * (v₁ * v₂) * g ∈ U
          rw [h]
          exact U.mul_mem hv₁ hv₂
        one_mem' := by simp [U.one_mem]
        inv_mem' := fun {v} hv => by
          have h : g⁻¹ * v⁻¹ * g = (g⁻¹ * v * g)⁻¹ := by group
          change g⁻¹ * v⁻¹ * g ∈ U
          rw [h]
          exact U.inv_mem hv }
    refine ⟨V, ?_, fun x v hv => ?_⟩
    · have hcont : Continuous (fun v : G => g⁻¹ * v * g) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact hUo.preimage hcont
    · dsimp only
      have hmul : x * v * g = (x * g) * (g⁻¹ * v * g) := by group
      rw [hmul]
      exact hU (x * g) (g⁻¹ * v * g) hv

/-! ### Section 5: Invariance of `Λ` under Bruhat generators -/

private lemma sum_zmod_split_parity {n : ℕ} (hn : 1 ≤ n) (F : ZMod (2 ^ n) → ℂ) :
    (∑ x : ZMod (2 ^ n), F x) =
      (∑ y : ZMod (2 ^ (n - 1)), F ((2 * y.val : ℕ) : ZMod (2 ^ n))) +
      (∑ x ∈ (Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => x.val % 2 = 1), F x) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : ZMod (2 ^ n) => x.val % 2 = 0)]
  have hodd : (Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => ¬ x.val % 2 = 0) =
      (Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => x.val % 2 = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hodd]
  congr 1
  symm
  refine Finset.sum_bij (fun (y : ZMod (2 ^ (n - 1))) _ => ((2 * y.val : ℕ) : ZMod (2 ^ n)))
    ?_ ?_ ?_ ?_
  · intro y _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : 2 * y.val < 2 ^ n := by
      have hy : y.val < 2 ^ (n - 1) := y.val_lt
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      omega
    rw [ZMod.val_natCast_of_lt hlt]
    omega
  · intro y₁ _ y₂ _ heq
    have hlt1 : 2 * y₁.val < 2 ^ n := by
      have hy : y₁.val < 2 ^ (n - 1) := y₁.val_lt
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      omega
    have hlt2 : 2 * y₂.val < 2 ^ n := by
      have hy : y₂.val < 2 ^ (n - 1) := y₂.val_lt
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hy : y₁.val = y₂.val := by omega
    exact ZMod.val_injective _ hy
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hlt : x.val / 2 < 2 ^ (n - 1) := by
      have hxlt : x.val < 2 ^ n := x.val_lt
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      omega
    refine ⟨((x.val / 2 : ℕ) : ZMod (2 ^ (n - 1))), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt hlt]
    have h2 : 2 * (x.val / 2) = x.val := by omega
    rw [h2, ZMod.natCast_zmod_val]
  · intro _ _
    rfl

private lemma isUnit_zmod_pow_two_of_odd {n : ℕ} {x : ZMod (2 ^ n)} (hx : x.val % 2 = 1) :
    IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  have hcop : Nat.Coprime x.val 2 := by
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hx
  exact hcop.pow_right n

private lemma odd_of_isUnit_zmod_pow_two {n : ℕ} (hn : 1 ≤ n) {x : ZMod (2 ^ n)}
    (hu : IsUnit x) : x.val % 2 = 1 := by
  have hcop : Nat.Coprime x.val (2 ^ n) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hu
  by_contra hne
  have hev : x.val % 2 = 0 := by omega
  have h2dvd : 2 ∣ x.val := Nat.dvd_of_mod_eq_zero hev
  have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h2gcd : 2 ∣ Nat.gcd x.val (2 ^ n) := Nat.dvd_gcd h2dvd h2pow
  rw [hcop.gcd_eq_one] at h2gcd
  omega

private lemma zmod_inv_eq_unit_inv {m : ℕ} (u : (ZMod m)ˣ) :
    (u : ZMod m)⁻¹ = (u⁻¹ : (ZMod m)ˣ) := by
  calc
    (u : ZMod m)⁻¹ = (u : ZMod m)⁻¹ * ((u : ZMod m) * (u⁻¹ : (ZMod m)ˣ)) := by simp
    _ = ((u : ZMod m)⁻¹ * (u : ZMod m)) * (u⁻¹ : (ZMod m)ˣ) := (mul_assoc _ _ _).symm
    _ = (u⁻¹ : (ZMod m)ˣ) := by rw [ZMod.inv_mul_of_unit _ (Units.isUnit u), one_mul]

private lemma isUnit_inv_zmod {m : ℕ} {x : ZMod m} (hu : IsUnit x) : IsUnit x⁻¹ := by
  rcases hu with ⟨u, rfl⟩
  rw [zmod_inv_eq_unit_inv]
  exact Units.isUnit u⁻¹

private lemma sum_lowMat_weyl {n : ℕ} (hn : 1 ≤ n) {f : G → ℂ}
    (hf : f ∈ ParabolicInd 2 χ₁ χ₂) (hinv : IsRightKnInv n f) :
    (∑ x : ZMod (2 ^ n), f (lowMat (x.val : ℚ_[2]) * weylMat)) =
      (∑ y : ZMod (2 ^ (n - 1)), f (highMat (y.val : ℚ_[2]))) +
      (∑ x ∈ (Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => x.val % 2 = 1),
        f (lowMat (x.val : ℚ_[2]))) := by
  rw [sum_zmod_split_parity hn]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hlt : 2 * y.val < 2 ^ n := by
      have hy : y.val < 2 ^ (n - 1) := y.val_lt
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      omega
    rw [ZMod.val_natCast_of_lt hlt]
    have hmul : lowMat (((2 * y.val : ℕ) : ℚ_[2])) * weylMat = highMat (y.val : ℚ_[2]) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowMat, highMat, weylMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul]
  · refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact odd_of_isUnit_zmod_pow_two hn (isUnit_inv_zmod (isUnit_zmod_pow_two_of_odd hx))
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      rcases isUnit_zmod_pow_two_of_odd hx₁ with ⟨u₁, rfl⟩
      rcases isUnit_zmod_pow_two_of_odd hx₂ with ⟨u₂, rfl⟩
      rw [zmod_inv_eq_unit_inv u₁, zmod_inv_eq_unit_inv u₂] at heq
      have hu : u₁⁻¹ = u₂⁻¹ := Units.ext heq
      rw [inv_inj.mp hu]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases isUnit_zmod_pow_two_of_odd hx with ⟨u, rfl⟩
      have huinv : IsUnit ((u : ZMod (2 ^ n))⁻¹) := isUnit_inv_zmod (Units.isUnit u)
      have hodd : ((u : ZMod (2 ^ n))⁻¹).val % 2 = 1 := odd_of_isUnit_zmod_pow_two hn huinv
      refine ⟨(u : ZMod (2 ^ n))⁻¹, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hodd, ?_⟩
      rw [zmod_inv_eq_unit_inv u, zmod_inv_eq_unit_inv u⁻¹, inv_inv]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hnorm : ‖(x.val : ℚ_[2])‖ = 1 := padic_norm_odd_eq_one hx
      have hne : (x.val : ℚ_[2]) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
      let ux : ℚ_[2]ˣ := Units.mk0 (x.val : ℚ_[2]) hne
      have hmul : lowMat (x.val : ℚ_[2]) * weylMat =
          borelMat 2 (-ux⁻¹) ux 1 * lowMat ((ux⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [lowMat, weylMat, borelMat, ux, Matrix.mul_apply, Fin.sum_univ_two,
            -ZMod.natCast_val]
        exact (mul_inv_cancel₀ hne).symm
      rw [hmul, hf.1 (-ux⁻¹) ux 1 (lowMat ((ux⁻¹ : ℚ_[2]ˣ) : ℚ_[2]))]
      have hchi : (χ₁.toFun (-ux⁻¹) : ℂ) * (χ₂.toFun ux : ℂ) = 1 := by
        rw [chi1_val, chi2_val]
        simp only [Units.val_neg, Units.val_inv_eq_inv_val, norm_neg, norm_inv, ux,
          Units.val_mk0, hnorm, inv_one, Complex.ofReal_one, mul_one]
      rw [hchi, one_mul]
      apply lowMat_eq_of_norm_sub hinv
      have hunit : IsUnit x := isUnit_zmod_pow_two_of_odd hx
      have hprod : ((x.val * (x⁻¹).val : ℕ) : ZMod (2 ^ n)) = ((1 : ℕ) : ZMod (2 ^ n)) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact ZMod.mul_inv_of_unit x hunit
      have hsub := padic_norm_natCast_sub_of_mod_eq hprod
      have heq : ((ux⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) - ((x⁻¹).val : ℚ_[2]) =
          -((x.val : ℚ_[2])⁻¹ * (((x.val * (x⁻¹).val : ℕ) : ℚ_[2]) - ((1 : ℕ) : ℚ_[2]))) := by
        simp only [ux, Units.val_inv_eq_inv_val, Units.val_mk0, Nat.cast_mul, Nat.cast_one]
        field_simp [hne]
        ring
      rw [heq, norm_neg, norm_mul, norm_inv, hnorm, inv_one, one_mul]
      exact hsub

private lemma Λ_right_weyl {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    Λ (fun x => f (x * weylMat)) (rightAction_mem weylMat f hf) = Λ f hf := by
  rcases exists_Kn_inv hf with ⟨n, hn, hinv⟩
  have hinvW : IsRightKnInv n (fun x => f (x * weylMat)) := by
    intro g k hk
    dsimp only
    have hmul : g * k * weylMat = (g * weylMat) * (weylMat * k * weylMat) := by
      have hw2 : weylMat * weylMat = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [weylMat, Matrix.mul_apply, Fin.sum_univ_two]
      calc
        g * k * weylMat = g * (weylMat * weylMat) * k * weylMat := by rw [hw2, mul_one]
        _ = (g * weylMat) * (weylMat * k * weylMat) := by group
    rw [hmul]
    apply hinv
    intro i j
    have hconj : (weylMat * k * weylMat).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j =
        k.1 (1 - i) (1 - j) - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) (1 - i) (1 - j) := by
      fin_cases i <;> fin_cases j <;>
        simp [weylMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hconj]
    exact hk (1 - i) (1 - j)
  rw [Λ_eq_lambdaN _ hn hinvW, Λ_eq_lambdaN _ hn hinv]
  unfold lambdaN
  congr 1
  rw [sum_lowMat_weyl hn hf hinv]
  have hhigh : (∑ y : ZMod (2 ^ (n - 1)), f (highMat (y.val : ℚ_[2]) * weylMat)) =
      ∑ y : ZMod (2 ^ (n - 1)), f (lowMat (((2 * y.val : ℕ) : ZMod (2 ^ n)).val : ℚ_[2])) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hlt : 2 * y.val < 2 ^ n := by
      have hy : y.val < 2 ^ (n - 1) := y.val_lt
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      omega
    rw [ZMod.val_natCast_of_lt hlt]
    have hm : highMat (y.val : ℚ_[2]) * weylMat = lowMat ((2 * y.val : ℕ) : ℚ_[2]) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [highMat, weylMat, lowMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm]
  rw [hhigh, sum_zmod_split_parity hn (fun x => f (lowMat (x.val : ℚ_[2])))]
  ring

private lemma Λ_right_scalar (z : ℚ_[2]ˣ) {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    Λ (fun x => f (x * scalarMat z)) (rightAction_mem (scalarMat z) f hf) = Λ f hf := by
  have heq : (fun x => f (x * scalarMat z)) = f := by
    ext x
    have hcomm : x * scalarMat z = borelMat 2 z z 0 * x := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [scalarMat, borelMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hcomm, hf.1 z z 0 x, chi1_val, chi2_val]
    have hnz : ((‖(z : ℚ_[2])‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)
    rw [mul_inv_cancel₀ hnz, one_mul]
  congr 1

private lemma Λ_right_diagUnit (a d : ℚ_[2]ˣ) (ha : ‖(a : ℚ_[2])‖ = 1) (hd : ‖(d : ℚ_[2])‖ = 1)
    {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    Λ (fun x => f (x * diagMat a d)) (rightAction_mem (diagMat a d) f hf) = Λ f hf := by
  rcases exists_Kn_inv hf with ⟨n, hn, hinv⟩
  have hinvD : IsRightKnInv n (fun x => f (x * diagMat a d)) := by
    intro g k hk
    dsimp only
    have hmul : g * k * diagMat a d = (g * diagMat a d) * ((diagMat a d)⁻¹ * k * diagMat a d) := by
      group
    rw [hmul]
    apply hinv
    intro i j
    fin_cases i <;> fin_cases j
    · have h : ((diagMat a d)⁻¹ * k * diagMat a d).1 0 0 - 1 = k.1 0 0 - 1 := by
        simp [diagMat, borelMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        field_simp [a.ne_zero]
      change ‖((diagMat a d)⁻¹ * k * diagMat a d).1 0 0 - 1‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [h]; exact hk 0 0
    · have h : ((diagMat a d)⁻¹ * k * diagMat a d).1 0 1 =
          (a⁻¹ : ℚ_[2]) * k.1 0 1 * (d : ℚ_[2]) := by
        simp [diagMat, borelMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change ‖((diagMat a d)⁻¹ * k * diagMat a d).1 0 1 - 0‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [sub_zero, h, norm_mul, norm_mul, norm_inv, ha, hd,
        inv_one, one_mul, mul_one]
      simpa using hk 0 1
    · have h : ((diagMat a d)⁻¹ * k * diagMat a d).1 1 0 =
          (d⁻¹ : ℚ_[2]) * k.1 1 0 * (a : ℚ_[2]) := by
        simp [diagMat, borelMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change ‖((diagMat a d)⁻¹ * k * diagMat a d).1 1 0 - 0‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [sub_zero, h, norm_mul, norm_mul, norm_inv, ha, hd,
        inv_one, one_mul, mul_one]
      simpa using hk 1 0
    · have h : ((diagMat a d)⁻¹ * k * diagMat a d).1 1 1 - 1 = k.1 1 1 - 1 := by
        simp [diagMat, borelMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        field_simp [d.ne_zero]
      change ‖((diagMat a d)⁻¹ * k * diagMat a d).1 1 1 - 1‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [h]; exact hk 1 1
  rw [Λ_eq_lambdaN _ hn hinvD, Λ_eq_lambdaN _ hn hinv]
  unfold lambdaN
  congr 1
  have had_le : ‖(a : ℚ_[2]) * (d : ℚ_[2])⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, ha, hd]; norm_num
  have hda_le : ‖(d : ℚ_[2]) * (a : ℚ_[2])⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, ha, hd]; norm_num
  let r1 : ℤ_[2] := ⟨(a : ℚ_[2]) * (d : ℚ_[2])⁻¹, had_le⟩
  let r2 : ℤ_[2] := ⟨(d : ℚ_[2]) * (a : ℚ_[2])⁻¹, hda_le⟩
  have hr12 : r1 * r2 = 1 := by
    apply Subtype.ext
    change ((a : ℚ_[2]) * (d : ℚ_[2])⁻¹) * ((d : ℚ_[2]) * (a : ℚ_[2])⁻¹) = 1
    field_simp [a.ne_zero, d.ne_zero]
  let u1 : (ZMod (2 ^ n))ˣ :=
    ⟨PadicInt.toZModPow n r1, PadicInt.toZModPow n r2,
      by rw [← map_mul, hr12, map_one], by rw [← map_mul, mul_comm, hr12, map_one]⟩
  let u2 : (ZMod (2 ^ (n - 1)))ˣ :=
    ⟨PadicInt.toZModPow (n - 1) r2, PadicInt.toZModPow (n - 1) r1,
      by rw [← map_mul, mul_comm, hr12, map_one], by rw [← map_mul, hr12, map_one]⟩
  congr 1
  · refine Finset.sum_bij (fun x _ => x * (u1 : ZMod (2 ^ n))) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by simpa using congrArg (· * (u1⁻¹ : ZMod (2 ^ n))) h)
      (fun y _ => ⟨y * (u1⁻¹ : ZMod (2 ^ n)), Finset.mem_univ _, by simp [mul_assoc]⟩)
      (fun x _ => ?_)
    dsimp only
    have hmul : lowMat (x.val : ℚ_[2]) * diagMat a d =
        borelMat 2 a d 0 * lowMat ((x.val : ℚ_[2]) * ((a : ℚ_[2]) * (d : ℚ_[2])⁻¹)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lowMat, diagMat, borelMat, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.natCast_val]
      field_simp [d.ne_zero]
    rw [hmul, hf.1 a d 0 _, chi1_val, chi2_val, ha, hd]
    simp only [Complex.ofReal_one, inv_one, mul_one, one_mul]
    apply lowMat_eq_of_norm_sub hinv
    have hsub1 := padic_norm_int_sub_toZModPow n r1
    have hmod : ((x.val * (u1 : ZMod (2 ^ n)).val : ℕ) : ZMod (2 ^ n)) =
        (((x * (u1 : ZMod (2 ^ n))).val : ℕ) : ZMod (2 ^ n)) := by
      push_cast; simp
    have hsub2 := padic_norm_natCast_sub_of_mod_eq hmod
    have hsplit : (x.val : ℚ_[2]) * (r1 : ℚ_[2]) - ((x * (u1 : ZMod (2 ^ n))).val : ℚ_[2]) =
        (x.val : ℚ_[2]) * ((r1 : ℚ_[2]) - ((u1 : ZMod (2 ^ n)).val : ℚ_[2])) +
        (((x.val * (u1 : ZMod (2 ^ n)).val : ℕ) : ℚ_[2]) -
          ((x * (u1 : ZMod (2 ^ n))).val : ℚ_[2])) := by
      push_cast; ring
    change ‖(x.val : ℚ_[2]) * (r1 : ℚ_[2]) - ((x * (u1 : ZMod (2 ^ n))).val : ℚ_[2])‖ ≤ _
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hsub2)
    rw [norm_mul]
    exact (mul_le_mul (padic_norm_nat_le_one x.val) hsub1 (norm_nonneg _) zero_le_one).trans
      (by simp)
  · refine Finset.sum_bij (fun y _ => y * (u2 : ZMod (2 ^ (n - 1)))) (fun _ _ => Finset.mem_univ _)
      (fun y₁ _ y₂ _ h => by simpa using congrArg (· * (u2⁻¹ : ZMod (2 ^ (n - 1)))) h)
      (fun z _ => ⟨z * (u2⁻¹ : ZMod (2 ^ (n - 1))), Finset.mem_univ _, by simp [mul_assoc]⟩)
      (fun y _ => ?_)
    dsimp only
    have hmul : highMat (y.val : ℚ_[2]) * diagMat a d =
        borelMat 2 d a 0 * highMat ((y.val : ℚ_[2]) * ((d : ℚ_[2]) * (a : ℚ_[2])⁻¹)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [highMat, diagMat, borelMat, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.natCast_val]
      field_simp [a.ne_zero]
    rw [hmul, hf.1 d a 0 _, chi1_val, chi2_val, ha, hd]
    simp only [Complex.ofReal_one, inv_one, mul_one, one_mul]
    apply highMat_eq_of_norm_sub hn hinv
    have hsub1 := padic_norm_int_sub_toZModPow (n - 1) r2
    have hmod : ((y.val * (u2 : ZMod (2 ^ (n - 1))).val : ℕ) : ZMod (2 ^ (n - 1))) =
        (((y * (u2 : ZMod (2 ^ (n - 1)))).val : ℕ) : ZMod (2 ^ (n - 1))) := by
      push_cast; simp
    have hsub2 := padic_norm_natCast_sub_of_mod_eq hmod
    have hsplit : (y.val : ℚ_[2]) * (r2 : ℚ_[2]) - ((y * (u2 : ZMod (2 ^ (n - 1)))).val : ℚ_[2]) =
        (y.val : ℚ_[2]) * ((r2 : ℚ_[2]) - ((u2 : ZMod (2 ^ (n - 1))).val : ℚ_[2])) +
        (((y.val * (u2 : ZMod (2 ^ (n - 1))).val : ℕ) : ℚ_[2]) -
          ((y * (u2 : ZMod (2 ^ (n - 1)))).val : ℚ_[2])) := by
      push_cast; ring
    change ‖(y.val : ℚ_[2]) * (r2 : ℚ_[2]) - ((y * (u2 : ZMod (2 ^ (n - 1)))).val : ℚ_[2])‖ ≤ _
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hsub2)
    rw [norm_mul]
    exact (mul_le_mul (padic_norm_nat_le_one y.val) hsub1 (norm_nonneg _) zero_le_one).trans
      (by simp)

private lemma Λ_right_a0 {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    Λ (fun x => f (x * a0Mat)) (rightAction_mem a0Mat f hf) = Λ f hf := by
  rcases exists_Kn_inv hf with ⟨n, hn, hinv⟩
  have hinvA : IsRightKnInv (n + 1) (fun x => f (x * a0Mat)) := by
    intro g k hk
    dsimp only
    have hmul : g * k * a0Mat = (g * a0Mat) * (a0Mat⁻¹ * k * a0Mat) := by group
    rw [hmul]
    apply hinv
    intro i j
    fin_cases i <;> fin_cases j
    · have h : (a0Mat⁻¹ * k * a0Mat).1 0 0 - 1 = k.1 0 0 - 1 := by
        simp [a0Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        have h2 : (2 : ℚ_[2])⁻¹ * k.1 0 0 * 2 = ((2 : ℚ_[2])⁻¹ * 2) * k.1 0 0 := by ring
        rw [h2, inv_mul_cancel₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), one_mul]
      change ‖(a0Mat⁻¹ * k * a0Mat).1 0 0 - 1‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [h]; exact (inKn_mono (Nat.le_succ n) hk) 0 0
    · have h : (a0Mat⁻¹ * k * a0Mat).1 0 1 = (2 : ℚ_[2])⁻¹ * k.1 0 1 := by
        simp [a0Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change ‖(a0Mat⁻¹ * k * a0Mat).1 0 1 - 0‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [sub_zero, h, norm_mul, norm_inv, norm_two_padic, inv_inv]
      have h01 : ‖k.1 0 1‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by simpa using hk 0 1
      calc
        (2 : ℝ) * ‖k.1 0 1‖ ≤ (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h01 (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ n := by rw [pow_succ']; ring
    · have h : (a0Mat⁻¹ * k * a0Mat).1 1 0 = (2 : ℚ_[2]) * k.1 1 0 := by
        simp [a0Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      change ‖(a0Mat⁻¹ * k * a0Mat).1 1 0 - 0‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [sub_zero, h, norm_mul, norm_two_padic]
      have h10 : ‖k.1 1 0‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by simpa using hk 1 0
      calc
        (2 : ℝ)⁻¹ * ‖k.1 1 0‖ ≤ 1 * (2 : ℝ)⁻¹ ^ n :=
          mul_le_mul (by norm_num) (h10.trans (pow_le_pow_of_le_one (by positivity) (by norm_num)
            (Nat.le_succ n))) (norm_nonneg _) (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ n := one_mul _
    · have h : (a0Mat⁻¹ * k * a0Mat).1 1 1 - 1 = k.1 1 1 - 1 := by
        simp [a0Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change ‖(a0Mat⁻¹ * k * a0Mat).1 1 1 - 1‖ ≤ (2 : ℝ)⁻¹ ^ n
      rw [h]; exact (inKn_mono (Nat.le_succ n) hk) 1 1
  rw [Λ_eq_lambdaN _ (by omega : 1 ≤ n + 1) hinvA, Λ_eq_lambdaN _ hn hinv]
  unfold lambdaN
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  let u2 : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) h2ne
  have h1 : (∑ x : ZMod (2 ^ (n + 1)), f (lowMat (x.val : ℚ_[2]) * a0Mat)) =
      2 * ∑ y : ZMod (2 ^ (n - 1)), f (lowMat (((2 * y.val : ℕ) : ZMod (2 ^ n)).val : ℚ_[2])) := by
    have hstep : ∀ x : ZMod (2 ^ (n + 1)),
        f (lowMat (x.val : ℚ_[2]) * a0Mat) = (2 : ℂ)⁻¹ * f (lowMat ((2 * x.val : ℕ) : ℚ_[2])) := by
      intro x
      have hmul : lowMat (x.val : ℚ_[2]) * a0Mat =
          borelMat 2 u2 1 0 * lowMat ((2 * x.val : ℕ) : ℚ_[2]) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lowMat, a0Mat, borelMat, u2, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hmul, hf.1 u2 1 0 _, chi1_val, chi2_val]
      have hn2 : ‖(u2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := norm_two_padic
      rw [hn2]
      simp
    simp_rw [hstep, ← Finset.mul_sum]
    have hper : ∀ a b : ℕ, (a : ZMod (2 ^ (n - 1))) = (b : ZMod (2 ^ (n - 1))) →
        f (lowMat ((2 * a : ℕ) : ℚ_[2])) = f (lowMat ((2 * b : ℕ) : ℚ_[2])) := by
      intro a b hab
      apply lowMat_eq_of_norm_sub hinv
      have hsub := padic_norm_natCast_sub_of_mod_eq hab
      have heq : ((2 * a : ℕ) : ℚ_[2]) - ((2 * b : ℕ) : ℚ_[2]) =
          (2 : ℚ_[2]) * ((a : ℚ_[2]) - (b : ℚ_[2])) := by push_cast; ring
      rw [heq, norm_mul, norm_two_padic]
      have hpow : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) = (2 : ℝ)⁻¹ ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    have hdouble1 := sum_zmod_double n (fun a => f (lowMat ((2 * a : ℕ) : ℚ_[2]))) fun a b hab => by
      apply hper
      have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hab
      have hdvd2 : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
        dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 (Nat.sub_le n 1)) hdvd
      rw [← sub_eq_zero]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
    have hdouble2 : (∑ x : ZMod (2 ^ n), f (lowMat ((2 * x.val : ℕ) : ℚ_[2]))) =
        2 * ∑ y : ZMod (2 ^ (n - 1)), f (lowMat ((2 * y.val : ℕ) : ℚ_[2])) := by
      have hne : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hne]
      exact sum_zmod_double (n - 1) (fun a => f (lowMat ((2 * a : ℕ) : ℚ_[2]))) hper
    rw [hdouble1, hdouble2]
    have hmatch : (∑ y : ZMod (2 ^ (n - 1)), f (lowMat ((2 * y.val : ℕ) : ℚ_[2]))) =
        ∑ y : ZMod (2 ^ (n - 1)), f (lowMat (((2 * y.val : ℕ) : ZMod (2 ^ n)).val : ℚ_[2])) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hlt : 2 * y.val < 2 ^ n := by
        have hy : y.val < 2 ^ (n - 1) := y.val_lt
        have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
        omega
      rw [ZMod.val_natCast_of_lt hlt]
    rw [hmatch]
    ring
  have h2 : (∑ y : ZMod (2 ^ (n + 1 - 1)), f (highMat (y.val : ℚ_[2]) * a0Mat)) =
      2 * ∑ x : ZMod (2 ^ n), f (lowMat (x.val : ℚ_[2]) * weylMat) := by
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmul : highMat (y.val : ℚ_[2]) * a0Mat =
        borelMat 2 1 u2 0 * (lowMat (y.val : ℚ_[2]) * weylMat) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [highMat, a0Mat, borelMat, u2, lowMat, weylMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, hf.1 1 u2 0 _, chi1_val, chi2_val]
    have hn2 : ‖(u2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := norm_two_padic
    rw [hn2]
    simp
  rw [h1, h2, sum_lowMat_weyl hn hf hinv,
      sum_zmod_split_parity hn (fun x => f (lowMat (x.val : ℚ_[2])))]
  have h2c : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [h2c]
  ring

private lemma zmod_one_add_two_mul_isUnit (k : ℕ) (a : ZMod (2 ^ k)) :
    IsUnit (1 + 2 * a) := by
  by_cases hk : k = 0
  · subst hk
    have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · apply isUnit_zmod_pow_two_of_odd
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk
    have hval : (1 + 2 * a).val % 2 = (1 + 2 * a.val) % 2 := by
      have hcast : ((1 + 2 * a.val : ℕ) : ZMod (2 ^ k)) = 1 + 2 * a := by
        push_cast; simp
      rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2]
    rw [hval]
    omega

private lemma Λ_right_lowInt (s : ℤ_[2]) {f : G → ℂ} (hf : f ∈ ParabolicInd 2 χ₁ χ₂) :
    Λ (fun x => f (x * lowMat (s : ℚ_[2]))) (rightAction_mem (lowMat (s : ℚ_[2])) f hf) =
      Λ f hf := by
  rcases exists_Kn_inv hf with ⟨n, hn, hinv⟩
  have hs : ‖(s : ℚ_[2])‖ ≤ 1 := s.2
  have hinvL : IsRightKnInv n (fun x => f (x * lowMat (s : ℚ_[2]))) := by
    intro g k hk
    dsimp only
    have hmul : g * k * lowMat (s : ℚ_[2]) =
        (g * lowMat (s : ℚ_[2])) * ((lowMat (s : ℚ_[2]))⁻¹ * k * lowMat (s : ℚ_[2])) := by group
    rw [hmul]
    apply hinv
    intro i j
    have hdiff : ((lowMat (s : ℚ_[2]))⁻¹ * k * lowMat (s : ℚ_[2])).1 i j -
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j =
        (((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) i j := by
      have h1 : (lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1 =
          (lowMat (s : ℚ_[2]))⁻¹.1 * k.1 * (lowMat (s : ℚ_[2])).1 - 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        have hinv1 : (lowMat (s : ℚ_[2]))⁻¹.1 * (lowMat (s : ℚ_[2])).1 = 1 := by
          change ((lowMat (s : ℚ_[2]))⁻¹ * lowMat (s : ℚ_[2])).1 = 1
          simp
        rw [hinv1]
      rw [h1]
      rfl
    rw [hdiff]
    have hbound : ∀ u v : Fin 2, ‖(k.1 - 1) u v‖ ≤ (2 : ℝ)⁻¹ ^ n := fun u v => hk u v
    have hmul_le : ∀ x y : ℚ_[2], ‖x‖ ≤ 1 → ‖y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖x * y‖ ≤ (2 : ℝ)⁻¹ ^ n := by
      intro x y hx hy
      rw [norm_mul]
      exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (by simp)
    have hadd_le : ∀ x y : ℚ_[2], ‖x‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖y‖ ≤ (2 : ℝ)⁻¹ ^ n →
        ‖x + y‖ ≤ (2 : ℝ)⁻¹ ^ n := fun x y hx hy =>
      (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    fin_cases i <;> fin_cases j
    · have hv : (((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 0 0 =
          (k.1 - 1) 0 0 + (s : ℚ_[2]) * (k.1 - 1) 0 1 := by
        simp [lowMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      change ‖(((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 0 0‖ ≤ _
      rw [hv]
      exact hadd_le _ _ (hbound 0 0) (hmul_le _ _ hs (hbound 0 1))
    · have hv : (((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 0 1 =
          (k.1 - 1) 0 1 := by
        simp [lowMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change ‖(((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 0 1‖ ≤ _
      rw [hv]
      exact hbound 0 1
    · have hv : (((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 1 0 =
          (-((s : ℚ_[2]) * (k.1 - 1) 0 0) + (k.1 - 1) 1 0) +
            (s : ℚ_[2]) * (-((s : ℚ_[2]) * (k.1 - 1) 0 1) + (k.1 - 1) 1 1) := by
        simp [lowMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      change ‖(((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 1 0‖ ≤ _
      rw [hv]
      refine hadd_le _ _ (hadd_le _ _ (by rw [norm_neg]; exact hmul_le _ _ hs (hbound 0 0))
        (hbound 1 0)) (hmul_le _ _ hs (hadd_le _ _ (by rw [norm_neg]; exact hmul_le _ _ hs (hbound 0 1))
        (hbound 1 1)))
    · have hv : (((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 1 1 =
          -((s : ℚ_[2]) * (k.1 - 1) 0 1) + (k.1 - 1) 1 1 := by
        simp [lowMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change ‖(((lowMat (s : ℚ_[2]))⁻¹.1 * (k.1 - 1) * (lowMat (s : ℚ_[2])).1)) 1 1‖ ≤ _
      rw [hv]
      exact hadd_le _ _ (by rw [norm_neg]; exact hmul_le _ _ hs (hbound 0 1)) (hbound 1 1)
  rw [Λ_eq_lambdaN _ hn hinvL, Λ_eq_lambdaN _ hn hinv]
  unfold lambdaN
  congr 1
  congr 1
  · let sbar : ZMod (2 ^ n) := PadicInt.toZModPow n s
    refine Finset.sum_bij (fun x _ => x + sbar) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => add_right_cancel h)
      (fun y _ => ⟨y - sbar, Finset.mem_univ _, sub_add_cancel y sbar⟩)
      (fun x _ => ?_)
    dsimp only
    rw [lowMat_mul]
    apply lowMat_eq_of_norm_sub hinv
    have hsub1 := padic_norm_int_sub_toZModPow n s
    have hmod : ((x.val + sbar.val : ℕ) : ZMod (2 ^ n)) = (((x + sbar).val : ℕ) : ZMod (2 ^ n)) := by
      push_cast; simp
    have hsub2 := padic_norm_natCast_sub_of_mod_eq hmod
    have hsplit : (x.val : ℚ_[2]) + (s : ℚ_[2]) - ((x + sbar).val : ℚ_[2]) =
        ((s : ℚ_[2]) - (sbar.val : ℚ_[2])) +
        (((x.val + sbar.val : ℕ) : ℚ_[2]) - ((x + sbar).val : ℚ_[2])) := by
      push_cast; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsub1 hsub2)
  · let sbar : ZMod (2 ^ (n - 1)) := PadicInt.toZModPow (n - 1) s
    let phi : ZMod (2 ^ (n - 1)) → ZMod (2 ^ (n - 1)) := fun y => y * (1 + 2 * y * sbar)⁻¹
    let psi : ZMod (2 ^ (n - 1)) → ZMod (2 ^ (n - 1)) := fun z => z * (1 - 2 * z * sbar)⁻¹
    have hinv1 : ∀ y : ZMod (2 ^ (n - 1)), psi (phi y) = y := by
      intro y
      have hu : IsUnit (1 + 2 * y * sbar) := by
        simpa [mul_assoc] using zmod_one_add_two_mul_isUnit (n - 1) (y * sbar)
      have hmul : (1 + 2 * y * sbar) * (1 + 2 * y * sbar)⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hu
      have hdenom : 1 - 2 * phi y * sbar = (1 + 2 * y * sbar)⁻¹ := by
        dsimp only [phi]
        calc
          1 - 2 * (y * (1 + 2 * y * sbar)⁻¹) * sbar
              = (1 + 2 * y * sbar) * (1 + 2 * y * sbar)⁻¹ -
                (2 * y * sbar) * (1 + 2 * y * sbar)⁻¹ := by rw [hmul]; ring
          _ = (1 + 2 * y * sbar - 2 * y * sbar) * (1 + 2 * y * sbar)⁻¹ := by ring
          _ = (1 + 2 * y * sbar)⁻¹ := by ring
      dsimp only [psi]
      rw [hdenom]
      rcases hu with ⟨u, hu_eq⟩
      rw [← hu_eq]
      have h1 : (u : ZMod (2 ^ (n - 1)))⁻¹ = (u⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) :=
        zmod_inv_eq_unit_inv u
      rw [h1, zmod_inv_eq_unit_inv u⁻¹, inv_inv]
      dsimp only [phi]
      rw [← hu_eq, h1, mul_assoc]
      change y * ((u⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) * (u : (ZMod (2 ^ (n - 1)))ˣ) : ZMod (2 ^ (n - 1))) = y
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hinv2 : ∀ z : ZMod (2 ^ (n - 1)), phi (psi z) = z := by
      intro z
      have hu : IsUnit (1 - 2 * z * sbar) := by
        have h : 1 - 2 * z * sbar = 1 + 2 * (-z * sbar) := by ring
        rw [h]
        exact zmod_one_add_two_mul_isUnit (n - 1) (-z * sbar)
      have hmul : (1 - 2 * z * sbar) * (1 - 2 * z * sbar)⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hu
      have hdenom : 1 + 2 * psi z * sbar = (1 - 2 * z * sbar)⁻¹ := by
        dsimp only [psi]
        calc
          1 + 2 * (z * (1 - 2 * z * sbar)⁻¹) * sbar
              = (1 - 2 * z * sbar) * (1 - 2 * z * sbar)⁻¹ +
                (2 * z * sbar) * (1 - 2 * z * sbar)⁻¹ := by rw [hmul]; ring
          _ = (1 - 2 * z * sbar + 2 * z * sbar) * (1 - 2 * z * sbar)⁻¹ := by ring
          _ = (1 - 2 * z * sbar)⁻¹ := by ring
      dsimp only [phi]
      rw [hdenom]
      rcases hu with ⟨u, hu_eq⟩
      rw [← hu_eq]
      have h1 : (u : ZMod (2 ^ (n - 1)))⁻¹ = (u⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) :=
        zmod_inv_eq_unit_inv u
      rw [h1, zmod_inv_eq_unit_inv u⁻¹, inv_inv]
      dsimp only [psi]
      rw [← hu_eq, h1, mul_assoc]
      change z * ((u⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) * (u : (ZMod (2 ^ (n - 1)))ˣ) : ZMod (2 ^ (n - 1))) = z
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    refine Finset.sum_bij (fun y _ => phi y) (fun _ _ => Finset.mem_univ _)
      (fun y₁ _ y₂ _ h => by simpa [hinv1] using congrArg psi h)
      (fun z _ => ⟨psi z, Finset.mem_univ _, hinv2 z⟩)
      (fun y _ => ?_)
    dsimp only
    have hvnorm : ‖(1 : ℚ_[2]) + 2 * (y.val : ℚ_[2]) * (s : ℚ_[2])‖ = 1 := by
      have hlt : ‖(2 : ℚ_[2]) * (y.val : ℚ_[2]) * (s : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
        rw [norm_mul, norm_mul, norm_two_padic, norm_one]
        have hy := padic_norm_nat_le_one y.val
        have hmul1 : ‖(y.val : ℚ_[2])‖ * ‖(s : ℚ_[2])‖ ≤ 1 :=
          (mul_le_mul hy hs (norm_nonneg _) zero_le_one).trans (by simp)
        nlinarith [norm_nonneg (y.val : ℚ_[2]), norm_nonneg (s : ℚ_[2])]
      have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt)
      rw [h, max_eq_left (le_of_lt hlt), norm_one]
    have hvne : (1 : ℚ_[2]) + 2 * (y.val : ℚ_[2]) * (s : ℚ_[2]) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hvnorm; exact zero_ne_one hvnorm
    let uv : ℚ_[2]ˣ := Units.mk0 (1 + 2 * (y.val : ℚ_[2]) * (s : ℚ_[2])) hvne
    have hmul : highMat (y.val : ℚ_[2]) * lowMat (s : ℚ_[2]) =
        borelMat 2 uv⁻¹ uv (s : ℚ_[2]) * highMat ((y.val : ℚ_[2]) * (uv⁻¹ : ℚ_[2])) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [highMat, lowMat, borelMat, uv, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.natCast_val]
      · field_simp [hvne]
      · field_simp [hvne]
    rw [hmul, hf.1 uv⁻¹ uv (s : ℚ_[2]) _, chi1_val, chi2_val]
    simp only [Units.val_inv_eq_inv_val, norm_inv, uv, Units.val_mk0, hvnorm, inv_one,
      Complex.ofReal_one, mul_one, one_mul]
    apply highMat_eq_of_norm_sub hn hinv
    have hdiff : (y.val : ℚ_[2]) * (1 + 2 * (y.val : ℚ_[2]) * (s : ℚ_[2]))⁻¹ - ((phi y).val : ℚ_[2]) =
        (1 + 2 * (y.val : ℚ_[2]) * (s : ℚ_[2]))⁻¹ *
          ((y.val : ℚ_[2]) - ((phi y).val : ℚ_[2]) * (uv : ℚ_[2])) := by
      simp only [uv, Units.val_mk0]
      rw [mul_sub, mul_comm ((1 + 2 * (y.val : ℚ_[2]) * (s : ℚ_[2]))⁻¹) (y.val : ℚ_[2]),
          mul_left_comm ((1 + 2 * (y.val : ℚ_[2]) * (s : ℚ_[2]))⁻¹),
          inv_mul_cancel₀ hvne, mul_one]
    rw [hdiff, norm_mul, norm_inv, hvnorm, inv_one, one_mul]
    have hsub_s := padic_norm_int_sub_toZModPow (n - 1) s
    have hmod : (((phi y).val * (1 + 2 * y.val * sbar.val) : ℕ) : ZMod (2 ^ (n - 1))) =
        ((y.val : ℕ) : ZMod (2 ^ (n - 1))) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hu : IsUnit (1 + 2 * y * sbar) := by
        simpa [mul_assoc] using zmod_one_add_two_mul_isUnit (n - 1) (y * sbar)
      dsimp only [phi]
      rw [mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
    have hsub_mod := padic_norm_natCast_sub_of_mod_eq hmod
    have hsplit : (y.val : ℚ_[2]) - ((phi y).val : ℚ_[2]) * (uv : ℚ_[2]) =
        -((y.val : ℚ_[2]) * ((phi y).val : ℚ_[2]) * 2 * ((s : ℚ_[2]) - (sbar.val : ℚ_[2]))) +
        -((((phi y).val * (1 + 2 * y.val * sbar.val) : ℕ) : ℚ_[2]) - (y.val : ℚ_[2])) := by
      simp only [uv, Units.val_mk0]
      push_cast; ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact hsub_mod))
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_two_padic]
    have hle1 : ‖(y.val : ℚ_[2])‖ * ‖((phi y).val : ℚ_[2])‖ * (2 : ℝ)⁻¹ ≤ 1 := by
      have hy := padic_norm_nat_le_one y.val
      have hp := padic_norm_nat_le_one (phi y).val
      nlinarith [norm_nonneg (y.val : ℚ_[2]), norm_nonneg ((phi y).val : ℚ_[2])]
    exact (mul_le_mul hle1 hsub_s (norm_nonneg _) zero_le_one).trans (by simp)

/-! ### Section 6: Bruhat decomposition and full `GL₂(ℚ_2)`-invariance of `Λ` -/

private def invSubgroup : Subgroup G where
  carrier := { g | ∀ (f : G → ℂ) (hf : f ∈ ParabolicInd 2 χ₁ χ₂),
    Λ (fun x => f (x * g)) (rightAction_mem g f hf) = Λ f hf }
  one_mem' := fun f hf => by simp
  mul_mem' := fun {g₁ g₂} hg₁ hg₂ f hf => by
    have h1 := hg₁ (fun x => f (x * g₂)) (rightAction_mem g₂ f hf)
    have h2 := hg₂ f hf
    have heq : (fun x => f (x * (g₁ * g₂))) = (fun x => f (x * g₁ * g₂)) := by
      ext x; rw [mul_assoc]
    calc
      Λ (fun x => f (x * (g₁ * g₂))) (rightAction_mem (g₁ * g₂) f hf)
          = Λ (fun x => f (x * g₁ * g₂)) (rightAction_mem g₁ (fun x => f (x * g₂))
              (rightAction_mem g₂ f hf)) := by congr 1
      _ = Λ (fun x => f (x * g₂)) (rightAction_mem g₂ f hf) := h1
      _ = Λ f hf := h2
  inv_mem' := fun {g} hg f hf => by
    have h1 := hg (fun x => f (x * g⁻¹)) (rightAction_mem g⁻¹ f hf)
    have heq : (fun x => f (x * g * g⁻¹)) = f := by
      ext x; simp
    calc
      Λ (fun x => f (x * g⁻¹)) (rightAction_mem g⁻¹ f hf)
          = Λ (fun x => f (x * g * g⁻¹)) (rightAction_mem g (fun x => f (x * g⁻¹))
              (rightAction_mem g⁻¹ f hf)) := h1.symm
      _ = Λ f hf := by congr 1

private lemma a0Mat_zpow (k : ℤ) :
    (a0Mat ^ k).1 = !![(2 : ℚ_[2]) ^ k, 0; 0, 1] := by
  induction k using Int.induction_on with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a0Mat, Matrix.mul_apply, Fin.sum_univ_two,
        zpow_add_one₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a0Mat, Matrix.mul_apply, Fin.sum_univ_two,
        zpow_sub_one₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]

private lemma diagMat_mem_invSubgroup (a d : ℚ_[2]ˣ) : diagMat a d ∈ invSubgroup := by
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  set k : ℤ := (a : ℚ_[2]).valuation - (d : ℚ_[2]).valuation
  let u2k : ℚ_[2]ˣ := Units.mk0 ((2 : ℚ_[2]) ^ k) (zpow_ne_zero k h2ne)
  let r : ℚ_[2]ˣ := a * d⁻¹ * u2k⁻¹
  have hr : ‖(r : ℚ_[2])‖ = 1 := by
    simp only [r, Units.val_mul, Units.val_inv_eq_inv_val, u2k, Units.val_mk0, norm_mul, norm_inv,
      norm_zpow, norm_two_padic]
    rw [Padic.norm_eq_zpow_neg_valuation a.ne_zero, Padic.norm_eq_zpow_neg_valuation d.ne_zero]
    simp only [Nat.cast_ofNat]
    have hpow : ((2 : ℝ)⁻¹) ^ k = (2 : ℝ) ^ (-k) := by rw [inv_zpow, zpow_neg]
    rw [hpow, ← zpow_neg, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -(a : ℚ_[2]).valuation + -(-(d : ℚ_[2]).valuation) + -(-k) = 0 := by
      dsimp only [k]; omega
    rw [hexp, zpow_zero]
  have hdecomp : diagMat a d = scalarMat d * a0Mat ^ k * diagMat r 1 := by
    ext i j
    simp only [Units.val_mul, a0Mat_zpow]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, scalarMat, borelMat, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [r, Units.val_mul, Units.val_inv_eq_inv_val, u2k, Units.val_mk0]
    field_simp [d.ne_zero, zpow_ne_zero k h2ne]
  rw [hdecomp]
  refine invSubgroup.mul_mem (invSubgroup.mul_mem ?_ ?_) ?_
  · exact fun f hf => Λ_right_scalar d hf
  · exact invSubgroup.zpow_mem (fun f hf => Λ_right_a0 hf) k
  · exact fun f hf => Λ_right_diagUnit r 1 hr norm_one hf

private lemma lowMat_mem_invSubgroup (t : ℚ_[2]) : lowMat t ∈ invSubgroup := by
  by_cases ht : t = 0
  · subst ht
    have h1 : lowMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [lowMat]
    rw [h1]
    exact invSubgroup.one_mem
  · set k : ℕ := (-t.valuation).toNat
    have hle : ‖(2 : ℚ_[2]) ^ k * t‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_two_padic, Padic.norm_eq_zpow_neg_valuation ht]
      simp only [Nat.cast_ofNat]
      have h1 : ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [inv_pow, ← zpow_natCast, zpow_neg]
      rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -(k : ℤ) + -t.valuation ≤ 0 := by
        dsimp only [k]; omega
      calc
        (2 : ℝ) ^ (-(k : ℤ) + -t.valuation) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hexp
        _ = 1 := zpow_zero _
    let s : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ k * t, hle⟩
    have hconj : lowMat t = a0Mat ^ (k : ℤ) * lowMat (s : ℚ_[2]) * a0Mat ^ (-(k : ℤ)) := by
      ext i j
      simp only [Units.val_mul, a0Mat_zpow]
      fin_cases i <;> fin_cases j <;>
        simp [lowMat, s, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [pow_ne_zero k (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    rw [hconj]
    refine invSubgroup.mul_mem (invSubgroup.mul_mem ?_ ?_) ?_
    · exact invSubgroup.zpow_mem (fun f hf => Λ_right_a0 hf) (k : ℤ)
    · exact fun f hf => Λ_right_lowInt s hf
    · exact invSubgroup.zpow_mem (fun f hf => Λ_right_a0 hf) (-(k : ℤ))

private lemma upMat_mem_invSubgroup (t : ℚ_[2]) : borelMat 2 1 1 t ∈ invSubgroup := by
  have h : borelMat 2 1 1 t = weylMat * lowMat t * weylMat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [borelMat, weylMat, lowMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  exact invSubgroup.mul_mem
    (invSubgroup.mul_mem (fun f hf => Λ_right_weyl hf) (lowMat_mem_invSubgroup t))
    (fun f hf => Λ_right_weyl hf)

private lemma all_mem_invSubgroup (g : G) : g ∈ invSubgroup := by
  have hdet : g.1.det ≠ 0 := by
    intro h0
    have h1 : (g.1 * g⁻¹.1).det = 1 := by simp
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  by_cases hc : g.1 1 0 = 0
  · have ha : g.1 0 0 ≠ 0 := by
      intro h0; rw [Matrix.det_fin_two, h0, hc] at hdet; simp at hdet
    have hd : g.1 1 1 ≠ 0 := by
      intro h0; rw [Matrix.det_fin_two, h0, hc] at hdet; simp at hdet
    let ua : ℚ_[2]ˣ := Units.mk0 (g.1 0 0) ha
    let ud : ℚ_[2]ˣ := Units.mk0 (g.1 1 1) hd
    have hdecomp : g = diagMat ua ud * borelMat 2 1 1 ((ua⁻¹ : ℚ_[2]) * g.1 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagMat, borelMat, ua, ud, hc, Matrix.mul_apply, Fin.sum_univ_two]
      have : g.1 0 0 * ((g.1 0 0)⁻¹ * g.1 0 1) = (g.1 0 0 * (g.1 0 0)⁻¹) * g.1 0 1 := by ring
      rw [this, mul_inv_cancel₀ ha, one_mul]
    rw [hdecomp]
    exact invSubgroup.mul_mem (diagMat_mem_invSubgroup ua ud) (upMat_mem_invSubgroup _)
  · let uc : ℚ_[2]ˣ := Units.mk0 (g.1 1 0) hc
    have hneg : -(g.1.det * (g.1 1 0)⁻¹) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hdet (inv_ne_zero hc))
    let ub : ℚ_[2]ˣ := Units.mk0 (-(g.1.det * (g.1 1 0)⁻¹)) hneg
    have hdecomp : g =
        borelMat 2 1 1 (g.1 0 0 * (g.1 1 0)⁻¹) * diagMat ub uc * weylMat *
          borelMat 2 1 1 ((g.1 1 0)⁻¹ * g.1 1 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagMat, borelMat, weylMat, ub, uc, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.det_fin_two]
      · field_simp [hc]
      · field_simp [hc]; ring
      · field_simp [hc]
    rw [hdecomp]
    refine invSubgroup.mul_mem (invSubgroup.mul_mem (invSubgroup.mul_mem ?_ ?_) ?_) ?_
    · exact upMat_mem_invSubgroup _
    · exact diagMat_mem_invSubgroup ub uc
    · exact fun f hf => Λ_right_weyl hf
    · exact upMat_mem_invSubgroup _

/-! ### Section 7: Witness functions `f₀, f₁` and disproof of irreducibility -/

private lemma bottom_row_max_pos (g : G) : 0 < max ‖g.1 1 0‖ ‖g.1 1 1‖ := by
  by_contra hle
  push Not at hle
  have h10 : ‖g.1 1 0‖ ≤ 0 := (le_max_left _ _).trans hle
  have h11 : ‖g.1 1 1‖ ≤ 0 := (le_max_right _ _).trans hle
  have h00 : g.1 1 0 = 0 := norm_eq_zero.mp (le_antisymm h10 (norm_nonneg _))
  have h01 : g.1 1 1 = 0 := norm_eq_zero.mp (le_antisymm h11 (norm_nonneg _))
  have hdet : g.1.det = 0 := by rw [Matrix.det_fin_two, h00, h01]; ring
  have h1 : (g.1 * g⁻¹.1).det = 1 := by simp
  rw [Matrix.det_mul, hdet, zero_mul] at h1
  exact zero_ne_one h1

private noncomputable def f₀ (g : G) : ℂ :=
  ((‖g.1.det‖ / (max ‖g.1 1 0‖ ‖g.1 1 1‖) ^ 2 : ℝ) : ℂ)

private noncomputable def f₁ (g : G) : ℂ :=
  if ‖g.1 1 0‖ ≤ ‖g.1 1 1‖ then f₀ g else (-2 : ℂ) * f₀ g

private lemma inKn1_row_max (g k : G) (hk : inKn 1 k) :
    max ‖(g * k).1 1 0‖ ‖(g * k).1 1 1‖ = max ‖g.1 1 0‖ ‖g.1 1 1‖ := by
  have hstep : ∀ (x y : G), inKn 1 y →
      max ‖(x * y).1 1 0‖ ‖(x * y).1 1 1‖ ≤ max ‖x.1 1 0‖ ‖x.1 1 1‖ := by
    intro x y hy
    have hle : ∀ i j, ‖y.1 i j‖ ≤ 1 := inKn_entry_norm_le_one (le_refl 1) hy
    refine max_le ?_ ?_
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (hle 0 0) (norm_nonneg _)).trans (by simp)).trans
          (le_max_left _ _)
      · rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (hle 1 0) (norm_nonneg _)).trans (by simp)).trans
          (le_max_right _ _)
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (hle 0 1) (norm_nonneg _)).trans (by simp)).trans
          (le_max_left _ _)
      · rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (hle 1 1) (norm_nonneg _)).trans (by simp)).trans
          (le_max_right _ _)
  apply le_antisymm (hstep g k hk)
  have hback := hstep (g * k) k⁻¹ (inKn_inv (le_refl 1) hk)
  simpa using hback

private lemma f0_borel (a d : ℚ_[2]ˣ) (u : ℚ_[2]) (g : G) :
    f₀ (borelMat 2 a d u * g) = (χ₁.toFun a : ℂ) * (χ₂.toFun d : ℂ) * f₀ g := by
  unfold f₀
  rw [chi1_val, chi2_val]
  have hdet : (borelMat 2 a d u * g).1.det = (a : ℚ_[2]) * (d : ℚ_[2]) * g.1.det := by
    rw [Units.val_mul, Matrix.det_mul, Matrix.det_fin_two]
    simp [borelMat]
  have h10 : (borelMat 2 a d u * g).1 1 0 = (d : ℚ_[2]) * g.1 1 0 := by
    simp [borelMat, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (borelMat 2 a d u * g).1 1 1 = (d : ℚ_[2]) * g.1 1 1 := by
    simp [borelMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hdet, h10, h11, norm_mul, norm_mul, norm_mul, norm_mul,
      ← mul_max_of_nonneg _ _ (norm_nonneg _)]
  have hdne : ‖(d : ℚ_[2])‖ ≠ 0 := norm_ne_zero_iff.mpr d.ne_zero
  have hmne : max ‖g.1 1 0‖ ‖g.1 1 1‖ ≠ 0 := ne_of_gt (bottom_row_max_pos g)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp [hdne, hmne]

private lemma f0_right_Kn1 : IsRightKnInv 1 f₀ := by
  intro g k hk
  unfold f₀
  have hdet : ‖(g * k).1.det‖ = ‖g.1.det‖ := by
    rw [Units.val_mul, Matrix.det_mul, norm_mul, inKn_det_norm (le_refl 1) hk, mul_one]
  rw [hdet, inKn1_row_max g k hk]

private lemma f0_mem : f₀ ∈ ParabolicInd 2 χ₁ χ₂ :=
  ⟨f0_borel, KnSubgroup 1 (le_refl 1), isOpen_Kn 1 (le_refl 1), f0_right_Kn1⟩

private lemma inKn1_row_cmp (g k : G) (hk : inKn 1 k) :
    ‖(g * k).1 1 0‖ ≤ ‖(g * k).1 1 1‖ ↔ ‖g.1 1 0‖ ≤ ‖g.1 1 1‖ := by
  have hk00 : ‖k.1 0 0‖ = 1 :=
    padic_norm_eq_one_of_sub_one (le_refl 1) (by simpa using hk 0 0)
  have hk11 : ‖k.1 1 1‖ = 1 :=
    padic_norm_eq_one_of_sub_one (le_refl 1) (by simpa using hk 1 1)
  have hk01 : ‖k.1 0 1‖ ≤ (2 : ℝ)⁻¹ := by simpa using hk 0 1
  have hk10 : ‖k.1 1 0‖ ≤ (2 : ℝ)⁻¹ := by simpa using hk 1 0
  have hpos := bottom_row_max_pos g
  have h0 : (g * k).1 1 0 = g.1 1 0 * k.1 0 0 + g.1 1 1 * k.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (g * k).1 1 1 = g.1 1 0 * k.1 0 1 + g.1 1 1 * k.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h0, h1]
  by_cases hle : ‖g.1 1 0‖ ≤ ‖g.1 1 1‖
  · have hdpos : 0 < ‖g.1 1 1‖ := by
      rwa [max_eq_right hle] at hpos
    have hlt : ‖g.1 1 0 * k.1 0 1‖ < ‖g.1 1 1 * k.1 1 1‖ := by
      rw [norm_mul, norm_mul, hk11, mul_one]
      calc
        ‖g.1 1 0‖ * ‖k.1 0 1‖ ≤ ‖g.1 1 1‖ * (2 : ℝ)⁻¹ :=
          mul_le_mul hle hk01 (norm_nonneg _) (le_of_lt hdpos)
        _ < ‖g.1 1 1‖ := by linarith
    have hrhs : ‖g.1 1 0 * k.1 0 1 + g.1 1 1 * k.1 1 1‖ = ‖g.1 1 1‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt),
          max_eq_right (le_of_lt hlt), norm_mul, hk11, mul_one]
    have hlhs : ‖g.1 1 0 * k.1 0 0 + g.1 1 1 * k.1 1 0‖ ≤ ‖g.1 1 1‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, hk00, mul_one]; exact hle
      · rw [norm_mul]
        calc
          ‖g.1 1 1‖ * ‖k.1 1 0‖ ≤ ‖g.1 1 1‖ * (2 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hk10 (le_of_lt hdpos)
          _ ≤ ‖g.1 1 1‖ := by linarith
    rw [hrhs]
    exact ⟨fun _ => hle, fun _ => hlhs⟩
  · push Not at hle
    have hcpos : 0 < ‖g.1 1 0‖ := by
      rwa [max_eq_left (le_of_lt hle)] at hpos
    have hlt : ‖g.1 1 1 * k.1 1 0‖ < ‖g.1 1 0 * k.1 0 0‖ := by
      rw [norm_mul, norm_mul, hk00, mul_one]
      calc
        ‖g.1 1 1‖ * ‖k.1 1 0‖ ≤ ‖g.1 1 0‖ * (2 : ℝ)⁻¹ :=
          mul_le_mul (le_of_lt hle) hk10 (norm_nonneg _) (le_of_lt hcpos)
        _ < ‖g.1 1 0‖ := by linarith
    have hlhs : ‖g.1 1 0 * k.1 0 0 + g.1 1 1 * k.1 1 0‖ = ‖g.1 1 0‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
          max_eq_left (le_of_lt hlt), norm_mul, hk00, mul_one]
    have hrhs : ‖g.1 1 0 * k.1 0 1 + g.1 1 1 * k.1 1 1‖ < ‖g.1 1 0‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]
        calc
          ‖g.1 1 0‖ * ‖k.1 0 1‖ ≤ ‖g.1 1 0‖ * (2 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hk01 (le_of_lt hcpos)
          _ < ‖g.1 1 0‖ := by linarith
      · rw [norm_mul, hk11, mul_one]; exact hle
    rw [hlhs]
    exact ⟨fun h => absurd h (not_le_of_gt hrhs), fun h => absurd h (not_le_of_gt hle)⟩

private lemma f1_right_Kn1 : IsRightKnInv 1 f₁ := by
  intro g k hk
  unfold f₁
  simp only [inKn1_row_cmp g k hk, f0_right_Kn1 g k hk]

private lemma f1_mem : f₁ ∈ ParabolicInd 2 χ₁ χ₂ := by
  refine ⟨fun a d u g => ?_, KnSubgroup 1 (le_refl 1), isOpen_Kn 1 (le_refl 1), f1_right_Kn1⟩
  unfold f₁
  have h10 : (borelMat 2 a d u * g).1 1 0 = (d : ℚ_[2]) * g.1 1 0 := by
    simp [borelMat, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (borelMat 2 a d u * g).1 1 1 = (d : ℚ_[2]) * g.1 1 1 := by
    simp [borelMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdpos : 0 < ‖(d : ℚ_[2])‖ := norm_pos_iff.mpr d.ne_zero
  have hiff : ‖(borelMat 2 a d u * g).1 1 0‖ ≤ ‖(borelMat 2 a d u * g).1 1 1‖ ↔
      ‖g.1 1 0‖ ≤ ‖g.1 1 1‖ := by
    rw [h10, h11, norm_mul, norm_mul, mul_le_mul_iff_right₀ hdpos]
  simp only [hiff, f0_borel]
  split_ifs <;> ring

private lemma f0_low (x : ℕ) : f₀ (lowMat (x : ℚ_[2])) = 1 := by
  unfold f₀
  have hdet : (lowMat (x : ℚ_[2])).1.det = 1 := by
    rw [Matrix.det_fin_two]; simp [lowMat]
  have hmax : max ‖(lowMat (x : ℚ_[2])).1 1 0‖ ‖(lowMat (x : ℚ_[2])).1 1 1‖ = 1 := by
    simp only [lowMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, norm_one]
    exact max_eq_right (padic_norm_nat_le_one x)
  rw [hdet, norm_one, hmax]
  norm_num

private lemma f0_high (y : ℕ) : f₀ (highMat (y : ℚ_[2])) = 1 := by
  unfold f₀
  have hdet : (highMat (y : ℚ_[2])).1.det = -1 := by
    rw [Matrix.det_fin_two]; simp [highMat]
  have hmax : max ‖(highMat (y : ℚ_[2])).1 1 0‖ ‖(highMat (y : ℚ_[2])).1 1 1‖ = 1 := by
    simp only [highMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, norm_one]
    apply max_eq_left
    rw [norm_mul, norm_two_padic]
    have hy := padic_norm_nat_le_one y
    linarith
  rw [hdet, norm_neg, norm_one, hmax]
  norm_num

private lemma f1_low (x : ℕ) : f₁ (lowMat (x : ℚ_[2])) = 1 := by
  unfold f₁
  have hle : ‖(lowMat (x : ℚ_[2])).1 1 0‖ ≤ ‖(lowMat (x : ℚ_[2])).1 1 1‖ := by
    simp only [lowMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, norm_one]
    exact padic_norm_nat_le_one x
  rw [if_pos hle, f0_low]

private lemma f1_high (y : ℕ) : f₁ (highMat (y : ℚ_[2])) = -2 := by
  unfold f₁
  have hgt : ¬ ‖(highMat (y : ℚ_[2])).1 1 0‖ ≤ ‖(highMat (y : ℚ_[2])).1 1 1‖ := by
    simp only [highMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, norm_one, norm_mul, norm_two_padic]
    have hy := padic_norm_nat_le_one y
    linarith
  rw [if_neg hgt, f0_high]
  ring

private lemma Λ_f0_ne_zero : Λ f₀ f0_mem ≠ 0 := by
  rw [Λ_eq_lambdaN f0_mem (le_refl 1) f0_right_Kn1]
  unfold lambdaN
  simp only [pow_one, Nat.sub_self, pow_zero, f0_low, f0_high, Finset.sum_const,
    Finset.card_univ, ZMod.card]
  norm_num

private lemma Λ_f1_eq_zero : Λ f₁ f1_mem = 0 := by
  rw [Λ_eq_lambdaN f1_mem (le_refl 1) f1_right_Kn1]
  unfold lambdaN
  simp only [pow_one, Nat.sub_self, pow_zero, f1_low, f1_high, Finset.sum_const,
    Finset.card_univ, ZMod.card]
  norm_num

private lemma f1_ne_zero : f₁ ≠ 0 := by
  intro h
  have h1 : f₁ (lowMat 0) = 0 := by rw [h]; rfl
  have h2 : f₁ (lowMat (0 : ℕ)) = 1 := f1_low 0
  simp only [Nat.cast_zero] at h2
  rw [h2] at h1
  exact one_ne_zero h1

private def kerSubmodule : Submodule ℂ (G → ℂ) where
  carrier := { f | ∃ hf : f ∈ ParabolicInd 2 χ₁ χ₂, Λ f hf = 0 }
  add_mem' := by
    rintro f₁' f₂' ⟨hf₁, h1⟩ ⟨hf₂, h2⟩
    exact ⟨Submodule.add_mem _ hf₁ hf₂, by rw [Λ_add hf₁ hf₂, h1, h2, add_zero]⟩
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    have h0 : IsRightKnInv 1 (0 : G → ℂ) := fun _ _ _ => rfl
    rw [Λ_eq_lambdaN (Submodule.zero_mem _) (le_refl 1) h0]
    unfold lambdaN
    simp
  smul_mem' := by
    rintro c f ⟨hf, h⟩
    exact ⟨Submodule.smul_mem _ c hf, by rw [Λ_smul c hf, h, mul_zero]⟩

private lemma not_isIrreducibleInd_two : ¬ IsIrreducibleInd 2 χ₁ χ₂ := by
  intro hirr
  have hle : kerSubmodule ≤ ParabolicInd 2 χ₁ χ₂ := fun _ ⟨hf, _⟩ => hf
  have hinv : IsGInvariant 2 kerSubmodule := by
    rintro g f ⟨hf, h0⟩
    refine ⟨rightAction_mem g f hf, ?_⟩
    rw [all_mem_invSubgroup g f hf, h0]
  rcases hirr.2 kerSubmodule hle hinv with hbot | htop
  · have hmem : f₁ ∈ kerSubmodule := ⟨f1_mem, Λ_f1_eq_zero⟩
    rw [hbot] at hmem
    simp only [Submodule.mem_bot] at hmem
    exact f1_ne_zero hmem
  · have hmem : f₀ ∈ kerSubmodule := by rw [htop]; exact f0_mem
    rcases hmem with ⟨_, h0⟩
    exact Λ_f0_ne_zero h0

end OMA.S_mo_300686_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300686.main) := by
  intro h
  exact OMA.S_mo_300686_Proof.not_isIrreducibleInd_two
    (h 2 OMA.S_mo_300686_Proof.χ₁ OMA.S_mo_300686_Proof.χ₂ OMA.S_mo_300686_Proof.chi1_ne_chi2)
