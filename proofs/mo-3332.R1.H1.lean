import OMAReductions.R_mo_3332_R1

/-!
Proof of `mo-3332.R1.H1`: the 2D Brouwer Fixed-Point Theorem on the closed unit disk in `ℝ²`,
proved via the ray retraction to the unit circle and a discrete angle-cocycle telescoping argument
on a fine grid of `[0, 1] × [0, 1]`.
-/

open Metric Finset

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def toC (x : E2) : ℂ := ⟨x 0, x 1⟩

private noncomputable def ofC (z : ℂ) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]

private lemma toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

private lemma ofC_toC (x : E2) : ofC (toC x) = x := by
  ext i
  fin_cases i <;> simp [toC, ofC]

private lemma norm_toC (x : E2) : ‖toC x‖ = ‖x‖ := by
  have h1 : ‖toC x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, toC, pow_two]
  have h2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (toC x), norm_nonneg x]

private lemma norm_ofC (z : ℂ) : ‖ofC z‖ = ‖z‖ := by
  rw [← norm_toC, toC_ofC]

private lemma continuous_toC : Continuous toC := by
  have h0 : Continuous (fun x : E2 => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun x : E2 => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have heq : toC = fun x : E2 => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [toC]
  rw [heq]
  exact (Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul continuous_const)

private lemma continuous_ofC : Continuous ofC := by
  have hmap : Continuous (fun z : ℂ => (![z.re, z.im] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa using Complex.continuous_re
    · simpa using Complex.continuous_im
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hmap

private lemma arg_inv_of_re_pos {u : ℂ} (hre : 0 < u.re) : u⁻¹.arg = -u.arg := by
  rw [Complex.arg_inv]
  have hne : u.arg ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hpi := Real.pi_pos
    linarith [abs_lt.mp hlt]
  simp [hne]

private lemma re_div_pos_of_norm_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hd : ‖z - w‖ < 1) :
    0 < (w / z).re := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hu1 : ‖w / z‖ = 1 := by rw [norm_div, hw, hz, div_one]
  have hsub : ‖w / z - 1‖ < 1 := by
    have heq : w / z - 1 = (w - z) / z := by field_simp [hz0]
    rw [heq, norm_div, hz, div_one, norm_sub_rev]
    exact hd
  have hsq1 : (w / z).re ^ 2 + (w / z).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (w / z)
    rw [hu1, one_pow, Complex.normSq_apply] at this
    linarith
  have hsq2 : ((w / z).re - 1) ^ 2 + (w / z).im ^ 2 < 1 := by
    have := Complex.normSq_eq_norm_sq (w / z - 1)
    have hlt : ‖w / z - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w / z - 1)]
    rw [Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  nlinarith

private lemma exp_arg_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h
  exact h

private lemma cell_cocycle {z₁ z₂ z₃ z₄ : ℂ}
    (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (h3 : ‖z₃‖ = 1) (h4 : ‖z₄‖ = 1)
    (d12 : ‖z₁ - z₂‖ < 1) (d23 : ‖z₂ - z₃‖ < 1)
    (d34 : ‖z₃ - z₄‖ < 1) (d41 : ‖z₄ - z₁‖ < 1) :
    (z₂ / z₁).arg + (z₃ / z₂).arg + (z₄ / z₃).arg + (z₁ / z₄).arg = 0 := by
  have hz1 : z₁ ≠ 0 := by intro h; simp [h] at h1
  have hz2 : z₂ ≠ 0 := by intro h; simp [h] at h2
  have hz3 : z₃ ≠ 0 := by intro h; simp [h] at h3
  have hz4 : z₄ ≠ 0 := by intro h; simp [h] at h4
  have ha12 : |(z₂ / z₁).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_div_pos_of_norm_one h1 h2 d12))
  have ha23 : |(z₃ / z₂).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_div_pos_of_norm_one h2 h3 d23))
  have ha34 : |(z₄ / z₃).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_div_pos_of_norm_one h3 h4 d34))
  have ha41 : |(z₁ / z₄).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_div_pos_of_norm_one h4 h1 d41))
  let θ : ℝ := (z₂ / z₁).arg + (z₃ / z₂).arg + (z₄ / z₃).arg + (z₁ / z₄).arg
  have hθ_abs : |θ| < 2 * Real.pi := by
    dsimp only [θ]
    rw [abs_lt] at ha12 ha23 ha34 ha41 ⊢
    constructor <;> linarith
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    have hsplit : (θ : ℂ) * Complex.I =
        ((z₂ / z₁).arg : ℂ) * Complex.I + ((z₃ / z₂).arg : ℂ) * Complex.I +
        ((z₄ / z₃).arg : ℂ) * Complex.I + ((z₁ / z₄).arg : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      exp_arg_of_norm_one (by rw [norm_div, h2, h1, div_one]),
      exp_arg_of_norm_one (by rw [norm_div, h3, h2, div_one]),
      exp_arg_of_norm_one (by rw [norm_div, h4, h3, div_one]),
      exp_arg_of_norm_one (by rw [norm_div, h1, h4, div_one])]
    field_simp [hz1, hz2, hz3, hz4]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hk' : θ = (k : ℝ) * (2 * Real.pi) := by
    have hmul : ((θ : ℂ) * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    have heq := mul_right_cancel₀ Complex.I_ne_zero hmul
    exact Complex.ofReal_injective heq
  have hk0 : k = 0 := by
    rw [hk', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hθ_abs
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hlt1' : |k| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at hlt1'
    omega
  change θ = 0
  rw [hk', hk0]
  simp

private lemma no_retraction_disk (r : closedBall (0 : ℂ) 1 → ℂ)
    (hr_cont : Continuous r)
    (hr_norm : ∀ z, ‖r z‖ = 1)
    (hr_bdy : ∀ z : closedBall (0 : ℂ) 1, ‖z.val‖ = 1 → r z = z.val) : False := by
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t, 0 ≤ clamp t ∧ clamp t ≤ 1 := by
    intro t
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let toDisk : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun p =>
    ⟨(clamp p.2 : ℂ) * Complex.exp ((2 * Real.pi * p.1 : ℝ) * Complex.I), by
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hclamp_mem p.2).1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hclamp_mem p.2).2⟩
  have htoDisk_cont : Continuous toDisk := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_snd)).mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul continuous_const)
  let H : ℝ × ℝ → ℂ := fun p => r (toDisk p)
  have hH_cont : Continuous H := hr_cont.comp htoDisk_cont
  have hH_norm : ∀ p, ‖H p‖ = 1 := fun p => hr_norm (toDisk p)
  have hH_zero : ∀ s, H (s, 0) = H (0, 0) := by
    intro s
    dsimp only [H, toDisk]
    congr 1
    apply Subtype.ext
    simp [clamp]
  have hH_one : ∀ s, H (s, 1) = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
    intro s
    have hval : (toDisk (s, 1)).val = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
      simp [toDisk, clamp]
    have hn : ‖(toDisk (s, 1)).val‖ = 1 := by
      rw [hval, Complex.norm_exp_ofReal_mul_I]
    exact (hr_bdy (toDisk (s, 1)) hn).trans hval
  have hH_per : ∀ t, H (1, t) = H (0, t) := by
    intro t
    dsimp only [H, toDisk]
    congr 1
    apply Subtype.ext
    simp [Complex.exp_two_pi_mul_I]
  have hcomp : IsCompact ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hH_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max N₀ 5
  have hN5 : 5 ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < N := by positivity
  have hN_inv : (1 : ℝ) / N < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 5)
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ_pos] at h1
    linarith
  let v : ℕ → ℕ → ℂ := fun i j => H ((i : ℝ) / N, (j : ℝ) / N)
  have hv_norm : ∀ i j, ‖v i j‖ = 1 := fun i j => hH_norm _
  have hdist_h : ∀ i < N, ∀ j ≤ N, ‖v i j - v (i + 1) j‖ < 1 := by
    intro i hi j hj
    have hmem1 : ((i : ℝ) / N, (j : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      refine ⟨⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast le_of_lt hi)⟩,
        ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj)⟩⟩
    have hmem2 : (((i + 1 : ℕ) : ℝ) / N, (j : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      refine ⟨⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hi)⟩,
        ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj)⟩⟩
    have hd : dist ((i : ℝ) / N, (j : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N, (j : ℝ) / N) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have heq : (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by push_cast; ring
      rw [heq, abs_neg, abs_of_pos (by positivity), max_eq_left (by positivity)]
      exact hN_inv
    simpa [v, dist_eq_norm] using hδ _ hmem1 _ hmem2 hd
  have hdist_v : ∀ i ≤ N, ∀ j < N, ‖v i j - v i (j + 1)‖ < 1 := by
    intro i hi j hj
    have hmem1 : ((i : ℝ) / N, (j : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      refine ⟨⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hi)⟩,
        ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast le_of_lt hj)⟩⟩
    have hmem2 : ((i : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      refine ⟨⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hi)⟩,
        ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj)⟩⟩
    have hd : dist ((i : ℝ) / N, (j : ℝ) / N) ((i : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have heq : (j : ℝ) / N - ((j + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by push_cast; ring
      rw [heq, abs_neg, abs_of_pos (by positivity), max_eq_right (by positivity)]
      exact hN_inv
    simpa [v, dist_eq_norm] using hδ _ hmem1 _ hmem2 hd
  let hE : ℕ → ℕ → ℝ := fun i j => (v (i + 1) j / v i j).arg
  let vE : ℕ → ℕ → ℝ := fun i j => (v i (j + 1) / v i j).arg
  have hcell : ∀ i < N, ∀ j < N,
      hE i j + vE (i + 1) j - hE i (j + 1) - vE i j = 0 := by
    intro i hi j hj
    have hc := cell_cocycle (hv_norm i j) (hv_norm (i + 1) j)
      (hv_norm (i + 1) (j + 1)) (hv_norm i (j + 1))
      (hdist_h i hi j (le_of_lt hj))
      (hdist_v (i + 1) hi j hj)
      (by rw [norm_sub_rev]; exact hdist_h i hi (j + 1) hj)
      (by rw [norm_sub_rev]; exact hdist_v i (le_of_lt hi) j hj)
    have hinv1 : (v i (j + 1) / v (i + 1) (j + 1)).arg = -hE i (j + 1) := by
      have hre := re_div_pos_of_norm_one (hv_norm i (j + 1)) (hv_norm (i + 1) (j + 1))
        (hdist_h i hi (j + 1) hj)
      have hinv := arg_inv_of_re_pos hre
      rw [inv_div] at hinv
      exact hinv
    have hinv2 : (v i j / v i (j + 1)).arg = -vE i j := by
      have hre := re_div_pos_of_norm_one (hv_norm i j) (hv_norm i (j + 1))
        (hdist_v i (le_of_lt hi) j hj)
      have hinv := arg_inv_of_re_pos hre
      rw [inv_div] at hinv
      exact hinv
    dsimp only [hE, vE] at hinv1 hinv2 ⊢
    linarith
  have hsum0 : ∑ i ∈ range N, ∑ j ∈ range N,
      (hE i j - hE i (j + 1) + (vE (i + 1) j - vE i j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have := hcell i (mem_range.mp hi) j (mem_range.mp hj)
    linarith
  have hsplit : ∑ i ∈ range N, ∑ j ∈ range N,
      (hE i j - hE i (j + 1) + (vE (i + 1) j - vE i j)) =
      (∑ i ∈ range N, (hE i 0 - hE i N)) + (∑ j ∈ range N, (vE N j - vE 0 j)) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_range_sub' (fun j => hE i j) N
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_range_sub (fun i => vE i j) N
  have hvert : ∑ j ∈ range N, (vE N j - vE 0 j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h1 : v N (j + 1) = v 0 (j + 1) := by
      dsimp only [v]
      rw [div_self (ne_of_gt hNpos), Nat.cast_zero, zero_div]
      exact hH_per _
    have h2 : v N j = v 0 j := by
      dsimp only [v]
      rw [div_self (ne_of_gt hNpos), Nat.cast_zero, zero_div]
      exact hH_per _
    simp [vE, h1, h2]
  have hbot : ∀ i ∈ range N, hE i 0 = 0 := by
    intro i _
    have h1 : v (i + 1) 0 = v i 0 := by
      dsimp only [v]
      rw [Nat.cast_zero, zero_div, hH_zero]
      exact (hH_zero _).symm
    have hne : v i 0 ≠ 0 := by intro h; have := hv_norm i 0; simp [h] at this
    simp [hE, h1, div_self hne]
  have htop : ∀ i ∈ range N, hE i N = 2 * Real.pi / N := by
    intro i _
    have h1 : v i N = Complex.exp ((2 * Real.pi * ((i : ℝ) / N) : ℝ) * Complex.I) := by
      dsimp only [v]
      rw [div_self (ne_of_gt hNpos)]
      exact hH_one _
    have h2 : v (i + 1) N = Complex.exp ((2 * Real.pi * (((i + 1 : ℕ) : ℝ) / N) : ℝ) * Complex.I) := by
      dsimp only [v]
      rw [div_self (ne_of_gt hNpos)]
      exact hH_one _
    have hdiv : v (i + 1) N / v i N = Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      rw [h1, h2, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    dsimp only [hE]
    rw [hdiv, Complex.exp_mul_I]
    apply Complex.arg_cos_add_sin_mul_I
    have hpi := Real.pi_pos
    have hNge : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    refine ⟨?_, ?_⟩
    · linarith [div_pos (by linarith : 0 < 2 * Real.pi) hNpos]
    · rw [div_le_iff₀ hNpos]
      nlinarith
  have hhor : ∑ i ∈ range N, (hE i 0 - hE i N) = -(2 * Real.pi) := by
    have hterm : ∑ i ∈ range N, (hE i 0 - hE i N) = ∑ _i ∈ range N, (-(2 * Real.pi / N)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hbot i hi, htop i hi, zero_sub]
    rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hNpos]
  rw [hsplit, hvert, hhor, add_zero] at hsum0
  linarith [Real.pi_pos]

private lemma brouwer_complex
    (f : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (hf : Continuous f) :
    ∃ z, f z = z := by
  by_contra hnofix
  push Not at hnofix
  let v : closedBall (0 : ℂ) 1 → ℂ := fun z => z.val - (f z).val
  have hv_ne : ∀ z, v z ≠ 0 := by
    intro z h
    apply hnofix z
    apply Subtype.ext
    exact (sub_eq_zero.mp h).symm
  have hv_cont : Continuous v := continuous_subtype_val.sub (continuous_subtype_val.comp hf)
  let a : closedBall (0 : ℂ) 1 → ℝ := fun z => ‖v z‖ ^ 2
  let b : closedBall (0 : ℂ) 1 → ℝ := fun z => z.val.re * (v z).re + z.val.im * (v z).im
  let c : closedBall (0 : ℂ) 1 → ℝ := fun z => ‖z.val‖ ^ 2 - 1
  have ha_pos : ∀ z, 0 < a z := fun z => sq_pos_of_pos (norm_pos_iff.mpr (hv_ne z))
  have hc_nonpos : ∀ z, c z ≤ 0 := by
    intro z
    have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    dsimp only [c]
    nlinarith [norm_nonneg z.val]
  have hdisc : ∀ z, 0 ≤ (b z) ^ 2 - a z * c z := by
    intro z
    have h1 : 0 ≤ (b z) ^ 2 := sq_nonneg _
    have h2 : a z * c z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (ha_pos z)) (hc_nonpos z)
    linarith
  let t : closedBall (0 : ℂ) 1 → ℝ := fun z => (-b z + Real.sqrt ((b z) ^ 2 - a z * c z)) / a z
  have ha_cont : Continuous a := (hv_cont.norm).pow 2
  have hb_cont : Continuous b :=
    ((Complex.continuous_re.comp continuous_subtype_val).mul (Complex.continuous_re.comp hv_cont)).add
    ((Complex.continuous_im.comp continuous_subtype_val).mul (Complex.continuous_im.comp hv_cont))
  have hc_cont : Continuous c := ((continuous_subtype_val.norm).pow 2).sub continuous_const
  have ht_cont : Continuous t :=
    (hb_cont.neg.add (Real.continuous_sqrt.comp ((hb_cont.pow 2).sub (ha_cont.mul hc_cont)))).div
      ha_cont (fun z => ne_of_gt (ha_pos z))
  let r : closedBall (0 : ℂ) 1 → ℂ := fun z => z.val + (t z : ℂ) * v z
  have hr_cont : Continuous r :=
    continuous_subtype_val.add ((Complex.continuous_ofReal.comp ht_cont).mul hv_cont)
  have hr_norm : ∀ z, ‖r z‖ = 1 := by
    intro z
    have hsq : ‖r z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (r z).re = z.val.re + t z * (v z).re := by simp [r]
      have him : (r z).im = z.val.im + t z * (v z).im := by simp [r]
      rw [hre, him]
      have hzsq : z.val.re ^ 2 + z.val.im ^ 2 = ‖z.val‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hvsq : (v z).re ^ 2 + (v z).im ^ 2 = a z := by
        dsimp only [a]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hquad : a z * (t z) ^ 2 + 2 * b z * t z + c z = 0 := by
        have hane : a z ≠ 0 := ne_of_gt (ha_pos z)
        have hs : Real.sqrt ((b z) ^ 2 - a z * c z) ^ 2 = (b z) ^ 2 - a z * c z :=
          Real.sq_sqrt (hdisc z)
        dsimp only [t]
        field_simp [hane]
        nlinarith [hs]
      dsimp only [b, c] at hquad
      nlinarith [hzsq, hvsq, hquad]
    nlinarith [norm_nonneg (r z)]
  have hr_bdy : ∀ z : closedBall (0 : ℂ) 1, ‖z.val‖ = 1 → r z = z.val := by
    intro z hz
    have hc0 : c z = 0 := by dsimp only [c]; rw [hz]; norm_num
    have hb0 : 0 ≤ b z := by
      have hf1 : ‖(f z).val‖ ≤ 1 := mem_closedBall_zero_iff.mp (f z).property
      have hfsq : (f z).val.re ^ 2 + (f z).val.im ^ 2 ≤ 1 := by
        have := Complex.normSq_eq_norm_sq (f z).val
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg (f z).val]
      have hzsq : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z.val
        rw [hz, one_pow, Complex.normSq_apply] at this
        linarith
      dsimp only [b, v]
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (z.val.re - (f z).val.re), sq_nonneg (z.val.im - (f z).val.im)]
    have ht0 : t z = 0 := by
      dsimp only [t]
      rw [hc0, mul_zero, sub_zero, Real.sqrt_sq hb0]
      simp
    simp [r, ht0]
  exact no_retraction_disk r hr_cont hr_norm hr_bdy

theorem OMA.solution : OMA.R_mo_3332_R1.H1 := by
  intro h hh
  let e1 : closedBall (0 : ℂ) 1 → closedBall (0 : E2) 1 := fun z =>
    ⟨ofC z.val, mem_closedBall_zero_iff.mpr (by rw [norm_ofC]; exact mem_closedBall_zero_iff.mp z.property)⟩
  let e2 : closedBall (0 : E2) 1 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨toC x.val, mem_closedBall_zero_iff.mpr (by rw [norm_toC]; exact mem_closedBall_zero_iff.mp x.property)⟩
  have he1 : Continuous e1 := (continuous_ofC.comp continuous_subtype_val).subtype_mk _
  have he2 : Continuous e2 := (continuous_toC.comp continuous_subtype_val).subtype_mk _
  obtain ⟨z, hz⟩ := brouwer_complex (e2 ∘ h ∘ e1) (he2.comp (hh.comp he1))
  refine ⟨e1 z, ?_⟩
  apply Subtype.ext
  have hval : toC (h (e1 z)).val = z.val := congrArg Subtype.val hz
  have hval' := congrArg ofC hval
  rw [ofC_toC] at hval'
  exact hval'
