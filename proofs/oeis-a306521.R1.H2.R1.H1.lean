import OMAReductions.R_oeis_a306521_R1_H2_R1

-- Credit: @GusEllerm

open OMA.R_oeis_a306521_R1_H2_R1

private noncomputable def f (x : ℝ) : ℝ :=
  Real.sqrt (x / Real.log x)

private noncomputable def df (x : ℝ) : ℝ :=
  (Real.log x - 1) / (2 * (Real.log x) ^ 2 * f x)

private lemma three_lt_log_of_ge {x : ℝ} (hx : 25 ≤ x) : 3 < Real.log x := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 < 25 := by
    have he : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith [sq_nonneg (Real.exp 1)]
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith

private lemma f_pos {x : ℝ} (hx : 25 ≤ x) : 0 < f x := by
  have hlog : 0 < Real.log x := by linarith [three_lt_log_of_ge hx]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) hlog)

private lemma df_pos {x : ℝ} (hx : 25 ≤ x) : 0 < df x := by
  have hlog : 3 < Real.log x := three_lt_log_of_ge hx
  have hsub : 0 < Real.log x - 1 := by linarith
  have hf : 0 < f x := f_pos hx
  unfold df
  positivity

private lemma hasDerivAt_f {x : ℝ} (hx : 25 ≤ x) : HasDerivAt f (df x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog : 3 < Real.log x := three_lt_log_of_ge hx
  have hlog0 : Real.log x ≠ 0 := by linarith
  have hg : HasDerivAt (fun t : ℝ => t / Real.log t)
      ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) x :=
    (hasDerivAt_id x).div (Real.hasDerivAt_log hx0) hlog0
  have hdiv_pos : x / Real.log x ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t / Real.log t))
      (((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) / (2 * Real.sqrt (x / Real.log x))) x :=
    hg.sqrt hdiv_pos
  have heq : ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) / (2 * Real.sqrt (x / Real.log x)) = df x := by
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    rw [hxx]
    unfold df f
    ring
  rw [heq] at hsqrt
  exact hsqrt

private lemma df_sq {x : ℝ} (hx : 25 ≤ x) :
    (df x) ^ 2 = (Real.log x - 1) ^ 2 / (4 * x * (Real.log x) ^ 3) := by
  have hlog : 3 < Real.log x := three_lt_log_of_ge hx
  have hlog0 : Real.log x ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  have hfsq : (f x) ^ 2 = x / Real.log x :=
    Real.sq_sqrt (div_pos (by linarith) (by linarith)).le
  unfold df
  rw [div_pow, mul_pow, hfsq]
  field_simp
  ring

private lemma df_antitone : AntitoneOn df (Set.Ici 25) := by
  let h : ℝ → ℝ := fun x => (Real.log x - 1) ^ 2 / (4 * x * (Real.log x) ^ 3)
  have hh : AntitoneOn h (Set.Ici 25) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 25)
    · intro x hx
      have hx25 : 25 ≤ x := hx
      have hlog : 3 < Real.log x := three_lt_log_of_ge hx25
      have h1 : ContinuousAt (fun t => (Real.log t - 1) ^ 2) x :=
        ((Real.continuousAt_log (by linarith)).sub continuousAt_const).pow 2
      have h2 : ContinuousAt (fun t => 4 * t * (Real.log t) ^ 3) x :=
        (continuousAt_const.mul continuousAt_id).mul ((Real.continuousAt_log (by linarith)).pow 3)
      have hpos : 0 < 4 * x * (Real.log x) ^ 3 := by positivity
      exact (h1.div h2 hpos.ne').continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx25 : 25 ≤ x := hx.le
      have hx0 : x ≠ 0 := by linarith
      have hlog : 3 < Real.log x := three_lt_log_of_ge hx25
      have h1 : DifferentiableAt ℝ (fun t => (Real.log t - 1) ^ 2) x :=
        ((Real.differentiableAt_log hx0).sub (differentiableAt_const 1)).pow 2
      have h2 : DifferentiableAt ℝ (fun t => 4 * t * (Real.log t) ^ 3) x :=
        ((differentiableAt_const 4).mul differentiableAt_id).mul ((Real.differentiableAt_log hx0).pow 3)
      exact (h1.div h2 (by positivity)).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx25 : 25 ≤ x := hx.le
      have hx0 : x ≠ 0 := by linarith
      have hlog : 3 < Real.log x := three_lt_log_of_ge hx25
      have hlog0 : Real.log x ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun t => (Real.log t - 1) ^ 2)
          (2 * (Real.log x - 1) ^ (2 - 1) * x⁻¹) x := by
        exact ((Real.hasDerivAt_log hx0).sub_const 1).pow 2
      have hd2 : HasDerivAt (fun t => 4 * t * (Real.log t) ^ 3)
          ((4 * 1) * (Real.log x) ^ 3 + (4 * x) * (3 * (Real.log x) ^ (3 - 1) * x⁻¹)) x := by
        have ha : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) x := (hasDerivAt_id x).const_mul 4
        have hb : HasDerivAt (fun t => (Real.log t) ^ 3) (3 * (Real.log x) ^ (3 - 1) * x⁻¹) x :=
          (Real.hasDerivAt_log hx0).pow 3
        exact ha.mul hb
      have hdh : HasDerivAt h
          ((2 * (Real.log x - 1) ^ (2 - 1) * x⁻¹ * (4 * x * (Real.log x) ^ 3) -
            (Real.log x - 1) ^ 2 * ((4 * 1) * (Real.log x) ^ 3 +
              (4 * x) * (3 * (Real.log x) ^ (3 - 1) * x⁻¹))) /
            (4 * x * (Real.log x) ^ 3) ^ 2) x :=
        hd1.div hd2 (by positivity)
      rw [hdh.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hnum : 2 * (Real.log x - 1) ^ (2 - 1) * x⁻¹ * (4 * x * (Real.log x) ^ 3) -
          (Real.log x - 1) ^ 2 * ((4 * 1) * (Real.log x) ^ 3 +
            (4 * x) * (3 * (Real.log x) ^ (3 - 1) * x⁻¹)) =
          4 * (Real.log x - 1) * (Real.log x) ^ 2 * (3 - (Real.log x) ^ 2) := by
        field_simp
        ring
      rw [hnum]
      have hp1 : 0 < 4 * (Real.log x - 1) * (Real.log x) ^ 2 := by
        have hsub : 0 < Real.log x - 1 := by linarith
        positivity
      have hp2 : 3 - (Real.log x) ^ 2 < 0 := by nlinarith
      nlinarith
  intro a ha b hb hab
  have hle : h b ≤ h a := hh ha hb hab
  dsimp only [h] at hle
  rw [← df_sq ha, ← df_sq hb] at hle
  have hda : 0 < df a := df_pos ha
  have hdb : 0 < df b := df_pos hb
  nlinarith

private lemma f_strictMono : StrictMonoOn f (Set.Ici 25) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 25)
  · intro x hx
    exact (hasDerivAt_f hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_f hx.le).deriv]
    exact df_pos hx.le

private lemma f_mvt_bounds {a b : ℝ} (ha : 25 ≤ a) (hab : a ≤ b) :
    df b * (b - a) ≤ f b - f a ∧ f b - f a ≤ df a * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc a b) := fun x hx =>
      (hasDerivAt_f (le_trans ha hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo a b) := fun x hx =>
      (hasDerivAt_f (le_trans ha hx.1.le)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hc25 : 25 ≤ c := le_trans ha hc.1.le
    rw [(hasDerivAt_f hc25).deriv] at hce
    have hba : 0 < b - a := sub_pos.mpr hlt
    have heq : f b - f a = df c * (b - a) := by
      rw [hce, div_mul_cancel₀ _ hba.ne']
    rw [heq]
    have h1 : df b ≤ df c := df_antitone hc25 (le_trans ha hab) hc.2.le
    have h2 : df c ≤ df a := df_antitone ha hc25 hc.1.le
    exact ⟨mul_le_mul_of_nonneg_right h1 hba.le, mul_le_mul_of_nonneg_right h2 hba.le⟩

private lemma f_at_25_lt_3 : f 25 < 3 := by
  have hlog : 3 < Real.log 25 := three_lt_log_of_ge le_rfl
  unfold f
  have hdiv : (25 : ℝ) / Real.log 25 < 9 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h3 : (3 : ℝ) = Real.sqrt 9 := by norm_num
  rw [h3]
  exact Real.sqrt_lt_sqrt (div_nonneg (by norm_num) (by linarith)) hdiv

private lemma log_le_eight_root8 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  let s := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hs_pos : 0 < s := by positivity
  have hs8 : s ^ 8 = x := by
    have h1 : s ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
    calc s ^ 8 = ((s ^ 2) ^ 2) ^ 2 := by ring
      _ = x := by rw [h1, h2, h3]
  have hlog : Real.log x = 8 * Real.log s := by
    rw [← hs8, Real.log_pow]; ring
  rw [hlog]
  have hle : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

private lemma f_unbounded (M : ℝ) : ∃ x : ℝ, 25 ≤ x ∧ M ≤ f x := by
  let t : ℝ := max 25 (max M 1)
  let x : ℝ := 64 * t ^ 8
  have ht1 : 1 ≤ t := le_trans (le_max_right M 1) (le_max_right 25 _)
  have htM : M ≤ t := le_trans (le_max_left M 1) (le_max_right 25 _)
  have ht25 : 25 ≤ t := le_max_left 25 _
  have hx25 : 25 ≤ x := by
    dsimp only [x]
    have : (1 : ℝ) ≤ t ^ 8 := one_le_pow₀ ht1
    nlinarith
  refine ⟨x, hx25, ?_⟩
  have hlog_pos : 0 < Real.log x := by linarith [three_lt_log_of_ge hx25]
  have hroot8 : Real.sqrt (Real.sqrt (Real.sqrt x)) ≤ 2 * t := by
    have h2t : 0 ≤ 2 * t := by linarith
    have hsq : x ≤ (2 * t) ^ 8 := by dsimp only [x]; nlinarith [pow_pos (by linarith : (0 : ℝ) < t) 8]
    have h1 : Real.sqrt x ≤ (2 * t) ^ 4 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [hsq]⟩
    have h2 : Real.sqrt (Real.sqrt x) ≤ (2 * t) ^ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [h1]⟩
    rw [Real.sqrt_le_iff]
    exact ⟨h2t, h2⟩
  have hlog_le : Real.log x ≤ 16 * t := by
    have := log_le_eight_root8 (by linarith : (1 : ℝ) ≤ x)
    linarith
  have hge : t ^ 2 ≤ x / Real.log x := by
    rw [le_div_iff₀ hlog_pos]
    dsimp only [x]
    have ht5 : 1 ≤ t ^ 5 := one_le_pow₀ ht1
    nlinarith [mul_le_mul_of_nonneg_left hlog_le (sq_nonneg t),
      mul_le_mul_of_nonneg_left ht5 (by positivity : (0 : ℝ) ≤ t ^ 3)]
  have hft : t ≤ f x := by
    unfold f
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ t)]
    exact Real.sqrt_le_sqrt hge
  linarith

private lemma exists_f_eq {y : ℝ} (hy : 3 ≤ y) : ∃ x : ℝ, 25 ≤ x ∧ f x = y := by
  obtain ⟨b, hb25, hby⟩ := f_unbounded y
  have hcont : ContinuousOn f (Set.Icc 25 b) := fun x hx =>
    (hasDerivAt_f hx.1).continuousAt.continuousWithinAt
  have hmem : y ∈ Set.Icc (f 25) (f b) := ⟨le_trans f_at_25_lt_3.le hy, hby⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hb25 hcont hmem
  exact ⟨x, hx.1, hfx⟩

private lemma card_nat_Ico_bounds {a b : ℝ} {n : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ n + 1) :
    b - a - 1 ≤ (((Finset.Icc 2 n).filter (fun m : ℕ => a ≤ (m : ℝ) ∧ (m : ℝ) < b)).card : ℝ) ∧
    (((Finset.Icc 2 n).filter (fun m : ℕ => a ≤ (m : ℝ) ∧ (m : ℝ) < b)).card : ℝ) ≤ b - a + 1 := by
  let lo := Nat.ceil a
  let hi := Nat.ceil b
  have hlo2 : 2 ≤ lo := by
    have : (2 : ℝ) ≤ lo := le_trans ha (Nat.le_ceil a)
    exact_mod_cast this
  have hlo_hi : lo ≤ hi := Nat.ceil_mono hab
  have hhi_n : hi ≤ n + 1 := Nat.ceil_le.mpr (by exact_mod_cast hb)
  have hset : (Finset.Icc 2 n).filter (fun m : ℕ => a ≤ (m : ℝ) ∧ (m : ℝ) < b) =
      Finset.Ico lo hi := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    have h1 : a ≤ (m : ℝ) ↔ lo ≤ m := Nat.ceil_le.symm
    have h2 : (m : ℝ) < b ↔ m < hi := Nat.lt_ceil.symm
    rw [h1, h2]
    omega
  rw [hset, Nat.card_Ico, Nat.cast_sub hlo_hi]
  have ha1 : a ≤ (lo : ℝ) := Nat.le_ceil a
  have ha2 : (lo : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb1 : b ≤ (hi : ℝ) := Nat.le_ceil b
  have hb2 : (hi : ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith)
  constructor <;> linarith

private lemma fract_Ico_iff {t : ℝ} {k : ℕ} (hk1 : (k : ℝ) ≤ t) (hk2 : t < (k : ℝ) + 1) :
    Int.fract t ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) ↔ (k : ℝ) + 1 / 2 ≤ t ∧ t < (k : ℝ) + 3 / 4 := by
  have hfl : ⌊t⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
  simp only [Int.fract, hfl, Int.cast_natCast, Set.mem_Ico]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma block_bound {k n : ℕ} (hk : 3 ≤ k)
    {x0 x1 : ℝ} (hx0 : 25 ≤ x0) (hfx0 : f x0 = k) (hx1 : 25 ≤ x1) (hfx1 : f x1 = (k : ℝ) + 1)
    (hx1n : x1 ≤ (n : ℝ) + 1) :
    let B := (Finset.Icc 2 n).filter (fun m : ℕ => 25 ≤ m ∧ (k : ℝ) ≤ f m ∧ f m < (k : ℝ) + 1)
    let G := B.filter (fun m : ℕ => Int.fract (f m) ∈ Set.Ico (1 / 2 : ℝ) (3 / 4))
    |(4 : ℝ) * G.card - B.card| ≤ 5 + (1 / df x1 - 1 / df x0) := by
  intro B G
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨y, hy25, hfy⟩ := exists_f_eq (y := (k : ℝ) + 1 / 2) (by linarith)
  obtain ⟨z, hz25, hfz⟩ := exists_f_eq (y := (k : ℝ) + 3 / 4) (by linarith)
  have hxy : x0 ≤ y := by
    by_contra hlt; push Not at hlt
    have := f_strictMono hy25 hx0 hlt
    linarith
  have hyz : y ≤ z := by
    by_contra hlt; push Not at hlt
    have := f_strictMono hz25 hy25 hlt
    linarith
  have hzx1 : z ≤ x1 := by
    by_contra hlt; push Not at hlt
    have := f_strictMono hx1 hz25 hlt
    linarith
  have hx01 : x0 ≤ x1 := le_trans hxy (le_trans hyz hzx1)
  have hB_eq : B = (Finset.Icc 2 n).filter (fun m : ℕ => x0 ≤ (m : ℝ) ∧ (m : ℝ) < x1) := by
    ext m
    simp only [B, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, hm25, hlo, hhi⟩
      have hm25' : (25 : ℝ) ≤ m := by exact_mod_cast hm25
      refine ⟨hm, ?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have := f_strictMono hm25' hx0 hlt; linarith
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← heq] at hhi; linarith
        · have := f_strictMono hx1 hm25' hlt; linarith
    · rintro ⟨hm, hlo, hhi⟩
      have hm25' : (25 : ℝ) ≤ m := le_trans hx0 hlo
      have hm25 : 25 ≤ m := by exact_mod_cast hm25'
      refine ⟨hm, hm25, ?_, ?_⟩
      · rcases eq_or_lt_of_le hlo with heq | hlt
        · rw [← heq]; linarith
        · have := f_strictMono hx0 hm25' hlt; linarith
      · have := f_strictMono hm25' hx1 hhi; linarith
  have hG_eq : G = (Finset.Icc 2 n).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) < z) := by
    ext m
    simp only [G, B, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm, hm25, hlo, hhi⟩, hfr⟩
      rw [fract_Ico_iff hlo hhi] at hfr
      have hm25' : (25 : ℝ) ≤ m := by exact_mod_cast hm25
      refine ⟨hm, ?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have := f_strictMono hm25' hy25 hlt; linarith
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← heq] at hfr; linarith
        · have := f_strictMono hz25 hm25' hlt; linarith
    · rintro ⟨hm, hlo, hhi⟩
      have hm25' : (25 : ℝ) ≤ m := le_trans hy25 hlo
      have hm25 : 25 ≤ m := by exact_mod_cast hm25'
      have hfm_lo : (k : ℝ) + 1 / 2 ≤ f m := by
        rcases eq_or_lt_of_le hlo with heq | hlt
        · rw [← heq, hfy]
        · have := f_strictMono hy25 hm25' hlt; linarith
      have hfm_hi : f m < (k : ℝ) + 3 / 4 := by
        have := f_strictMono hm25' hz25 hhi; linarith
      refine ⟨⟨hm, hm25, by linarith, by linarith⟩, ?_⟩
      exact (fract_Ico_iff (by linarith) (by linarith)).mpr ⟨hfm_lo, hfm_hi⟩
  have hB_card := card_nat_Ico_bounds (by linarith) hx01 hx1n
  have hG_card := card_nat_Ico_bounds (by linarith) hyz (le_trans hzx1 hx1n)
  rw [← hB_eq] at hB_card
  rw [← hG_eq] at hG_card
  have hmvt_B := f_mvt_bounds hx0 hx01
  have hmvt_G := f_mvt_bounds hy25 hyz
  have hdf0 : 0 < df x0 := df_pos hx0
  have hdf1 : 0 < df x1 := df_pos hx1
  have hdy : df y ≤ df x0 := df_antitone hx0 hy25 hxy
  have hdz : df x1 ≤ df z := df_antitone hz25 hx1 hzx1
  have hB_lo : 1 / df x0 ≤ x1 - x0 := by
    rw [div_le_iff₀ hdf0]; linarith [hmvt_B.2]
  have hB_hi : x1 - x0 ≤ 1 / df x1 := by
    rw [le_div_iff₀ hdf1]; linarith [hmvt_B.1]
  have hG_lo : 1 / (4 * df x0) ≤ z - y := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : f z - f y ≤ df x0 * (z - y) :=
      le_trans hmvt_G.2 (mul_le_mul_of_nonneg_right hdy (sub_nonneg.mpr hyz))
    linarith
  have hG_hi : z - y ≤ 1 / (4 * df x1) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : df x1 * (z - y) ≤ f z - f y :=
      le_trans (mul_le_mul_of_nonneg_right hdz (sub_nonneg.mpr hyz)) hmvt_G.1
    linarith
  have h4G_lo : 1 / df x0 ≤ 4 * (z - y) := by
    have : 4 * (1 / (4 * df x0)) = 1 / df x0 := by field_simp
    linarith
  have h4G_hi : 4 * (z - y) ≤ 1 / df x1 := by
    have : 4 * (1 / (4 * df x1)) = 1 / df x1 := by field_simp
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma inv_df_bound {x : ℝ} (hx : 25 ≤ x) :
    1 / df x ≤ 100 * (Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 6 := by
  have hlog : 3 < Real.log x := three_lt_log_of_ge hx
  have hf : 0 < f x := f_pos hx
  have hdf : 0 < df x := df_pos hx
  let s := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hs_pos : 0 < s := by positivity
  have hs1 : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hs8 : s ^ 8 = x := by
    have h1 : s ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
    calc s ^ 8 = ((s ^ 2) ^ 2) ^ 2 := by ring
      _ = x := by rw [h1, h2, h3]
  have hlog_le : Real.log x ≤ 8 * s := log_le_eight_root8 (by linarith)
  have hinv_eq : 1 / df x = 2 * (Real.log x) ^ 2 * f x / (Real.log x - 1) := by
    unfold df; field_simp
  rw [hinv_eq]
  have hfx_le : f x ≤ s ^ 4 := by
    unfold f
    have hdiv : x / Real.log x ≤ x := div_le_self (by linarith) (by linarith)
    have hsq : Real.sqrt x = s ^ 4 := by
      have h1 : s ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc Real.sqrt x = (Real.sqrt (Real.sqrt x)) ^ 2 := h2.symm
        _ = (s ^ 2) ^ 2 := by rw [h1]
        _ = s ^ 4 := by ring
    rw [← hsq]
    exact Real.sqrt_le_sqrt hdiv
  have hnum : 2 * (Real.log x) ^ 2 * f x ≤ 128 * s ^ 6 := by
    have hlsq : (Real.log x) ^ 2 ≤ (8 * s) ^ 2 := by nlinarith
    have h1 : 2 * (Real.log x) ^ 2 * f x ≤ 2 * (8 * s) ^ 2 * s ^ 4 := by
      have : 0 ≤ 2 * (Real.log x) ^ 2 := by positivity
      calc 2 * (Real.log x) ^ 2 * f x
          ≤ 2 * (Real.log x) ^ 2 * s ^ 4 := mul_le_mul_of_nonneg_left hfx_le this
        _ ≤ 2 * (8 * s) ^ 2 * s ^ 4 := by nlinarith [pow_nonneg hs_pos.le 4]
    linarith [show 2 * (8 * s) ^ 2 * s ^ 4 = 128 * s ^ 6 by ring]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hs_pos.le 6]

private lemma main_error_bound {n : ℕ} (hn100 : 100 ≤ n)
    (hs_ge10 : (10 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) :
    let W := fun (m : ℕ) => Int.fract (f (m : ℝ)) ∈ Set.Ico (1 / 2 : ℝ) (3 / 4)
    |(4 : ℝ) * (((Finset.Icc 2 n).filter W).card : ℝ) - (n : ℝ)| ≤
      600 * (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 6 := by
  intro W
  have hn25 : (25 : ℝ) ≤ n := by exact_mod_cast (by omega : 25 ≤ n)
  let s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  have hs_pos : 0 < s := by positivity
  have hs8 : s ^ 8 = (n : ℝ) := by
    have h1 : s ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    calc s ^ 8 = ((s ^ 2) ^ 2) ^ 2 := by ring
      _ = (n : ℝ) := by rw [h1, h2, h3]
  have hfn_ge : (4 : ℝ) ≤ f n := by
    have hlog : Real.log (n : ℝ) ≤ 8 * s := log_le_eight_root8 (by linarith)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [three_lt_log_of_ge hn25]
    have hdiv : (16 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hs7 : (10 : ℝ) ^ 7 ≤ s ^ 7 := pow_le_pow_left₀ (by norm_num) hs_ge10 7
      have hmul : 16 * (8 * s) ≤ s ^ 8 := by nlinarith
      linarith
    have h4 : (4 : ℝ) = Real.sqrt 16 := by norm_num
    rw [h4]; exact Real.sqrt_le_sqrt hdiv
  let K : ℕ := Nat.floor (f n)
  have hK4 : 4 ≤ K := Nat.le_floor (by exact_mod_cast hfn_ge)
  have hK_le : (K : ℝ) ≤ f n := Nat.floor_le (f_pos hn25).le
  have hK_lt : f n < (K : ℝ) + 1 := Nat.lt_floor_add_one (f n)
  have hxs : ∀ k : ℕ, 3 ≤ k → ∃ x : ℝ, 25 ≤ x ∧ f x = k := fun k hk =>
    exists_f_eq (by exact_mod_cast hk)
  choose x0 hx25_0 hfx_0 using hxs
  let x : ℕ → ℝ := fun k => if h : 3 ≤ k then x0 k h else 25
  have hx25 : ∀ k : ℕ, 3 ≤ k → 25 ≤ x k := fun k hk => by dsimp only [x]; rw [dif_pos hk]; exact hx25_0 k hk
  have hfx : ∀ k : ℕ, 3 ≤ k → f (x k) = k := fun k hk => by dsimp only [x]; rw [dif_pos hk]; exact hfx_0 k hk
  have hxK_le_n : x K ≤ n := by
    by_contra hgt; push Not at hgt
    have := f_strictMono hn25 (hx25 K (by omega)) hgt
    rw [hfx K (by omega)] at this
    linarith
  have hx_mono : ∀ k1 k2 : ℕ, 3 ≤ k1 → 3 ≤ k2 → k1 ≤ k2 → x k1 ≤ x k2 := by
    intro k1 k2 h1 h2 h12
    by_contra hgt; push Not at hgt
    have := f_strictMono (hx25 k2 h2) (hx25 k1 h1) hgt
    rw [hfx k1 h1, hfx k2 h2] at this
    have : (k1 : ℝ) ≤ k2 := by exact_mod_cast h12
    linarith
  let I : Finset ℕ := Finset.Icc 2 n
  let B : ℕ → Finset ℕ := fun k =>
    I.filter (fun (m : ℕ) => 25 ≤ m ∧ (k : ℝ) ≤ f (m : ℝ) ∧ f (m : ℝ) < (k : ℝ) + 1)
  let S_small : Finset ℕ := I.filter (fun (m : ℕ) => m < 25 ∨ (25 ≤ m ∧ f (m : ℝ) < 3))
  let S_tail : Finset ℕ := I.filter (fun (m : ℕ) => 25 ≤ m ∧ (K : ℝ) ≤ f (m : ℝ))
  let S_mid : Finset ℕ := (Finset.Ico 3 K).biUnion B
  have hdisj_B : Set.PairwiseDisjoint (↑(Finset.Ico 3 K) : Set ℕ) B := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [B, Finset.mem_filter] at hm1 hm2
    rcases lt_or_gt_of_ne hne with h | h
    · have : (k1 : ℝ) + 1 ≤ k2 := by exact_mod_cast h
      linarith
    · have : (k2 : ℝ) + 1 ≤ k1 := by exact_mod_cast h
      linarith
  have hpart : I = S_small ∪ S_mid ∪ S_tail := by
    ext m
    simp only [Finset.mem_union, S_small, S_mid, S_tail, B, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_Ico]
    constructor
    · intro hm
      by_cases hm25 : m < 25
      · exact Or.inl (Or.inl ⟨hm, Or.inl hm25⟩)
      · push Not at hm25
        by_cases h3 : f (m : ℝ) < 3
        · exact Or.inl (Or.inl ⟨hm, Or.inr ⟨hm25, h3⟩⟩)
        · push Not at h3
          by_cases hK : (K : ℝ) ≤ f (m : ℝ)
          · exact Or.inr ⟨hm, hm25, hK⟩
          · push Not at hK
            left; right
            refine ⟨Nat.floor (f (m : ℝ)), ⟨Nat.le_floor h3, ?_⟩, hm, hm25,
              Nat.floor_le (by linarith), Nat.lt_floor_add_one (f (m : ℝ))⟩
            have hfl : (Nat.floor (f (m : ℝ)) : ℝ) < K :=
              lt_of_le_of_lt (Nat.floor_le (by linarith)) hK
            exact_mod_cast hfl
    · rintro ((⟨hm, _⟩ | ⟨k, _, hm, _⟩) | ⟨hm, _⟩) <;> exact hm
  have hd1 : Disjoint S_small S_mid := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [S_small, S_mid, B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico] at h1 h2
    obtain ⟨k, ⟨hk3, _⟩, _, hm25, hlo, _⟩ := h2
    rcases h1.2 with hlt25 | ⟨_, hlt3⟩
    · omega
    · have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
  have hd2 : Disjoint (S_small ∪ S_mid) S_tail := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_union, S_small, S_mid, S_tail, B, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_Ico] at h1 h2
    obtain ⟨_, hm25, hK⟩ := h2
    rcases h1 with ⟨_, hlt25 | ⟨_, hlt3⟩⟩ | ⟨k, ⟨_, hkK⟩, _, _, _, hhi⟩
    · omega
    · have : (4 : ℝ) ≤ K := by exact_mod_cast hK4
      linarith
    · have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK
      linarith
  have hcard_I : (I.card : ℝ) = S_small.card + (∑ k ∈ Finset.Ico 3 K, ((B k).card : ℝ)) + S_tail.card := by
    have hc : I.card = S_small.card + S_mid.card + S_tail.card := by
      rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hm : S_mid.card = ∑ k ∈ Finset.Ico 3 K, (B k).card := Finset.card_biUnion hdisj_B
    rw [hc, hm]; push_cast; ring
  have hcard_W : ((I.filter W).card : ℝ) = (S_small.filter W).card +
      (∑ k ∈ Finset.Ico 3 K, (((B k).filter W).card : ℝ)) + (S_tail.filter W).card := by
    have hpartW : I.filter W = S_small.filter W ∪ S_mid.filter W ∪ S_tail.filter W := by
      rw [hpart, Finset.filter_union, Finset.filter_union]
    have hd1W : Disjoint (S_small.filter W) (S_mid.filter W) :=
      hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hd2W : Disjoint (S_small.filter W ∪ S_mid.filter W) (S_tail.filter W) :=
      (hd2.mono (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _))
    have hmidW : (S_mid.filter W).card = ∑ k ∈ Finset.Ico 3 K, ((B k).filter W).card := by
      have : S_mid.filter W = (Finset.Ico 3 K).biUnion (fun k => (B k).filter W) := by
        ext m
        simp only [S_mid, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨k, hk, hm⟩, hw⟩; exact ⟨k, hk, hm, hw⟩
        · rintro ⟨k, hk, hm, hw⟩; exact ⟨⟨k, hk, hm⟩, hw⟩
      rw [this]
      exact Finset.card_biUnion (fun k1 h1 k2 h2 hne =>
        (hdisj_B h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hc : (I.filter W).card = (S_small.filter W).card + (S_mid.filter W).card + (S_tail.filter W).card := by
      rw [hpartW, Finset.card_union_of_disjoint hd2W, Finset.card_union_of_disjoint hd1W]
    rw [hc, hmidW]; push_cast; ring
  have hsmall_card : (S_small.card : ℝ) ≤ x 3 + 2 := by
    have hsub : S_small ⊆ Finset.Icc 0 (Nat.ceil (x 3)) := by
      intro m hm
      simp only [S_small, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨Nat.zero_le m, ?_⟩
      rcases hm.2 with hlt25 | ⟨hm25, hlt3⟩
      · have h25x : (25 : ℝ) ≤ x 3 := hx25 3 (by omega)
        have hmx : (m : ℝ) ≤ x 3 := le_trans (by exact_mod_cast hlt25.le) h25x
        simpa using Nat.ceil_mono hmx
      · have hm25' : (25 : ℝ) ≤ m := by exact_mod_cast hm25
        have hmx : (m : ℝ) ≤ x 3 := by
          by_contra hgt; push Not at hgt
          have := f_strictMono (hx25 3 (by omega)) hm25' hgt
          rw [hfx 3 (by omega)] at this; norm_num at this; linarith
        simpa using Nat.ceil_mono hmx
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.sub_zero] at hc
    have hlt := Nat.ceil_lt_add_one (by linarith [hx25 3 (by omega)] : 0 ≤ x 3)
    have hc' : (S_small.card : ℝ) ≤ (Nat.ceil (x 3) : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hx3_le : x 3 ≤ 100 := by
    by_contra hgt; push Not at hgt
    have hf100 : (3 : ℝ) < f 100 := by
      have hlog : Real.log 100 < 5 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he5]
        have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        nlinarith [pow_pos hpos 2, pow_pos hpos 3, pow_pos hpos 4]
      have hlog_pos : 0 < Real.log 100 := by linarith [three_lt_log_of_ge (by norm_num : (25 : ℝ) ≤ 100)]
      have hdiv : (9 : ℝ) < 100 / Real.log 100 := by
        rw [lt_div_iff₀ hlog_pos]; linarith
      have h3 : (3 : ℝ) = Real.sqrt 9 := by norm_num
      rw [h3]; exact Real.sqrt_lt_sqrt (by norm_num) hdiv
    have := f_strictMono (by norm_num) (hx25 3 (by omega)) hgt
    rw [hfx 3 (by omega)] at this; norm_num at this; linarith
  have htail_card : (S_tail.card : ℝ) ≤ 1 / df n + 2 := by
    have hsub : S_tail ⊆ I.filter (fun m : ℕ => x K ≤ (m : ℝ) ∧ (m : ℝ) < (n : ℝ) + 1) := by
      intro m hm
      simp only [S_tail, Finset.mem_filter, I, Finset.mem_Icc] at hm ⊢
      refine ⟨hm.1, ?_, by exact_mod_cast (by omega : m < n + 1)⟩
      have hm25' : (25 : ℝ) ≤ m := by exact_mod_cast hm.2.1
      by_contra hlt; push Not at hlt
      have := f_strictMono hm25' (hx25 K (by omega)) hlt
      rw [hfx K (by omega)] at this; linarith
    have hc : (S_tail.card : ℝ) ≤ ((I.filter (fun m : ℕ => x K ≤ (m : ℝ) ∧ (m : ℝ) < (n : ℝ) + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hbd := (card_nat_Ico_bounds (n := n) (by linarith [hx25 K (by omega)])
      (le_trans hxK_le_n (by linarith)) le_rfl).2
    have hmvt := (f_mvt_bounds (hx25 K (by omega)) hxK_le_n).1
    have hdfn : 0 < df n := df_pos hn25
    have hdiff : (n : ℝ) - x K ≤ 1 / df n := by
      rw [le_div_iff₀ hdfn]
      rw [hfx K (by omega)] at hmvt
      linarith
    linarith only [hc, hbd, hdiff]
  have hmid_err : |∑ k ∈ Finset.Ico 3 K, ((4 : ℝ) * ((B k).filter W).card - (B k).card)| ≤
      5 * (K : ℝ) + 1 / df n := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun k => (4 : ℝ) * ((B k).filter W).card - (B k).card) (Finset.Ico 3 K)
    have hterm : ∀ k ∈ Finset.Ico 3 K,
        |(4 : ℝ) * ((B k).filter W).card - (B k).card| ≤
        5 + (1 / df (x (k + 1)) - 1 / df (x k)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hk1 : x (k + 1) ≤ (n : ℝ) + 1 :=
        le_trans (hx_mono (k + 1) K (by omega) (by omega) hk.2) (le_trans hxK_le_n (by linarith))
      exact block_bound hk.1 (hx25 k (by omega)) (hfx k (by omega))
        (hx25 (k + 1) (by omega)) (by simpa [Nat.cast_add, Nat.cast_one] using hfx (k + 1) (by omega)) hk1
    have hsum1 : ∑ k ∈ Finset.Ico 3 K, |(4 : ℝ) * ((B k).filter W).card - (B k).card| ≤
        ∑ k ∈ Finset.Ico 3 K, (5 + (1 / df (x (k + 1)) - 1 / df (x k))) :=
      Finset.sum_le_sum hterm
    have htele : ∀ m : ℕ, 3 ≤ m →
        ∑ k ∈ Finset.Ico 3 m, (1 / df (x (k + 1)) - 1 / df (x k)) =
        1 / df (x m) - 1 / df (x 3) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        ring
    have hsum_eq : ∑ k ∈ Finset.Ico 3 K,
        (5 + (1 / df (x (k + 1)) - 1 / df (x k))) =
        5 * ((K - 3 : ℕ) : ℝ) + (1 / df (x K) - 1 / df (x 3)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        htele K (by omega)]
      ring
    have hK3 : ((K - 3 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 3
    have hdfK : 1 / df (x K) ≤ 1 / df n := by
      have h1 : df n ≤ df (x K) := df_antitone (hx25 K (by omega)) hn25 hxK_le_n
      exact one_div_le_one_div_of_le (df_pos hn25) h1
    have hdf3_pos : 0 < 1 / df (x 3) := one_div_pos.mpr (df_pos (hx25 3 (by omega)))
    linarith only [htri, hsum1, hsum_eq, hK3, hdfK, hdf3_pos]
  have hI_card : (I.card : ℝ) = (n : ℝ) - 1 := by
    have : I.card = n - 1 := by simp [I, Nat.card_Icc]
    rw [this, Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hsum_split : (4 : ℝ) * ((I.filter W).card : ℝ) - (n : ℝ) =
      (4 * ((S_small.filter W).card : ℝ) - S_small.card) +
      (∑ k ∈ Finset.Ico 3 K, ((4 : ℝ) * ((B k).filter W).card - (B k).card)) +
      (4 * ((S_tail.filter W).card : ℝ) - S_tail.card) - 1 := by
    rw [hcard_W, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hcard_I, hI_card]
  have hsmW : ((S_small.filter W).card : ℝ) ≤ S_small.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have htlW : ((S_tail.filter W).card : ℝ) ≤ S_tail.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hK_bd : (K : ℝ) ≤ s ^ 4 := by
    have hfn_le : f n ≤ s ^ 4 := by
      unfold f
      have hlog : 3 < Real.log (n : ℝ) := three_lt_log_of_ge hn25
      have hdiv : (n : ℝ) / Real.log (n : ℝ) ≤ n := div_le_self (by positivity) (by linarith)
      have hsq : Real.sqrt (n : ℝ) = s ^ 4 := by
        have h1 : s ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
        have h2 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
        calc Real.sqrt (n : ℝ) = (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 := h2.symm
          _ = (s ^ 2) ^ 2 := by rw [h1]
          _ = s ^ 4 := by ring
      rw [← hsq]; exact Real.sqrt_le_sqrt hdiv
    linarith only [hK_le, hfn_le]
  have hinv_bd : 1 / df n ≤ 100 * s ^ 6 := inv_df_bound hn25
  have h1 : |4 * ((S_small.filter W).card : ℝ) - S_small.card| ≤ 3 * S_small.card := by
    have h0 : (0 : ℝ) ≤ (S_small.filter W).card := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith only [hsmW, h0]
  have h2 : |4 * ((S_tail.filter W).card : ℝ) - S_tail.card| ≤ 3 * S_tail.card := by
    have h0 : (0 : ℝ) ≤ (S_tail.filter W).card := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith only [htlW, h0]
  have h3 : |(4 : ℝ) * ((I.filter W).card : ℝ) - (n : ℝ)| ≤
      |4 * ((S_small.filter W).card : ℝ) - S_small.card| +
      |∑ k ∈ Finset.Ico 3 K, ((4 : ℝ) * ((B k).filter W).card - (B k).card)| +
      |4 * ((S_tail.filter W).card : ℝ) - S_tail.card| + 1 := by
    rw [hsum_split]
    have a := abs_sub ((4 * ((S_small.filter W).card : ℝ) - S_small.card) +
      (∑ k ∈ Finset.Ico 3 K, ((4 : ℝ) * ((B k).filter W).card - (B k).card)) +
      (4 * ((S_tail.filter W).card : ℝ) - S_tail.card)) 1
    have b := abs_add_le ((4 * ((S_small.filter W).card : ℝ) - S_small.card) +
      (∑ k ∈ Finset.Ico 3 K, ((4 : ℝ) * ((B k).filter W).card - (B k).card)))
      (4 * ((S_tail.filter W).card : ℝ) - S_tail.card)
    have c := abs_add_le (4 * ((S_small.filter W).card : ℝ) - S_small.card)
      (∑ k ∈ Finset.Ico 3 K, ((4 : ℝ) * ((B k).filter W).card - (B k).card))
    simp only [abs_one] at a
    linarith only [a, b, c]
  have hs4_le : s ^ 4 ≤ s ^ 6 := by
    have : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    nlinarith [pow_nonneg hs_pos.le 4]
  have hs6_ge : (1000000 : ℝ) ≤ s ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hs_ge10 6
    norm_num at this; exact this
  linarith only [h1, h2, h3, hsmall_card, hx3_le, htail_card, hmid_err, hK_bd, hinv_bd, hs4_le, hs6_ge]

theorem OMA.solution : OMA.R_oeis_a306521_R1_H2_R1.H1 := by
  intro q
  let s0 : ℕ := 200 * (q + 1) + 10
  let N : ℕ := s0 ^ 8 + 100
  refine ⟨N, fun n hn => ?_⟩
  let W := fun (m : ℕ) => Int.fract (f (m : ℝ)) ∈ Set.Ico (1 / 2 : ℝ) (3 / 4)
  change ((q : ℤ) + 1) * |4 * (((Finset.Icc 2 n).filter W).card : ℤ) - n| < 4 * (n : ℤ)
  have hs0_ge : 10 ≤ s0 := by dsimp only [s0]; omega
  have hn100 : 100 ≤ n := by
    have : 100 ≤ N := by dsimp only [N]; omega
    omega
  let s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  have hs_pos : 0 < s := by positivity
  have hs8 : s ^ 8 = (n : ℝ) := by
    have h1 : s ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    calc s ^ 8 = ((s ^ 2) ^ 2) ^ 2 := by ring
      _ = (n : ℝ) := by rw [h1, h2, h3]
  have hs_ge : (s0 : ℝ) ≤ s := by
    have hpow : ((s0 : ℝ)) ^ 8 ≤ (n : ℝ) := by
      have : s0 ^ 8 ≤ n := by dsimp only [N] at hn; omega
      exact_mod_cast this
    rw [← hs8] at hpow
    by_contra hlt; push Not at hlt
    have : s ^ 8 < ((s0 : ℝ)) ^ 8 := pow_lt_pow_left₀ hlt hs_pos.le (by norm_num)
    linarith
  have hs_ge10 : (10 : ℝ) ≤ s := le_trans (by exact_mod_cast hs0_ge) hs_ge
  have herr_total := main_error_bound hn100 hs_ge10
  have hreal : (((q : ℤ) + 1 : ℤ) : ℝ) *
      |(4 : ℝ) * (((Finset.Icc 2 n).filter W).card : ℝ) - (n : ℝ)| < 4 * (n : ℝ) := by
    have hq_pos : (0 : ℝ) < ((q : ℤ) + 1 : ℤ) := by positivity
    have hq_le : (600 : ℝ) * (((q : ℤ) + 1 : ℤ) : ℝ) < 4 * s ^ 2 := by
      have hsq : (200 * ((q : ℝ) + 1) + 10) ≤ s := by
        have : (s0 : ℝ) = 200 * ((q : ℝ) + 1) + 10 := by dsimp only [s0]; push_cast; ring
        linarith
      have : (((q : ℤ) + 1 : ℤ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
      rw [this]
      nlinarith
    calc (((q : ℤ) + 1 : ℤ) : ℝ) * |(4 : ℝ) * (((Finset.Icc 2 n).filter W).card : ℝ) - (n : ℝ)|
        ≤ (((q : ℤ) + 1 : ℤ) : ℝ) * (600 * s ^ 6) := mul_le_mul_of_nonneg_left herr_total hq_pos.le
      _ = (600 * (((q : ℤ) + 1 : ℤ) : ℝ)) * s ^ 6 := by ring
      _ < (4 * s ^ 2) * s ^ 6 := mul_lt_mul_of_pos_right hq_le (pow_pos hs_pos 6)
      _ = 4 * s ^ 8 := by ring
      _ = 4 * (n : ℝ) := by rw [hs8]
  exact_mod_cast hreal
