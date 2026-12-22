import OMAStatements.S_mo_475957
open MeasureTheory Set Filter
open scoped Topology Interval
namespace OMA.S_mo_475957
private noncomputable def blocks (a b c x : ℝ) : ℝ :=
  if x ≤ 1/2 then a else if x ≤ 11/12 then b else c

private lemma blocks_meas (a b c : ℝ) : Measurable (blocks a b c) := by
  unfold blocks
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

private lemma block_int (a b c l u : ℝ) (φ : ℝ → ℝ) :
    IntervalIntegrable (fun x => φ (blocks a b c x)) volume l u := by
  have hfun : (fun x => φ (blocks a b c x)) = blocks (φ a) (φ b) (φ c) := by
    funext x; simp only [blocks]; split_ifs <;> rfl
  rw [hfun, intervalIntegrable_iff]
  apply (integrableOn_const (C := |φ a|+|φ b|+|φ c|) (s := Ι l u) (by simp)).mono'
    (blocks_meas ..).aestronglyMeasurable
  filter_upwards with x
  simp only [blocks, Real.norm_eq_abs]
  split_ifs <;> linarith [abs_nonneg (φ a),abs_nonneg (φ b),abs_nonneg (φ c)]

private lemma block_cost (a b c : ℝ) (φ : ℝ → ℝ) :
    cost φ (blocks a b c) = (6*φ a+5*φ b+φ c)/12 := by
  let F := fun x => φ (blocks a b c x)
  have split_at (s t u : ℝ) : (∫ x in s..u, F x) = (∫ x in s..t, F x)+(∫ x in t..u, F x) :=
    (intervalIntegral.integral_add_adjacent_intervals (block_int a b c s t φ) (block_int a b c t u φ)).symm
  have const_at {s t y : ℝ} (hst : s ≤ t) (H : ∀ x ∈ Ioc s t, F x = y) :
      (∫ x in s..t, F x) = (t-s)*y := by
    rw [← show (∫ _x in s..t,y) = (t-s)*y by simp,
      intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst]
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioc).mono H
  change (∫ x in 0..1, F x) = _
  rw [split_at 0 (1/2) 1, split_at (1/2) (11/12) 1,
    const_at (y := φ a) (by norm_num : (0:ℝ) ≤ 1/2) (fun x hx => by simp only [F,blocks,if_pos hx.2]),
    const_at (y := φ b) (by norm_num : (1/2:ℝ) ≤ 11/12) (fun x hx => by simp only [F,blocks,if_neg (not_le.mpr hx.1),if_pos hx.2]),
    const_at (y := φ c) (by norm_num : (11/12:ℝ) ≤ 1) (fun x hx => by
      have hx' : ¬ x ≤ 1/2 := by linarith [hx.1]
      simp only [F,blocks,if_neg hx',if_neg (not_le.mpr hx.1)])]
  ring

private noncomputable def A := blocks (2/5) (8/5) (8/5)
private noncomputable def B := blocks (4/5) (4/5) (16/5)

private lemma endpoints (m : ℕ) (hm : 2 ≤ m) : power m A < power m B := by
  change cost _ (blocks _ _ _) < cost _ (blocks _ _ _)
  rw [block_cost, block_cost]
  try dsimp only
  have h4 : (4:ℝ)^m = (2^m)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have h8 : (8:ℝ)^m = (2^m)^3 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have h16 : (16:ℝ)^m = (2^m)^4 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hge : 4 ≤ (2:ℝ)^m := calc
    4 = (2:ℝ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm
  have hlt : 0 < ((2:ℝ)^m-1) * (2^m-2) * (2^m-3) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  simp only [div_pow,h4,h8,h16]
  field_simp
  linarith

private lemma entropy_flip : info B < info A := by
  change cost _ (blocks _ _ _) < cost _ (blocks _ _ _)
  rw [block_cost,block_cost]
  try dsimp only
  have hlog (n : ℕ) : Real.log ((2:ℝ)^n / 5) = n * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
  have h₁ := hlog 1
  have h₂ := hlog 2
  have h₃ := hlog 3
  have h₄ := hlog 4
  norm_num at h₁ h₂ h₃ h₄
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
private lemma radial_bound (q φ : ℝ → ℝ) (hq : ContinuousOn q unitI)
    (hn : ∀ x ∈ unitI, 0 ≤ q x) (hm : (∫ x in (0:ℝ)..1, q x) = 1)
    (hφ : Continuous φ) (hv : ConvexOn ℝ (Ici 0) φ) (t : ℝ) (ht : t ∈ unitI) :
    cost φ (mix t (fun _ => 1) q) ≤ cost φ q := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hi {u : ℝ → ℝ} (hu : ContinuousOn u unitI) : Integrable u μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp (hu.intervalIntegrable_of_Icc h01)
  have hpos : ∀ᵐ x ∂μ, q x ∈ Ici 0 := (ae_restrict_mem measurableSet_Ioc).mono
    (fun x hx => hn x ⟨hx.1.le,hx.2⟩)
  have hcost : φ 1 ≤ cost φ q := by
    have he := hv.map_integral_le hφ.continuousOn isClosed_Ici hpos (hi hq) (hi (hφ.comp_continuousOn hq))
    rw [intervalIntegral.integral_of_le h01] at hm
    rw [show (∫ x, q x ∂μ)=1 from hm] at he
    simpa only [cost,intervalIntegral.integral_of_le h01] using he
  have hmixed : ContinuousOn (mix t (fun _ => 1) q) unitI :=
    (continuousOn_const.mul continuousOn_const).add (continuousOn_const.mul hq)
  unfold cost
  calc
    _ ≤ ∫ x in (0:ℝ)..1, (1-t)*φ 1+t*φ (q x) := by
      apply intervalIntegral.integral_mono_on h01
        ((hφ.comp_continuousOn hmixed).intervalIntegrable_of_Icc h01)
        ((continuousOn_const.add (continuousOn_const.mul (hφ.comp_continuousOn hq))).intervalIntegrable_of_Icc h01)
      intro x hx
      exact hv.2 (by norm_num : (1:ℝ) ∈ Ici 0) (hn x hx) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    _ = (1-t)*φ 1 + t * cost φ q := by
      rw [intervalIntegral.integral_add (f := fun _ => (1-t)*φ 1) (g := fun x => t*φ (q x)) intervalIntegrable_const
        ((hφ.comp_continuousOn hq).intervalIntegrable_of_Icc h01 |>.const_mul t),
        intervalIntegral.integral_const_mul]; simp [cost]
    _ ≤ _ := by change _ ≤ cost φ q; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hcost)]
private noncomputable def exampleFamily (t : ℝ) :=
  blocks ((1-t)*(2/5)+t*(4/5)) ((1-t)*(8/5)+t*(4/5)) ((1-t)*(8/5)+t*(16/5))

private lemma family_zero : exampleFamily 0 = A := by simp [exampleFamily,A]
private lemma family_one : exampleFamily 1 = B := by simp [exampleFamily,B]

private lemma family_cont (x : ℝ) : Continuous (fun t => exampleFamily t x) := by
  unfold exampleFamily blocks
  split_ifs <;> fun_prop

private lemma family_mass (t : ℝ) : (∫ x in (0:ℝ)..1, exampleFamily t x) = 1 := by
  change cost id (blocks _ _ _) = 1
  rw [block_cost]; simp only [id_eq]; ring

private lemma family_pos {t : ℝ} (ht : t ∈ unitI) (x : ℝ) : 0 < exampleFamily t x := by
  unfold exampleFamily blocks
  split_ifs <;> linarith [ht.1,ht.2]

private lemma power_convex (m : ℕ) {t : ℝ} (ht : t ∈ unitI) :
    power m (exampleFamily t) ≤ (1-t)*power m A + t*power m B := by
  have H (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ((1-t)*a+t*b)^m ≤ (1-t)*a^m+t*b^m :=
    (convexOn_pow (𝕜 := ℝ) m).2 ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  unfold power exampleFamily A B
  rw [block_cost,block_cost,block_cost]
  try dsimp only
  linarith [H (2/5) (4/5) (by norm_num) (by norm_num),
    H (8/5) (4/5) (by norm_num) (by norm_num),H (8/5) (16/5) (by norm_num) (by norm_num)]

private lemma family_winner (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : t ∈ unitI) :
    power m (exampleFamily t) ≤ power m (exampleFamily 1) := by
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with he|he
  · subst m
    simpa [power,cost] using (family_mass t).trans (family_mass 1).symm |>.le
  rw [family_one]
  have hab := endpoints m he
  nlinarith [power_convex m ht, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab.le)]

private lemma family_strict (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Ico 0 1) :
    power m (exampleFamily t) < power m (exampleFamily 1) := by
  rw [family_one]
  have hab := endpoints m hm
  nlinarith [power_convex m ⟨ht.1,ht.2.le⟩,mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hab)]

private def amplitude (c : ℝ) := 4*c*(1-c)

private lemma amplitude_range {c} (hc : c ∈ unitI) : amplitude c ∈ unitI := by
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hc.1) (sub_nonneg.mpr hc.2),
    by dsimp [amplitude]; nlinarith [sq_nonneg (2*c-1)]⟩

private lemma amplitude_strict {c : ℝ} (hc : c ≠ 1/2) : amplitude c < 1 := by
  have hd : 2*c-1 ≠ 0 := by intro e; apply hc; linarith
  dsimp [amplitude]; nlinarith [sq_pos_of_ne_zero hd]

private lemma amplitude_mid : amplitude (1/2) = 1 := by norm_num [amplitude]
private noncomputable def peak (x : ℝ) := 1 + Real.cos (2*Real.pi*x)

private lemma peak_mass : (∫ x in (0:ℝ)..1, peak x) = 1 := by
  have hc : Continuous (fun x : ℝ => Real.cos (2*Real.pi*x)) := by fun_prop
  simp only [peak, intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable 0 1),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2*Real.pi ≠ 0),
    integral_cos, mul_zero, mul_one, sub_zero, Real.sin_zero, Real.sin_two_pi,
    add_zero, smul_eq_mul]

private lemma cosine_bound (φ : ℝ → ℝ) (hφ : Continuous φ) (hv : ConvexOn ℝ (Ici 0) φ)
    (c : ℝ) (hc : c ∈ unitI) : cost φ (cosine c) ≤ cost φ (cosine (1/2)) := by
  let t := 2*Real.sqrt (c*(1-c))
  have hs := Real.sq_sqrt (mul_nonneg hc.1 (sub_nonneg.mpr hc.2))
  have ht : t ∈ unitI := by
    refine ⟨by dsimp [t]; positivity, ?_⟩
    dsimp [t]; nlinarith [sq_nonneg (c-1/2),Real.sqrt_nonneg (c*(1-c))]
  have hmid : cosine (1/2) = peak := by
    funext x
    have h : Real.sqrt ((1/2:ℝ)*(1-1/2)) = 1/2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    simp only [cosine,peak,h]; ring
  have he : cosine c = mix t (fun _ => 1) peak := by funext x; dsimp [cosine,mix,t,peak]; ring
  rw [he,hmid]
  apply radial_bound _ _ (by unfold peak; fun_prop) _ peak_mass hφ hv _ ht
  intro x _; dsimp [peak]; linarith [Real.neg_one_le_cos (2*Real.pi*x)]

end OMA.S_mo_475957

open OMA.S_mo_475957

theorem OMA.solution : type_of% @OMA.S_mo_475957.main := by
  refine ⟨⟨fun c => exampleFamily (amplitude c), ?_, ?_, ?_, ?_, ?_⟩, radial_bound, ?_⟩
  · intro x
    exact (family_cont x).comp (by unfold amplitude; fun_prop)
  · intro c hc
    exact ⟨blocks_meas ..,fun x _ => family_pos (amplitude_range hc) x,family_mass _,
      fun m => block_int _ _ _ _ _ (fun z => z^m),block_int _ _ _ _ _ (fun z => z*Real.log z)⟩
  · intro m hm c hc
    simp only [amplitude_mid]
    exact family_winner m hm (amplitude_range hc)
  · intro m hm c hc hne
    simp only [amplitude_mid]
    exact family_strict m hm ⟨(amplitude_range hc).1,amplitude_strict hne⟩
  · simp only [amplitude_mid,show amplitude 0 = 0 by norm_num [amplitude], family_zero,family_one]
    exact entropy_flip
  · intro c hc
    exact ⟨cosine_bound _ Real.continuous_mul_log Real.convexOn_mul_log c hc,
      fun m => cosine_bound _ (continuous_pow m) (convexOn_pow m) c hc⟩
