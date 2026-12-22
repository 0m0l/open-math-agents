import OMAStatements.S_mo_300735

namespace OMA.X_mo_300735

open Filter Topology Set

universe u

abbrev RealL1 (ι : Type u) := lp (fun _ : ι => ℝ) 1

variable {ι : Type u}

lemma norm_l1 (x : RealL1 ι) : ‖x‖ = ∑' i, |x i| := by
  simp [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal), Real.norm_eq_abs]

lemma summable_l1 (x : RealL1 ι) : Summable (fun i => |x i|) := by
  simpa [Real.norm_eq_abs] using (lp.hasSum_norm (by norm_num : 0 < (1 : ENNReal).toReal) x).summable

noncomputable def clipReal (x y : ℝ) : ℝ := max (min 0 x) (min (max 0 x) y)

lemma clipReal_mem (x y : ℝ) : clipReal x y ∈ Icc (min 0 x) (max 0 x) := by
  exact ⟨le_max_left .., max_le (le_trans (min_le_left ..) (le_max_left ..)) (min_le_left ..)⟩

lemma abs_le_of_mem_segment {x y : ℝ} (hy : y ∈ Icc (min 0 x) (max 0 x)) : |y| ≤ |x| := by
  apply abs_le.mpr
  exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hy.1,
    hy.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

lemma abs_clipReal_le (x y : ℝ) : |clipReal x y| ≤ |x| := abs_le_of_mem_segment (clipReal_mem x y)

lemma clipReal_distance (x y : ℝ) : 2 * |y - clipReal x y| = |y| + |x-y| - |x| := by
  rcases le_total 0 x with h₀ | h₀
  · rw [clipReal, min_eq_left h₀, max_eq_right h₀, abs_of_nonneg h₀]
    rcases le_total y 0 with hy | hy
    · rw [min_eq_right (hy.trans h₀), max_eq_left hy, sub_zero, abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ x-y)]
      ring
    · rcases le_total y x with hyx | hyx
      · rw [min_eq_right hyx, max_eq_right hy, sub_self, abs_zero, abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr hyx)]
        ring
      · rw [min_eq_left hyx, max_eq_right h₀, abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg hy,
          abs_of_nonpos (sub_nonpos.mpr hyx)]
        ring
  · rw [clipReal, min_eq_right h₀, max_eq_left h₀, abs_of_nonpos h₀]
    rcases le_total 0 y with hy | hy
    · rw [min_eq_left hy, max_eq_right h₀, sub_zero, abs_of_nonneg hy, abs_of_nonpos (by linarith : x-y ≤ 0)]
      ring
    · rcases le_total x y with hyx | hyx
      · rw [min_eq_right hy, max_eq_right hyx, sub_self, abs_zero, abs_of_nonpos hy, abs_of_nonpos (sub_nonpos.mpr hyx)]
        ring
      · rw [min_eq_right hy, max_eq_left hyx, abs_of_nonpos (sub_nonpos.mpr hyx), abs_of_nonpos hy,
          abs_of_nonneg (sub_nonneg.mpr hyx)]
        ring

noncomputable def clip (x y : RealL1 ι) : RealL1 ι :=
  ⟨fun i => clipReal (x i) (y i), memℓp_gen (by
    simpa [Real.norm_eq_abs] using (summable_l1 x).of_nonneg_of_le
      (fun i => abs_nonneg (clipReal (x i) (y i))) (fun i => abs_clipReal_le (x i) (y i)))⟩

lemma clip_apply (x y : RealL1 ι) (i : ι) : clip x y i = clipReal (x i) (y i) := rfl

lemma clip_distance (x y : RealL1 ι) : 2 * ‖y - clip x y‖ = ‖y‖ + ‖x-y‖ - ‖x‖ := by
  rw [norm_l1 (y - _), norm_l1 y, norm_l1 (x-y), norm_l1 x, ← tsum_mul_left]
  have h := ((summable_l1 y).add (summable_l1 (x-y))).tsum_sub (summable_l1 x)
  rw [((summable_l1 y).tsum_add (summable_l1 (x-y)) : _)] at h
  rw [← h]
  apply tsum_congr
  intro i
  simpa only [lp.coeFn_sub, Pi.sub_apply, clip_apply] using clipReal_distance (x i) (y i)

noncomputable def normInterval {E : Type*} [NormedAddCommGroup E] (x : E) : Set E :=
  {y | ‖y‖ + ‖x-y‖ = ‖x‖}

lemma mem_normInterval_of_mem_segment (x y : RealL1 ι)
    (h : ∀ i, y i ∈ Icc (min 0 (x i)) (max 0 (x i))) : y ∈ normInterval x := by
  have he : clip x y = y := by
    ext i
    rw [clip_apply, clipReal, min_eq_right (h i).2, max_eq_right (h i).1]
  have hh := clip_distance x y
  rw [he, sub_self, norm_zero, mul_zero] at hh
  exact sub_eq_zero.mp hh.symm

lemma continuousAt_box_into_l1 (x : RealL1 ι) :
    let box := (Set.univ : Set ι).pi (fun i => Icc (min 0 (x i)) (max 0 (x i)))
    let embed : box → RealL1 ι := fun y => ⟨y.1, memℓp_gen (by
      simpa [Real.norm_eq_abs] using (summable_l1 x).of_nonneg_of_le
        (fun i => abs_nonneg (y.1 i)) (fun i => abs_le_of_mem_segment (y.2 i (mem_univ i))))⟩
    Continuous embed := by
  intro box embed
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₀ (z : box) (i : ι) : |z.1 i| ≤ |x i| := abs_le_of_mem_segment (z.2 i (mem_univ i))
  simp_rw [norm_l1, lp.coeFn_sub, Pi.sub_apply]
  have hlim (i : ι) : Tendsto (fun z : box => |z.1 i - y.1 i|) (𝓝 y) (𝓝 0) := by
    have hcont : Continuous (fun z : box => |z.1 i - y.1 i|) :=
      ((continuous_apply i).comp continuous_subtype_val |>.sub continuous_const).abs
    simpa using hcont.continuousAt.tendsto (x := y)
  have hh : ∀ᶠ z : box in 𝓝 y, ∀ i, ‖|z.1 i-y.1 i|‖ ≤ 2*|x i| := by
    filter_upwards with z i
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith [h₀ z i, h₀ y i])
  simpa [embed] using tendsto_tsum_of_dominated_convergence
    ((summable_l1 x).mul_left 2) (g := fun _ : ι => (0 : ℝ)) hlim hh

lemma exists_compact_box (x : RealL1 ι) :
    ∃ K : Set (RealL1 ι), IsCompact K ∧ ∀ y, clip x y ∈ K := by
  let box := (Set.univ : Set ι).pi (fun i => Icc (min 0 (x i)) (max 0 (x i)))
  let embed : box → RealL1 ι := fun y => ⟨y.1, memℓp_gen (by
    simpa [Real.norm_eq_abs] using (summable_l1 x).of_nonneg_of_le
      (fun i => abs_nonneg (y.1 i)) (fun i => abs_le_of_mem_segment (y.2 i (mem_univ i))))⟩
  have hBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  haveI : CompactSpace box := isCompact_iff_compactSpace.mp hBox
  refine ⟨range embed, isCompact_range (continuousAt_box_into_l1 x), ?_⟩
  intro y
  exact ⟨⟨clip x y, fun i _ => clipReal_mem (x i) (y i)⟩, rfl⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def NearL1Hull (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : Submodule ℝ E, TopologicalSpace.IsSeparable (M : Set E) →
    ∃ F : Submodule ℝ E, M ≤ F ∧ ∃ T : RealL1 ℕ ≃L[ℝ] F,
      ‖(T : RealL1 ℕ →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] RealL1 ℕ)‖ ≤ 1+δ

lemma dist_clip_in_hull (T : RealL1 ℕ ≃L[ℝ] E) (x y : E) {δ : ℝ}
    (hT : ‖(T : RealL1 ℕ →L[ℝ] E)‖ * ‖(T.symm : E →L[ℝ] RealL1 ℕ)‖ ≤ 1+δ) :
    2*dist y (T (clip (T.symm x) (T.symm y))) ≤ (1+δ)*(‖y‖+‖x-y‖) - ‖x‖ := by
  let A := ‖(T : RealL1 ℕ →L[ℝ] E)‖
  let B := ‖(T.symm : E →L[ℝ] RealL1 ℕ)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hx : ‖x‖ ≤ A * ‖T.symm x‖ := by
    simpa using (T : RealL1 ℕ →L[ℝ] E).le_opNorm (T.symm x)
  have hy : ‖T.symm y‖ ≤ B * ‖y‖ := (T.symm : E →L[ℝ] RealL1 ℕ).le_opNorm y
  have hxy : ‖T.symm x - T.symm y‖ ≤ B * ‖x-y‖ := by
    rw [← map_sub]
    exact (T.symm : E →L[ℝ] RealL1 ℕ).le_opNorm (x-y)
  have hClip : dist y (T (clip (T.symm x) (T.symm y))) ≤ A * ‖T.symm y - clip (T.symm x) (T.symm y)‖ := by
    simpa [dist_eq_norm] using (T : RealL1 ℕ →L[ℝ] E).le_opNorm (T.symm y - clip (T.symm x) (T.symm y))
  have h₁ := mul_le_mul_of_nonneg_left hClip (by norm_num : 0 ≤ (2:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hy hxy) hA
  have h₃ := mul_le_mul_of_nonneg_right hT (add_nonneg (norm_nonneg y) (norm_nonneg (x-y)))
  have he := congrArg (A * ·) (clip_distance (T.symm x) (T.symm y))
  change A * B ≤ 1+δ at hT
  change A * B * (‖y‖+‖x-y‖) ≤ _ at h₃
  linarith only [h₁, h₂, h₃, hx, he]

lemma nearIntervalSequence_totallyBounded (hHull : NearL1Hull E) (x : E) (y : ℕ → E)
    (hExcess : Tendsto (fun n => ‖y n‖ + ‖x-y n‖ - ‖x‖) atTop (𝓝 0)) :
    TotallyBounded (range y) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let S : Set E := {x} ∪ range y
  let M := Submodule.span ℝ S
  let δ := min 1 (ε / (‖x‖+2))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδ₂ : δ * (‖x‖+2) ≤ ε := (le_div_iff₀ (by positivity : 0 < ‖x‖+2)).mp (min_le_right ..)
  have hS : S.Countable := (countable_singleton x).union (countable_range y)
  obtain ⟨F,hF,T,hT⟩ := hHull δ hδ M hS.isSeparable.span
  have hx : x ∈ F := hF (Submodule.subset_span (Or.inl rfl))
  have hy (n : ℕ) : y n ∈ F := hF (Submodule.subset_span (Or.inr (mem_range_self n)))
  let xF : F := ⟨x,hx⟩
  let yF (n : ℕ) : F := ⟨y n,hy n⟩
  obtain ⟨K,hK,hClip⟩ := exists_compact_box (T.symm xF)
  let t (a : RealL1 ℕ) : E := (T a : E)
  have hK' : IsCompact (t '' K) := hK.image (continuous_subtype_val.comp T.continuous)
  obtain ⟨Q,hQ,hCover⟩ := Metric.totallyBounded_iff.mp hK'.totallyBounded (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hExcess.eventually (Iio_mem_nhds hδ))
  refine ⟨y '' Iio N ∪ Q, (Set.finite_Iio N).image y |>.union hQ, ?_⟩
  rintro z ⟨n,rfl⟩
  by_cases hn : n < N
  · apply mem_iUnion₂.mpr
    exact ⟨y n, Or.inl ⟨n, hn, rfl⟩, Metric.mem_ball_self hε⟩
  · let c := clip (T.symm xF) (T.symm (yF n))
    have hc : t c ∈ t '' K := ⟨c,hClip _,rfl⟩
    obtain ⟨q,hq,hqd⟩ := mem_iUnion₂.mp (hCover hc)
    have hqd' := Metric.mem_ball.mp hqd
    have hclipDist := dist_clip_in_hull T xF (yF n) hT
    change 2*dist (y n) (t c) ≤ (1+δ)*(‖y n‖+‖x-y n‖) - ‖x‖ at hclipDist
    have hEx : ‖y n‖ + ‖x-y n‖ - ‖x‖ < δ := hN n (le_of_not_gt hn)
    have hL := mul_le_mul_of_nonneg_left hEx.le (show 0 ≤ 1+δ by positivity)
    have hδsq := mul_le_mul_of_nonneg_left hδ₁ hδ.le
    apply mem_iUnion₂.mpr
    refine ⟨q, Or.inr hq, Metric.mem_ball.mpr ?_⟩
    have htri := dist_triangle (y n) (t c) q
    nlinarith only [htri, hqd', hclipDist, hδ₂, hδsq, hL, hε]

lemma nearIntervalSequence_subseq [CompleteSpace E] (hHull : NearL1Hull E) (x : E) (y : ℕ → E)
    (hExcess : Tendsto (fun n => ‖y n‖ + ‖x-y n‖ - ‖x‖) atTop (𝓝 0)) :
    ∃ a ∈ normInterval x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 a) := by
  have hC := (nearIntervalSequence_totallyBounded hHull x y hExcess).closure.isCompact_of_isClosed
    isClosed_closure
  have hFreq : ∃ᶠ n in atTop, y n ∈ closure (range y) :=
    Frequently.of_forall (fun n => subset_closure (mem_range_self n))
  obtain ⟨a,_,φ,hφ,hlim⟩ := hC.isSeqCompact.subseq_of_frequently_in hFreq
  have hCont : Continuous (fun q : E => ‖q‖ + ‖x-q‖ - ‖x‖) :=
    (continuous_norm.add (continuous_const.sub continuous_id).norm).sub continuous_const
  have hzero := tendsto_nhds_unique (hCont.continuousAt.tendsto.comp hlim) (hExcess.comp hφ.tendsto_atTop)
  exact ⟨a, sub_eq_zero.mp hzero, φ, hφ, hlim⟩

lemma isClosed_normInterval (x : E) : IsClosed (normInterval x) := by
  apply isClosed_eq _ continuous_const
  exact continuous_norm.add (continuous_const.sub continuous_id).norm

lemma isCompact_normInterval [CompleteSpace E] (hHull : NearL1Hull E) (x : E) :
    IsCompact (normInterval x) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro y hy
  have hh : (fun n => ‖y n‖ + ‖x-y n‖ - ‖x‖) = fun _ => 0 := by
    funext n
    exact sub_eq_zero.mpr (hy n)
  exact nearIntervalSequence_subseq hHull x y (by rw [hh]; exact tendsto_const_nhds)

lemma nearInterval_close [CompleteSpace E] (hHull : NearL1Hull E) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, ‖y‖ + ‖x-y‖ - ‖x‖ < δ →
      ∃ z ∈ normInterval x, dist y z < ε := by
  by_contra! h
  have hBad (n : ℕ) : ∃ y : E, ‖y‖ + ‖x-y‖ - ‖x‖ < 1 / ((n : ℝ)+1) ∧
      ∀ z ∈ normInterval x, ε ≤ dist y z := h _ (by positivity)
  choose y hEy hDy using hBad
  have hEx : Tendsto (fun n => ‖y n‖+‖x-y n‖-‖x‖) atTop (𝓝 0) := by
    have hOne : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOne
    · intro n
      have ht : ‖x‖ ≤ ‖y n‖+‖x-y n‖ := by
        simpa [add_comm (y n), sub_add_cancel] using norm_add_le (y n) (x-y n)
      exact sub_nonneg.mpr ht
    · exact fun n => (hEy n).le
  obtain ⟨z,hz,φ,_,hLim⟩ := nearIntervalSequence_subseq hHull x y hEx
  have hBall := hLim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε : z ∈ Metric.ball z ε))
  obtain ⟨n,hn⟩ := hBall.exists
  exact (not_lt_of_ge (hDy (φ n) z hz)) (Metric.mem_ball.mp hn)

lemma mem_normInterval_trans {x z y : E} (hy : y ∈ normInterval x) (hz : z ∈ normInterval y) :
    z ∈ normInterval x := by
  change ‖y‖ + ‖x-y‖ = ‖x‖ at hy
  change ‖z‖ + ‖y-z‖ = ‖y‖ at hz
  change ‖z‖ + ‖x-z‖ = ‖x‖
  have h₁ := norm_add_le (x-y) (y-z)
  rw [sub_add_sub_cancel] at h₁
  have h₂ := norm_add_le (x-z) z
  rw [sub_add_cancel] at h₂
  linarith

lemma normExcess_le_of_memInterval {x y z : E} (hy : y ∈ normInterval x) :
    ‖y‖ + ‖z-y‖ - ‖z‖ ≤ 2 * ‖x-z‖ := by
  change ‖y‖+‖x-y‖ = ‖x‖ at hy
  have h₁ := norm_add_le (z-x) (x-y)
  rw [sub_add_sub_cancel, norm_sub_rev z x] at h₁
  have h₂ := norm_add_le (x-z) z
  rw [sub_add_cancel] at h₂
  linarith

lemma clip_single_eq_smul [DecidableEq ι] (i : ι) (a : ℝ) (y : RealL1 ι) :
    ∃ c ∈ Icc (0 : ℝ) 1, clip (lp.single 1 i a) y = c • lp.single 1 i a := by
  have hMem := clipReal_mem a (y i)
  change clipReal a (y i) ∈ uIcc 0 a at hMem
  rw [← segment_eq_uIcc, segment_eq_image] at hMem
  obtain ⟨c,hc,he⟩ := hMem
  refine ⟨c,hc,?_⟩
  classical
  ext j
  by_cases h : j = i
  · subst j
    simpa [lp.coeFn_smul, clip_apply, lp.single_apply_self] using he.symm
  · rw [clip_apply, lp.single_apply_ne _ _ _ h, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ h]
    simp [clipReal]

lemma single_in_normInterval [DecidableEq ι] (x : RealL1 ι) (i : ι) : lp.single 1 i (x i) ∈ normInterval x := by
  apply mem_normInterval_of_mem_segment
  intro j
  classical
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self]
    exact ⟨min_le_right .., le_max_right ..⟩
  · rw [lp.single_apply_ne _ _ _ h]
    exact ⟨min_le_left .., le_max_left ..⟩

lemma normExcess_image_le (T : RealL1 ℕ ≃L[ℝ] E) {x y : RealL1 ℕ} {δ : ℝ}
    (hy : y ∈ normInterval x)
    (hT : ‖(T : RealL1 ℕ →L[ℝ] E)‖ * ‖(T.symm : E →L[ℝ] RealL1 ℕ)‖ ≤ 1+δ) :
    ‖T y‖+‖T x - T y‖-‖T x‖ ≤ δ*‖T x‖ := by
  let A := ‖(T : RealL1 ℕ →L[ℝ] E)‖
  let B := ‖(T.symm : E →L[ℝ] RealL1 ℕ)‖
  have hA : 0 ≤ A := norm_nonneg _
  change ‖y‖ + ‖x-y‖ = ‖x‖ at hy
  have hx : ‖x‖ ≤ B * ‖T x‖ := by
    simpa using (T.symm : E →L[ℝ] RealL1 ℕ).le_opNorm (T x)
  have hY := (T : RealL1 ℕ →L[ℝ] E).le_opNorm y
  have hXY := (T : RealL1 ℕ →L[ℝ] E).le_opNorm (x-y)
  change ‖T y‖ ≤ A * ‖y‖ at hY
  change ‖T (x-y)‖ ≤ A * ‖x-y‖ at hXY
  rw [map_sub] at hXY
  have h₁ := mul_le_mul_of_nonneg_left hx hA
  have h₂ := mul_le_mul_of_nonneg_right hT (norm_nonneg (T x))
  change A*B*‖T x‖ ≤ _ at h₂
  have h₃ := congrArg (A * ·) hy
  linarith only [hY,hXY,h₁,h₂,h₃]

def NormAtom (a : E) : Prop :=
  a ≠ 0 ∧ ∀ y ∈ normInterval a, ∃ c ∈ Icc (0 : ℝ) 1, y = c • a

lemma normAtom_of_limit_coordinates {x a : E} (ha : a ∈ normInterval x) (ha₀ : a ≠ 0)
    (F : ℕ → Submodule ℝ E) (T : ∀ n, RealL1 ℕ ≃L[ℝ] F n)
    (hF : ∀ n, normInterval x ⊆ F n) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hT : ∀ n, ‖(T n : RealL1 ℕ →L[ℝ] F n)‖ * ‖((T n).symm : F n →L[ℝ] RealL1 ℕ)‖ ≤ 1+δ n)
    (i : ℕ → ℕ) (b : ℕ → ℝ)
    (hlim : Tendsto (fun n => (T n (lp.single 1 (i n) (b n)) : E)) atTop (𝓝 a)) : NormAtom a := by
  refine ⟨ha₀, fun y hy => ?_⟩
  let yF (n : ℕ) : F n := ⟨y,hF n (mem_normInterval_trans ha hy)⟩
  let u (n : ℕ) : RealL1 ℕ := lp.single 1 (i n) (b n)
  let v (n : ℕ) : E := T n (u n)
  have hClip (n : ℕ) : ∃ c ∈ Icc (0 : ℝ) 1,
      clip (u n) ((T n).symm (yF n)) = c • u n := clip_single_eq_smul ..
  choose c hc he using hClip
  have hErr (n : ℕ) : 2*dist y (c n • v n) ≤ (1+δ n)*(‖y‖+‖v n-y‖)-‖v n‖ := by
    have hh := dist_clip_in_hull (T n) (T n (u n)) (yF n) (hT n)
    rw [ContinuousLinearEquiv.symm_apply_apply, he n, map_smul] at hh
    exact hh
  have hUpper : Tendsto (fun n => (1+δ n)*(‖y‖+‖v n-y‖)-‖v n‖) atTop (𝓝 0) := by
    have hl : Tendsto v atTop (𝓝 a) := hlim
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).add hδ).mul
      ((tendsto_const_nhds (x := ‖y‖)).add ((hl.sub_const y).norm)) |>.sub hl.norm
    change ‖y‖+‖a-y‖ = ‖a‖ at hy
    simpa [hy] using hh
  have hd : Tendsto (fun n => 2*dist y (c n • v n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => by positivity) hErr
  have hNear : Tendsto (fun n => c n • v n) atTop (𝓝 y) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hHalf := hd.const_mul (1/2 : ℝ)
    simpa [dist_eq_norm, norm_sub_rev y] using hHalf
  obtain ⟨k,hk,φ,hφ,hcLim⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).isSeqCompact hc
  refine ⟨k,hk,?_⟩
  have hAt := hφ.tendsto_atTop
  exact tendsto_nhds_unique (hNear.comp hAt) (hcLim.smul (hlim.comp hAt))

lemma normInterval_self (x : E) : x ∈ normInterval x := by simp [normInterval]

lemma exists_normAtom_of_coordinates [CompleteSpace E] (hHull : NearL1Hull E) (x : E)
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ)
    (hLarge : ∀ (F : Submodule ℝ E), (normInterval x : Set E) ⊆ F →
      ∀ (T : RealL1 ℕ ≃L[ℝ] F),
      ‖(T : RealL1 ℕ →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] RealL1 ℕ)‖ ≤ 1+τ →
      ∀ xF : F, (xF : E) = x →
      ∃ i : ℕ, κ ≤ ‖(T (lp.single 1 i (T.symm xF i)) : E)‖) :
    ∃ a ∈ normInterval x, NormAtom a := by
  let M := Submodule.span ℝ (normInterval x)
  let δ (n : ℕ) : ℝ := min τ (1 / ((n : ℝ)+1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [δ, min_eq_right hτ.le] using (tendsto_const_nhds (x := τ)).min hInv
  have hH (n : ℕ) := hHull (δ n) (lt_min hτ (by positivity)) M
    (isCompact_normInterval hHull x).isSeparable.span
  choose F hMF T hT using hH
  have hF (n : ℕ) : (normInterval x : Set E) ⊆ F n := fun _ hy => hMF n (Submodule.subset_span hy)
  let xF (n : ℕ) : F n := ⟨x,hF n (normInterval_self x)⟩
  have hT₂ (n : ℕ) : ‖(T n : RealL1 ℕ →L[ℝ] F n)‖ * ‖((T n).symm : F n →L[ℝ] RealL1 ℕ)‖ ≤ 1+τ := by
    have h₁ : δ n ≤ τ := min_le_left ..
    linarith [hT n]
  choose i hi using fun n => hLarge (F n) (hF n) (T n) (hT₂ n) (xF n) rfl
  let b (n : ℕ) : ℝ := (T n).symm (xF n) (i n)
  let y (n : ℕ) : E := (T n (lp.single 1 (i n) (b n)) : E)
  have hErr (n : ℕ) : ‖y n‖+‖x-y n‖-‖x‖ ≤ δ n * ‖x‖ := by
    have hh := normExcess_image_le (T n) (single_in_normInterval ((T n).symm (xF n)) (i n)) (hT n)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh
  have hErr₀ (n : ℕ) : 0 ≤ ‖y n‖+‖x-y n‖-‖x‖ := by
    have hh := norm_add_le (x-y n) (y n)
    rw [sub_add_cancel] at hh
    linarith
  have hEx := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hδ.mul_const ‖x‖) hErr₀ hErr
  obtain ⟨a,ha,φ,hφ,hlim⟩ := nearIntervalSequence_subseq hHull x y hEx
  have ha₀ : a ≠ 0 := by
    have hκa : κ ≤ ‖a‖ := ge_of_tendsto hlim.norm (Eventually.of_forall (fun n => hi (φ n)))
    intro he
    simp [he] at hκa
    linarith
  exact ⟨a, ha, normAtom_of_limit_coordinates ha ha₀ (F ∘ φ) (fun n => T (φ n))
    (fun n => hF (φ n)) (δ ∘ φ) (hδ.comp hφ.tendsto_atTop) (fun n => hT (φ n)) (i ∘ φ)
    (b ∘ φ) hlim⟩

lemma exists_disjoint_weight_blocks (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable w) {q : ℝ} (hq : 0 < q) (hSmall : ∀ n, w n ≤ q/2)
    (r : ℕ) (hr : (r : ℝ)*q < ∑' n, w n) :
    ∃ B : Fin r → Finset ℕ, Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, q/2 ≤ ∑ n ∈ B i, w n := by
  classical
  let S (k : ℕ) : ℝ := ∑ n ∈ Finset.range k, w n
  have hS : Tendsto S atTop (𝓝 (∑' n, w n)) := hs.hasSum.tendsto_sum_nat
  have hex (j : Fin (r+1)) : ∃ k, (j : ℝ)*q ≤ S k := by
    have hj : (j : ℝ) ≤ r := by exact_mod_cast (show j.val ≤ r by omega)
    have he := hS.eventually (Ioi_mem_nhds ((mul_le_mul_of_nonneg_right hj hq.le).trans_lt hr))
    obtain ⟨k,hk⟩ := he.exists
    exact ⟨k, hk.le⟩
  let cut (j : Fin (r+1)) : ℕ := Nat.find (hex j)
  have hCut (j : Fin (r+1)) : (j : ℝ)*q ≤ S (cut j) := Nat.find_spec (hex j)
  have hOver (j : Fin (r+1)) : S (cut j) ≤ (j : ℝ)*q+q/2 := by
    rcases Nat.eq_zero_or_pos (cut j) with hz | hp
    · rw [hz]
      simp only [S, Finset.range_zero, Finset.sum_empty]
      positivity
    · let k := cut j - 1
      have hlt : k < cut j := by dsimp [k]; omega
      have he : k+1 = cut j := by dsimp [k]; omega
      have hmin : ¬ (j : ℝ)*q ≤ S k := Nat.find_min (hex j) hlt
      have hstep : S (cut j) = S k + w k := by rw [← he]; exact Finset.sum_range_succ ..
      linarith [hSmall k, lt_of_not_ge hmin]
  have hm : Monotone cut := by
    intro j l hjl
    have hj : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl
    exact Nat.find_min' (hex j) ((mul_le_mul_of_nonneg_right hj hq.le).trans (hCut l))
  let B (j : Fin r) := Finset.Ico (cut j.castSucc) (cut j.succ)
  refine ⟨B, ?_, ?_⟩
  · intro i j hij
    have hlt (a b : Fin r) (hab : a < b) : Disjoint (B a) (B b) := by
      rw [Finset.disjoint_left]
      intro n hn hm'
      have hn' := (Finset.mem_Ico.mp hn).2
      have hm'' := (Finset.mem_Ico.mp hm').1
      have hcut : cut a.succ ≤ cut b.castSucc := hm (by change a.val+1 ≤ b.val; omega)
      omega
    rcases lt_or_gt_of_ne hij with hlt' | hlt'
    · exact hlt i j hlt'
    · exact (hlt j i hlt').symm
  · intro j
    have hcut : cut j.castSucc ≤ cut j.succ := hm (by change j.val ≤ j.val+1; omega)
    have hsums : (∑ n ∈ B j, w n) = S (cut j.succ) - S (cut j.castSucc) := by
      exact Finset.sum_Ico_eq_sub _ hcut
    rw [hsums]
    have h₁ := hCut j.succ
    have h₂ := hOver j.castSucc
    change (((j.val+1 : ℕ) : ℝ)*q) ≤ _ at h₁
    change _ ≤ ((j.val : ℝ)*q)+q/2 at h₂
    push_cast at h₁
    nlinarith only [h₁,h₂]

lemma disagree_count {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    2 * (Finset.univ.filter (fun ω : Fin m → Bool => ω i ≠ ω j)).card = Fintype.card (Fin m → Bool) := by
  classical
  let flip (ω : Fin m → Bool) (k : Fin m) : Bool := if k = i then !ω k else ω k
  have ht : Function.Involutive flip := by
    intro ω
    ext k
    by_cases hk : k = i <;> simp [flip,hk]
  have hh (ω : Fin m → Bool) : (ω i ≠ ω j) ↔ ¬ (flip ω i ≠ flip ω j) := by
    cases h₁ : ω i <;> cases h₂ : ω j <;> simp [flip,hij.symm,h₁,h₂]
  have he := Finset.card_bijective flip ht.bijective (s := Finset.univ.filter (fun ω : Fin m → Bool => ω i ≠ ω j))
    (t := Finset.univ.filter (fun ω : Fin m → Bool => ¬ (ω i ≠ ω j))) (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hh)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool)))
    (fun ω => ω i ≠ ω j)
  rw [Finset.card_univ] at hsum
  omega

noncomputable def restrictL1 [DecidableEq ι] (x : RealL1 ι) (S : Finset ι) : RealL1 ι :=
  ⟨fun i => if i ∈ S then x i else 0, memℓp_gen (by
    have h : Summable (fun i => |if i ∈ S then x i else 0|) :=
      (summable_l1 x).of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => by split_ifs <;> simp)
    simpa [Real.norm_eq_abs] using h)⟩

lemma restrictL1_apply [DecidableEq ι] (x : RealL1 ι) (S : Finset ι) (i : ι) :
    restrictL1 x S i = if i ∈ S then x i else 0 := rfl

lemma restrictL1_mem_interval [DecidableEq ι] (x : RealL1 ι) (S : Finset ι) :
    restrictL1 x S ∈ normInterval x := by
  apply mem_normInterval_of_mem_segment
  intro i
  rw [restrictL1_apply]
  split_ifs
  · exact ⟨min_le_right .., le_max_right ..⟩
  · exact ⟨min_le_left .., le_max_left ..⟩

lemma interval_packing (x : RealL1 ℕ) (hx : 0 < ‖x‖) (m : ℕ)
    (hSmall : ∀ n, |x n| ≤ ‖x‖ / (4 * (Fintype.card (Fin m → Bool) : ℝ))) :
    ∃ y : Fin m → RealL1 ℕ, (∀ i, y i ∈ normInterval x) ∧
      Pairwise (fun i j => ‖x‖/8 ≤ dist (y i) (y j)) := by
  classical
  let Ω := Fin m → Bool
  let r := Fintype.card Ω
  let q := ‖x‖ / (2 * (r : ℝ))
  have hrNat : 0 < r := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hr : 0 < (r : ℝ) := by exact_mod_cast hrNat
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : (r : ℝ)*q = ‖x‖/2 := by dsimp [q]; field_simp [hr.ne']
  have hSmall' (n : ℕ) : |x n| ≤ q/2 := by
    have he : q/2 = ‖x‖ / (4 * (r : ℝ)) := by dsimp [q]; rw [div_div]; congr 1; ring
    rw [he]
    exact hSmall n
  obtain ⟨B,hBD,hBw⟩ := exists_disjoint_weight_blocks (fun n => |x n|) (fun _ => abs_nonneg _)
    (summable_l1 x) hq hSmall' r (by rw [hq₁, ← norm_l1]; linarith)
  let P (ω : Ω) := B (Fintype.equivFin Ω ω)
  have hPD : Pairwise (fun ω ν => Disjoint (P ω) (P ν)) :=
    fun _ _ h => hBD ((Fintype.equivFin Ω).injective.ne h)
  let U (i : Fin m) : Finset ℕ := (Finset.univ.filter (fun ω : Ω => ω i = true)).biUnion P
  let y (i : Fin m) := restrictL1 x (U i)
  refine ⟨y, fun i => restrictL1_mem_interval x (U i), ?_⟩
  intro i j hij
  let D := Finset.univ.filter (fun ω : Ω => ω i ≠ ω j)
  have hD : 2*D.card = r := disagree_count hij
  have hMem (ω : Ω) {n : ℕ} (hn : n ∈ P ω) (k : Fin m) : n ∈ U k ↔ ω k = true := by
    constructor
    · intro h
      obtain ⟨ν,hν,hνn⟩ := Finset.mem_biUnion.mp h
      have he : ω = ν := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hPD hne)) hn hνn
      exact he ▸ (Finset.mem_filter.mp hν).2
    · intro h
      exact Finset.mem_biUnion.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hn⟩
  have hCoord (n : ℕ) (hn : n ∈ D.biUnion P) : |(y i-y j) n| = |x n| := by
    obtain ⟨ω,hω,hn⟩ := Finset.mem_biUnion.mp hn
    have he := (Finset.mem_filter.mp hω).2
    simp only [y,lp.coeFn_sub,Pi.sub_apply,restrictL1_apply,hMem _ hn]
    cases h₁ : ω i <;> cases h₂ : ω j <;> simp_all
  calc
    ‖x‖/8 = (D.card : ℝ)*(q/2) := by
      have hCast : 2*(D.card : ℝ) = r := by exact_mod_cast hD
      nlinarith only [hq₁, congrArg (· * q) hCast]
    _ = ∑ _ω ∈ D, q/2 := by simp
    _ ≤ ∑ ω ∈ D, ∑ n ∈ P ω, |x n| := Finset.sum_le_sum (fun ω _ => hBw _)
    _ = ∑ n ∈ D.biUnion P, |x n| := (Finset.sum_biUnion fun _ _ _ _ h => hPD h).symm
    _ = ∑ n ∈ D.biUnion P, |(y i-y j) n| := Finset.sum_congr rfl (fun n hn => (hCoord n hn).symm)
    _ ≤ dist (y i) (y j) := by
      rw [dist_eq_norm, norm_l1]
      exact (summable_l1 (y i-y j)).sum_le_tsum _ (fun _ _ => abs_nonneg _)

lemma exists_normAtom [CompleteSpace E] (hHull : NearL1Hull E) (x : E) (hx : x ≠ 0) :
    ∃ a ∈ normInterval x, NormAtom a := by
  classical
  let ε := ‖x‖ / 128
  have hx₀ := norm_pos_iff.mpr hx
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Q,hQ,hCover⟩ := Metric.totallyBounded_iff.mp (isCompact_normInterval hHull x).totallyBounded ε hε
  obtain ⟨δ,hδ,hClose⟩ := nearInterval_close hHull x hε
  let τ := min 1 (δ/(2*‖x‖))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ₁ : τ ≤ 1 := min_le_left ..
  have hτ₂ : τ * ‖x‖ < δ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*‖x‖)).mp (min_le_right 1 (δ/(2*‖x‖)))
    change τ * (2*‖x‖) ≤ δ at hh
    linarith
  letI : Fintype Q := hQ.fintype
  let m := Fintype.card Q + 1
  let r := Fintype.card (Fin m → Bool)
  let κ := ‖x‖/(8*(r : ℝ))
  have hr : 0 < (r : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ : Fin m => false⟩)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  apply exists_normAtom_of_coordinates hHull x hκ hτ
  intro F hF T hT xF hxF
  by_contra! hSmall
  let u := T.symm xF
  let A := ‖(T : RealL1 ℕ →L[ℝ] F)‖
  let B := ‖(T.symm : F →L[ℝ] RealL1 ℕ)‖
  have hA : 0 ≤ A := norm_nonneg (T : RealL1 ℕ →L[ℝ] F)
  have hB : 0 ≤ B := norm_nonneg (T.symm : F →L[ℝ] RealL1 ℕ)
  have hAB : A*B ≤ 2 := by change A*B ≤ 1+τ at hT; linarith
  have hu₀ : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro hu
    have hh := T.symm.injective (hu.trans (map_zero T.symm).symm)
    apply hx
    rw [← hxF, hh]
    rfl
  have hX : ‖x‖ ≤ A*‖u‖ := by
    have hh := (T : RealL1 ℕ →L[ℝ] F).le_opNorm u
    change ‖T u‖ ≤ A*‖u‖ at hh
    rw [show T u = xF by simp [u]] at hh
    change ‖(xF : E)‖ ≤ _ at hh
    rwa [hxF] at hh
  have hBound (i : ℕ) : |u i| ≤ ‖u‖/(4*(r : ℝ)) := by
    let ui : RealL1 ℕ := lp.single 1 i (u i)
    have hInv := (T.symm : F →L[ℝ] RealL1 ℕ).le_opNorm (T ui)
    change ‖T.symm (T ui)‖ ≤ B*‖T ui‖ at hInv
    rw [ContinuousLinearEquiv.symm_apply_apply, lp.norm_single zero_lt_one] at hInv
    have hSmall' : ‖T ui‖ < κ := hSmall i
    have hle := hInv.trans (mul_le_mul_of_nonneg_left hSmall'.le hB)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    have hXB := mul_le_mul_of_nonneg_left hX hB
    have hABu := mul_le_mul_of_nonneg_right hAB hu₀.le
    have hb : B*‖x‖ ≤ 2*‖u‖ := by linarith only [hXB,hABu]
    have hR : 0 < 8*(r : ℝ) := by positivity
    calc
      _ = (B*‖x‖)/(8*(r : ℝ)) := by simp only [κ, mul_div_assoc]
      _ ≤ (2*‖u‖)/(8*(r : ℝ)) := div_le_div_of_nonneg_right hb hR.le
      _ = _ := by field_simp [hr.ne']; ring
  obtain ⟨y,hy,hSep⟩ := interval_packing u hu₀ m hBound
  let z (i : Fin m) : E := (T (y i) : E)
  have hNear (i : Fin m) : ∃ c : Q, dist (z i) c < 2*ε := by
    have hh := normExcess_image_le T (hy i) hT
    rw [show T u = xF by simp [u]] at hh
    change ‖z i‖+‖(xF : E)-z i‖-‖(xF : E)‖ ≤ τ*‖(xF : E)‖ at hh
    rw [hxF] at hh
    obtain ⟨v,hv,hDist⟩ := hClose (z i) (hh.trans_lt hτ₂)
    obtain ⟨c,hc,hBall⟩ := mem_iUnion₂.mp (hCover hv)
    refine ⟨⟨c,hc⟩, ?_⟩
    linarith [dist_triangle (z i) v c, Metric.mem_ball.mp hBall]
  choose c hc using hNear
  have hSepE (i j : Fin m) (hij : i ≠ j) : ‖x‖/16 ≤ dist (z i) (z j) := by
    have hI := (T.symm : F →L[ℝ] RealL1 ℕ).dist_le_opNorm (T (y i)) (T (y j))
    change dist (T.symm (T (y i))) (T.symm (T (y j))) ≤ B * dist (z i) (z j) at hI
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hI
    have hI' := mul_le_mul_of_nonneg_left ((hSep hij).trans hI) hA
    have hABd := mul_le_mul_of_nonneg_right hAB (dist_nonneg (x := z i) (y := z j))
    linarith only [hI',hABd,hX]
  have hInj : Function.Injective c := by
    intro i j he
    by_contra hij
    have htri := dist_triangle (z i) (c i : E) (z j)
    rw [dist_comm (c i : E) (z j)] at htri
    have hj := hc j
    rw [← he] at hj
    dsimp [ε] at hc hj
    linarith [hSepE i j hij, hc i, hj]
  have hCard := Fintype.card_le_of_injective c hInj
  rw [Fintype.card_fin] at hCard
  dsimp [m] at hCard
  omega

lemma norm_restrictL1 [DecidableEq ι] (x : RealL1 ι) (S : Finset ι) :
    ‖restrictL1 x S‖ = ∑ i ∈ S, |x i| := by
  rw [norm_l1, tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl (fun _ hi => by simp [restrictL1_apply, hi])
  · intro i hi
    simp [restrictL1_apply,hi]

lemma norm_add_eq_l1_of_disjoint (u v : RealL1 ι) (h : ∀ i, u i = 0 ∨ v i = 0) :
    ‖u+v‖ = ‖u‖+‖v‖ := by
  simp only [norm_l1, ← (summable_l1 u).tsum_add (summable_l1 v)]
  apply tsum_congr
  intro i
  rcases h i with hi | hi <;> simp [lp.coeFn_add, hi]

lemma norm_restrict_sub_smul_l1 [DecidableEq ι] (u : RealL1 ι) (S : Finset ι) (c : ℝ) :
    ‖restrictL1 u S - c • u‖ = |1-c| * ‖restrictL1 u S‖ + |c| * ‖u-restrictL1 u S‖ := by
  let v := restrictL1 u S
  have he : v - c • u = (1-c) • v + (-c) • (u-v) := by module
  change ‖v - c • u‖ = _
  rw [he, norm_add_eq_l1_of_disjoint, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  intro i
  rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply]
  by_cases hi : i ∈ S
  · right
    simp [v, restrictL1_apply,hi]
  · left
    simp [v, restrictL1_apply,hi]

lemma balanced_restrict_exists (u : RealL1 ℕ) (hu : 0 < ‖u‖) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hSmall : ∀ i, |u i| ≤ (1-η) * ‖u‖) :
    ∃ S : Finset ℕ, η/2 * ‖u‖ ≤ ‖restrictL1 u S‖ ∧ η/2 * ‖u‖ ≤ ‖u - restrictL1 u S‖ := by
  classical
  let q := η/2 * ‖u‖
  let p (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, |u i|
  have hp : Tendsto p atTop (𝓝 ‖u‖) := by rw [norm_l1]; exact (summable_l1 u).hasSum.tendsto_sum_nat
  have hq : 0 < q := by dsimp [q]; positivity
  have hqu : q < ‖u‖ := by dsimp [q]; nlinarith only [hη₁, hu, mul_nonneg (sub_nonneg.mpr hη₁) hu.le]
  have hex : ∃ n, q ≤ p n := by
    obtain ⟨n,hn⟩ := (hp.eventually (Ioi_mem_nhds hqu)).exists
    exact ⟨n, hn.le⟩
  let N := Nat.find hex
  have hN : q ≤ p N := Nat.find_spec hex
  have hNz : N ≠ 0 := by
    intro he
    simp [he,p] at hN
    linarith
  have hN' : p (N-1) < q := lt_of_not_ge (Nat.find_min hex (show N-1 < N by omega))
  have hstep : p N = p (N-1) + |u (N-1)| := by
    conv_lhs => rw [show N = (N-1)+1 by omega]
    exact Finset.sum_range_succ ..
  let S := Finset.range N
  let v := restrictL1 u S
  have hv : ‖v‖ = p N := norm_restrictL1 u S
  have hAdd : ‖v‖ + ‖u-v‖ = ‖u‖ := restrictL1_mem_interval u S
  refine ⟨S, by simpa only [v, hv] using hN, ?_⟩
  change q ≤ ‖u-v‖
  dsimp [q] at *
  linarith only [hN',hstep,hSmall (N-1),hv,hAdd]

lemma atom_concentrates [CompleteSpace E] (hHull : NearL1Hull E) {a : E} (ha : NormAtom a)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (F : Submodule ℝ E) (aF : F), (aF : E) = a →
      ∀ (T : RealL1 ℕ ≃L[ℝ] F),
      ‖(T : RealL1 ℕ →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] RealL1 ℕ)‖ ≤ 1+τ →
      ∃ i : ℕ, (1-η)*‖T.symm aF‖ < |T.symm aF i| := by
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.mpr ha.1
  let ε := η * ‖a‖ / 8
  obtain ⟨δ,hδ,hNear⟩ := nearInterval_close hHull a (show 0 < ε by dsimp [ε]; positivity)
  let τ := min 1 (δ / (2*‖a‖))
  have hτ₁ : τ ≤ 1 := min_le_left ..
  have hτ₀ : τ*‖a‖ < δ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*‖a‖)).mp (min_le_right 1 (δ/(2*‖a‖)))
    change τ * (2*‖a‖) ≤ δ at h
    linarith
  refine ⟨τ, lt_min (by norm_num) (by positivity), ?_⟩
  intro F aF haF T hT
  by_contra! hSmall
  let u := T.symm aF
  let A := ‖(T : RealL1 ℕ →L[ℝ] F)‖
  let B := ‖(T.symm : F →L[ℝ] RealL1 ℕ)‖
  have hA : 0 ≤ A := norm_nonneg (T : RealL1 ℕ →L[ℝ] F)
  have hAB : A*B ≤ 2 := by change A*B ≤ 1+τ at hT; linarith
  have hAu : ‖a‖ ≤ A*‖u‖ := by
    have hh := (T : RealL1 ℕ →L[ℝ] F).le_opNorm u
    change ‖T u‖ ≤ A*‖u‖ at hh
    rw [show T u = aF by simp [u]] at hh
    change ‖(aF : E)‖ ≤ _ at hh
    rwa [haF] at hh
  have hu : 0 < ‖u‖ := by
    by_contra! h
    have he : ‖u‖ = 0 := le_antisymm h (norm_nonneg u)
    rw [he, mul_zero] at hAu
    linarith
  obtain ⟨S,hv,hv'⟩ := balanced_restrict_exists u hu hη hη₁ hSmall
  let v := restrictL1 u S
  let y : E := T v
  have hEx := normExcess_image_le T (restrictL1_mem_interval u S) hT
  rw [show T u = aF by simp [u]] at hEx
  change ‖y‖+‖(aF : E)-y‖-‖(aF : E)‖ ≤ τ*‖(aF : E)‖ at hEx
  rw [haF] at hEx
  obtain ⟨z,hz,hDist⟩ := hNear y (hEx.trans_lt hτ₀)
  obtain ⟨c,hc,rfl⟩ := ha.2 z hz
  have hLb : η/2*‖u‖ ≤ ‖v-c•u‖ := by
    rw [norm_restrict_sub_smul_l1, abs_of_nonneg (sub_nonneg.mpr hc.2), abs_of_nonneg hc.1]
    have h₁ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hc.2)
    have h₂ := mul_le_mul_of_nonneg_left hv' hc.1
    linarith only [h₁,h₂]
  have hUb : ‖v - c•u‖ ≤ B * dist y (c•a) := by
    have hh := (T.symm : F →L[ℝ] RealL1 ℕ).le_opNorm (T v - c•aF)
    change ‖T.symm (T v - c • aF)‖ ≤ B * ‖T v - c • aF‖ at hh
    rw [map_sub, map_smul, ContinuousLinearEquiv.symm_apply_apply] at hh
    change ‖v-c•u‖ ≤ B * ‖y-c•(aF : E)‖ at hh
    simpa [haF, dist_eq_norm] using hh
  have hP := mul_le_mul_of_nonneg_left (hLb.trans hUb) hA
  have hQ := mul_le_mul_of_nonneg_right hAB (dist_nonneg (x := y) (y := c•a))
  have hR := mul_le_mul_of_nonneg_left hAu (show 0 ≤ η/2 by positivity)
  dsimp [ε] at hDist
  nlinarith only [hP,hQ,hR,hDist,mul_pos hη ha₀]

lemma inputNorm_compare (T : RealL1 ℕ ≃L[ℝ] E) {τ : ℝ}
    (hT : ‖(T : RealL1 ℕ →L[ℝ] E)‖ * ‖(T.symm : E →L[ℝ] RealL1 ℕ)‖ ≤ 1+τ) (x : E) :
    ‖x‖ ≤ ‖(T : RealL1 ℕ →L[ℝ] E)‖ * ‖T.symm x‖ ∧
      ‖(T : RealL1 ℕ →L[ℝ] E)‖ * ‖T.symm x‖ ≤ (1+τ)*‖x‖ := by
  refine ⟨by simpa using (T : RealL1 ℕ →L[ℝ] E).le_opNorm (T.symm x), ?_⟩
  have hh := mul_le_mul_of_nonneg_left ((T.symm : E →L[ℝ] RealL1 ℕ).le_opNorm x)
    (norm_nonneg (T : RealL1 ℕ →L[ℝ] E))
  exact hh.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hT (norm_nonneg _))

lemma norm_of_smul_perturb_coordinate (u w : RealL1 ℕ) (i : ℕ) (hw : w i = 0)
    {η v : ℝ} (hu : (1-η)*‖u‖ ≤ |u i|) :
    ‖w‖ + (1-2*η) * |v| * ‖u‖ ≤ ‖w + v • u‖ := by
  let ui : RealL1 ℕ := lp.single 1 i (u i)
  have hui : ‖ui‖ = |u i| := by dsimp [ui]; rw [lp.norm_single zero_lt_one, Real.norm_eq_abs]
  have hTail : ‖ui‖ + ‖u-ui‖ = ‖u‖ := single_in_normInterval u i
  have hSep : ‖w + v•ui‖ = ‖w‖ + |v| * ‖ui‖ := by
    rw [norm_add_eq_l1_of_disjoint, norm_smul, Real.norm_eq_abs]
    intro j
    by_cases hj : j = i
    · subst j
      exact Or.inl hw
    · right
      simp [lp.coeFn_smul, ui, Pi.single_eq_of_ne hj]
  have hle := norm_add_le (w+v•u) ((-v) • (u-ui))
  rw [show w+v•u+(-v)•(u-ui) = w+v•ui by module, hSep, norm_smul, norm_neg, Real.norm_eq_abs] at hle
  have h₁ := mul_le_mul_of_nonneg_left hu (abs_nonneg v)
  have h₂ := congrArg (|v| * ·) hTail
  rw [← hui] at h₁
  linarith only [hle,h₁,h₂]

noncomputable def coordinateCoeff (T : RealL1 ℕ ≃L[ℝ] E) (a : E) (i : ℕ) : E →ₗ[ℝ] ℝ :=
  (T.symm a i)⁻¹ • (lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ => ℝ) 1 i).comp T.symm.toLinearEquiv.toLinearMap

lemma coordinateCoeff_apply (T : RealL1 ℕ ≃L[ℝ] E) (a x : E) (i : ℕ) :
    coordinateCoeff T a i x = T.symm x i / T.symm a i := by
  simp [coordinateCoeff, div_eq_inv_mul]

lemma coordinateCoeff_props (T : RealL1 ℕ ≃L[ℝ] E) {a : E} (ha : ‖a‖ = 1)
    {τ η : ℝ} (hτ : τ ≤ 1) (hη : η ≤ 1/2)
    (hT : ‖(T : RealL1 ℕ →L[ℝ] E)‖ * ‖(T.symm : E →L[ℝ] RealL1 ℕ)‖ ≤ 1+τ)
    {i : ℕ} (hi : (1-η)*‖T.symm a‖ < |T.symm a i|) (x : E) :
    let c := coordinateCoeff T a i x
    |c| ≤ 4*‖x‖ ∧ ∀ t : ℝ,
      ‖x-c•a‖ + (1-2*η)*|t-c| ≤ (1+τ)*‖x-t•a‖ := by
  intro c
  let u := T.symm a
  let w := T.symm (x-c•a)
  let A := ‖(T : RealL1 ℕ →L[ℝ] E)‖
  have hA : 0 ≤ A := norm_nonneg (T : RealL1 ℕ →L[ℝ] E)
  have hAu : 1 ≤ A*‖u‖ := by simpa [ha] using (inputNorm_compare T hT a).1
  have hnonneg : 0 ≤ 1-η := by linarith
  have hi₀ : 0 < |u i| := (mul_nonneg hnonneg (norm_nonneg u)).trans_lt hi
  have hi' : u i ≠ 0 := abs_pos.mp hi₀
  have hw : w i = 0 := by
    change T.symm (x-c•a) i = 0
    rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      show c = T.symm x i / T.symm a i from coordinateCoeff_apply T a x i]
    change T.symm x i - T.symm x i / u i * u i = 0
    rw [div_mul_cancel₀ _ hi', sub_self]
  constructor
  · have h₁ := lp.norm_apply_le_norm (p := 1) one_ne_zero (T.symm x) i
    rw [Real.norm_eq_abs] at h₁
    rw [show c = T.symm x i / T.symm a i from coordinateCoeff_apply T a x i, abs_div]
    apply (div_le_iff₀ hi₀).mpr
    have h₂ : 1/2 ≤ A*|u i| := by
      have hh := mul_le_mul_of_nonneg_left hi.le hA
      have hh' := mul_le_mul_of_nonneg_left hAu hnonneg
      linarith only [hh, hh', hη]
    have h₃ := mul_le_mul_of_nonneg_left h₁ hA
    have h₄ := (inputNorm_compare T hT x).2
    have h₅ := mul_le_mul_of_nonneg_right hτ (norm_nonneg x)
    have h₆ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 4*‖x‖ by positivity)
    have hMap : A * |T.symm x i| ≤ A * (4*‖x‖ * |u i|) := by
      change A * ‖T.symm x‖ ≤ _ at h₄
      linarith only [h₃,h₄,h₅,h₆]
    have hApos : 0 < A := by
      by_contra! hh
      have he := le_antisymm hh hA
      rw [he, zero_mul] at hAu
      linarith
    exact le_of_mul_le_mul_left hMap hApos
  · intro t
    have he : w + (c-t) • u = T.symm (x-t•a) := by
      dsimp [u,w]
      simp only [map_sub, map_smul]
      module
    have h₁ := norm_of_smul_perturb_coordinate u w i hw (v := c-t) hi.le
    rw [he, abs_sub_comm c t] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ hA
    have h₃ := (inputNorm_compare T hT (x-c•a)).1
    have h₄ := (inputNorm_compare T hT (x-t•a)).2
    have h₅ := mul_le_mul_of_nonneg_left hAu (show 0 ≤ (1-2*η)*|t-c| by
      exact mul_nonneg (by linarith) (abs_nonneg _))
    change ‖x-c•a‖ ≤ A*‖w‖ at h₃
    change A*‖T.symm (x-t•a)‖ ≤ _ at h₄
    linarith only [h₂,h₃,h₄,h₅]

def AtomCoeffEq (a x : E) (c : ℝ) : Prop :=
  ∀ t : ℝ, ‖x-t•a‖ = ‖x-c•a‖ + |t-c|

lemma AtomCoeffEq.unique {a x : E} {c d : ℝ} (hc : AtomCoeffEq a x c) (hd : AtomCoeffEq a x d) : c = d := by
  have h₁ := hc d
  have h₂ := hd c
  rw [abs_sub_comm c d] at h₂
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  rw [abs_sub_comm c d]
  linarith only [h₁,h₂]

lemma AtomCoeffEq.norm_le {a x : E} {c : ℝ} (hc : AtomCoeffEq a x c) : |c| ≤ ‖x‖ := by
  have hh := hc 0
  rw [zero_smul, sub_zero, zero_sub, abs_neg] at hh
  linarith [norm_nonneg (x-c•a)]

lemma approx_coeff_limit {a x : E} (ha : ‖a‖ = 1) (q τ η : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hBound : ∀ n, |q n| ≤ 4*‖x‖) (hη₁ : ∀ n, η n ≤ 1/2)
    (hEx : ∀ n (t : ℝ), ‖x-q n•a‖ + (1-2*η n)*|t-q n| ≤ (1+τ n)*‖x-t•a‖) :
    ∃ c, AtomCoeffEq a x c ∧ Tendsto q atTop (𝓝 c) := by
  obtain ⟨c,_,φ,hφ,hlim⟩ := (isCompact_Icc (a := -(4*‖x‖)) (b := 4*‖x‖)).isSeqCompact
    (fun n => abs_le.mp (hBound n))
  have hφ₀ := hφ.tendsto_atTop
  have hC : AtomCoeffEq a x c := by
    intro t
    have hNorm := (tendsto_const_nhds (x := x) |>.sub (hlim.smul_const a)).norm
    have hFactor := (tendsto_const_nhds (x := (1:ℝ))).sub ((hη.comp hφ₀).const_mul 2)
    have hAbs := ((tendsto_const_nhds (x := t)).sub hlim).abs
    have hLeft := hNorm.add (hFactor.mul hAbs)
    have hRight := ((tendsto_const_nhds (x := (1:ℝ))).add (hτ.comp hφ₀)).mul_const (‖x-t•a‖)
    have hLe := le_of_tendsto_of_tendsto' hLeft hRight (fun n => hEx (φ n) t)
    simp only [mul_zero, sub_zero, one_mul, add_zero] at hLe
    apply le_antisymm _ hLe
    have ht := norm_add_le (x-c•a) ((c-t)•a)
    rw [show x-c•a+(c-t)•a = x-t•a by module, norm_smul, ha, mul_one, Real.norm_eq_abs,
      abs_sub_comm c t] at ht
    exact ht
  refine ⟨c,hC,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hτ.mul_const ‖x-c•a‖) (fun _ => abs_nonneg _) ?_
  intro n
  have hAdd := hC (q n)
  have hL := hEx n c
  rw [abs_sub_comm c (q n), hAdd] at hL
  have h₁ : 0 ≤ 1-2*η n := by linarith [hη₁ n]
  linarith only [hL, mul_nonneg h₁ (abs_nonneg (q n-c))]

lemma atomCoeff_on_separable [CompleteSpace E] (hHull : NearL1Hull E) {a : E} (ha : NormAtom a)
    (ha₁ : ‖a‖ = 1) (M : Submodule ℝ E) (hM : TopologicalSpace.IsSeparable (M : Set E))
    (haM : a ∈ M) : ∃ p : M →ₗ[ℝ] ℝ, ∀ x : M, AtomCoeffEq a (x : E) (p x) := by
  let η (n : ℕ) : ℝ := 1/((n : ℝ)+2)
  have hη₀ (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hη₁ (n : ℕ) : η n ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hη : Tendsto η atTop (𝓝 0) := by
    simp only [η,one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  choose τ hτ₀ hτ using fun n => atom_concentrates hHull ha (hη₀ n) ((hη₁ n).trans (by norm_num))
  let δ (n : ℕ) : ℝ := min (τ n) (η n)
  have hδ₀ (n : ℕ) : 0 < δ n := lt_min (hτ₀ n) (hη₀ n)
  have hδτ (n : ℕ) : δ n ≤ τ n := min_le_left ..
  have hδη (n : ℕ) : δ n ≤ η n := min_le_right ..
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη (fun n => (hδ₀ n).le) hδη
  choose F hMF T hT using fun n => hHull (δ n) (hδ₀ n) M hM
  let aF (n : ℕ) : F n := ⟨a,hMF n haM⟩
  have hT' (n : ℕ) : ‖(T n : RealL1 ℕ →L[ℝ] F n)‖ * ‖((T n).symm : F n →L[ℝ] RealL1 ℕ)‖ ≤ 1+τ n := by
    linarith [hT n,hδτ n]
  choose i hi using fun n => hτ n (F n) (aF n) rfl (T n) (hT' n)
  let q (n : ℕ) : M →ₗ[ℝ] ℝ := (coordinateCoeff (T n) (aF n) (i n)).comp (Submodule.inclusion (hMF n))
  have hApprox (x : M) (n : ℕ) : |q n x| ≤ 4*‖(x:E)‖ ∧ ∀ t : ℝ,
      ‖(x:E)-q n x•a‖ + (1-2*η n)*|t-q n x| ≤ (1+δ n)*‖(x:E)-t•a‖ := by
    have hδ₁ : δ n ≤ 1 := ((hδη n).trans (hη₁ n)).trans (by norm_num)
    have ha' : ‖aF n‖ = 1 := ha₁
    exact coordinateCoeff_props (T n) ha' hδ₁ (hη₁ n) (hT n) (hi n) (Submodule.inclusion (hMF n) x)
  choose c hc hcLim using fun x : M => approx_coeff_limit ha₁ (fun n => q n x) δ η hδ hη
    (fun n => (hApprox x n).1) hη₁ (fun n => (hApprox x n).2)
  let p : M →ₗ[ℝ] ℝ :=
    { toFun := c
      map_add' := fun x y => tendsto_nhds_unique (hcLim (x+y)) (by simpa only [map_add] using (hcLim x).add (hcLim y))
      map_smul' := fun t x => tendsto_nhds_unique (hcLim (t•x)) (by simpa only [map_smul, RingHom.id_apply] using (hcLim x).const_smul t) }
  exact ⟨p,hc⟩

lemma atomCoeff_global [CompleteSpace E] (hHull : NearL1Hull E) {a : E} (ha : NormAtom a)
    (ha₁ : ‖a‖ = 1) : ∃ p : E →L[ℝ] ℝ, ∀ x, AtomCoeffEq a x (p x) := by
  classical
  have hLoc (x y : E) : ∃ (M : Submodule ℝ E) (hx : x ∈ M) (hy : y ∈ M)
      (p : M →ₗ[ℝ] ℝ), ∀ z : M, AtomCoeffEq a (z:E) (p z) := by
    let S : Finset E := {a,x,y}
    let M := Submodule.span ℝ (S : Set E)
    have hx : x ∈ M := Submodule.subset_span (by simp [S])
    have hy : y ∈ M := Submodule.subset_span (by simp [S])
    have haM : a ∈ M := Submodule.subset_span (by simp [S])
    obtain ⟨p,hp⟩ := atomCoeff_on_separable hHull ha ha₁ M S.finite_toSet.isSeparable.span haM
    exact ⟨M,hx,hy,p,hp⟩
  have he (x : E) : ∃ c, AtomCoeffEq a x c := by
    obtain ⟨M,hx,_,p,hp⟩ := hLoc x x
    exact ⟨p ⟨x,hx⟩, hp ⟨x,hx⟩⟩
  choose c hc using he
  have hLinear (x y : E) : c (x+y) = c x+c y ∧ ∀ t : ℝ, c (t•x) = t*c x := by
    obtain ⟨M,hx,hy,p,hp⟩ := hLoc x y
    let xM : M := ⟨x,hx⟩
    let yM : M := ⟨y,hy⟩
    have h (z : M) : c (z:E) = p z := (hc z).unique (hp z)
    have h₁ := h (xM+yM)
    have h₂ := h xM
    have h₃ := h yM
    change c (x+y) = p (xM+yM) at h₁
    change c x = p xM at h₂
    change c y = p yM at h₃
    constructor
    · rwa [h₂,h₃, ← map_add]
    · intro t
      have h₄ := h (t•xM)
      change c (t•x) = p (t•xM) at h₄
      rwa [h₂, ← smul_eq_mul, ← map_smul]
  let p : E →ₗ[ℝ] ℝ :=
    { toFun := c
      map_add' := fun x y => (hLinear x y).1
      map_smul' := fun t x => (hLinear x x).2 t }
  refine ⟨p.mkContinuous 1 (fun x => ?_), hc⟩
  simpa [p, Real.norm_eq_abs] using (hc x).norm_le

lemma normAtom_smul {a : E} (ha : NormAtom a) {r : ℝ} (hr : r ≠ 0) : NormAtom (r•a) := by
  refine ⟨smul_ne_zero hr ha.1, fun y hy => ?_⟩
  have y' : r⁻¹ • y ∈ normInterval a := by
    change ‖r⁻¹•y‖ + ‖a-r⁻¹•y‖ = ‖a‖
    have hy' : ‖y‖+‖r•a-y‖ = ‖r•a‖ := hy
    have he : r⁻¹ • (r•a-y) = a-r⁻¹•y := by rw [smul_sub, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [← he, norm_smul, norm_smul, ← mul_add, hy', norm_smul, ← mul_assoc, ← norm_mul,
      inv_mul_cancel₀ hr, norm_one, one_mul]
  obtain ⟨c,hc,he⟩ := ha.2 _ y'
  refine ⟨c,hc,?_⟩
  have hh := congrArg (r • ·) he
  rwa [smul_smul, mul_inv_cancel₀ hr, one_smul, smul_comm r c a] at hh

abbrev AtomIndex (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  { a : E // NormAtom a ∧ ‖a‖ = 1 ∧ WellOrderingRel a (-a) }

namespace AtomIndex

variable [CompleteSpace E]

noncomputable def projection (hHull : NearL1Hull E) (a : AtomIndex E) : E →L[ℝ] ℝ :=
  Classical.choose (atomCoeff_global hHull a.2.1 a.2.2.1)

lemma projection_eq (hHull : NearL1Hull E) (a : AtomIndex E) (x : E) :
    AtomCoeffEq (a : E) x (projection hHull a x) :=
  Classical.choose_spec (atomCoeff_global hHull a.2.1 a.2.2.1) x

lemma projection_self (hHull : NearL1Hull E) (a : AtomIndex E) : projection hHull a a = 1 := by
  apply (projection_eq hHull a (a : E)).unique
  intro t
  have hNorm : ‖(a:E)- t•(a:E)‖ = |t-1| := by
    rw [show (a:E)- t•(a:E) = (1-t)•(a:E) by module, norm_smul, a.2.2.1, mul_one, Real.norm_eq_abs,
      abs_sub_comm 1 t]
  simpa only [one_smul, sub_self, norm_zero, zero_add] using hNorm

lemma projection_other (hHull : NearL1Hull E) {a b : AtomIndex E} (hab : a ≠ b) : projection hHull a b = 0 := by
  let c := projection hHull a b
  by_contra hc
  have hc₀ : c ≠ 0 := hc
  have h₀ := projection_eq hHull a b 0
  rw [zero_smul, sub_zero, zero_sub, abs_neg] at h₀
  have haB : c • (a:E) ∈ normInterval (b:E) := by
    change ‖c • (a:E)‖ + ‖(b:E)-c•(a:E)‖ = ‖(b:E)‖
    rw [norm_smul, a.2.2.1, mul_one, Real.norm_eq_abs]
    linarith
  obtain ⟨d,_,hd⟩ := b.2.1.2 _ haB
  have he : (a:E) = (d/c) • (b:E) := by
    have h := congrArg (c⁻¹ • ·) hd
    rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul, smul_smul] at h
    simpa only [div_eq_inv_mul] using h
  have hNorm := congrArg norm he
  rw [norm_smul, a.2.2.1, b.2.2.1, mul_one, Real.norm_eq_abs] at hNorm
  rcases (abs_eq (by norm_num : 0 ≤ (1:ℝ))).mp hNorm.symm with h | h
  · rw [h, one_smul] at he
    exact hab (Subtype.ext he)
  · rw [h, neg_smul, one_smul] at he
    have ha := a.2.2.2
    have hb := b.2.2.2
    rw [he, neg_neg] at ha
    exact asymm ha hb

lemma scaled_oriented_exists {a : E} (ha : NormAtom a) :
    ∃ (i : AtomIndex E) (c : ℝ), c ≠ 0 ∧ a = c • (i : E) := by
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.mpr ha.1
  let u : E := ‖a‖⁻¹ • a
  have hu : NormAtom u := normAtom_smul ha (inv_ne_zero ha₀.ne')
  have hu₁ : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ ha₀.ne']
  have huNeg : u ≠ -u := by
    intro he
    have hh : (2:ℝ) • u = 0 := by
      calc
        _ = u+u := by module
        _ = -u+u := congrArg (· + u) he
        _ = 0 := neg_add_cancel u
    exact hu.1 ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  have huRep : a = ‖a‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ ha₀.ne', one_smul]
  rcases trichotomous_of WellOrderingRel u (-u) with h | h | h
  · exact ⟨⟨u, hu, hu₁, h⟩, ‖a‖, ha₀.ne', huRep⟩
  · exact (huNeg h).elim
  · refine ⟨⟨-u, ?_, by simpa using hu₁, by simpa using h⟩, -‖a‖, neg_ne_zero.mpr ha₀.ne', ?_⟩
    · simpa only [neg_one_smul] using normAtom_smul hu (show (-1:ℝ) ≠ 0 by norm_num)
    · change a = (-‖a‖) • (-u)
      rw [neg_smul, smul_neg, neg_neg]
      exact huRep

lemma residual_norm (hHull : NearL1Hull E) (x : E) (s : Finset (AtomIndex E)) :
    ‖x - ∑ i ∈ s, projection hHull i x • (i : E)‖ + ∑ i ∈ s, |projection hHull i x| = ‖x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let y := x - ∑ j ∈ s, projection hHull j x • (j : E)
    have hP : projection hHull i y = projection hHull i x := by
      simp only [y,map_sub,map_sum,map_smul,smul_eq_mul]
      have hs : ∑ j ∈ s, projection hHull j x * projection hHull i (j:E) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        rw [projection_other hHull hne, mul_zero]
      rw [hs,sub_zero]
    have he := projection_eq hHull i y 0
    rw [hP, zero_smul, sub_zero, zero_sub, abs_neg] at he
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hsub : x - (projection hHull i x • (i:E) + ∑ j ∈ s, projection hHull j x • (j:E)) =
        y - projection hHull i x • (i:E) := by dsimp [y]; abel
    rw [hsub]
    change ‖y‖ + ∑ j ∈ s, |projection hHull j x| = ‖x‖ at ih
    linarith only [ih,he]

lemma projections_zero (hHull : NearL1Hull E) {x : E}
    (h : ∀ i : AtomIndex E, projection hHull i x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨a,ha,ha'⟩ := exists_normAtom hHull x hx
  obtain ⟨i,c,hc,he⟩ := scaled_oriented_exists ha'
  have hEq := projection_eq hHull i x c
  rw [h i, zero_smul, sub_zero] at hEq
  change ‖a‖ + ‖x-a‖ = ‖x‖ at ha
  rw [← he] at hEq
  rw [sub_zero] at hEq
  have hc₀ := abs_pos.mpr hc
  linarith [norm_nonneg a]

noncomputable def encode (hHull : NearL1Hull E) : E →ₗ[ℝ] RealL1 (AtomIndex E) where
  toFun x := ⟨fun i => projection hHull i x, memℓp_gen' (C := ‖x‖) (by
    intro s
    have h := residual_norm hHull x s
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    linarith [norm_nonneg (x - ∑ i ∈ s, projection hHull i x • (i : E))])⟩
  map_add' x y := by ext i; exact map_add (projection hHull i) x y
  map_smul' t x := by ext i; exact map_smul (projection hHull i) t x

lemma encode_apply (hHull : NearL1Hull E) (x : E) (i : AtomIndex E) :
    encode hHull x i = projection hHull i x := rfl

lemma norm_encode_le (hHull : NearL1Hull E) (x : E) : ‖encode hHull x‖ ≤ ‖x‖ := by
  rw [norm_l1]
  apply Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
  intro s
  simp only [encode_apply]
  have h := residual_norm hHull x s
  linarith [norm_nonneg (x - ∑ i ∈ s, projection hHull i x • (i : E))]

noncomputable def decode (f : RealL1 (AtomIndex E)) : E := ∑' i, f i • (i : E)

lemma summable_norm_terms (f : RealL1 (AtomIndex E)) : Summable (fun i => ‖f i • (i : E)‖) := by
  refine (summable_l1 f).congr fun i => ?_
  rw [norm_smul, i.2.2.1, mul_one, Real.norm_eq_abs]

lemma projection_decode (hHull : NearL1Hull E) (f : RealL1 (AtomIndex E)) (i : AtomIndex E) :
    projection hHull i (decode f) = f i := by
  classical
  rw [decode, ContinuousLinearMap.map_tsum (projection hHull i) (summable_norm_terms f).of_norm]
  rw [tsum_eq_single i]
  · rw [map_smul, projection_self, smul_eq_mul,mul_one]
  · intro j hj
    rw [map_smul, projection_other hHull hj.symm, smul_zero]

lemma decode_encode (hHull : NearL1Hull E) (x : E) : decode (encode hHull x) = x := by
  apply sub_eq_zero.mp
  apply projections_zero hHull
  intro i
  rw [map_sub, projection_decode, encode_apply, sub_self]

lemma norm_encode (hHull : NearL1Hull E) (x : E) : ‖encode hHull x‖ = ‖x‖ := by
  apply le_antisymm (norm_encode_le hHull x)
  have h := norm_tsum_le_tsum_norm (summable_norm_terms (encode hHull x))
  change ‖decode (encode hHull x)‖ ≤ _ at h
  rw [decode_encode] at h
  rw [norm_l1]
  simpa only [norm_smul, Real.norm_eq_abs, show ∀ i : AtomIndex E, ‖(i : E)‖ = 1 from fun i => i.2.2.1,
    mul_one] using h

noncomputable def equiv (hHull : NearL1Hull E) : E ≃L[ℝ] RealL1 (AtomIndex E) :=
  (LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := encode hHull, norm_map' := norm_encode hHull } : E →ₗᵢ[ℝ] RealL1 (AtomIndex E))
    (fun f => ⟨decode f, by ext i; exact projection_decode hHull f i⟩)).toContinuousLinearEquiv

end AtomIndex

lemma exists_l1_equiv [CompleteSpace E] (hHull : NearL1Hull E) :
    ∃ Γ : Type u, Nonempty (E ≃L[ℝ] RealL1 Γ) :=
  ⟨AtomIndex E, ⟨AtomIndex.equiv hHull⟩⟩


end OMA.X_mo_300735


theorem OMA.solution : type_of% @OMA.S_mo_300735.main := by
  intro E _ _ _ _ h
  apply OMA.X_mo_300735.exists_l1_equiv
  intro δ hδ M hM
  obtain ⟨F, hMF, ⟨T, hT⟩, _⟩ := h δ hδ M hM
  exact ⟨F, hMF, T, hT⟩
