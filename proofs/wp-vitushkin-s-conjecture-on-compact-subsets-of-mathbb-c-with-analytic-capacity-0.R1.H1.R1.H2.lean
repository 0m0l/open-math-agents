import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H1_R1

-- Credit: @longvvy

/-!
The planar Besicovitch projection theorem.

We use the cone and density method, as in Section 3.3 of "One-Dimensional
Rectifiable Sets" (https://doi.org/10.1017/9781009288057.004).
We require each point to be isolated in its fibre and impose an upper
bound on the mass of strips through the point.
In the angular argument we work inside compact sets of such directions,
covering their gaps by balls. For a fixed direction, a pair of points in a
narrow cone then rules out density of the projection near the first point.
-/

noncomputable section

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

namespace PlaneProjection

def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_lim : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall step_pos⟩

lemma psub (θ : ℝ) (x y : ℂ) : projection θ x - projection θ y = projection θ (x - y) := by
  simp only [projection, Complex.sub_re, Complex.sub_im]
  ring

lemma rot (θ : ℝ) (z : ℂ) :
    projection θ z ^ 2 + (z.im * Real.cos θ - z.re * Real.sin θ)^2 = ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, projection]
  linear_combination (z.re^2 + z.im^2) * Real.sin_sq_add_cos_sq θ

lemma plip (θ : ℝ) : LipschitzWith 1 (projection θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, psub, NNReal.coe_one, one_mul, dist_eq_norm]
  nlinarith [rot θ (x-y), sq_abs (projection θ (x-y)), norm_nonneg (x-y),
    sq_nonneg ((x-y).im * Real.cos θ - (x-y).re * Real.sin θ)]

lemma proj_le (θ : ℝ) (S : Set ℂ) : volume (projection θ '' S) ≤ μH[1] S := by
  rw [← hausdorffMeasure_real]
  simpa using (plip θ).hausdorffMeasure_image_le (d := 1) zero_le_one S

lemma angle_change {θ φ : ℝ} {x y : ℂ} (h : projection φ y = projection φ x) :
    dist (projection θ y) (projection θ x) ≤ 2 * dist θ φ * dist y x := by
  rw [Real.dist_eq, psub, dist_eq_norm y x, Real.dist_eq]
  have hz : projection φ (y - x) = 0 := by rw [← psub, h, sub_self]
  let z := y - x
  rw [← sub_zero (projection θ (y-x)), ← hz]
  change |projection θ z - projection φ z| ≤ 2 * |θ - φ| * ‖z‖
  rw [show projection θ z - projection φ z =
    z.re * (Real.cos θ - Real.cos φ) + z.im * (Real.sin θ - Real.sin φ) by
      unfold projection; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (Complex.abs_re_le_norm z) (Real.abs_cos_sub_cos_le θ φ)
    (abs_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul (Complex.abs_im_le_norm z) (Real.abs_sin_sub_sin_le θ φ)
    (abs_nonneg _) (norm_nonneg _)
  linarith

lemma small_angle (u : ℝ) : |Real.arctan u| ≤ |u| := by
  have aux (v : ℝ) (hv : 0 ≤ v) : Real.arctan v ≤ v := by
    simpa using Real.le_tan (Real.arctan_nonneg.mpr hv) (Real.arctan_lt_pi_div_two v)
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.arctan_nonneg.mpr hu)]
    exact aux _ hu
  · rw [abs_of_nonpos hu, abs_of_nonpos (Real.arctan_le_zero.mpr hu), ← Real.arctan_neg]
    exact aux _ (neg_nonneg.mpr hu)

lemma near_zero {θ s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) {x y : ℂ}
    (h : dist (projection θ y) (projection θ x) < s * dist y x) :
    ∃ φ, dist φ θ ≤ 4*s ∧ projection φ y = projection φ x := by
  rw [Real.dist_eq, psub, dist_eq_norm y x] at h
  let z := y-x
  let a := projection θ z
  let b := z.im * Real.cos θ - z.re * Real.sin θ
  change |a| < s * ‖z‖ at h
  have hab : a^2+b^2 = ‖z‖^2 := rot θ z
  have ha : |a| < ‖z‖ / 2 := by nlinarith [norm_nonneg z]
  have hb : ‖z‖ / 2 < |b| := by
    nlinarith [sq_abs a, sq_abs b, abs_nonneg b, abs_nonneg a, norm_nonneg z]
  have hbp : 0 < |b| := by linarith [norm_nonneg z]
  refine ⟨θ - Real.arctan (a/b), ?_, ?_⟩
  · rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg]
    apply (small_angle _).trans
    rw [abs_div, div_le_iff₀ hbp]
    nlinarith
  · rw [← sub_eq_zero, psub]
    change projection (θ - Real.arctan (a/b)) z = 0
    have eq (v : ℝ) : projection (θ-v) z = a * Real.cos v - b * Real.sin v := by
      unfold a b projection
      rw [Real.cos_sub, Real.sin_sub]
      ring
    rw [eq, Real.cos_arctan, Real.sin_arctan]
    have hn := abs_pos.mp hbp
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hn, mul_one, sub_self]

def strip (x : ℂ) (θ w : ℝ) := {y : ℂ | dist (projection θ y) (projection θ x) < w}
def cone (x : ℂ) (θ s r : ℝ) := {y : ℂ | dist y x < r ∧ dist (projection θ y) (projection θ x) < s * dist y x}

variable {K : Set ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]

def Thin (μ : Measure ℂ) (D : ℝ) (x : ℂ) (θ s : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ D → μ.real (cone x θ s r) ≤ s*r/1000

def Good (K : Set ℂ) (μ : Measure ℂ) (D M : ℝ) (x : ℂ) (θ : ℝ) : Prop :=
  (∀ w : ℝ, 0 < w → μ.real (strip x θ w) ≤ M * w) ∧
  ∀ y ∈ K, 0 < dist y x → dist y x ≤ D → projection θ y ≠ projection θ x

/-- Compact approximation also works for open sections varying in a parameter. -/
lemma real_le_of_compact {U : Set ℂ} (hu : MeasurableSet U) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ F ⊆ U, IsCompact F → μ.real F ≤ c) : μ.real U ≤ c := by
  by_contra! hn
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hn)).mpr hn
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ U)] at hlt
  obtain ⟨F, hf, hfc, hfm⟩ := hu.exists_lt_isCompact_of_ne_top (measure_ne_top μ U) hlt
  have h' := ENNReal.toReal_le_toReal (measure_ne_top μ F) (ENNReal.ofReal_ne_top (r := c))
  rw [ENNReal.toReal_ofReal hc] at h'
  exact hfm.not_ge (h'.mp (h F hf hfc))

lemma closed_section (U : (ℂ × ℝ) → Set ℂ)
    (hu : IsOpen {p : (ℂ × ℝ) × ℂ | p.2 ∈ U p.1}) {c : ℝ} (hc : 0 ≤ c) :
    IsClosed {p | μ.real (U p) ≤ c} := by
  apply isClosed_iff_frequently.mpr
  intro p hp
  have ho : IsOpen (U p) := hu.preimage (continuous_const.prodMk continuous_id)
  apply real_le_of_compact ho.measurableSet hc
  intro F hF hFc
  obtain ⟨A,B,hA,_,ha,hb,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) hFc hu (by
      rintro ⟨q,y⟩ ⟨he,hy⟩
      change q = p at he
      subst q
      exact hF hy)
  obtain ⟨q,hq,hqA⟩ := (hp.and_eventually (hA.mem_nhds (ha (mem_singleton p)))).exists
  exact (measureReal_mono (show F ⊆ U q from fun y hy => hab (show (q,y) ∈ A ×ˢ B from
    ⟨hqA,hb hy⟩))).trans hq

lemma closed_thin (μ : Measure ℂ) [IsFiniteMeasure μ] (D s : ℝ) (hs : 0 < s) :
    IsClosed {p : ℂ × ℝ | Thin μ D p.1 p.2 s} := by
  simp only [Thin, ofPred_forall]
  refine isClosed_iInter fun r => isClosed_iInter fun hr => isClosed_iInter fun _ => ?_
  apply closed_section (μ := μ) (fun p => cone p.1 p.2 s r) _ (by positivity)
  simp only [cone, ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by unfold projection; fun_prop) (by fun_prop))

lemma measurable_good (hK : IsCompact K) (μ : Measure ℂ) [IsFiniteMeasure μ]
    (D M : ℝ) (hM : 0 < M) :
    MeasurableSet {p : ℂ × ℝ | Good K μ D M p.1 p.2} := by
  have := isCompact_iff_compactSpace.mp hK
  have hi (n : ℕ) : IsClosed {p : ℂ × ℝ | ∃ y ∈ K, step n ≤ dist y p.1 ∧
      dist y p.1 ≤ D ∧ projection p.2 y = projection p.2 p.1} := by
    let S := {q : (ℂ × ℝ) × K | step n ≤ dist q.2.val q.1.1 ∧
      dist q.2.val q.1.1 ≤ D ∧ projection q.1.2 q.2.val = projection q.1.2 q.1.1}
    have hS : IsClosed S := by
      simp only [S, ofPred_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_eq (by unfold projection; fun_prop) (by unfold projection; fun_prop)))
    convert isClosedMap_fst_of_compactSpace S hS using 1
    ext p
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨(p,⟨y,hy⟩),h,rfl⟩
    · rintro ⟨⟨q,y⟩,h,rfl⟩
      exact ⟨y,y.property,h⟩
  simp only [Good, ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    apply IsClosed.measurableSet
    refine isClosed_iInter fun w => isClosed_iInter fun hw => ?_
    apply closed_section (μ := μ) (fun p => strip p.1 p.2 w) _ (by positivity)
    change IsOpen {q : (ℂ × ℝ) × ℂ | dist (projection q.1.2 q.2) (projection q.1.2 q.1.1) < w}
    apply isOpen_lt _ continuous_const
    unfold projection
    fun_prop
  · convert (MeasurableSet.iUnion fun n => (hi n).measurableSet).compl using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
    constructor
    · rintro h ⟨n,y,hy,hd,hD,e⟩
      exact h y hy ((step_pos n).trans_le hd) hD e
    · intro h y hy hd hD e
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
      exact h ⟨n,y,hy,hn.le,hD,e⟩

/-- A form of the density theorem that does not assume the set is measurable. -/
lemma density (S : Set ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᵐ t ∂volume.restrict S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (2-ε)*r < volume.real (S ∩ closedBall t r) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume S] with t ht
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  rw [ENNReal.toReal_one] at h
  filter_upwards [h.eventually (Ioi_mem_nhds (show (2-ε)/2 < 1 by linarith)),
    self_mem_nhdsWithin] with r hr hrp
  change 0 < r at hrp
  change (2-ε)/2 < (_ / _ : ℝ≥0∞).toReal at hr
  rw [ENNReal.toReal_div] at hr
  change (2-ε)/2 < volume.real (S ∩ closedBall t r) / volume.real (closedBall t r) at hr
  rw [Real.volume_real_closedBall hrp.le, lt_div_iff₀ (by positivity)] at hr
  linarith

lemma cone_open (x : ℂ) (θ s r : ℝ) : IsOpen (cone x θ s r) := by
  simp only [cone, ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by unfold projection; fun_prop) (by fun_prop))

/- Cover angular gaps by Whitney balls. Enlarging each ball gives a strip
at a good direction, and the original disjoint balls pay for the strips. -/
set_option maxHeartbeats 800000 in
lemma angular (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    {x : ℂ} {D M θ s : ℝ} (hM : 0 < M) (hs : 0 < s) (hs' : s ≤ 1/4)
    {F : Set ℝ} (hc : IsCompact F) (ht : θ ∈ F)
    (hg : ∀ φ ∈ F, Good K μ D M x φ)
    (hl : volume.real (closedBall θ (8*s) \ F) ≤ s/(10000*M)) :
    Thin μ D x θ s := by
  intro r hr hD
  let A := closedBall θ (4*s) \ F
  let ρ := fun a => infDist a F
  choose f hf he using fun a => hc.exists_infDist_eq_dist ⟨θ,ht⟩ a
  have hp (a : ℝ) (ha : a ∈ A) : 0 < ρ a := by
    change 0 < infDist a F
    rw [he a]
    exact dist_pos.mpr (fun e => ha.2 (e ▸ hf a))
  have hu (a : ℝ) (ha : a ∈ A) : ρ a ≤ 4*s :=
    (infDist_le_dist_of_mem ht).trans ha.1
  obtain ⟨U,hU,hd,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    A id ρ (4*s) hu 4 (by norm_num)
  let B := fun a => strip x (f a) (10 * ρ a * r)
  have cover : cone x θ s r ∩ K ⊆ ⋃ a ∈ U, B a := by
    rintro y ⟨⟨hy,hy'⟩,hyK⟩
    have dy : 0 < dist y x := pos_of_mul_pos_right
      ((dist_nonneg (x := projection θ y) (y := projection θ x)).trans_lt hy') hs.le
    obtain ⟨φ,hφ,hφ'⟩ := near_zero hs hs' hy'
    have ha : φ ∈ A := ⟨hφ, fun h => (hg φ h).2 y hyK dy (hy.le.trans hD) hφ'⟩
    obtain ⟨a,haU,haφ⟩ := hcov φ ha
    have hdist : dist φ a < 4 * ρ a := haφ (mem_ball_self (hp φ ha))
    have hfa : dist (f a) φ < 5 * ρ a := by
      have e : ρ a = dist a (f a) := he a
      linarith [dist_triangle φ a (f a), dist_comm φ (f a)]
    refine mem_iUnion₂.mpr ⟨a,haU,?_⟩
    change dist (projection (f a) y) (projection (f a) x) < 10 * ρ a * r
    apply (angle_change hφ').trans_lt
    exact (mul_lt_mul_of_pos_right (by linarith : 2 * dist (f a) φ < 10 * ρ a) dy).trans
      (mul_lt_mul_of_pos_left hy (mul_pos (by norm_num) (hp a (hU haU))))
  have same : μ.real (cone x θ s r) = μ.real (cone x θ s r ∩ K) := by
    rw [hμ, measureReal_restrict_apply (cone_open x θ s r).measurableSet,
      measureReal_restrict_apply ((cone_open x θ s r).measurableSet.inter hK.measurableSet),
      inter_assoc, inter_self]
  rw [same]
  apply real_le_of_compact ((cone_open x θ s r).measurableSet.inter hK.measurableSet) (by positivity)
  intro L hL hLc
  have hop (a : ℝ) (_ : a ∈ U) : IsOpen (B a) :=
    isOpen_lt ((plip _).continuous.dist continuous_const) continuous_const
  obtain ⟨V,hV,hVf,hVc⟩ := hLc.elim_finite_subcover_image hop (hL.trans cover)
  let J := hVf.toFinset
  have je : (J : Set ℝ) = V := hVf.coe_toFinset
  have jU : (J : Set ℝ) ⊆ U := je ▸ hV
  have jp (a) (ha : a ∈ J) : 0 < ρ a := hp a (hU (jU ha))
  have bound : ∑ a ∈ J, 2 * ρ a ≤ s/(10000*M) := by
    have sub : (⋃ a ∈ J, ball a (ρ a)) ⊆ closedBall θ (8*s) \ F := by
      intro b hb
      obtain ⟨a,ha,hb⟩ := mem_iUnion₂.mp hb
      have ba := mem_ball.mp hb
      have ha' := hU (jU ha)
      refine ⟨mem_closedBall.mpr ?_, fun h => ba.not_ge ((infDist_le_dist_of_mem h).trans_eq (dist_comm a b))⟩
      linarith [dist_triangle b a θ, mem_closedBall.mp ha'.1, hu a ha']
    apply le_trans _ ((measureReal_mono sub (measure_ne_top_of_subset sdiff_subset
      (measure_closedBall_lt_top.ne))).trans hl)
    change U.PairwiseDisjoint (fun a => ball a (ρ a)) at hd
    rw [measureReal_biUnion_finset (μ := volume) (hd.subset jU) (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    exact le_of_eq (Finset.sum_congr rfl fun a ha => (Real.volume_real_ball (jp a ha).le).symm)
  have hLc' : L ⊆ ⋃ a ∈ J, B a := by
    change L ⊆ ⋃ a ∈ (J : Set ℝ), B a
    rwa [je]
  calc
    μ.real L ≤ ∑ a ∈ J, μ.real (B a) :=
      (measureReal_mono (μ := μ) hLc' (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le J B)
    _ ≤ ∑ a ∈ J, (5*M*r) * (2 * ρ a) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hpa := jp a ha
      apply ((hg (f a) (hf a)).1 (10 * ρ a * r) (by positivity)).trans
      exact le_of_eq (by ring)
    _ ≤ s*r/1000 := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 5*M*r)).trans
      field_simp
      norm_num

def Small (μ : Measure ℂ) (D : ℝ) (x : ℂ) (θ : ℝ) : Prop :=
  ∃ n : ℕ, ∀ m ≥ n, Thin μ D x θ (step m)

lemma measurable_small (μ : Measure ℂ) [IsFiniteMeasure μ] (D : ℝ) :
    MeasurableSet {p : ℂ × ℝ | Small μ D p.1 p.2} := by
  simp only [Small, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => (closed_thin μ D _ (step_pos m)).measurableSet

/- A compact family of exceptional angles of positive measure would have a
density point. There the preceding gap estimate makes every small cone thin. -/
lemma no_compact_bad (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (D M : ℝ) (hM : 0 < M) (x : ℂ) {F : Set ℝ} (hFc : IsCompact F) (hFp : 0 < volume F)
    (hf : ∀ θ ∈ F, Good K μ D M x θ ∧ ¬ Small μ D x θ) : False := by
  have : (ae (volume.restrict F)).NeBot := ae_neBot.mpr
    (by simpa [Measure.restrict_eq_zero] using hFp.ne')
  obtain ⟨θ,ht,hd⟩ := ((ae_restrict_mem hFc.measurableSet).and
    (density F (1 / (80000*M)) (by positivity))).exists
  apply (hf θ ht).2
  change ∃ n : ℕ, ∀ m ≥ n, Thin μ D x θ (step m)
  refine eventually_atTop.1 (show ∀ᶠ n in atTop, Thin μ D x θ (step n) from ?_)
  have htend : Tendsto (fun n => 8 * step n) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_nhdsWithin_iff.mp step_lim).1.const_mul 8,
      Eventually.of_forall fun n => mul_pos (by norm_num) (step_pos n)⟩
  filter_upwards [htend.eventually hd,
    (tendsto_nhdsWithin_iff.mp step_lim).1.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with n hden hsn
  refine angular hK hμ hM (step_pos n) (le_of_lt hsn) hFc ht (fun φ h => (hf φ h).1) ?_
  have hs := step_pos n
  have eq : closedBall θ (8 * step n) \ F =
      closedBall θ (8 * step n) \ (F ∩ closedBall θ (8 * step n)) := by
    ext a
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  rw [eq, measureReal_sdiff inter_subset_right
    (hFc.measurableSet.inter measurableSet_closedBall) measure_closedBall_lt_top.ne, Real.volume_real_closedBall (by positivity)]
  change (2 - 1/(80000*M)) * (8*step n) <
    volume.real (F ∩ closedBall θ (8*step n)) at hden
  have heq : (1/(80000*M)) * (8*step n) = step n / (10000*M) := by field_simp; ring
  linarith

lemma swap_null (μ : Measure ℂ) [IsFiniteMeasure μ] (B : Set (ℂ × ℝ))
    (hb : MeasurableSet B)
    (h : ∀ x : ℂ, ∀ F : Set ℝ, IsCompact F → 0 < volume F → (∀ θ ∈ F, (x,θ) ∈ B) → False) :
    ∀ᵐ θ : ℝ, ∀ᵐ x ∂μ, (x,θ) ∉ B := by
  refine (Measure.ae_ae_comm (μ := μ) (ν := volume)
    (p := fun x θ => (x,θ) ∉ B) hb.compl).mp ?_
  refine Eventually.of_forall fun x => ?_
  rw [ae_iff]
  simp only [not_not]
  by_contra hn
  have hh : MeasurableSet {θ : ℝ | (x,θ) ∈ B} :=
    hb.preimage (measurable_const.prodMk measurable_id)
  obtain ⟨F,hF,hFc,hFp⟩ := hh.exists_lt_isCompact (pos_iff_ne_zero.mpr hn)
  exact h x F hFc hFp hF

lemma ae_small (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (D M : ℝ) (hM : 0 < M) :
    ∀ᵐ θ : ℝ, ∀ᵐ x ∂μ, Good K μ D M x θ → Small μ D x θ := by
  let B := {p : ℂ × ℝ | Good K μ D M p.1 p.2} \ {p | Small μ D p.1 p.2}
  have hb : MeasurableSet B := (measurable_good hK μ D M hM).inter (measurable_small μ D).compl
  have ha := swap_null μ B hb (fun x F hc hf hx => no_compact_bad hK hμ D M hM x hc hf hx)
  filter_upwards [ha] with θ hθ
  filter_upwards [hθ] with x hx
  exact fun hg => Classical.byContradiction fun hn => hx ⟨hg,hn⟩

def Pure (K : Set ℂ) : Prop :=
  ∀ (C : ℝ≥0) (γ : ℝ → ℂ), LipschitzWith C γ → μH[1] (K ∩ γ '' Icc 0 1) = 0

lemma curve_null (hp : Pure K) {C : ℝ≥0} {g : ℝ → ℂ} (hg : LipschitzWith C g) :
    μH[1] (K ∩ range g) = 0 := by
  have h (z : ℤ) : μH[1] (K ∩ (fun u : ℝ => g (u + z)) '' Icc 0 1) = 0 := by
    apply hp C
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using hg.dist_le_mul (x + z) (y + z)
  refine measure_mono_null ?_ (measure_iUnion_null h)
  rintro _ ⟨hk,t,rfl⟩
  exact mem_iUnion.mpr ⟨⌊t⌋,hk,Int.fract t,⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    by simp only [Int.fract, sub_add_cancel]⟩

/-- A set missing a fixed cone lies on a Lipschitz curve. Extend the two
real coordinates of the inverse projection separately. -/
lemma graph_null (hp : Pure K) {S : Set ℂ} (hS : S ⊆ K) (θ : ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ S, ∀ y ∈ S, c * dist y x ≤ dist (projection θ y) (projection θ x)) :
    volume (projection θ '' S) = 0 := by
  let f := Function.invFunOn (projection θ) S
  let C : ℝ≥0 := ⟨c⁻¹, by positivity⟩
  have hleft : LeftInvOn f (projection θ) S := by
    apply InjOn.leftInvOn_invFunOn
    intro x hx y hy e
    have he := h y hy x hx
    rw [e, dist_self] at he
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right he hc)
  have aux (x : ℝ) (hx : x ∈ projection θ '' S) (y : ℝ) (hy : y ∈ projection θ '' S) :
      ‖f x - f y‖ ≤ (C : ℝ) * dist x y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    rw [hleft ha,hleft hb,← dist_eq_norm]
    exact (le_inv_mul_iff₀ hc).mpr (h b hb a ha)
  have hr : LipschitzOnWith C (fun t => (f t).re) (projection θ '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (aux x hx y hy)
  have hi : LipschitzOnWith C (fun t => (f t).im) (projection θ '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (aux x hx y hy)
  obtain ⟨a,ha,ea⟩ := hr.extend_real
  obtain ⟨b,hb,eb⟩ := hi.extend_real
  let g := fun t => (⟨a t, b t⟩ : ℂ)
  have hg : LipschitzWith (C+C) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, NNReal.coe_add, add_mul]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa only [g, Complex.sub_re, Complex.sub_im, Real.dist_eq] using
      add_le_add (ha.dist_le_mul x y) (hb.dist_le_mul x y)
  have sub : S ⊆ K ∩ range g := by
    intro z hz
    have hz' : projection θ z ∈ projection θ '' S := mem_image_of_mem _ hz
    refine ⟨hS hz,projection θ z,?_⟩
    change (⟨a (projection θ z), b (projection θ z)⟩ : ℂ) = z
    rw [← ea hz',← eb hz']
    exact hleft hz
  exact nonpos_iff_eq_zero.mp ((proj_le θ S).trans
    (measure_mono_null sub (curve_null hp hg)).le)

lemma compare_projection (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (θ : ℝ) {S U : Set ℂ} (hs : S ⊆ K) (hu : S ⊆ U) :
    volume.real (projection θ '' S) ≤ μ.real U := by
  have h : volume (projection θ '' S) ≤ μ U := by
    rw [hμ, Measure.restrict_apply' hK.measurableSet]
    exact (proj_le θ _).trans (measure_mono (subset_inter hu hs))
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- A near-vertical pair of almost maximal separation covers the slice
through its first endpoint by two short cones. -/
lemma pair_cover {θ s : ℝ} (hs : 0 < s) {x y z : ℂ}
    (hp : 0 < dist y x) (hy : dist (projection θ y) (projection θ x) < s/16 * dist y x)
    (hz : dist (projection θ z) (projection θ x) ≤ s * dist y x / 16)
    (hm : dist (projection θ z) (projection θ x) < s/16 * dist z x → dist z x ≤ 2 * dist y x) :
    z ∈ cone x θ s (4 * dist y x) ∪ cone y θ s (4 * dist y x) := by
  by_cases h : dist y x / 2 ≤ dist z x
  · left
    constructor
    · by_contra! hc
      have h' := hm (by nlinarith)
      linarith
    · nlinarith
  · right
    constructor
    · linarith [dist_triangle z x y, dist_comm x y]
    · have hyz : dist y x / 2 ≤ dist z y := by
        linarith [dist_triangle y z x, dist_comm z y]
      have ht := dist_triangle (projection θ z) (projection θ x) (projection θ y)
      rw [dist_comm (projection θ x) (projection θ y)] at ht
      nlinarith

lemma far_pair {S : Set ℂ} {x : ℂ} {θ s D : ℝ}
    (hb : ∀ z ∈ S, dist z x ≤ D)
    (hex : ∃ y ∈ S, dist (projection θ y) (projection θ x) < s/16 * dist y x) :
    ∃ y ∈ S, 0 < dist y x ∧ dist (projection θ y) (projection θ x) < s/16 * dist y x ∧
      ∀ z ∈ S, dist (projection θ z) (projection θ x) < s/16 * dist z x → dist z x ≤ 2 * dist y x := by
  let A := {z ∈ S | dist (projection θ z) (projection θ x) < s/16 * dist z x}
  let R := (fun z => dist z x) '' A
  have hR : BddAbove R := ⟨D, by rintro _ ⟨z,hz,rfl⟩; exact hb z hz.1⟩
  obtain ⟨a,ha,h⟩ := hex
  have ha' : dist a x ∈ R := ⟨a,⟨ha,h⟩,rfl⟩
  have hx : 0 < dist a x := dist_pos.mpr (by rintro rfl; simp at h)
  have hpos := hx.trans_le (le_csSup hR ha')
  obtain ⟨_,⟨y,hy,rfl⟩,hmax⟩ := exists_lt_of_lt_csSup
    (show R.Nonempty from ⟨_,ha'⟩) (show sSup R / 2 < sSup R by linarith)
  refine ⟨y,hy.1,by linarith,hy.2,fun z hz he => ?_⟩
  exact (le_csSup hR (show dist z x ∈ R from ⟨z,⟨hz,he⟩,rfl⟩)).trans (by linarith)

lemma density_full {S : Set ℝ} (hs : MeasurableSet S) :
    ∀ᵐ t : ℝ, t ∈ S → ∀ᶠ r : ℝ in 𝓝[>] 0, r < volume.real (S ∩ closedBall t r) := by
  apply (ae_restrict_iff' hs).mp
  simpa only [show (2:ℝ)-1 = 1 by norm_num, one_mul] using density S 1 zero_lt_one

lemma piece_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (hp : Pure K) {S : Set ℂ} (hc : IsCompact S) (hk : S ⊆ K)
    (θ D : ℝ) (hD : 0 < D) (hb : ∀ x ∈ S, ∀ y ∈ S, dist y x ≤ D / 4)
    (n : ℕ) (hth : ∀ x ∈ S, ∀ m ≥ n, Thin μ D x θ (step m)) :
    volume (projection θ '' S) = 0 := by
  let E := fun m => {x ∈ S | ∀ y ∈ S, step m/16 * dist y x ≤ dist (projection θ y) (projection θ x)}
  have hn (m) : volume (projection θ '' E m) = 0 :=
    graph_null hp (fun _ hx => hk hx.1) θ (div_pos (step_pos m) (by norm_num))
      (fun _ hx _ hy => hx.2 _ hy.1)
  have hae : ∀ᵐ t : ℝ, t ∉ projection θ '' S := by
    have he : ∀ᵐ t : ℝ, t ∉ ⋃ m, projection θ '' E m := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using measure_iUnion_null hn
    filter_upwards [he,density_full (hc.image (plip θ).continuous).measurableSet] with t ht hden
    intro h
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hden h)
    change 0 < δ at hδ
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨m,hm,hs⟩ := ((eventually_ge_atTop n).and
      ((tendsto_nhdsWithin_iff.mp step_lim).1.eventually
        (Iio_mem_nhds (div_pos hδ hD)))).exists
    change step m < δ / D at hs
    have hz : ∃ y ∈ S, dist (projection θ y) (projection θ x) < step m/16 * dist y x := by
      by_contra! hh
      exact ht (mem_iUnion.mpr ⟨m,x,⟨hx,hh⟩,rfl⟩)
    obtain ⟨y,hy,hp',hy',hmax⟩ := far_pair (hb x hx) hz
    let r := step m * dist y x / 16
    have hsm := step_pos m
    have hr : r ∈ Ioo 0 δ := by
      unfold r
      exact ⟨by positivity, by nlinarith [hb x hx y hy,(lt_div_iff₀ hD).mp hs]⟩
    have lower : r < volume.real ((projection θ '' S) ∩ closedBall (projection θ x) r) := hδ' hr
    rw [← image_inter_preimage] at lower
    let R := 4 * dist y x
    have hr0 : 0 < R := by unfold R; positivity
    have hrD : R ≤ D := by unfold R; linarith [hb x hx y hy]
    have sub : S ∩ projection θ ⁻¹' closedBall (projection θ x) r ⊆
        cone x θ (step m) R ∪ cone y θ (step m) R :=
      fun z hz => pair_cover hsm hp' hy' (mem_closedBall.mp hz.2) (hmax z hz.1)
    have hu := lower.trans_le (compare_projection hK hμ θ (inter_subset_left.trans hk) sub)
    have hlt := hu.trans_le (measureReal_union_le _ _)
    have hx1 := hth x hx m hm R hr0 hrD
    have hy1 := hth y hy m hm R hr0 hrD
    unfold r R at hlt
    unfold R at hx1 hy1
    nlinarith
  simpa only [ae_iff, not_not, ofPred_mem_eq] using hae

/-- Split the points into compact pieces with a common aperture threshold
and diameter at most one fourth of the radius allowed in the estimate. -/
lemma small_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (hp : Pure K) (θ D : ℝ) (hD : 0 < D) :
    volume (projection θ '' {x ∈ K | Small μ D x θ}) = 0 := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq ℂ
  let S := fun i n : ℕ => K ∩ closedBall (u i) (D/8) ∩
    {x | ∀ m ≥ n, Thin μ D x θ (step m)}
  have hs (i n) : volume (projection θ '' S i n) = 0 := by
    have hc : IsClosed {x | ∀ m ≥ n, Thin μ D x θ (step m)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun _ =>
        (closed_thin μ D _ (step_pos m)).preimage (continuous_id.prodMk continuous_const)
    refine piece_null hK hμ hp ((hK.inter_right isClosed_closedBall).inter_right hc)
      (fun _ h => h.1.1) θ D hD ?_ n (fun _ h => h.2)
    intro x hx y hy
    linarith [mem_closedBall.mp hx.1.2,mem_closedBall.mp hy.1.2,dist_triangle_right y x (u i)]
  refine measure_mono_null ?_ (measure_iUnion_null fun i => measure_iUnion_null (hs i))
  rintro _ ⟨x,⟨hx,n,hn⟩,rfl⟩
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu x (D/8) (by positivity)
  exact mem_iUnion₂.mpr ⟨i,n,x,⟨⟨hx,mem_closedBall.mpr hi.le⟩,hn⟩,rfl⟩

def slab (θ t r : ℝ) := projection θ ⁻¹' closedBall t r

lemma slab_meas (θ t r : ℝ) : MeasurableSet (slab θ t r) :=
  (plip θ).continuous.measurable measurableSet_closedBall

/-- The derivative of the projected measure is finite almost everywhere.
Enlarge the constant for the widths away from zero. -/
lemma strips_bound (μ : Measure ℂ) [IsFiniteMeasure μ] (θ : ℝ) :
    ∀ᵐ t : ℝ, ∃ N : ℕ, ∀ r : ℝ, 0 < r → μ.real (slab θ t r) ≤ ((N:ℝ)+1)*r := by
  let ν := μ.map (projection θ)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume]
    with t ht hfin
  let c := (ν.rnDeriv volume t).toReal
  have hd := (ENNReal.tendsto_toReal hfin.ne).comp ht
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (slab θ t r) ≤ (2*(c+1))*r := by
    filter_upwards [hd.eventually (Iio_mem_nhds (show c < c+1 by linarith)),
      self_mem_nhdsWithin] with r hr hpos
    change 0 < r at hpos
    change (ν (closedBall t r) / volume (closedBall t r)).toReal < c+1 at hr
    rw [ENNReal.toReal_div] at hr
    change ν.real (closedBall t r) / volume.real (closedBall t r) < c+1 at hr
    rw [Real.volume_real_closedBall hpos.le, div_lt_iff₀ (by positivity)] at hr
    have heq : ν.real (closedBall t r) = μ.real (slab θ t r) := by
      rw [measureReal_def, Measure.map_apply (plip θ).continuous.measurable measurableSet_closedBall]
      rfl
    rw [heq] at hr
    linarith
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < δ at hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*(c+1)) (μ.real univ / δ))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hN
  refine ⟨N, fun r hr => ?_⟩
  rcases lt_or_ge r δ with hl | hl
  · exact (show μ.real (slab θ t r) ≤ 2*(c+1)*r from h ⟨hr,hl⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  · apply (measureReal_mono (μ := μ) (subset_univ _)).trans
    nlinarith [(div_lt_iff₀ hδ).mp hb, Nat.cast_nonneg (α := ℝ) N]

def LocalMass (μ : Measure ℂ) (θ t : ℝ) (x : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in 𝓝[>] 0, r < μ.real (slab θ t r ∩ ball x δ)

lemma local_mass (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (θ : ℝ) :
    ∀ᵐ t : ℝ, ∀ x ∈ K, projection θ x = t → LocalMass μ θ t x := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq ℂ
  let S := fun i n => K ∩ closedBall (u i) (step n)
  have h (i n : ℕ) : MeasurableSet (projection θ '' S i n) :=
    ((hK.inter_right isClosed_closedBall).image (plip θ).continuous).measurableSet
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => density_full (h i n)]
    with t ht
  intro x hx he δ hδ
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ/2 by positivity)
  change step n < δ/2 at hn
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu x (step n) (step_pos n)
  have sub : S i n ⊆ ball x δ := by
    intro y hy
    exact mem_ball.mpr (by linarith [dist_triangle_right y x (u i), mem_closedBall.mp hy.2])
  filter_upwards [ht i n ⟨x,⟨hx,mem_closedBall.mpr hi.le⟩,he⟩] with r hr
  rw [← image_inter_preimage] at hr
  exact hr.trans_le (compare_projection hK hμ θ (fun _ hz => hz.1.1)
    (fun _ hz => ⟨hz.2,sub hz.1⟩))

/-- If the fibre accumulates at x, every ball about x contains arbitrarily
many disjoint contributions of size at least r for small strip widths r. -/
lemma isolated (μ : Measure ℂ) [IsFiniteMeasure μ] (θ t : ℝ) (N : ℕ)
    (hb : ∀ r : ℝ, 0 < r → μ.real (slab θ t r) ≤ ((N:ℝ)+1)*r)
    (hl : ∀ x ∈ K, projection θ x = t → LocalMass μ θ t x) (x : ℂ) :
    ∃ n, ∀ y ∈ K, 0 < dist y x → dist y x ≤ step n → projection θ y ≠ t := by
  by_contra! h
  have many (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, (m:ℝ)*r ≤ μ.real (slab θ t r ∩ ball x δ) := by
    induction m generalizing δ with
    | zero => exact Eventually.of_forall fun r => by simp [measureReal_nonneg]
    | succ m ih =>
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ/2 by positivity)
      change step n < δ/2 at hn
      obtain ⟨y,hy,hd,hD,he⟩ := h n
      let d := dist y x / 3
      have hd' : 0 < d := by unfold d; positivity
      filter_upwards [ih d hd',hl y hy he d hd'] with r hr hr'
      let A := slab θ t r ∩ ball x d
      let B := slab θ t r ∩ ball y d
      have dis : Disjoint A B := by
        rw [Set.disjoint_left]
        intro z hz hz'
        have h₁ : dist z x < dist y x / 3 := hz.2
        have h₂ : dist z y < dist y x / 3 := hz'.2
        linarith [dist_triangle_left y x z]
      have sub : A ∪ B ⊆ slab θ t r ∩ ball x δ := by
        rintro z (hz|hz)
        · exact ⟨hz.1, mem_ball.mpr (by
            have h₁ : dist z x < dist y x / 3 := hz.2
            linarith)⟩
        · exact ⟨hz.1, mem_ball.mpr (by
            have h₁ : dist z y < dist y x / 3 := hz.2
            linarith [dist_triangle z y x])⟩
      apply le_trans _ (measureReal_mono (μ := μ) sub (measure_ne_top _ _))
      rw [measureReal_union dis ((slab_meas θ t r).inter measurableSet_ball)
        (measure_ne_top _ _) (measure_ne_top _ _), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hr hr'.le
  obtain ⟨r,hr,hp⟩ := ((many (N+2) 1 zero_lt_one).and self_mem_nhdsWithin).exists
  change 0 < r at hp
  have hle := (hr.trans (measureReal_mono inter_subset_left (measure_ne_top _ _))).trans (hb r hp)
  push_cast at hle
  linarith

lemma good_values (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (θ : ℝ) :
    ∀ᵐ t : ℝ, ∀ x ∈ K, projection θ x = t →
      ∃ n N : ℕ, Good K μ (step n) ((N:ℝ)+1) x θ := by
  filter_upwards [strips_bound μ θ, local_mass hK hμ θ] with t ht hl
  obtain ⟨N,hN⟩ := ht
  intro x _ he
  obtain ⟨n,hn⟩ := isolated μ θ t N hN hl x
  refine ⟨n,N,?_,by rwa [he]⟩
  intro r hr
  refine le_trans (measureReal_mono (μ := μ) ?_ (measure_ne_top _ _)) (hN r hr)
  intro y hy
  change dist (projection θ y) (projection θ x) < r at hy
  rw [he] at hy
  exact mem_closedBall.mpr hy.le

lemma good_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (hp : Pure K)
    (θ D M : ℝ) (hD : 0 < D) (ha : ∀ᵐ x ∂μ, Good K μ D M x θ → Small μ D x θ) :
    volume (projection θ '' {x ∈ K | Good K μ D M x θ}) = 0 := by
  let E := {x | ¬ (Good K μ D M x θ → Small μ D x θ)}
  have hn : μH[1] (E ∩ K) = 0 := by
    rw [← Measure.restrict_apply' hK.measurableSet, ← hμ]
    exact ae_iff.mp ha
  have he : volume (projection θ '' (E ∩ K)) = 0 := nonpos_iff_eq_zero.mp ((proj_le _ _).trans hn.le)
  refine measure_mono_null ?_ (measure_union_null he (small_null hK hμ hp θ D hD))
  rintro _ ⟨x,⟨hx,hg⟩,rfl⟩
  by_cases h : Small μ D x θ
  · exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  · exact Or.inl ⟨x,⟨fun a => h (a hg),hx⟩,rfl⟩

lemma projections_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (hp : Pure K) :
    ∀ᵐ θ : ℝ, volume (projection θ '' K) = 0 := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun N : ℕ =>
    ae_small hK hμ (step n) ((N:ℝ)+1) (by positivity)] with θ hθ
  have hu := measure_iUnion_null fun n : ℕ => measure_iUnion_null fun N : ℕ =>
    good_null hK hμ hp θ (step n) ((N:ℝ)+1) (step_pos n) (hθ n N)
  have ht : ∀ᵐ t : ℝ, t ∉ projection θ '' K := by
    have havoid : ∀ᵐ t : ℝ, t ∉ ⋃ n : ℕ, ⋃ N : ℕ,
        projection θ '' {x ∈ K | Good K μ (step n) ((N:ℝ)+1) x θ} := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hu
    filter_upwards [good_values hK hμ θ, havoid] with t hg he
    rintro ⟨x,hx,hxt⟩
    obtain ⟨n,N,hg'⟩ := hg x hx hxt
    exact he (mem_iUnion₂.mpr ⟨n,N,x,⟨hx,hg'⟩,hxt⟩)
  simpa only [ae_iff, not_not, ofPred_mem_eq] using ht

end PlaneProjection

theorem OMA.solution :
    OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H1_R1.H2 := by
  intro K hK _ hf hp
  let μ := (μH[1]).restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  have ha := PlaneProjection.projections_null (μ := μ) hK rfl hp
  unfold favardLength
  rw [lintegral_congr_ae (ae_restrict_of_ae ha), lintegral_zero]
