import OMAStatements.S_mo_13215
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff
namespace OMA.X_mo_13215
abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def q : ℕ → E2 := TopologicalSpace.denseSeq E2

lemma q_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq E2

noncomputable def rho (n : ℕ) : ℝ := (1 / 2) ^ n / 8

lemma rho_pos (n : ℕ) : 0 < rho n := by unfold rho; positivity

lemma rho_le (n : ℕ) : rho n ≤ 1 / 8 := by
  unfold rho
  have : ((1:ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma rho_small {δ : ℝ} (hδ : 0 < δ) : ∃ M, ∀ n, M ≤ n → rho n < δ := by
  have h : Tendsto (fun n : ℕ => ((1:ℝ) / 2) ^ n / 8) atTop (𝓝 (0 / 8)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).div_const 8
  rw [zero_div] at h
  have := (h.eventually (gt_mem_nhds hδ))
  rw [eventually_atTop] at this
  exact this

noncomputable def good : ℕ → Prop
  | n => q n ∈ ball (0 : E2) 1 ∧
      ∀ i, (h : i < n) → good i → 3 * rho n + 3 * rho i < dist (q n) (q i)

lemma good_iff (n : ℕ) : good n ↔ (q n ∈ ball (0 : E2) 1 ∧
      ∀ i, i < n → good i → 3 * rho n + 3 * rho i < dist (q n) (q i)) := by
  rw [good]

lemma good_mem {n : ℕ} (h : good n) : q n ∈ ball (0 : E2) 1 := ((good_iff n).1 h).1

lemma good_sep {i j : ℕ} (hi : good i) (hj : good j) (hij : i ≠ j) :
    3 * rho i + 3 * rho j < dist (q i) (q j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · have := ((good_iff j).1 hj).2 i h hi
    rw [dist_comm]; linarith
  · exact ((good_iff i).1 hi).2 j h hj

lemma exists_far (M : ℕ) (x : E2) {δ : ℝ} (hδ : 0 < δ) : ∃ n, M ≤ n ∧ dist (q n) x < δ := by
  have : ∀ y : E2, (𝓝[≠] y).NeBot := fun y => Module.punctured_nhds_neBot ℝ E2 y
  have hd : Dense (range q \ ((Finset.range M).image q : Finset E2)) :=
    q_dense.sdiff_finset _
  obtain ⟨y, hyd, hy⟩ := hd.exists_mem_open isOpen_ball (nonempty_ball.2 hδ : (ball x δ).Nonempty)
  obtain ⟨⟨n, rfl⟩, hn⟩ := hyd
  refine ⟨n, ?_, hy⟩
  by_contra hlt
  push Not at hlt
  exact hn (by simpa using ⟨n, hlt, rfl⟩)

lemma exists_eta (x : E2) (hK : ∀ j, good j → x ∉ closedBall (q j) (3 * rho j)) {a : ℝ}
    (ha : 0 < a) (M : ℕ) :
    ∃ η, 0 < η ∧ η ≤ a ∧ ∀ i, i < M → good i → η ≤ dist x (q i) - 3 * rho i := by
  induction M with
  | zero => exact ⟨a, ha, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ M ih =>
    obtain ⟨η, hη, hηa, h⟩ := ih
    by_cases hg : good M
    · have hpos : 0 < dist x (q M) - 3 * rho M := by
        have := hK M hg
        rw [mem_closedBall, not_le] at this
        linarith
      refine ⟨min η (dist x (q M) - 3 * rho M), lt_min hη hpos, (min_le_left _ _).trans hηa, ?_⟩
      intro i hi gi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact (min_le_left _ _).trans (h i h1 gi)
      · subst h1; exact min_le_right _ _
    · refine ⟨η, hη, hηa, ?_⟩
      intro i hi gi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact h i h1 gi
      · subst h1; exact absurd gi hg

theorem accumulate (x : E2) (hx : x ∈ ball (0 : E2) 1)
    (hK : ∀ j, good j → x ∉ closedBall (q j) (3 * rho j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, good j ∧ closedBall (q j) (3 * rho j) ⊆ ball x ε := by
  rw [mem_ball] at hx
  set ε₁ := min ε (1 - dist x 0) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min hε (by linarith)
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁x : ε₁ ≤ 1 - dist x 0 := min_le_right _ _
  obtain ⟨M0, hM0⟩ := rho_small (δ := ε₁ / 12) (by positivity)
  obtain ⟨η, hη, hηa, hηM⟩ := exists_eta x hK (a := ε₁ / 4) (by positivity) M0
  obtain ⟨M1, hM1⟩ := rho_small (δ := η / 12) (by positivity)
  obtain ⟨n, hn, hnx⟩ := exists_far (max M0 M1) x (δ := η / 4) (by positivity)
  have hρn : rho n < η / 12 := hM1 n ((le_max_right _ _).trans hn)
  by_cases hg : good n
  · refine ⟨n, hg, fun y hy => ?_⟩
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have := dist_triangle y (q n) x
    linarith
  · rw [good_iff] at hg
    have hq : q n ∈ ball (0 : E2) 1 := by
      rw [mem_ball]
      have := dist_triangle (q n) x 0
      linarith
    have : ¬ ∀ i, i < n → good i → 3 * rho n + 3 * rho i < dist (q n) (q i) := fun h => hg ⟨hq, h⟩
    push Not at this
    obtain ⟨i, hin, gi, hdi⟩ := this
    have hiM : M0 ≤ i := by
      by_contra hlt
      push Not at hlt
      have h1 := hηM i hlt gi
      have h2 := dist_triangle x (q n) (q i)
      rw [dist_comm x (q n)] at h2
      linarith
    have hρi : rho i < ε₁ / 12 := hM0 i hiM
    refine ⟨i, gi, fun y hy => ?_⟩
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have h1 := dist_triangle y (q i) x
    have h2 := dist_triangle (q i) (q n) x
    rw [dist_comm (q i) (q n)] at h2
    linarith


noncomputable def e0 : E2 := EuclideanSpace.single 0 1
noncomputable def e1 : E2 := EuclideanSpace.single 1 1
noncomputable def pt (a b : ℝ) : E2 := a • e0 + b • e1

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := by simp [pt, e0, e1]
@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := by simp [pt, e0, e1]
lemma pt_eta (x : E2) : pt (x 0) (x 1) = x := by
  ext i; fin_cases i <;> simp [pt, e0, e1]
lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]
lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]
lemma abs_coord_le (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa using this

def box (a₁ b₁ a₂ b₂ : ℝ) : Set E2 := {x | x 0 ∈ Ioc a₁ b₁ ∧ x 1 ∈ Ioc a₂ b₂}

noncomputable def em : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma em_mp : MeasurePreserving em :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

lemma em_apply (x : E2) : em x = (x 0, x 1) := rfl

lemma measurableSet_box (a₁ b₁ a₂ b₂ : ℝ) : MeasurableSet (box a₁ b₁ a₂ b₂) := by
  have : box a₁ b₁ a₂ b₂ = em ⁻¹' (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) := by
    ext x; simp [box, em_apply]
  rw [this]
  exact em.measurable (measurableSet_Ioc.prod measurableSet_Ioc)

lemma box_gg (φ : E2 → E2) (hφ : ContDiff ℝ 1 φ) (a₁ b₁ a₂ b₂ : ℝ) (h₁ : a₁ ≤ b₁)
    (h₂ : a₂ ≤ b₂) :
    ∫ x in box a₁ b₁ a₂ b₂, (fderiv ℝ φ x e0 0 + fderiv ℝ φ x e1 1) =
      (((∫ t in Ioo a₁ b₁, φ (pt t b₂) 1) - ∫ t in Ioo a₁ b₁, φ (pt t a₂) 1)
        + ∫ t in Ioo a₂ b₂, φ (pt b₁ t) 0) - ∫ t in Ioo a₂ b₂, φ (pt a₁ t) 0 := by
  let L : ℝ × ℝ →L[ℝ] E2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e0 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e1
  have hL : ∀ p : ℝ × ℝ, L p = pt p.1 p.2 := fun p => by simp [L, pt]
  have hL10 : L (1, 0) = e0 := by simp [L]
  have hL01 : L (0, 1) = e1 := by simp [L]
  let P0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd : ∀ p : ℝ × ℝ, HasFDerivAt (fun p => φ (L p)) ((fderiv ℝ φ (L p)).comp L) p :=
    fun p => ((hφ.differentiable one_ne_zero (L p)).hasFDerivAt).comp p L.hasFDerivAt
  have hc : Continuous (fun p : ℝ × ℝ => φ (L p)) := hφ.continuous.comp L.continuous
  have hcd : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ (L p)) :=
    (hφ.continuous_fderiv one_ne_zero).comp L.continuous
  let D : E2 → ℝ := fun x => fderiv ℝ φ x e0 0 + fderiv ℝ φ x e1 1
  have hDc : Continuous (fun p : ℝ × ℝ => D (L p)) :=
    (P0.continuous.comp (hcd.clm_apply continuous_const)).add
      (P1.continuous.comp (hcd.clm_apply continuous_const))
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable
    (fun p => P0 (φ (L p))) (fun p => P1 (φ (L p)))
    (fun p => P0.comp ((fderiv ℝ φ (L p)).comp L)) (fun p => P1.comp ((fderiv ℝ φ (L p)).comp L))
    a₁ a₂ b₁ b₂ ∅ countable_empty (P0.continuous.comp hc).continuousOn
    (P1.continuous.comp hc).continuousOn
    (fun p _ => P0.hasFDerivAt.comp p (hd p)) (fun p _ => P1.hasFDerivAt.comp p (hd p))
    (by
      have : (fun x : ℝ × ℝ => (P0.comp ((fderiv ℝ φ (L x)).comp L)) (1, 0)
          + (P1.comp ((fderiv ℝ φ (L x)).comp L)) (0, 1)) = fun p => D (L p) := by
        funext p
        simp only [ContinuousLinearMap.comp_apply, hL10, hL01]
        rfl
      rw [this]
      exact hDc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hbox : box a₁ b₁ a₂ b₂ = em ⁻¹' (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) := by
    ext x; simp [box, em_apply]
  have hpre := em_mp.setIntegral_preimage_emb em.measurableEmbedding (fun p => D (L p))
    (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)
  have hLem : ∀ x : E2, L (em x) = x := fun x => by rw [hL, em_apply]; exact pt_eta x
  simp only [hLem] at hpre
  rw [hbox, hpre]
  have hint : IntegrableOn (fun p : ℝ × ℝ => D (L p)) (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)
      (volume.prod volume) :=
    (hDc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hprod := setIntegral_prod (fun p : ℝ × ℝ => D (L p)) hint
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, hprod]
  simp only [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂,
    ContinuousLinearMap.comp_apply, hL10, hL01, hL, integral_Ioc_eq_integral_Ioo] at key
  simp only [hL, integral_Ioc_eq_integral_Ioo]
  exact key

lemma summable_rho : Summable rho := by
  unfold rho
  exact summable_geometric_two.div_const 8

lemma hasSum_rho : HasSum rho (2 / 8) := by
  unfold rho
  exact hasSum_geometric_two.div_const 8

def cbox (j : ℕ) : Set E2 := {x | |x 0 - q j 0| ≤ rho j ∧ |x 1 - q j 1| ≤ rho j}

lemma mem_cbox_of {j : ℕ} {x : E2} (h0l : q j 0 - rho j ≤ x 0) (h0u : x 0 ≤ q j 0 + rho j)
    (h1l : q j 1 - rho j ≤ x 1) (h1u : x 1 ≤ q j 1 + rho j) : x ∈ cbox j :=
  ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma cbox_dist {j : ℕ} {x : E2} (hx : x ∈ cbox j) : dist x (q j) ≤ 2 * rho j := by
  rw [dist_eq_norm, ← pt_eta (x - q j)]
  have h0 : (x - q j) 0 = x 0 - q j 0 := by simp
  have h1 : (x - q j) 1 = x 1 - q j 1 := by simp
  rw [h0, h1]
  unfold pt
  calc ‖(x 0 - q j 0) • e0 + (x 1 - q j 1) • e1‖
      ≤ ‖(x 0 - q j 0) • e0‖ + ‖(x 1 - q j 1) • e1‖ := norm_add_le _ _
    _ = |x 0 - q j 0| + |x 1 - q j 1| := by
        rw [norm_smul, norm_smul, norm_e0, norm_e1, Real.norm_eq_abs, Real.norm_eq_abs]; ring
    _ ≤ 2 * rho j := by linarith [hx.1, hx.2]

lemma cbox_near {i j : ℕ} {x y : E2} (hi : good i) (hj : good j) (hy : y ∈ cbox i)
    (hx : x ∈ cbox j) (hd : dist y x < rho j) : i = j := by
  by_contra hne
  have h1 := good_sep hi hj hne
  have h2 : dist (q i) (q j) ≤ dist (q i) y + dist y x + dist x (q j) := dist_triangle4 _ _ _ _
  have h3 := cbox_dist hy
  have h4 := cbox_dist hx
  rw [dist_comm] at h3
  linarith [rho_pos i, rho_pos j]

lemma cbox_unique {i j : ℕ} {x : E2} (hi : good i) (hj : good j) (hxi : x ∈ cbox i)
    (hxj : x ∈ cbox j) : i = j :=
  cbox_near hi hj hxi hxj (by rw [dist_self]; exact rho_pos j)

noncomputable def bx (j : ℕ) : Set E2 :=
  box (q j 0 - rho j) (q j 0 + rho j) (q j 1 - rho j) (q j 1 + rho j)

lemma bx_sub_cbox {j : ℕ} {x : E2} (hx : x ∈ bx j) : x ∈ cbox j :=
  mem_cbox_of hx.1.1.le hx.1.2 hx.2.1.le hx.2.2

def Top : Set E2 :=
  {x | ∃ j, good j ∧ x 1 = q j 1 + rho j ∧ x 0 ∈ Ioo (q j 0 - rho j) (q j 0 + rho j)}
def Lft : Set E2 :=
  {x | ∃ j, good j ∧ x 0 = q j 0 - rho j ∧ x 1 ∈ Ioo (q j 1 - rho j) (q j 1 + rho j)}
def Rgt : Set E2 :=
  {x | ∃ j, good j ∧ x 0 = q j 0 + rho j ∧ x 1 ∈ Ioo (q j 1 - rho j) (q j 1 + rho j)}

lemma top_of {j : ℕ} {x : E2} (hj : good j) (hx : x ∈ cbox j) (h : x ∈ Top) :
    x 1 = q j 1 + rho j := by
  obtain ⟨i, hi, h1, h0⟩ := h
  have hxi : x ∈ cbox i := mem_cbox_of (by linarith [h0.1]) (by linarith [h0.2])
    (by linarith [rho_pos i]) (by linarith)
  obtain rfl := cbox_unique hi hj hxi hx
  exact h1

lemma lft_of {j : ℕ} {x : E2} (hj : good j) (hx : x ∈ cbox j) (h : x ∈ Lft) :
    x 0 = q j 0 - rho j := by
  obtain ⟨i, hi, h0, h1⟩ := h
  have hxi : x ∈ cbox i := mem_cbox_of (by linarith) (by linarith [rho_pos i])
    (by linarith [h1.1]) (by linarith [h1.2])
  obtain rfl := cbox_unique hi hj hxi hx
  exact h0

lemma rgt_of {j : ℕ} {x : E2} (hj : good j) (hx : x ∈ cbox j) (h : x ∈ Rgt) :
    x 0 = q j 0 + rho j := by
  obtain ⟨i, hi, h0, h1⟩ := h
  have hxi : x ∈ cbox i := mem_cbox_of (by linarith [rho_pos i]) (by linarith)
    (by linarith [h1.1]) (by linarith [h1.2])
  obtain rfl := cbox_unique hi hj hxi hx
  exact h0

lemma meas_coord (i : Fin 2) : Measurable (fun x : E2 => x i) :=
  (EuclideanSpace.proj i).continuous.measurable

lemma measurableSet_Top : MeasurableSet Top := by
  have : Top = ⋃ j, ⋃ (_ : good j), ((fun x : E2 => x 1) ⁻¹' {q j 1 + rho j} ∩
      (fun x : E2 => x 0) ⁻¹' Ioo (q j 0 - rho j) (q j 0 + rho j)) := by
    ext x; constructor
    · rintro ⟨j, hj, h1, h0⟩
      exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, h1, h0⟩⟩
    · intro h
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨hj, h1, h0⟩ := mem_iUnion.1 h
      exact ⟨j, hj, h1, h0⟩
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    ((meas_coord 1) (measurableSet_singleton _)).inter ((meas_coord 0) measurableSet_Ioo)

lemma measurableSet_Lft : MeasurableSet Lft := by
  have : Lft = ⋃ j, ⋃ (_ : good j), ((fun x : E2 => x 0) ⁻¹' {q j 0 - rho j} ∩
      (fun x : E2 => x 1) ⁻¹' Ioo (q j 1 - rho j) (q j 1 + rho j)) := by
    ext x; constructor
    · rintro ⟨j, hj, h1, h0⟩
      exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, h1, h0⟩⟩
    · intro h
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨hj, h1, h0⟩ := mem_iUnion.1 h
      exact ⟨j, hj, h1, h0⟩
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    ((meas_coord 0) (measurableSet_singleton _)).inter ((meas_coord 1) measurableSet_Ioo)

lemma measurableSet_Rgt : MeasurableSet Rgt := by
  have : Rgt = ⋃ j, ⋃ (_ : good j), ((fun x : E2 => x 0) ⁻¹' {q j 0 + rho j} ∩
      (fun x : E2 => x 1) ⁻¹' Ioo (q j 1 - rho j) (q j 1 + rho j)) := by
    ext x; constructor
    · rintro ⟨j, hj, h1, h0⟩
      exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, h1, h0⟩⟩
    · intro h
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨hj, h1, h0⟩ := mem_iUnion.1 h
      exact ⟨j, hj, h1, h0⟩
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    ((meas_coord 0) (measurableSet_singleton _)).inter ((meas_coord 1) measurableSet_Ioo)

open Classical in
noncomputable def nu (x : E2) : E2 :=
  if x ∈ Top then -e1 else if x ∈ Lft then e0 else if x ∈ Rgt then -e0 else e1

lemma measurable_nu : Measurable nu := by
  classical
  unfold nu
  exact Measurable.ite measurableSet_Top measurable_const
    (Measurable.ite measurableSet_Lft measurable_const
      (Measurable.ite measurableSet_Rgt measurable_const measurable_const))

lemma norm_nu (x : E2) : ‖nu x‖ = 1 := by
  unfold nu; split_ifs <;> simp [norm_e0, norm_e1]

lemma nu_eq_e1 {x : E2} (h1 : x ∉ Top) (h2 : x ∉ Lft) (h3 : x ∉ Rgt) : nu x = e1 := by
  simp [nu, h1, h2, h3]
lemma nu_top {x : E2} (h : x ∈ Top) : nu x = -e1 := by simp [nu, h]
lemma nu_lft {x : E2} (h1 : x ∉ Top) (h : x ∈ Lft) : nu x = e0 := by simp [nu, h1, h]
lemma nu_rgt {x : E2} (h1 : x ∉ Top) (h2 : x ∉ Lft) (h : x ∈ Rgt) : nu x = -e0 := by
  simp [nu, h1, h2, h]

lemma nu_face_top {j : ℕ} (hj : good j) {t : ℝ}
    (ht : t ∈ Ioo (q j 0 - rho j) (q j 0 + rho j)) : nu (pt t (q j 1 + rho j)) = -e1 :=
  nu_top ⟨j, hj, by simp, by simpa using ht⟩

lemma nu_face_bot {j : ℕ} (hj : good j) {t : ℝ}
    (ht : t ∈ Ioo (q j 0 - rho j) (q j 0 + rho j)) : nu (pt t (q j 1 - rho j)) = e1 := by
  have hc : pt t (q j 1 - rho j) ∈ cbox j := mem_cbox_of
    (by simp only [pt_zero]; linarith [ht.1]) (by simp only [pt_zero]; linarith [ht.2])
    (by simp only [pt_one]; linarith) (by simp only [pt_one]; linarith [rho_pos j])
  refine nu_eq_e1 (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · have := top_of hj hc h; simp only [pt_one] at this; linarith [rho_pos j]
  · have := lft_of hj hc h; simp only [pt_zero] at this; linarith [ht.1]
  · have := rgt_of hj hc h; simp only [pt_zero] at this; linarith [ht.2]

lemma nu_face_lft {j : ℕ} (hj : good j) {t : ℝ}
    (ht : t ∈ Ioo (q j 1 - rho j) (q j 1 + rho j)) : nu (pt (q j 0 - rho j) t) = e0 := by
  have hc : pt (q j 0 - rho j) t ∈ cbox j := mem_cbox_of
    (by simp only [pt_zero]; linarith) (by simp only [pt_zero]; linarith [rho_pos j])
    (by simp only [pt_one]; linarith [ht.1]) (by simp only [pt_one]; linarith [ht.2])
  refine nu_lft (fun h => ?_) ⟨j, hj, by simp, by simpa using ht⟩
  have := top_of hj hc h; simp only [pt_one] at this; linarith [ht.2]

lemma nu_face_rgt {j : ℕ} (hj : good j) {t : ℝ}
    (ht : t ∈ Ioo (q j 1 - rho j) (q j 1 + rho j)) : nu (pt (q j 0 + rho j) t) = -e0 := by
  have hc : pt (q j 0 + rho j) t ∈ cbox j := mem_cbox_of
    (by simp only [pt_zero]; linarith [rho_pos j]) (by simp only [pt_zero]; linarith)
    (by simp only [pt_one]; linarith [ht.1]) (by simp only [pt_one]; linarith [ht.2])
  refine nu_rgt (fun h => ?_) (fun h => ?_) ⟨j, hj, by simp, by simpa using ht⟩
  · have := top_of hj hc h; simp only [pt_one] at this; linarith [ht.2]
  · have := lft_of hj hc h; simp only [pt_zero] at this; linarith [rho_pos j]

lemma cont_pt_left (c : ℝ) : Continuous (fun t : ℝ => pt t c) := by unfold pt; fun_prop
lemma cont_pt_right (c : ℝ) : Continuous (fun t : ℝ => pt c t) := by unfold pt; fun_prop

noncomputable def face (γ : ℝ → E2) (a b : ℝ) : Measure E2 :=
  Measure.map γ (volume.restrict (Ioo a b))

instance face_fin (γ : ℝ → E2) (a b : ℝ) : IsFiniteMeasure (face γ a b) := by
  unfold face; infer_instance

lemma face_univ (γ : ℝ → E2) (hγ : Continuous γ) (a b : ℝ) :
    face γ a b univ = ENNReal.ofReal (b - a) := by
  rw [face, Measure.map_apply hγ.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]

noncomputable abbrev mT (j : ℕ) : Measure E2 :=
  face (fun t => pt t (q j 1 + rho j)) (q j 0 - rho j) (q j 0 + rho j)
noncomputable abbrev mB (j : ℕ) : Measure E2 :=
  face (fun t => pt t (q j 1 - rho j)) (q j 0 - rho j) (q j 0 + rho j)
noncomputable abbrev mR (j : ℕ) : Measure E2 :=
  face (fun t => pt (q j 0 + rho j) t) (q j 1 - rho j) (q j 1 + rho j)
noncomputable abbrev mL (j : ℕ) : Measure E2 :=
  face (fun t => pt (q j 0 - rho j) t) (q j 1 - rho j) (q j 1 + rho j)

noncomputable def mu1 (j : ℕ) : Measure E2 := mT j + mB j + mR j + mL j

open Classical in
noncomputable def muj (j : ℕ) : Measure E2 := if good j then mu1 j else 0

noncomputable def mu : Measure E2 := Measure.sum muj

lemma mu1_univ (j : ℕ) : mu1 j univ = ENNReal.ofReal (8 * rho j) := by
  have h2 : ∀ c : ℝ, c + rho j - (c - rho j) = 2 * rho j := fun c => by ring
  have hp : (0:ℝ) ≤ 2 * rho j := by linarith [rho_pos j]
  simp only [mu1, Measure.add_apply, face_univ _ (cont_pt_left _), face_univ _ (cont_pt_right _),
    h2]
  rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add (by linarith) hp,
    ← ENNReal.ofReal_add (by linarith) hp]
  congr 1; ring

instance mu_fin : IsFiniteMeasure mu := by
  constructor
  rw [mu, Measure.sum_apply _ MeasurableSet.univ]
  calc ∑' j, muj j univ ≤ ∑' j, ENNReal.ofReal (8 * rho j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        unfold muj
        split_ifs
        · exact (mu1_univ j).le
        · simp
    _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by linarith [rho_pos j])
          (summable_rho.mul_left 8)]
        exact ENNReal.ofReal_lt_top

lemma inner_e0 (v : E2) : inner ℝ v e0 = v 0 := by
  rw [e0, EuclideanSpace.inner_single_right]; simp
lemma inner_e1 (v : E2) : inner ℝ v e1 = v 1 := by
  rw [e1, EuclideanSpace.inner_single_right]; simp

lemma int_inner (φ : E2 → E2) (hφ : Continuous φ) (hc : HasCompactSupport φ) (m : Measure E2)
    [IsFiniteMeasure m] : Integrable (fun x => inner ℝ (φ x) (nu x)) m := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  refine (integrable_const C).mono' (hφ.measurable.inner measurable_nu).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  calc ‖inner ℝ (φ x) (nu x)‖ ≤ ‖φ x‖ * ‖nu x‖ := norm_inner_le_norm _ _
    _ ≤ C := by rw [norm_nu, mul_one]; exact hC x

lemma face_int (φ : E2 → E2) (hφ : Continuous φ) (γ : ℝ → E2) (hγ : Continuous γ) (a b : ℝ)
    (v : E2) (hv : ∀ t ∈ Ioo a b, nu (γ t) = v) :
    ∫ x, inner ℝ (φ x) (nu x) ∂(face γ a b) = ∫ t in Ioo a b, inner ℝ (φ (γ t)) v := by
  rw [face, integral_map hγ.measurable.aemeasurable
    (hφ.measurable.inner measurable_nu).aestronglyMeasurable]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => by simp only [hv t ht])

lemma int_add4 (h : E2 → ℝ) (m1 m2 m3 m4 : Measure E2) (h1 : Integrable h m1)
    (h2 : Integrable h m2) (h3 : Integrable h m3) (h4 : Integrable h m4) :
    ∫ x, h x ∂(m1 + m2 + m3 + m4) = ∫ x, h x ∂m1 + ∫ x, h x ∂m2 + ∫ x, h x ∂m3 + ∫ x, h x ∂m4 := by
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2]

open Classical in
noncomputable def Qb (j : ℕ) : Set E2 := if good j then bx j else ∅

noncomputable def EE : Set E2 := ⋃ j, Qb j

lemma measurableSet_Qb (j : ℕ) : MeasurableSet (Qb j) := by
  unfold Qb
  split_ifs
  · exact measurableSet_box _ _ _ _
  · exact MeasurableSet.empty

lemma Qb_sub {j : ℕ} {x : E2} (hx : x ∈ Qb j) : good j ∧ x ∈ cbox j := by
  unfold Qb at hx
  by_cases hj : good j
  · rw [if_pos hj] at hx; exact ⟨hj, bx_sub_cbox hx⟩
  · rw [if_neg hj] at hx; exact absurd hx (notMem_empty x)

lemma disjoint_Qb : Pairwise (Function.onFun Disjoint Qb) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  exact hij (cbox_unique (Qb_sub hi).1 (Qb_sub hj).1 (Qb_sub hi).2 (Qb_sub hj).2)

theorem gauss_green (φ : E2 → E2) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x in EE, (∑ i : Fin 2, fderiv ℝ φ x (EuclideanSpace.single i 1) i)
      = - ∫ x, inner ℝ (φ x) (nu x) ∂mu := by
  have hD : (fun x => ∑ i : Fin 2, fderiv ℝ φ x (EuclideanSpace.single i 1) i)
      = fun x => fderiv ℝ φ x e0 0 + fderiv ℝ φ x e1 1 := by
    funext x; rw [Fin.sum_univ_two]; rfl
  rw [hD]
  have hDc : Continuous (fun x => fderiv ℝ φ x e0 0 + fderiv ℝ φ x e1 1) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hDs : HasCompactSupport (fun x => fderiv ℝ φ x e0 0 + fderiv ℝ φ x e1 1) :=
    (hc.fderiv ℝ).mono' (fun x hx => subset_tsupport _ (fun h0 => hx (by simp [h0])))
  have hDi : Integrable (fun x => fderiv ℝ φ x e0 0 + fderiv ℝ φ x e1 1) (volume : Measure E2) :=
    hDc.integrable_of_hasCompactSupport hDs
  have hI : ∀ (m : Measure E2) [IsFiniteMeasure m],
      Integrable (fun x => inner ℝ (φ x) (nu x)) m := fun m _ => int_inner φ hφ.continuous hc m
  unfold EE
  rw [integral_iUnion measurableSet_Qb disjoint_Qb hDi.integrableOn, mu,
    integral_sum_measure (show Integrable _ (Measure.sum muj) from hI mu), ← tsum_neg]
  congr 1; funext j
  by_cases hj : good j
  · rw [Qb, if_pos hj, muj, if_pos hj, bx, box_gg φ hφ _ _ _ _ (by linarith [rho_pos j])
      (by linarith [rho_pos j]), mu1,
      int_add4 _ (mT j) (mB j) (mR j) (mL j) (hI _) (hI _) (hI _) (hI _),
      face_int φ hφ.continuous _ (cont_pt_left _) _ _ (-e1) (fun t ht => nu_face_top hj ht),
      face_int φ hφ.continuous _ (cont_pt_left _) _ _ e1 (fun t ht => nu_face_bot hj ht),
      face_int φ hφ.continuous _ (cont_pt_right _) _ _ (-e0) (fun t ht => nu_face_rgt hj ht),
      face_int φ hφ.continuous _ (cont_pt_right _) _ _ e0 (fun t ht => nu_face_lft hj ht)]
    simp only [inner_neg_right, inner_e0, inner_e1, integral_neg]
    ring
  · rw [Qb, if_neg hj, muj, if_neg hj]; simp

lemma dist_pt_left (s t c : ℝ) : dist (pt s c) (pt t c) = |s - t| := by
  rw [dist_eq_norm]
  have : pt s c - pt t c = (s - t) • e0 := by simp [pt, sub_smul]
  rw [this, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]

lemma mB_le_mu {j : ℕ} (hj : good j) : mB j ≤ mu := by
  have h1 : mB j ≤ mu1 j := by
    unfold mu1
    exact Measure.le_add_right (Measure.le_add_right (Measure.le_add_left le_rfl))
  have h2 : muj j = mu1 j := by rw [muj, if_pos hj]
  calc mB j ≤ mu1 j := h1
    _ = muj j := h2.symm
    _ ≤ mu := Measure.le_sum muj j

lemma bottom_cbox {j : ℕ} {t : ℝ} (ht : t ∈ Ioo (q j 0 - rho j) (q j 0 + rho j)) :
    pt t (q j 1 - rho j) ∈ cbox j :=
  mem_cbox_of (by simp only [pt_zero]; linarith [ht.1]) (by simp only [pt_zero]; linarith [ht.2])
    (by simp only [pt_one]; linarith) (by simp only [pt_one]; linarith [rho_pos j])

lemma bottom_pos {j : ℕ} (hj : good j) {t : ℝ}
    (ht : t ∈ Ioo (q j 0 - rho j) (q j 0 + rho j)) {r : ℝ} (hr : 0 < r) :
    0 < mu (ball (pt t (q j 1 - rho j)) r) := by
  have hle := Measure.le_iff'.1 (mB_le_mu hj) (ball (pt t (q j 1 - rho j)) r)
  refine lt_of_lt_of_le ?_ hle
  unfold mB face
  rw [Measure.map_apply (cont_pt_left _).measurable measurableSet_ball,
    Measure.restrict_apply ((cont_pt_left _).measurable measurableSet_ball)]
  have hsub : Ioo (max (t - r) (q j 0 - rho j)) (min (t + r) (q j 0 + rho j)) ⊆
      (fun s => pt s (q j 1 - rho j)) ⁻¹' ball (pt t (q j 1 - rho j)) r ∩
        Ioo (q j 0 - rho j) (q j 0 + rho j) := by
    intro s hs
    have h1 := max_lt_iff.1 hs.1
    have h2 := lt_min_iff.1 hs.2
    refine ⟨?_, h1.2, h2.2⟩
    rw [mem_preimage, mem_ball, dist_pt_left, abs_lt]
    constructor <;> linarith [h1.1, h2.1]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  have : max (t - r) (q j 0 - rho j) < min (t + r) (q j 0 + rho j) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩⟩
  linarith

theorem bottom_mem_rb {j : ℕ} (hj : good j) {t : ℝ}
    (ht : t ∈ Ioo (q j 0 - rho j) (q j 0 + rho j)) :
    pt t (q j 1 - rho j) ∈ OMA.S_mo_13215.reducedBoundary mu nu := by
  have hc := bottom_cbox ht
  refine ⟨fun r hr => bottom_pos hj ht hr, e1, norm_e1, ?_⟩
  have hδpos : 0 < min (t - (q j 0 - rho j)) (q j 0 + rho j - t) :=
    lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hδρ : min (t - (q j 0 - rho j)) (q j 0 + rho j - t) ≤ rho j := by
    rcases le_total t (q j 0) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hclaim : ∀ r, r < min (t - (q j 0 - rho j)) (q j 0 + rho j - t) →
      ∀ y ∈ ball (pt t (q j 1 - rho j)) r, nu y = e1 := by
    intro r hr y hy
    rw [mem_ball] at hy
    have hyρ : dist y (pt t (q j 1 - rho j)) < rho j := by linarith
    have hco : ∀ i : Fin 2, |y i - pt t (q j 1 - rho j) i| < r := fun i => by
      have := abs_coord_le (y - pt t (q j 1 - rho j)) i
      rw [← dist_eq_norm] at this
      have h' : (y - pt t (q j 1 - rho j)) i = y i - pt t (q j 1 - rho j) i := by simp
      rw [h'] at this; linarith
    have h0 := hco 0
    have h1 := hco 1
    simp only [pt_zero, pt_one] at h0 h1
    rw [abs_lt] at h0 h1
    have hm1 := min_le_left (t - (q j 0 - rho j)) (q j 0 + rho j - t)
    have hm2 := min_le_right (t - (q j 0 - rho j)) (q j 0 + rho j - t)
    refine nu_eq_e1 (fun h => ?_) (fun h => ?_) (fun h => ?_)
    · obtain ⟨i, hi, hy1, hy0⟩ := h
      have hyi : y ∈ cbox i := mem_cbox_of (by linarith [hy0.1]) (by linarith [hy0.2])
        (by linarith [rho_pos i]) (by linarith)
      obtain rfl := cbox_near hi hj hyi hc hyρ
      linarith [h1.1, h1.2]
    · obtain ⟨i, hi, hy0, hy1⟩ := h
      have hyi : y ∈ cbox i := mem_cbox_of (by linarith) (by linarith [rho_pos i])
        (by linarith [hy1.1]) (by linarith [hy1.2])
      obtain rfl := cbox_near hi hj hyi hc hyρ
      linarith [h0.1, h0.2]
    · obtain ⟨i, hi, hy0, hy1⟩ := h
      have hyi : y ∈ cbox i := mem_cbox_of (by linarith [rho_pos i]) (by linarith)
        (by linarith [hy1.1]) (by linarith [hy1.2])
      obtain rfl := cbox_near hi hj hyi hc hyρ
      linarith [h0.1, h0.2]
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), ((mu (ball (pt t (q j 1 - rho j)) r)).toReal)⁻¹ •
      ∫ y in ball (pt t (q j 1 - rho j)) r, nu y ∂mu = e1 := by
    filter_upwards [Ioo_mem_nhdsGT hδpos] with r hr
    rw [setIntegral_congr_fun measurableSet_ball (hclaim r hr.2), setIntegral_const]
    have hne : (mu (ball (pt t (q j 1 - rho j)) r)).toReal ≠ 0 :=
      (ENNReal.toReal_pos (bottom_pos hj ht hr.1).ne' (measure_ne_top _ _)).ne'
    exact inv_smul_smul₀ hne e1
  exact tendsto_const_nhds.congr' (hev.mono fun r hr => hr.symm)

lemma h1_bottom_pos (j : ℕ) :
    0 < Measure.hausdorffMeasure (1:ℝ)
      ((fun s : ℝ => pt s (q j 1 - rho j)) '' Ioo (q j 0 - rho j) (q j 0 + rho j)) := by
  have hiso : Isometry (fun s : ℝ => pt s (q j 1 - rho j)) :=
    Isometry.of_dist_eq (fun s t => by rw [dist_pt_left, Real.dist_eq])
  rw [hiso.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Ioo,
    ENNReal.ofReal_pos]
  linarith [rho_pos j]

lemma one_le_inf : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma enorm_le_of_norm_le {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G] {a : F}
    {b : G} (h : ‖a‖ ≤ ‖b‖) : ‖a‖ₑ ≤ ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h

noncomputable def chi0 : ContDiffBump (0 : E2) := ⟨2, 3, by norm_num, by norm_num⟩
noncomputable def psi : ContDiffBump (0 : E2) := ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩

noncomputable def cc (j : ℕ) (x : E2) : ℝ := chi0 ((rho j)⁻¹ • (x - q j))

open Classical in
noncomputable def c (j : ℕ) : E2 → ℝ := if good j then cc j else fun _ => 0

lemma cc_smooth (j : ℕ) : ContDiff ℝ ∞ (cc j) := by
  unfold cc
  have h : ContDiff ℝ ∞ (fun x : E2 => (rho j)⁻¹ • (x - q j)) := by fun_prop
  exact chi0.contDiff.comp h

lemma arg_dist (j : ℕ) (x : E2) :
    dist ((rho j)⁻¹ • (x - q j)) 0 = (rho j)⁻¹ * dist x (q j) := by
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (rho_pos j)),
    dist_eq_norm]

lemma cc_one {j : ℕ} {x : E2} (hx : dist x (q j) ≤ 2 * rho j) : cc j x = 1 := by
  apply chi0.one_of_mem_closedBall
  rw [mem_closedBall, arg_dist, inv_mul_le_iff₀ (rho_pos j)]
  have : chi0.rIn = 2 := rfl
  rw [this]; linarith

lemma cc_zero {j : ℕ} {x : E2} (hx : 3 * rho j ≤ dist x (q j)) : cc j x = 0 := by
  apply chi0.zero_of_le_dist
  rw [arg_dist, le_inv_mul_iff₀ (rho_pos j)]
  have : chi0.rOut = 3 := rfl
  rw [this]; linarith

lemma c_nonneg (j : ℕ) (x : E2) : 0 ≤ c j x := by
  unfold c; split_ifs
  · exact chi0.nonneg
  · exact le_rfl

lemma c_le_one (j : ℕ) (x : E2) : c j x ≤ 1 := by
  unfold c; split_ifs
  · exact chi0.le_one
  · exact zero_le_one

lemma c_zero_of {j : ℕ} {x : E2} (h : ¬ (good j ∧ dist x (q j) < 3 * rho j)) : c j x = 0 := by
  unfold c; split_ifs with hj
  · exact cc_zero (not_lt.1 fun hd => h ⟨hj, hd⟩)
  · rfl

lemma c_one_of {j : ℕ} {x : E2} (hj : good j) (hx : dist x (q j) ≤ 2 * rho j) : c j x = 1 := by
  unfold c; rw [if_pos hj]; exact cc_one hx

lemma c_smooth (j : ℕ) : ContDiff ℝ ∞ (c j) := by
  unfold c; split_ifs
  · exact cc_smooth j
  · exact contDiff_const

lemma fat_unique {i j : ℕ} {x : E2} (hi : good i) (hj : good j)
    (hxi : dist x (q i) < 3 * rho i) (hxj : dist x (q j) < 3 * rho j) : i = j := by
  by_contra hne
  have h1 := good_sep hi hj hne
  have h2 : dist (q i) (q j) ≤ dist (q i) x + dist x (q j) := dist_triangle _ _ _
  rw [dist_comm (q i) x] at h2
  linarith

lemma c_supp {x : E2} {i j : ℕ} (hi : c i x ≠ 0) (hj : c j x ≠ 0) : i = j := by
  have h1 : good i ∧ dist x (q i) < 3 * rho i := by
    by_contra h; exact hi (c_zero_of h)
  have h2 : good j ∧ dist x (q j) < 3 * rho j := by
    by_contra h; exact hj (c_zero_of h)
  exact fat_unique h1.1 h2.1 h1.2 h2.2

lemma grad_zero_of_min {f : E2 → ℝ} {x : E2} (h0 : ∀ y, 0 ≤ f y) (hx : f x = 0) :
    gradient f x = 0 := by
  have h : IsLocalMin f x := Eventually.of_forall fun y => by rw [hx]; exact h0 y
  rw [gradient, h.fderiv_eq_zero, map_zero]

lemma grad_zero_of_max {f : E2 → ℝ} {x : E2} (h1 : ∀ y, f y ≤ 1) (hx : f x = 1) :
    gradient f x = 0 := by
  have h : IsLocalMax f x := Eventually.of_forall fun y => by rw [hx]; exact h1 y
  rw [gradient, h.fderiv_eq_zero, map_zero]

lemma gradc_supp {x : E2} {i j : ℕ} (hi : gradient (c i) x ≠ 0) (hj : gradient (c j) x ≠ 0) :
    i = j :=
  c_supp (fun h => hi (grad_zero_of_min (c_nonneg i) h))
    (fun h => hj (grad_zero_of_min (c_nonneg j) h))

lemma cont_grad {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) := by
  have : gradient f = fun x => (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (LinearIsometryEquiv.continuous _).comp ((hf.of_le one_le_inf).continuous_fderiv one_ne_zero)

lemma grad_coord (f : E2 → ℝ) (x : E2) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E2)
    (x := EuclideanSpace.single i (1:ℝ)) (y := fderiv ℝ f x)
  rw [← h, real_inner_comm, EuclideanSpace.inner_single_left]
  simp [gradient]

lemma exists_B : ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, ‖gradient (cc j) x‖ ≤ B / rho j := by
  have hc1 : ContDiff ℝ 1 (⇑chi0) := chi0.contDiff.of_le one_le_inf
  obtain ⟨B, hB⟩ := (hc1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (chi0.hasCompactSupport.fderiv ℝ)
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun j x => ?_⟩
  have h1 : HasFDerivAt (fun x : E2 => (rho j)⁻¹ • (x - q j))
      ((rho j)⁻¹ • ContinuousLinearMap.id ℝ E2) x :=
    ((hasFDerivAt_id x).sub_const (q j)).const_smul (rho j)⁻¹
  have hd : HasFDerivAt (cc j) ((fderiv ℝ (⇑chi0) ((rho j)⁻¹ • (x - q j))).comp
      ((rho j)⁻¹ • ContinuousLinearMap.id ℝ E2)) x :=
    ((hc1.differentiable one_ne_zero _).hasFDerivAt).comp x h1
  rw [gradient, LinearIsometryEquiv.norm_map, hd.fderiv]
  calc ‖(fderiv ℝ (⇑chi0) ((rho j)⁻¹ • (x - q j))).comp ((rho j)⁻¹ • ContinuousLinearMap.id ℝ E2)‖
      ≤ ‖fderiv ℝ (⇑chi0) ((rho j)⁻¹ • (x - q j))‖ * ‖(rho j)⁻¹ • ContinuousLinearMap.id ℝ E2‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * (rho j)⁻¹ := by
        apply mul_le_mul (hB _) _ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (rho_pos j))]
        exact mul_le_of_le_one_right (inv_pos.2 (rho_pos j)).le ContinuousLinearMap.norm_id_le
    _ = B / rho j := (div_eq_mul_inv _ _).symm

lemma vol_P (j : ℕ) : volume (closedBall (q j) (3 * rho j))
    = ENNReal.ofReal (9 * rho j ^ 2) * volume (ball (0:E2) 1) := by
  rw [Measure.addHaar_closedBall volume (q j) (by linarith [rho_pos j]),
    finrank_euclideanSpace_fin]
  congr 2; ring

lemma lint_le_of_supp {F : Type} [NormedAddCommGroup F] (f : E2 → F) (j : ℕ) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (h0 : ∀ x, 3 * rho j ≤ dist x (q j) → f x = 0) :
    ∫⁻ x, ‖f x‖ₑ ≤ ENNReal.ofReal (C * (9 * rho j ^ 2)) * volume (ball (0:E2) 1) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (q j))
  calc ∫⁻ x, ‖f x‖ₑ
      ≤ ∫⁻ x, (closedBall (q j) (3 * rho j)).indicator (fun _ => ENNReal.ofReal C) x := by
        apply lintegral_mono; intro x
        show ‖f x‖ₑ ≤ (closedBall (q j) (3 * rho j)).indicator (fun _ => ENNReal.ofReal C) x
        by_cases hx : x ∈ closedBall (q j) (3 * rho j)
        · rw [indicator_of_mem hx, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC x)
        · rw [indicator_of_notMem hx, h0 x (le_of_lt (not_le.1 hx)), enorm_zero]
    _ = ENNReal.ofReal C * volume (closedBall (q j) (3 * rho j)) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ = ENNReal.ofReal (C * (9 * rho j ^ 2)) * volume (ball (0:E2) 1) := by
        rw [vol_P, ← mul_assoc, ← ENNReal.ofReal_mul hC0]

lemma A1_bound (j : ℕ) :
    ∫⁻ x, ‖c j x‖ₑ ≤ ENNReal.ofReal (9 / 8 * rho j) * volume (ball (0:E2) 1) := by
  refine (lint_le_of_supp (c j) j 1 (fun x => ?_) (fun x hx => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (c_nonneg j x)]; exact c_le_one j x
  · exact c_zero_of fun h => absurd h.2 (not_lt.2 hx)
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    nlinarith [rho_le j, rho_pos j]

lemma exists_A2 : ∃ K : ℝ, 0 ≤ K ∧ ∀ j,
    ∫⁻ x, ‖gradient (c j) x‖ₑ ≤ ENNReal.ofReal (K * rho j) * volume (ball (0:E2) 1) := by
  obtain ⟨B, hB0, hB⟩ := exists_B
  refine ⟨9 * B, by positivity, fun j => ?_⟩
  have hbd : ∀ x, ‖gradient (c j) x‖ ≤ B / rho j := fun x => by
    by_cases hj : good j
    · have : c j = cc j := by unfold c; rw [if_pos hj]
      rw [this]; exact hB j x
    · rw [grad_zero_of_min (c_nonneg j) (c_zero_of fun h => hj h.1), norm_zero]
      exact div_nonneg hB0 (rho_pos j).le
  refine (lint_le_of_supp (gradient (c j)) j (B / rho j) hbd (fun x hx => ?_)).trans (le_of_eq ?_)
  · exact grad_zero_of_min (c_nonneg j) (c_zero_of fun h => absurd h.2 (not_lt.2 hx))
  · congr 2
    have := (rho_pos j).ne'
    field_simp

lemma sum_fin (K : ℝ) (hK : 0 ≤ K) :
    ∑' j, ENNReal.ofReal (K * rho j) * volume (ball (0:E2) 1) ≠ ⊤ := by
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg hK (rho_pos j).le) (summable_rho.mul_left K)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

lemma summable_single {F : Type} [NormedAddCommGroup F] {f : ℕ → F} (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) : Summable f := by
  by_cases hex : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := hex
    exact summable_of_ne_finset_zero (s := {i}) (fun b hb => by
      by_contra hne
      exact hb (Finset.mem_singleton.2 (h b i hne hi)))
  · exact summable_of_ne_finset_zero (s := ∅) (fun b _ => by
      by_contra hne
      exact hex ⟨b, hne⟩)

lemma tendsto_restrict {F : Type} [NormedAddCommGroup F] (u : ℕ → E2 → F) (Ω : Set E2)
    (h : Tendsto (fun n => ∫⁻ x, ‖u n x‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) (ENNReal.ofReal 1) (volume.restrict Ω)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun n => ?_)
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_mono' Measure.restrict_le_self le_rfl


lemma tail_bound {F : Type} [NormedAddCommGroup F] (f : ℕ → E2 → F) (hc : ∀ j, Continuous (f j))
    (hs : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j) (A : ℕ → ENNReal)
    (hA : ∀ j, ∫⁻ x, ‖f j x‖ₑ ≤ A j) (m : ℕ) :
    ∫⁻ x, ‖(∑' j, f j x) - ∑ j ∈ Finset.range m, f j x‖ₑ ≤ ∑' k, A (k + m) := by
  have h1 : ∀ x, (∑' j, f j x) - ∑ j ∈ Finset.range m, f j x = ∑' k, f (k + m) x := fun x => by
    rw [← (summable_single (hs x)).sum_add_tsum_nat_add m, add_sub_cancel_left]
  calc ∫⁻ x, ‖(∑' j, f j x) - ∑ j ∈ Finset.range m, f j x‖ₑ
      = ∫⁻ x, ‖∑' k, f (k + m) x‖ₑ := by simp only [h1]
    _ ≤ ∫⁻ x, ∑' k, ‖f (k + m) x‖ₑ := lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' k, ∫⁻ x, ‖f (k + m) x‖ₑ :=
        lintegral_tsum fun k => (hc (k + m)).enorm.measurable.aemeasurable
    _ ≤ ∑' k, A (k + m) := ENNReal.tsum_le_tsum fun k => hA (k + m)

lemma tail_tendsto {F : Type} [NormedAddCommGroup F] (f : ℕ → E2 → F) (hc : ∀ j, Continuous (f j))
    (hs : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j) (A : ℕ → ENNReal)
    (hA : ∀ j, ∫⁻ x, ‖f j x‖ₑ ≤ A j) (hsum : ∑' j, A j ≠ ⊤) :
    Tendsto (fun m => ∫⁻ x, ‖(∑' j, f j x) - ∑ j ∈ Finset.range m, f j x‖ₑ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add A hsum) (fun _ => zero_le) (tail_bound f hc hs A hA)

lemma tsum_measurable {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (f : ℕ → E2 → F) (hc : ∀ j, Continuous (f j))
    (hs : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j) : Measurable (fun x => ∑' j, f j x) := by
  refine measurable_of_tendsto_metrizable
    (f := fun m x => ∑ j ∈ Finset.range m, f j x)
    (fun m => (continuous_finsetSum _ (fun j _ => hc j)).measurable) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_single (hs x)).hasSum.tendsto_sum_nat

lemma tsum_memLp {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (f : ℕ → E2 → F) (hc : ∀ j, Continuous (f j))
    (hs : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j) (A : ℕ → ENNReal)
    (hA : ∀ j, ∫⁻ x, ‖f j x‖ₑ ≤ A j) (hsum : ∑' j, A j ≠ ⊤) :
    MemLp (fun x => ∑' j, f j x) 1 volume := by
  refine ⟨(tsum_measurable f hc hs).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  have := tail_bound f hc hs A hA 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero] at this
  exact lt_of_le_of_lt this (lt_top_iff_ne_top.2 hsum)


noncomputable def sfun (x : E2) : ℝ := ∑' j, c j x
noncomputable def Gfun (x : E2) : E2 := ∑' j, gradient (c j) x
noncomputable def wf (x : E2) : ℝ := psi x - sfun x
noncomputable def gf (x : E2) : E2 := gradient (⇑psi) x - Gfun x
noncomputable def phi (m : ℕ) (x : E2) : ℝ := psi x - ∑ j ∈ Finset.range m, c j x

lemma phi_smooth (m : ℕ) : ContDiff ℝ ∞ (phi m) := by
  unfold phi
  exact psi.contDiff.sub (ContDiff.sum fun j _ => c_smooth j)

lemma grad_phi (m : ℕ) (x : E2) :
    gradient (phi m) x = gradient (⇑psi) x - ∑ j ∈ Finset.range m, gradient (c j) x := by
  have hp : DifferentiableAt ℝ (⇑psi) x :=
    (psi.contDiff.of_le one_le_inf).differentiable one_ne_zero x
  have hcj : ∀ j ∈ Finset.range m, DifferentiableAt ℝ (c j) x := fun j _ =>
    ((c_smooth j).of_le one_le_inf).differentiable one_ne_zero x
  unfold phi
  simp only [gradient]
  rw [fderiv_fun_sub hp (DifferentiableAt.fun_sum hcj), fderiv_fun_sum hcj, map_sub, map_sum]

lemma far_zero {x : E2} (hx : 7 / 4 ≤ dist x 0) : psi x = 0 ∧ ∀ j, c j x = 0 := by
  refine ⟨psi.zero_of_le_dist (by have : psi.rOut = 7 / 4 := rfl; rw [this]; exact hx),
    fun j => c_zero_of fun ⟨hj, hd⟩ => ?_⟩
  have h1 := good_mem hj
  rw [mem_ball] at h1
  have h2 : dist x 0 ≤ dist x (q j) + dist (q j) 0 := dist_triangle _ _ _
  linarith [rho_le j]

lemma phi_supp (m : ℕ) : Function.support (phi m) ⊆ closedBall 0 (7 / 4) := by
  intro x hx
  by_contra hn
  rw [mem_closedBall, not_le] at hn
  obtain ⟨h1, h2⟩ := far_zero hn.le
  exact hx (by unfold phi; rw [h1, Finset.sum_eq_zero (fun j _ => h2 j), sub_zero])

lemma phi_cs (m : ℕ) : HasCompactSupport (phi m) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _) (phi_supp m)

lemma phi_ts (m : ℕ) : tsupport (phi m) ⊆ ball 0 2 :=
  (closure_minimal (phi_supp m) isClosed_closedBall).trans (closedBall_subset_ball (by norm_num))

lemma measurable_sfun : Measurable sfun :=
  tsum_measurable c (fun j => (c_smooth j).continuous) (fun _ _ _ => c_supp)

lemma measurable_Gfun : Measurable Gfun :=
  tsum_measurable (fun j => gradient (c j)) (fun j => cont_grad (c_smooth j))
    (fun _ _ _ => gradc_supp)

lemma approx_w (Ω : Set E2) : Tendsto (fun n => eLpNorm (fun x => phi n x - wf x)
    (ENNReal.ofReal 1) (volume.restrict Ω)) atTop (𝓝 0) := by
  apply tendsto_restrict
  have h := tail_tendsto c (fun j => (c_smooth j).continuous) (fun _ _ _ => c_supp) _ A1_bound
    (sum_fin (9 / 8) (by norm_num))
  refine h.congr fun n => ?_
  congr 1; funext x
  unfold phi wf sfun
  rw [sub_sub_sub_cancel_left]

lemma approx_g (Ω : Set E2) : Tendsto (fun n => eLpNorm (fun x => gradient (phi n) x - gf x)
    (ENNReal.ofReal 1) (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hA⟩ := exists_A2
  apply tendsto_restrict
  have h := tail_tendsto (fun j => gradient (c j)) (fun j => cont_grad (c_smooth j))
    (fun _ _ _ => gradc_supp) _ hA (sum_fin K hK)
  refine h.congr fun n => ?_
  congr 1; funext x
  rw [grad_phi]
  unfold gf Gfun
  rw [sub_sub_sub_cancel_left]

lemma memLp_wf : MemLp wf 1 volume := by
  have h1 : MemLp (⇑psi) 1 (volume : Measure E2) := memLp_one_iff_integrable.2 psi.integrable
  exact h1.sub (tsum_memLp c (fun j => (c_smooth j).continuous) (fun _ _ _ => c_supp) _ A1_bound
    (sum_fin (9 / 8) (by norm_num)))

lemma memLp_gf : MemLp gf 1 volume := by
  obtain ⟨K, hK, hA⟩ := exists_A2
  have hcs : HasCompactSupport (gradient (⇑psi)) :=
    (psi.hasCompactSupport.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E2).symm)
      (map_zero _)
  have h1 : MemLp (gradient (⇑psi)) 1 (volume : Measure E2) :=
    memLp_one_iff_integrable.2 ((cont_grad psi.contDiff).integrable_of_hasCompactSupport hcs)
  exact h1.sub (tsum_memLp (fun j => gradient (c j)) (fun j => cont_grad (c_smooth j))
    (fun _ _ _ => gradc_supp) _ hA (sum_fin K hK))

lemma lint_mul_bound (Ω : Set E2) (u d : E2 → ℝ) (C : ℝ) (hd : ∀ x, ‖d x‖ ≤ C)
    (U : E2 → ENNReal) (hu : ∀ x, ‖u x‖ₑ ≤ U x) :
    ∫⁻ x in Ω, ‖u x * d x‖ₑ ≤ ENNReal.ofReal C * ∫⁻ x in Ω, U x := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  show ‖u x * d x‖ₑ ≤ ENNReal.ofReal C * U x
  rw [enorm_mul, mul_comm]
  exact mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd x)) (hu x)

lemma tendsto_zero_of_le (a b : ℕ → ENNReal) (C : ENNReal) (hC : C ≠ ⊤)
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, a n ≤ C * b n) : Tendsto a atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => C * b n) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hb (Or.inr hC)
    rwa [mul_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h

theorem weak_of_approx (Ω : Set E2) (w : E2 → ℝ) (g : E2 → E2) (φ : ℕ → E2 → ℝ)
    (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (hwm : Measurable w) (hgm : Measurable g)
    (h1 : Tendsto (fun n => eLpNorm (fun x => φ n x - w x) (ENNReal.ofReal 1)
      (volume.restrict Ω)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => gradient (φ n) x - g x) (ENNReal.ofReal 1)
      (volume.restrict Ω)) atTop (𝓝 0))
    (θ : E2 → ℝ) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω)
    (i : Fin 2) :
    ∫ x in Ω, w x * fderiv ℝ θ x (EuclideanSpace.single i 1) = - ∫ x in Ω, g x i * θ x := by
  simp only [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm] at h1 h2
  have hθcont : Continuous θ := hθ.continuous
  have hdcont : Continuous (fun x => fderiv ℝ θ x (EuclideanSpace.single i 1)) :=
    (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdcs : HasCompactSupport (fun x => fderiv ℝ θ x (EuclideanSpace.single i 1)) :=
    (hθc.fderiv ℝ).mono' (fun x hx => subset_tsupport _ (fun h0 => hx (by simp [h0])))
  obtain ⟨C1, hC1⟩ := hdcont.bounded_above_of_compact_support hdcs
  obtain ⟨C2, hC2⟩ := hθcont.bounded_above_of_compact_support hθc
  have hgc : ∀ n, Continuous (fun x => gradient (φ n) x i) := fun n =>
    (EuclideanSpace.proj i).continuous.comp (cont_grad (hφ n))
  have hint1 : ∀ n, Integrable (fun x => φ n x * fderiv ℝ θ x (EuclideanSpace.single i 1))
      (volume : Measure E2) := fun n =>
    ((hφ n).continuous.mul hdcont).integrable_of_hasCompactSupport
      (hdcs.mul_left (f := φ n))
  have hint2 : ∀ n, Integrable (fun x => gradient (φ n) x i * θ x) (volume : Measure E2) :=
    fun n => ((hgc n).mul hθcont).integrable_of_hasCompactSupport
      (hθc.mul_left (f := fun x => gradient (φ n) x i))
  have ibp : ∀ n, ∫ x in Ω, φ n x * fderiv ℝ θ x (EuclideanSpace.single i 1)
      = - ∫ x in Ω, gradient (φ n) x i * θ x := by
    intro n
    have hφ1 : ContDiff ℝ 1 (φ n) := (hφ n).of_le one_le_inf
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hθs h))]; simp),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hθs h)), mul_zero])]
    have h2' := hint2 n
    simp only [grad_coord] at h2' ⊢
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2' (hint1 n)
      (((hφ n).continuous.mul hθcont).integrable_of_hasCompactSupport (hθc.mul_left (f := φ n)))
      (fun x _ => hφ1.differentiable one_ne_zero x) (fun x _ => hθ.differentiable one_ne_zero x)
  have L1 : Tendsto (fun n => ∫ x in Ω, φ n x * fderiv ℝ θ x (EuclideanSpace.single i 1)) atTop
      (𝓝 (∫ x in Ω, w x * fderiv ℝ θ x (EuclideanSpace.single i 1))) := by
    refine tendsto_integral_of_L1 (fun x => w x * fderiv ℝ θ x (EuclideanSpace.single i 1))
      ((hwm.mul hdcont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun n => (hint1 n).restrict) ?_
    refine tendsto_zero_of_le _ _ (ENNReal.ofReal C1) ENNReal.ofReal_ne_top h1 (fun n => ?_)
    have := lint_mul_bound Ω (fun x => φ n x - w x)
      (fun x => fderiv ℝ θ x (EuclideanSpace.single i 1)) C1 hC1
      (fun x => ‖φ n x - w x‖ₑ) (fun x => le_rfl)
    simpa only [sub_mul] using this
  have L2 : Tendsto (fun n => ∫ x in Ω, gradient (φ n) x i * θ x) atTop
      (𝓝 (∫ x in Ω, g x i * θ x)) := by
    refine tendsto_integral_of_L1 (fun x => g x i * θ x)
      ((((meas_coord i).comp hgm).mul hθcont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun n => (hint2 n).restrict) ?_
    refine tendsto_zero_of_le _ _ (ENNReal.ofReal C2) ENNReal.ofReal_ne_top h2 (fun n => ?_)
    have := lint_mul_bound Ω (fun x => (gradient (φ n) x - g x) i) θ C2 hC2
      (fun x => ‖gradient (φ n) x - g x‖ₑ)
      (fun x => enorm_le_of_norm_le (by rw [Real.norm_eq_abs]; exact abs_coord_le _ i))
    simpa only [PiLp.sub_apply, sub_mul] using this
  exact tendsto_nhds_unique L1 ((L2.neg).congr fun n => (ibp n).symm)

lemma measurable_wf : Measurable wf := psi.continuous.measurable.sub measurable_sfun

lemma measurable_gf : Measurable gf := (cont_grad psi.contDiff).measurable.sub measurable_Gfun

lemma EE_sub : EE ⊆ ball (0:E2) 2 := by
  intro x hx
  obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
  obtain ⟨hj, hc⟩ := Qb_sub hxj
  have h1 := good_mem hj
  rw [mem_ball] at h1
  have h2 := cbox_dist hc
  have h3 : dist x 0 ≤ dist x (q j) + dist (q j) 0 := dist_triangle _ _ _
  rw [mem_ball]; linarith [rho_le j]

lemma on_E {x : E2} (hx : x ∈ EE) : wf x = 0 ∧ gf x = 0 := by
  obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
  obtain ⟨hj, hc⟩ := Qb_sub hxj
  have hd := cbox_dist hc
  have hcj : c j x = 1 := c_one_of hj hd
  have hother : ∀ i, i ≠ j → c i x = 0 := fun i hi => by
    by_contra h
    exact hi (c_supp h (by rw [hcj]; exact one_ne_zero))
  have hs : sfun x = 1 := by unfold sfun; rw [tsum_eq_single j hother, hcj]
  have hGj : gradient (c j) x = 0 := grad_zero_of_max (c_le_one j) hcj
  have hG : Gfun x = 0 := by
    unfold Gfun
    rw [tsum_eq_single j (fun i hi => grad_zero_of_min (c_nonneg i) (hother i hi)), hGj]
  have h1 := good_mem hj
  rw [mem_ball] at h1
  have h3 : dist x 0 ≤ dist x (q j) + dist (q j) 0 := dist_triangle _ _ _
  have hpsi : psi x = 1 := psi.one_of_mem_closedBall (by
    have : psi.rIn = 3 / 2 := rfl
    rw [mem_closedBall, this]; linarith [rho_le j])
  have hgpsi : gradient (⇑psi) x = 0 := grad_zero_of_max (fun y => psi.le_one) hpsi
  exact ⟨by unfold wf; rw [hpsi, hs, sub_self], by unfold gf; rw [hgpsi, hG, sub_self]⟩

lemma on_K {x : E2} (hx : x ∈ ball (0:E2) 1)
    (hK : ∀ j, good j → x ∉ closedBall (q j) (3 * rho j)) : wf x = 1 := by
  have hc0 : ∀ j, c j x = 0 := fun j =>
    c_zero_of fun ⟨hj, hd⟩ => hK j hj (mem_closedBall.2 hd.le)
  have hs : sfun x = 0 := by unfold sfun; simp [hc0]
  rw [mem_ball] at hx
  have hpsi : psi x = 1 := psi.one_of_mem_closedBall (by
    have : psi.rIn = 3 / 2 := rfl
    rw [mem_closedBall, this]; linarith)
  unfold wf; rw [hpsi, hs, sub_zero]

open Classical in
noncomputable def Pj (j : ℕ) : Set E2 := if good j then closedBall (q j) (3 * rho j) else ∅

noncomputable def KK : Set E2 := ball (0:E2) 1 \ ⋃ j, Pj j

lemma measurableSet_KK : MeasurableSet KK :=
  measurableSet_ball.diff (MeasurableSet.iUnion fun j => by
    unfold Pj; split_ifs
    · exact measurableSet_closedBall
    · exact MeasurableSet.empty)

lemma KK_spec {x : E2} (hx : x ∈ KK) :
    x ∈ ball (0:E2) 1 ∧ ∀ j, good j → x ∉ closedBall (q j) (3 * rho j) :=
  ⟨hx.1, fun j hj hmem => hx.2 (mem_iUnion.2 ⟨j, by unfold Pj; rw [if_pos hj]; exact hmem⟩)⟩

lemma vol_KK_pos : 0 < volume KK := by
  have hv0 : 0 < volume (ball (0:E2) 1) := measure_ball_pos volume 0 one_pos
  have hvt : volume (ball (0:E2) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hU : volume (⋃ j, Pj j) ≤ ENNReal.ofReal (9 / 32) * volume (ball (0:E2) 1) := by
    calc volume (⋃ j, Pj j) ≤ ∑' j, volume (Pj j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (9 / 8 * rho j) * volume (ball (0:E2) 1) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          unfold Pj; split_ifs
          · rw [vol_P]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            nlinarith [rho_le j, rho_pos j]
          · simp
      _ = ENNReal.ofReal (9 / 32) * volume (ball (0:E2) 1) := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
            (fun j => by linarith [rho_pos j]) (summable_rho.mul_left _),
            (hasSum_rho.mul_left (9 / 8)).tsum_eq]
          norm_num
  have hlt : ENNReal.ofReal (9 / 32) * volume (ball (0:E2) 1) < volume (ball (0:E2) 1) := by
    have hV : 0 < (volume (ball (0:E2) 1)).toReal := ENNReal.toReal_pos hv0.ne' hvt
    rw [← ENNReal.ofReal_toReal hvt, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff hV]
    linarith
  calc 0 < volume (ball (0:E2) 1) - volume (⋃ j, Pj j) := tsub_pos_of_lt (lt_of_le_of_lt hU hlt)
    _ ≤ volume KK := le_measure_sdiff

theorem final (h : type_of% @OMA.S_mo_13215.main) : False := by
  have hEm : MeasurableSet EE := MeasurableSet.iUnion measurableSet_Qb
  have hgg : OMA.S_mo_13215.GaussGreenData EE mu nu :=
    ⟨inferInstance, measurable_nu, Eventually.of_forall norm_nu, gauss_green⟩
  have hwg : OMA.S_mo_13215.IsWeakGrad (ball (0:E2) 2) 1 wf gf := by
    refine ⟨?_, ?_, fun θ hθ hθc hθs i => ?_⟩
    · rw [ENNReal.ofReal_one]; exact memLp_wf.restrict _
    · rw [ENNReal.ofReal_one]; exact memLp_gf.restrict _
    · exact weak_of_approx (ball 0 2) wf gf phi phi_smooth measurable_wf measurable_gf
        (approx_w _) (approx_g _) θ (by exact_mod_cast hθ 1) hθc hθs i
  obtain ⟨wn, hwn, hconv, -⟩ := h 2 1 (by norm_num) le_rfl (ball (0:E2) 2) EE (ball (0:E2) 2)
    isOpen_ball isBounded_ball hEm EE_sub isOpen_ball subset_rfl mu nu hgg wf gf hwg
    ⟨phi, fun n => ⟨fun k => (phi_smooth n).of_le (by exact_mod_cast le_top), phi_cs n,
      phi_ts n⟩, approx_w _, approx_g _⟩
    (fun η _ _ _ => by
      have hz : EqOn (fun x => wf x * (∑ i : Fin 2, fderiv ℝ η x (EuclideanSpace.single i 1) i)
          + inner ℝ (gf x) (η x)) (fun _ => (0:ℝ)) EE := fun x hx => by
        show wf x * (∑ i : Fin 2, fderiv ℝ η x (EuclideanSpace.single i 1) i)
          + inner ℝ (gf x) (η x) = 0
        rw [(on_E hx).1, (on_E hx).2, zero_mul, inner_zero_left, add_zero]
      rw [setIntegral_congr_fun hEm hz]
      simp)
  have h21 : ((2:ℕ):ℝ) - 1 = 1 := by norm_num
  have hbound : ∀ n, volume KK ≤ eLpNorm (fun x => wn n x - wf x) (ENNReal.ofReal 1)
      (volume.restrict (ball (0:E2) 2)) := by
    intro n
    obtain ⟨hC1, -, -, hH⟩ := hwn n
    rw [h21] at hH
    have hface : ∀ j, good j → ∃ t ∈ Ioo (q j 0 - rho j) (q j 0 + rho j),
        wn n (pt t (q j 1 - rho j)) = 0 := by
      intro j hj
      by_contra hno
      have hall : ∀ t ∈ Ioo (q j 0 - rho j) (q j 0 + rho j),
          wn n (pt t (q j 1 - rho j)) ≠ 0 := fun t ht h0 => hno ⟨t, ht, h0⟩
      have hsub : (fun s : ℝ => pt s (q j 1 - rho j)) '' Ioo (q j 0 - rho j) (q j 0 + rho j) ⊆
          ball (0:E2) 2 ∩ OMA.S_mo_13215.reducedBoundary mu nu ∩ {x | wn n x ≠ 0} := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨⟨?_, bottom_mem_rb hj ht⟩, hall t ht⟩
        have h1 := good_mem hj
        rw [mem_ball] at h1
        have h2 := cbox_dist (bottom_cbox ht)
        have h3 : dist (pt t (q j 1 - rho j)) 0
            ≤ dist (pt t (q j 1 - rho j)) (q j) + dist (q j) 0 := dist_triangle _ _ _
        rw [mem_ball]; linarith [rho_le j]
      have hm := measure_mono (μ := Measure.hausdorffMeasure (1:ℝ)) hsub
      rw [hH] at hm
      exact absurd (h1_bottom_pos j) (not_lt.2 hm)
    have hzero : ∀ x ∈ KK, wn n x = 0 := by
      intro x hx
      obtain ⟨hx1, hxK⟩ := KK_spec hx
      have hcl : x ∈ closure {y | wn n y = 0} := Metric.mem_closure_iff.2 fun ε hε => by
        obtain ⟨j, hj, hsub⟩ := accumulate x hx1 hxK hε
        obtain ⟨t, ht, h0⟩ := hface j hj
        refine ⟨pt t (q j 1 - rho j), h0, ?_⟩
        have hm := hsub (mem_closedBall.2
          ((cbox_dist (bottom_cbox ht)).trans (by linarith [rho_pos j])))
        rw [mem_ball] at hm
        rw [dist_comm]; exact hm
      rwa [(isClosed_eq hC1.continuous continuous_const).closure_eq] at hcl
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm]
    calc volume KK = ∫⁻ x in KK, 1 := by simp
      _ ≤ ∫⁻ x in KK, ‖wn n x - wf x‖ₑ := setLIntegral_mono' measurableSet_KK (fun x hx => by
          rw [hzero x hx, on_K (KK_spec hx).1 (KK_spec hx).2]; simp)
      _ ≤ ∫⁻ x in ball (0:E2) 2, ‖wn n x - wf x‖ₑ :=
          lintegral_mono_set (fun x hx => ball_subset_ball (by norm_num) hx.1)
  have hle := ge_of_tendsto' hconv hbound
  exact absurd vol_KK_pos (not_lt.2 hle)

end OMA.X_mo_13215

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13215.main) := by
  intro h
  exact OMA.X_mo_13215.final h
