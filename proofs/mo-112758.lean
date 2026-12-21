import OMAStatements.S_mo_112758

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_112758.Sol

private lemma finite_cover {X : Type*} [MetricSpace X] {r : ℝ≥0} {F : Set X}
    (hF : IsCompact F) (hr : 0 < r) : N r F ≠ ⊤ := by
  obtain ⟨A, hAF, hAfin, hAcov⟩ := Metric.exists_finite_isCover_of_isCompact hr.ne' hF
  exact ne_top_of_le_ne_top hAfin.encard_lt_top.ne (hAcov.coveringNumber_le_encard hAF)

private lemma large_cover {X : Type*} [MetricSpace X] {F : Set X}
    (hF : F.Infinite) (m : ℕ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ r : ℝ≥0, r ≤ δ → (m : ℕ∞) ≤ N r F := by
  classical
  obtain ⟨s, hsF, hs⟩ := hF.exists_subset_card_eq m
  let D := s.offDiag.image (fun p => dist p.1 p.2)
  have hδ : ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * (δ : ℝ) < dist x y := by
    by_cases hD : D.Nonempty
    · let a := D.min' hD
      have ha : 0 < a := by
        obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
        change 0 < D.min' hD
        rw [← he]
        exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
      refine ⟨⟨a / 3, by positivity⟩, ?_, ?_⟩
      · change (0 : ℝ) < a / 3
        positivity
      · intro x hx y hy hxy
        have hmem : dist x y ∈ D :=
          Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
        have hle : a ≤ dist x y := Finset.min'_le D _ hmem
        change 2 * (a / 3) < dist x y
        linarith
    · refine ⟨1, zero_lt_one, fun x hx y hy hxy => False.elim (hD ?_)⟩
      exact ⟨dist x y, Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
  obtain ⟨δ, hδpos, hδdist⟩ := hδ
  refine ⟨δ, hδpos, fun r hr => ?_⟩
  have hsep : Metric.IsSeparated (↑(2 * r) : ℝ≥0∞) (s : Set X) := by
    intro x hx y hy hxy
    rw [edist_nndist, ENNReal.coe_lt_coe]
    have hrr : (r : ℝ) ≤ δ := hr
    change 2 * (r : ℝ) < dist x y
    linarith [hδdist x hx y hy hxy]
  calc
    (m : ℕ∞) = (s : Set X).encard := by simp [hs]
    _ ≤ Metric.packingNumber (2 * r) F := hsep.encard_le_packingNumber hsF
    _ ≤ Metric.externalCoveringNumber r F := Metric.packingNumber_two_mul_le_externalCoveringNumber r F
    _ ≤ N r F := Metric.externalCoveringNumber_le_coveringNumber r F

private lemma entropy_top {X : Type*} [MetricSpace X] {F : Set X}
    (hFc : IsCompact F) (hFi : F.Infinite) :
    Tendsto (fun r => entropy r F) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro C
  obtain ⟨k, hk⟩ := exists_nat_ge C
  obtain ⟨δ, hδpos, hδ⟩ := large_cover hFi (2 ^ k)
  filter_upwards [Ioc_mem_nhdsGT hδpos] with r hr
  have hnat := ENat.toNat_le_toNat (hδ r hr.2) (finite_cover hFc hr.1)
  simp only [ENat.toNat_natCast] at hnat
  have hpow : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  refine hk.trans ?_
  rw [← hpow]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity) (Nat.cast_le.mpr hnat)

private lemma entropy_anti {X : Type*} [MetricSpace X] {F : Set X}
    (hFc : IsCompact F) (hFne : F.Nonempty) {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) :
    entropy s F ≤ entropy r F := by
  have hs := finite_cover hFc (hr.trans_le hrs)
  have hpos : 0 < (N s F).toNat := by
    have h : 0 < N s F := Metric.coveringNumber_pos_iff.mpr hFne
    exact ENat.toNat_pos h.ne' hs
  exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hpos)
    (Nat.cast_le.mpr (ENat.toNat_le_toNat (Metric.coveringNumber_anti hrs) (finite_cover hFc hr)))

private lemma tendsto_pos {d : ℝ≥0 → ℝ≥0}
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) (h : ∀ r, 2 * r ≤ d r) :
    Tendsto d (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd
    (eventually_nhdsWithin_of_forall fun r hr => (mul_pos two_pos hr).trans_le (h r))

set_option maxHeartbeats 1000000 in
private lemma easy_of_prefix {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) (hFc : IsCompact F) (hFi : F.Infinite)
    (hS : ∃ n, IsCompact (sample L n F) ∧ (sample L n F).Infinite) :
    Easy L F := by
  obtain ⟨n, hSc, hSi⟩ := hS
  let e (k : ℕ) : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)
  have he_pos (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have he_anti : Antitone e := by
    intro k l hkl
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl)
  have he_zero : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => (k : ℝ≥0) + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by positivity))
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop)
    simpa [e, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h
  have hδ (k : ℕ) : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ e k ∧
      ∀ ε : ℝ≥0, 0 < ε → ε < δ → entropy (e k) F ≤ entropy ε (sample L n F) := by
    have hev := (tendsto_atTop.mp (entropy_top hSc hSi)) (entropy (e k) F)
    obtain ⟨u, hu, hfu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (0 : ℝ≥0) < 1 by norm_num)).mp hev
    exact ⟨min u (e k), lt_min hu (he_pos k), min_le_right _ _,
      fun ε hε hε' => hfu ⟨hε, hε'.trans_le (min_le_left _ _)⟩⟩
  choose δ hδpos hδle hδent using hδ
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he_zero (fun _ => bot_le) hδle
  let A (r : ℝ≥0) : Set ℕ := {k | r < δ k ^ 2}
  let K (r : ℝ≥0) := sSup (A r)
  have hA (r : ℝ≥0) (hr : 0 < r) : BddAbove (A r) := by
    have hsq : Tendsto (fun k => δ k ^ 2) atTop (𝓝 0) := by simpa using hδ_zero.pow 2
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hsq.eventually (gt_mem_nhds hr))
    exact ⟨k, fun l hl => (lt_of_not_ge fun hkl => (hk l hkl).not_gt hl).le⟩
  let D (r : ℝ≥0) := if r = 0 then 0 else e (K r)
  have hD : Monotone D := by
    intro r s hrs
    by_cases hr : r = 0
    · simp [D, hr]
    have hpos : 0 < r := pos_iff_ne_zero.mpr hr
    simp only [D, if_neg hr, if_neg (hpos.trans_le hrs).ne']
    apply he_anti
    by_cases hs : (A s).Nonempty
    · exact csSup_le_csSup (hA r hpos) hs (fun k hk => hrs.trans_lt hk)
    · rw [Set.not_nonempty_iff_eq_empty] at hs
      simp [K, hs]
  have hK : Tendsto K (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [Ioo_mem_nhdsGT (pow_pos (hδpos k) 2)] with r hr
    exact le_csSup (hA r hr.1) hr.2
  have hD_zero : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    apply (he_zero.comp hK).congr'
    exact eventually_nhdsWithin_of_forall (fun r hr => by simp [D, (show 0 < r from hr).ne'])
  let d (r : ℝ≥0) := max (2 * r) (D r)
  have hd2 (r : ℝ≥0) : 2 * r ≤ d r := le_max_left _ _
  have hd_zero : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ≥0 => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul := (tendsto_const_nhds (x := (2 : ℝ≥0))).mul h
    simpa [d] using hmul.max hD_zero
  refine ⟨d, fun r s hrs => max_le_max (mul_le_mul_of_nonneg_left hrs (by positivity)) (hD hrs), hd2, hd_zero, ?_⟩
  intro B hB
  have hqual : ∀ᶠ r in 𝓝[>] 0, qualifies L F (B * r) (d r) n := by
    have hbound : 0 < min (δ 0 ^ 2) ((B ^ 2)⁻¹) :=
      lt_min (pow_pos (hδpos 0) 2) (inv_pos.mpr (pow_pos hB 2))
    filter_upwards [Ioo_mem_nhdsGT hbound] with r hr
    have h0 : 0 ∈ A r := hr.2.trans_le (min_le_left _ _)
    have hkr : r < δ (K r) ^ 2 := Nat.sSup_mem ⟨0, h0⟩ (hA r hr.1)
    have hrB : r < (B ^ 2)⁻¹ := hr.2.trans_le (min_le_right _ _)
    have hB2r : B ^ 2 * r < 1 := by
      rw [← one_div, lt_div_iff₀ (pow_pos hB 2), mul_comm] at hrB
      exact hrB
    have hsq : (B * r) ^ 2 < δ (K r) ^ 2 := by
      calc
        (B * r) ^ 2 = (B ^ 2 * r) * r := by ring
        _ < 1 * r := mul_lt_mul_of_pos_right hB2r hr.1
        _ = r := one_mul r
        _ < δ (K r) ^ 2 := hkr
    have hlt : B * r < δ (K r) :=
      lt_of_not_ge fun h => hsq.not_ge (pow_le_pow_left' h 2)
    have hDle : e (K r) ≤ d r := by
      have hd' : D r = e (K r) := if_neg hr.1.ne'
      rw [← hd']
      exact le_max_right _ _
    have hBr : B * r ≤ d r := hlt.le.trans ((hδle _).trans hDle)
    have hp : 0 < B * r := mul_pos hB hr.1
    exact ⟨hBr, finite_cover hFc (hp.trans_le hBr), finite_cover hSc hp,
      (entropy_anti hFc hFi.nonempty (he_pos _) hDle).trans (hδent _ _ hp hlt)⟩
  refine ⟨hqual.mono fun r hr => ⟨n, hr⟩, ?_⟩
  have ht := (entropy_top hFc hFi).comp (tendsto_pos hd_zero hd2)
  have hlim : Tendsto (fun r => (n : ℝ) / entropy (d r) F) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [ht.eventually_ge_atTop 0] with r hr
    exact div_nonneg (Nat.cast_nonneg _) hr
  · filter_upwards [hqual, ht.eventually_ge_atTop 0] with r hr hnonneg
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le hr)) hnonneg

private lemma not_easy_of_const {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) (hFc : IsCompact F) (hFi : F.Infinite)
    (hconst : ∀ i x y, x ∈ F → y ∈ F → L i x = L i y) :
    ¬ Easy L F := by
  rintro ⟨d, _, hd2, hd0, hB⟩
  obtain ⟨x₀, hx₀⟩ := hFi.nonempty
  have ht := (entropy_top hFc hFi).comp (tendsto_pos hd0 hd2)
  obtain ⟨r, hr, n, _, _, _, hle⟩ :=
    ((ht.eventually_gt_atTop 0).and (hB 1 one_pos).1).exists
  have hs : sample L n F = {fun i : Fin n => L i.val x₀} := by
    ext v
    simp only [sample, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact funext fun i => hconst i.val x x₀ hx hx₀
    · rintro rfl
      exact ⟨x₀, hx₀, rfl⟩
  rw [hs] at hle
  exact hr.not_ge (by simpa [entropy, Metric.coveringNumber_singleton] using hle)

private lemma easy_of_separation {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) (hFc : IsCompact F) (hFp : IsPreconnected F)
    (hFi : F.Infinite) (hcont : ∀ i, ContinuousOn (L i) F)
    (hsep : ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y) : Easy L F := by
  obtain ⟨i, x, y, hx, hy, hxy⟩ := hsep
  let p (z : X) (j : Fin (i + 1)) := L j.val z
  have hp : ContinuousOn p F := continuousOn_pi.mpr fun j => hcont j.val
  refine easy_of_prefix L F hFc hFi ⟨i + 1, hFc.image_of_continuousOn hp, ?_⟩
  refine (hFp.image p hp).infinite_of_nontrivial ?_
  exact ⟨p x, mem_image_of_mem p hx, p y, mem_image_of_mem p hy,
    fun h => hxy (congr_fun h ⟨i, Nat.lt_succ_self i⟩)⟩

private lemma linear_criterion {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) (F : Set X)
    (hFc : IsCompact F) (hFcv : Convex ℝ F) (hFi : F.Infinite)
    (hcont : ∀ i, ContinuousOn (L i) F) :
    Easy (fun i x => L i x) F ↔ ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y := by
  constructor
  · intro h
    by_contra! hn
    exact not_easy_of_const (fun i x => L i x) F hFc hFi hn h
  · exact easy_of_separation (fun i x => L i x) F hFc hFcv.isPreconnected hFi hcont

private lemma linear_exists {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) :
    (∃ F : Set X, IsCompact F ∧ Convex ℝ F ∧ F.Infinite ∧
      Easy (fun i x => L i x) F) ↔ ∃ i x, L i x ≠ 0 := by
  constructor
  · rintro ⟨F, hFc, _, hFi, h⟩
    by_contra! hn
    exact not_easy_of_const (fun i x => L i x) F hFc hFi
      (fun i x y _ _ => (hn i x).trans (hn i y).symm) h
  · rintro ⟨i, x, hx⟩
    let φ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight x
    let F := φ '' Icc (0 : ℝ) 1
    have hc : Continuous φ := continuous_id.smul continuous_const
    have hFc : IsCompact F := isCompact_Icc.image hc
    have hFi : F.Infinite := (Set.Icc_infinite zero_lt_one).image
      (smul_left_injective ℝ (show x ≠ 0 from fun h => hx (by simp [h]))).injOn
    refine ⟨F, hFc, (convex_Icc 0 1).linear_image φ, hFi,
      easy_of_prefix (fun i x => L i x) F hFc hFi ⟨i + 1, ?_⟩⟩
    let ψ (t : ℝ) (j : Fin (i + 1)) := t • L j.val x
    have hs : sample (fun i x => L i x) (i + 1) F = ψ '' Icc 0 1 := by
      unfold sample F
      rw [Set.image_image]
      congr 1
      funext t j
      exact (L j.val).map_smul t x
    rw [hs]
    exact ⟨isCompact_Icc.image (continuous_pi fun j => continuous_id.smul continuous_const),
      (Set.Icc_infinite zero_lt_one).image (fun t _ u _ h =>
        smul_left_injective ℝ hx (congr_fun h ⟨i, Nat.lt_succ_self i⟩))⟩

private lemma separates {X Y : Type*} {L : ℕ → X → Y}
    (hL : Function.Injective (fun x i => L i x)) {F : Set X} (hF : F.Infinite) :
    ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hF.nontrivial
  by_contra! h
  exact hxy (hL (funext fun i => h i x y hx hy))

private noncomputable def coeffL2 (T : ℝ) [Fact (0 < T)] (i : ℤ) :
    CircleL2 T →L[ℂ] ℂ :=
  innerSL ℂ (fourierBasis (T := T) i)

private lemma coeffL2_apply (T : ℝ) [Fact (0 < T)] (i : ℤ) (f : CircleL2 T) :
    coeffL2 T i f = fourierCoeff f i := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  rfl

private noncomputable def embedL2 (T : ℝ) [Fact (0 < T)] :
    C(AddCircle T, ℂ) →L[ℂ] CircleL2 T :=
  ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ

private lemma embedL2_inj (T : ℝ) [Fact (0 < T)] :
    Function.Injective (embedL2 T) := by
  intro f g h
  exact (ContinuousMap.toLp_inj AddCircle.haarAddCircle).mp h

private lemma coeff_embed (T : ℝ) [Fact (0 < T)] (i : ℤ) (f : C(AddCircle T, ℂ)) :
    fourierCoeff (embedL2 T f) i = fourierCoeff (f : AddCircle T → ℂ) i := by
  exact congrFun (fourierCoeff_congr_ae
    (ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) f)) i

private noncomputable def coeffUniform (T : ℝ) [Fact (0 < T)] (i : ℤ) :
    C(AddCircle T, ℂ) →L[ℝ] (ℝ × ℝ) :=
  (Complex.reCLM.prod Complex.imCLM).comp (((coeffL2 T i).comp (embedL2 T)).restrictScalars ℝ)

private lemma coeffUniform_apply (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) (j : ℕ)
    (f : C(AddCircle T, ℂ)) : coeffUniform T (order j) f = FourierUniform T order j f := by
  change ((coeffL2 T (order j) (embedL2 T f)).re, (coeffL2 T (order j) (embedL2 T f)).im) = _
  rw [coeffL2_apply, coeff_embed]
  rfl

private lemma fourierL2_inj (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierL2 T order j f) := by
  intro f g h
  have heq (i : ℤ) : fourierCoeff f i = fourierCoeff g i := by
    simpa [FourierL2] using congr_fun h (order.symm i)
  have hf := hasSum_fourier_series_L2 f
  simp_rw [heq] at hf
  exact hf.unique (hasSum_fourier_series_L2 g)

private lemma fourierUniform_inj (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierUniform T order j f) := by
  intro f g h
  apply embedL2_inj T
  apply fourierL2_inj T order
  funext j
  change fourierCoeff (embedL2 T f) (order j) = fourierCoeff (embedL2 T g) (order j)
  rw [coeff_embed, coeff_embed]
  exact Complex.ext (congrArg Prod.fst (congr_fun h j)) (congrArg Prod.snd (congr_fun h j))

private lemma uniform_cover (T : ℝ) [Fact (0 < T)] (r : ℝ≥0) (F : Set C(AddCircle T, ℂ)) :
    N r F = ⨅ (A : Set C(AddCircle T, ℂ)) (_ : A ⊆ F)
      (_ : ∀ f ∈ F, ∃ g ∈ A, ∀ x : AddCircle T, dist (f x) (g x) ≤ (r : ℝ)), A.encard := by
  have cov (A : Set C(AddCircle T, ℂ)) :
      Metric.IsCover r F A ↔
        ∀ f ∈ F, ∃ g ∈ A, ∀ x : AddCircle T, dist (f x) (g x) ≤ (r : ℝ) := by
    change (∀ f ∈ F, ∃ g ∈ A, edist f g ≤ (r : ℝ≥0∞)) ↔ _
    simp only [edist_dist, ENNReal.ofReal_le_coe, ContinuousMap.dist_le (NNReal.coe_nonneg r)]
  simp only [N, Metric.coveringNumber, cov]

private lemma uniform_easy (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ)
    (F : Set C(AddCircle T, ℂ)) (hc : IsCompact F) (hv : Convex ℝ F) (hi : F.Infinite) :
    Easy (FourierUniform T order) F := by
  apply easy_of_separation _ _ hc hv.isPreconnected hi _ (separates (fourierUniform_inj T order) hi)
  intro j
  rw [← funext (coeffUniform_apply T order j)]
  exact (coeffUniform T (order j)).continuous.continuousOn

private lemma l2_easy (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ)
    (F : Set (CircleL2 T)) (hc : IsCompact F) (hv : Convex ℝ F) (hi : F.Infinite) :
    Easy (FourierL2 T order) F := by
  apply easy_of_separation _ _ hc hv.isPreconnected hi _ (separates (fourierL2_inj T order) hi)
  intro j
  change ContinuousOn (fun f : CircleL2 T => fourierCoeff f (order j)) F
  rw [← funext (coeffL2_apply T (order j))]
  exact (coeffL2 T (order j)).continuous.continuousOn

end OMA.S_mo_112758.Sol

open OMA.S_mo_112758.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_112758.main :=
  ⟨fun L F hc hi hs => easy_of_prefix L F hc hi hs,
   fun L => linear_exists L,
   fun L F hc hv hi hcont => linear_criterion L F hc hv hi hcont,
   fun T _ r F => uniform_cover T r F,
   fun T _ order => ⟨fourierUniform_inj T order, uniform_easy T order⟩,
   fun T _ order F hc hv hi => l2_easy T order F hc hv hi⟩
