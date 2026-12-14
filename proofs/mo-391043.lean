import OMAStatements.S_mo_391043

-- Proof of mo-391043: Density of weak-* support points in frontier D
-- Credit: @bajisci

namespace OMA.Proof_mo_391043

open Set Filter Topology Metric

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma weakStar_separate {D : Set (X →L[ℝ] ℝ)}
    (hDclosed : IsClosed ((fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D))
    (hDconv : Convex ℝ D) {f : X →L[ℝ] ℝ} (hf : f ∉ D) :
    ∃ (x : X) (u : ℝ), (∀ g ∈ D, g x < u) ∧ u < f x := by
  let Dw : Set (WeakDual ℝ X) := (fun g : WeakDual ℝ X => (show X →L[ℝ] ℝ from g)) ⁻¹' D
  have hDw_conv : Convex ℝ Dw := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab
    exact hDconv hg₁ hg₂ ha hb hab
  have hfw : StrongDual.toWeakDual f ∉ Dw := hf
  haveI : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
    (WeakDual.withSeminorms (𝕜 := ℝ) (E := X)).toLocallyConvexSpace
  obtain ⟨L, u, hLu, huL⟩ := geometric_hahn_banach_closed_point hDw_conv hDclosed hfw
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) L
  refine ⟨x, u, ?_, ?_⟩
  · intro g hg
    have h1 := hLu (StrongDual.toWeakDual g) hg
    rw [← hx] at h1
    exact h1
  · have h2 := huL
    rw [← hx] at h2
    exact h2

private lemma ekeland_on_closed [CompleteSpace X] {P : Set X} (hP : IsClosed P)
    {φ : X → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ x ∈ P, B ≤ φ x)
    {x₀ : X} (hx₀ : x₀ ∈ P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ P, φ x ≤ φ x₀ ∧ ∀ y ∈ P, φ x ≤ φ y + δ * ‖y - x‖ := by
  let S : X → Set X := fun u => {y ∈ P | φ y + δ * ‖y - u‖ ≤ φ u}
  let m : X → ℝ := fun u => sInf (φ '' S u)
  have hS_self : ∀ u ∈ P, u ∈ S u := fun u hu => ⟨hu, by simp⟩
  have hS_bdd : ∀ u, BddBelow (φ '' S u) := fun u => ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact hB y hy.1⟩
  have hm_le : ∀ u ∈ P, m u ≤ φ u := fun u hu => csInf_le (hS_bdd u) ⟨u, hS_self u hu, rfl⟩
  have hstep : ∀ u : {u : X // u ∈ P}, ∃ v : {v : X // v ∈ P},
      v.1 ∈ S u.1 ∧ φ v.1 ≤ (φ u.1 + m u.1) / 2 := by
    rintro ⟨u, hu⟩
    by_cases heq : m u = φ u
    · refine ⟨⟨u, hu⟩, hS_self u hu, ?_⟩
      linarith
    · have hlt : m u < φ u := lt_of_le_of_ne (hm_le u hu) heq
      have hmid : m u < (φ u + m u) / 2 := by linarith
      obtain ⟨_, ⟨v, hv, rfl⟩, hvmid⟩ := exists_lt_of_csInf_lt (Nonempty.image φ ⟨u, hS_self u hu⟩) hmid
      exact ⟨⟨v, hv.1⟩, hv, hvmid.le⟩
  choose next hnextS hnextφ using hstep
  let seq : ℕ → {u : X // u ∈ P} := Nat.rec ⟨x₀, hx₀⟩ (fun _ cur => next cur)
  have hseqP : ∀ n, (seq n).1 ∈ P := fun n => (seq n).2
  have hseqS : ∀ n, (seq (n + 1)).1 ∈ S (seq n).1 := fun n => hnextS (seq n)
  have hseqφ : ∀ n, φ (seq (n + 1)).1 ≤ (φ (seq n).1 + m (seq n).1) / 2 := fun n => hnextφ (seq n)
  have hanti : Antitone (fun n => φ (seq n).1) := by
    apply antitone_nat_of_succ_le
    intro n
    have h1 := (hseqS n).2
    have h2 : 0 ≤ δ * ‖(seq (n + 1)).1 - (seq n).1‖ := by positivity
    linarith
  have htele : ∀ n k, n ≤ k → δ * ‖(seq k).1 - (seq n).1‖ ≤ φ (seq n).1 - φ (seq k).1 := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => simp
    | succ k hnk ih =>
      have htri : ‖(seq (k + 1)).1 - (seq n).1‖ ≤
          ‖(seq (k + 1)).1 - (seq k).1‖ + ‖(seq k).1 - (seq n).1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le ((seq (k + 1)).1 - (seq k).1) ((seq k).1 - (seq n).1)
      have hstepk := (hseqS k).2
      nlinarith
  have hconvφ : Tendsto (fun n => φ (seq n).1) atTop (𝓝 (⨅ n, φ (seq n).1)) :=
    tendsto_atTop_ciInf hanti ⟨B, by rintro _ ⟨n, rfl⟩; exact hB _ (hseqP n)⟩
  have hcauchyφ : CauchySeq (fun n => φ (seq n).1) := hconvφ.cauchySeq
  have hcauchy : CauchySeq (fun n => (seq n).1) := by
    rw [Metric.cauchySeq_iff] at hcauchyφ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchyφ (δ * ε) (mul_pos hδ hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    rcases le_total i j with hij | hji
    · have h1 := htele i j hij
      have h2 := hN i hi j hj
      rw [Real.dist_eq, abs_lt] at h2
      rw [norm_sub_rev]
      nlinarith
    · have h1 := htele j i hji
      have h2 := hN j hj i hi
      rw [Real.dist_eq, abs_lt] at h2
      nlinarith
  obtain ⟨x, hxlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxP : x ∈ P := hP.mem_of_tendsto hxlim (Eventually.of_forall hseqP)
  have hlimφ : Tendsto (fun n => φ (seq n).1) atTop (𝓝 (φ x)) := (hφ.tendsto x).comp hxlim
  have hx_in_S : ∀ n, x ∈ S (seq n).1 := by
    intro n
    refine ⟨hxP, ?_⟩
    have hten : Tendsto (fun k => φ (seq k).1 + δ * ‖(seq k).1 - (seq n).1‖) atTop
        (𝓝 (φ x + δ * ‖x - (seq n).1‖)) :=
      hlimφ.add (tendsto_const_nhds.mul ((hxlim.sub tendsto_const_nhds).norm))
    apply le_of_tendsto hten
    filter_upwards [eventually_ge_atTop n] with k hk
    have h1 := htele n k hk
    linarith
  refine ⟨x, hxP, ?_, ?_⟩
  · have h0 := (hx_in_S 0).2
    have hnn : 0 ≤ δ * ‖x - (seq 0).1‖ := by positivity
    dsimp [seq] at h0 hnn
    linarith
  · intro y hyP
    by_contra hlt
    push_neg at hlt
    have hy_in_S : ∀ n, y ∈ S (seq n).1 := by
      intro n
      refine ⟨hyP, ?_⟩
      have htri : ‖y - (seq n).1‖ ≤ ‖y - x‖ + ‖x - (seq n).1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - (seq n).1)
      have hxn := (hx_in_S n).2
      nlinarith
    have hm_le_y : ∀ n, m (seq n).1 ≤ φ y := fun n => csInf_le (hS_bdd _) ⟨y, hy_in_S n, rfl⟩
    have hbound : ∀ n, 2 * φ (seq (n + 1)).1 - φ (seq n).1 ≤ φ y := by
      intro n
      linarith [hseqφ n, hm_le_y n]
    have hten2 : Tendsto (fun n => 2 * φ (seq (n + 1)).1 - φ (seq n).1) atTop
        (𝓝 (2 * φ x - φ x)) :=
      (tendsto_const_nhds.mul (hlimφ.comp (tendsto_add_atTop_nat 1))).sub hlimφ
    have hxy : 2 * φ x - φ x ≤ φ y := le_of_tendsto hten2 (Eventually.of_forall hbound)
    have hnn : 0 ≤ δ * ‖y - x‖ := by positivity
    linarith

private lemma exists_linear_minorant {P : Set X} (hPconv : Convex ℝ P)
    {x₀ : X} (hx₀ : x₀ ∈ P) (f₀ : X →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hek : ∀ x ∈ P, f₀ x - f₀ x₀ ≤ δ * ‖x - x₀‖) :
    ∃ h : X →L[ℝ] ℝ, ‖h‖ ≤ δ ∧ ∀ x ∈ P, (f₀ - h) x ≤ (f₀ - h) x₀ := by
  let U : Set (X × ℝ) := {p | δ * ‖p.1‖ < p.2}
  let V : Set (X × ℝ) := (fun x : X => (x - x₀, f₀ x - f₀ x₀)) '' P
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
  have hU_conv : Convex ℝ U := by
    intro p hp q hq a b ha hb hab
    show δ * ‖a • p.1 + b • q.1‖ < a * p.2 + b * q.2
    have h1 : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
      calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
        _ = a * ‖p.1‖ + b * ‖q.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h2 : δ * (a * ‖p.1‖ + b * ‖q.1‖) = a * (δ * ‖p.1‖) + b * (δ * ‖q.1‖) := by ring
    have hp' : δ * ‖p.1‖ < p.2 := hp
    have hq' : δ * ‖q.1‖ < q.2 := hq
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      nlinarith
    · nlinarith
  have hV_conv : Convex ℝ V := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hPconv hx hy ha hb hab, ?_⟩
    ext
    · simp only [Prod.smul_fst, Prod.fst_add]
      calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by rw [smul_sub, smul_sub, add_smul]; abel
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, map_add, map_smul]
      linear_combination (f₀ x₀) * hab
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro p hpU ⟨x, hxP, rfl⟩
    have h1 : δ * ‖x - x₀‖ < f₀ x - f₀ x₀ := hpU
    linarith [hek x hxP]
  obtain ⟨L, c, hLU, hLV⟩ := geometric_hahn_banach_open hU_conv hU_open hV_conv hdisj
  have h0V : (0 : X × ℝ) ∈ V := ⟨x₀, hx₀, by simp⟩
  have hc_le : c ≤ 0 := by
    have h := hLV 0 h0V
    simpa using h
  have h0t : ∀ t : ℝ, 0 < t → t * L (0, 1) < c := by
    intro t ht
    have hmem : ((0 : X), t) ∈ U := by
      show δ * ‖(0 : X)‖ < t
      simpa using ht
    have h := hLU ((0 : X), t) hmem
    have hsmul : ((0 : X), t) = t • ((0 : X), (1 : ℝ)) := by ext <;> simp
    rw [hsmul, map_smul, smul_eq_mul] at h
    exact h
  have hL01_neg : L (0, 1) < 0 := by
    have h := h0t 1 zero_lt_one
    linarith
  have hc_ge : 0 ≤ c := by
    by_contra hlt
    push_neg at hlt
    let t := c / (2 * L (0, 1))
    have ht : 0 < t := div_pos_of_neg_of_neg hlt (by linarith)
    have h1 := h0t t ht
    have h2 : t * L (0, 1) = c / 2 := by
      dsimp [t]
      field_simp [hL01_neg.ne]
    linarith
  have hc0 : c = 0 := le_antisymm hc_le hc_ge
  let α : ℝ := -L (0, 1)
  have hα : 0 < α := by dsimp [α]; linarith
  let h : X →L[ℝ] ℝ := α⁻¹ • L.comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hL_eq : ∀ (v : X) (t : ℝ), L (v, t) = α * (h v - t) := by
    intro v t
    have hsplit : (v, t) = (v, (0 : ℝ)) + t • ((0 : X), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    have hhv : h v = α⁻¹ * L (v, 0) := rfl
    rw [hhv]
    have hL01 : L (0, 1) = -α := by dsimp [α]; ring
    rw [hL01]
    field_simp [hα.ne']
    ring
  have hhv_le : ∀ v : X, h v ≤ δ * ‖v‖ := by
    intro v
    by_contra hgt
    push_neg at hgt
    let t := (δ * ‖v‖ + h v) / 2
    have hmem : (v, t) ∈ U := by
      show δ * ‖v‖ < t
      dsimp [t]; linarith
    have h1 := hLU (v, t) hmem
    rw [hc0, hL_eq] at h1
    have h2 : h v - t < 0 := by nlinarith
    dsimp [t] at h2
    linarith
  have hnorm : ‖h‖ ≤ δ := by
    refine ContinuousLinearMap.opNorm_le_bound h hδ.le fun v => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hneg := hhv_le (-v)
      rw [map_neg, norm_neg] at hneg
      linarith
    · exact hhv_le v
  refine ⟨h, hnorm, fun x hxP => ?_⟩
  have hmem : (x - x₀, f₀ x - f₀ x₀) ∈ V := ⟨x, hxP, rfl⟩
  have h1 := hLV _ hmem
  rw [hc0, hL_eq] at h1
  have h2 : 0 ≤ h (x - x₀) - (f₀ x - f₀ x₀) := by nlinarith
  simp only [ContinuousLinearMap.sub_apply, map_sub] at h2 ⊢
  linarith

private lemma support_points_dense_of_zero_mem_interior [CompleteSpace X]
    {D : Set (X →L[ℝ] ℝ)}
    (hDclosed : IsClosed ((fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D))
    (hDconv : Convex ℝ D) (h0int : (0 : X →L[ℝ] ℝ) ∈ interior D)
    {f₀ : X →L[ℝ] ℝ} (hf₀ : f₀ ∈ frontier D) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ D, (∃ x : X, x ≠ 0 ∧ ∀ g ∈ D, g x ≤ f x) ∧ ‖f - f₀‖ < ε := by
  have hDnorm_closed : IsClosed D :=
    hDclosed.preimage (NormedSpace.Dual.toWeakDual_continuous (𝕜 := ℝ) (E := X))
  have hf₀D : f₀ ∈ D := by
    rw [← hDnorm_closed.closure_eq]
    exact hf₀.1
  have hf₀notint : f₀ ∉ interior D := hf₀.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0int)
  have h0D : (0 : X →L[ℝ] ℝ) ∈ D := interior_subset h0int
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcball : Metric.closedBall (0 : X →L[ℝ] ℝ) r' ⊆ D := by
    intro g hg
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hg
    dsimp [r'] at hg
    linarith
  let P : Set X := {x : X | ∀ g ∈ D, g x ≤ 1}
  have hPclosed : IsClosed P := by
    have : P = ⋂ g ∈ D, {x : X | g x ≤ 1} := by ext x; simp [P]
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_le g.continuous continuous_const
  have hPconv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab g hg
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hx g hg, hy g hg]
  have hPbdd : ∀ x ∈ P, ‖x‖ ≤ 1 / r' := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]; positivity
    · obtain ⟨u, hunorm, hux⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
      let g : X →L[ℝ] ℝ := r' • u
      have hgD : g ∈ D := by
        apply hcball
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr'.le, hunorm, mul_one]
      have hgx : g x ≤ 1 := hx g hgD
      have hgx' : g x = r' * ‖x‖ := by
        simp [g, hux]
      rw [hgx'] at hgx
      exact (le_div_iff₀ hr').mpr (by linarith)
  have hsup : ∀ t : ℝ, 1 < t → ∃ x ∈ P, 1 / t < f₀ x := by
    intro t ht
    have htf₀ : t • f₀ ∉ D := by
      intro hmem
      apply hf₀notint
      have htpos : 0 < t := by linarith
      have hconv_eq : f₀ = t⁻¹ • (t • f₀) + (1 - t⁻¹) • (0 : X →L[ℝ] ℝ) := by
        rw [smul_zero, add_zero, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
      rw [hconv_eq]
      have htinv_pos : 0 < t⁻¹ := inv_pos.mpr htpos
      have h1sub_pos : 0 < 1 - t⁻¹ := by
        have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
        linarith
      have hsub : (fun g : X →L[ℝ] ℝ => t⁻¹ • (t • f₀) + (1 - t⁻¹) • g) '' interior D ⊆ D := by
        rintro _ ⟨g, hg, rfl⟩
        exact hDconv hmem (interior_subset hg) htinv_pos.le h1sub_pos.le (by ring)
      have hopen : IsOpen ((fun g : X →L[ℝ] ℝ => t⁻¹ • (t • f₀) + (1 - t⁻¹) • g) '' interior D) := by
        let hhomeo : Homeomorph (X →L[ℝ] ℝ) (X →L[ℝ] ℝ) :=
          (Homeomorph.smulOfNeZero (1 - t⁻¹) h1sub_pos.ne').trans (Homeomorph.addLeft (t⁻¹ • (t • f₀)))
        have hfun : (fun g : X →L[ℝ] ℝ => t⁻¹ • (t • f₀) + (1 - t⁻¹) • g) = hhomeo := rfl
        rw [hfun]
        exact hhomeo.isOpenMap _ isOpen_interior
      exact interior_maximal hsub hopen ⟨0, h0int, rfl⟩
    obtain ⟨x, u, hDx, hux⟩ := weakStar_separate hDclosed hDconv htf₀
    have hu_pos : 0 < u := by
      have h := hDx 0 h0D
      simpa using h
    refine ⟨u⁻¹ • x, ?_, ?_⟩
    · intro g hg
      rw [map_smul, smul_eq_mul]
      exact ((inv_mul_le_iff₀ hu_pos).mpr (by linarith [hDx g hg]))
    · rw [map_smul, smul_eq_mul]
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul] at hux
      have htpos : 0 < t := by linarith
      rw [div_lt_iff₀ htpos]
      have hmul : u⁻¹ * (t * f₀ x) > 1 := by
        rw [gt_iff_lt, lt_inv_mul_iff₀ hu_pos]
        linarith
      linarith
  let C : ℝ := 2 * (1 + 1 / r') * (‖f₀‖ + 1) + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := min (1 / 4) (min (r' / 4) (ε / (2 * C)))
  have hδ : 0 < δ := by
    dsimp [δ]
    apply lt_min (by norm_num)
    apply lt_min (by positivity)
    positivity
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ r' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hδr' : δ / r' ≤ 1 / 4 := (div_le_iff₀ hr').mpr (by linarith)
  have ht_gt : 1 < 1 / (1 - δ ^ 2) := by
    rw [one_lt_div (by nlinarith)]
    nlinarith
  obtain ⟨x₀, hx₀P, hx₀val⟩ := hsup (1 / (1 - δ ^ 2)) ht_gt
  have hx₀val' : 1 - δ ^ 2 < f₀ x₀ := by
    simpa [one_div_one_div] using hx₀val
  obtain ⟨xstar, hxstarP, hxstar_le, hek⟩ := ekeland_on_closed hPclosed
    (φ := fun x => -f₀ x) (continuous_neg.comp f₀.continuous)
    (B := -1) (fun x hx => by linarith [hx f₀ hf₀D]) hx₀P hδ
  have hf₀xstar : 1 - δ ^ 2 < f₀ xstar := by linarith
  have hek' : ∀ x ∈ P, f₀ x - f₀ xstar ≤ δ * ‖x - xstar‖ := by
    intro x hx
    linarith [hek x hx]
  obtain ⟨h, hhnorm, hmax⟩ := exists_linear_minorant hPconv hxstarP f₀ hδ hek'
  let f₁ : X →L[ℝ] ℝ := f₀ - h
  let M : ℝ := f₁ xstar
  have hxstar_norm : ‖xstar‖ ≤ 1 / r' := hPbdd xstar hxstarP
  have hhxstar : |h xstar| ≤ δ / r' := by
    calc |h xstar| = ‖h xstar‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖h‖ * ‖xstar‖ := h.le_opNorm xstar
      _ ≤ δ * (1 / r') := mul_le_mul hhnorm hxstar_norm (norm_nonneg _) hδ.le
      _ = δ / r' := by ring
  have hM_abs : |M - 1| ≤ δ ^ 2 + δ / r' := by
    have hf₀_le : f₀ xstar ≤ 1 := hxstarP f₀ hf₀D
    have hM_eq : M = f₀ xstar - h xstar := rfl
    rw [abs_le]
    have h1 := (abs_le.mp hhxstar).1
    have h2 := (abs_le.mp hhxstar).2
    constructor <;> linarith
  have hM_gt : 1 / 2 < M := by
    have h1 := (abs_le.mp hM_abs).1
    nlinarith
  have hM_pos : 0 < M := by linarith
  let f : X →L[ℝ] ℝ := M⁻¹ • f₁
  have hf_on_P : ∀ x ∈ P, f x ≤ 1 := by
    intro x hx
    have h1 : f₁ x ≤ M := hmax x hx
    change M⁻¹ * f₁ x ≤ 1
    rw [inv_mul_le_iff₀ hM_pos]
    linarith
  have hfD : f ∈ D := by
    by_contra hfnotD
    obtain ⟨y, u, hDy, huy⟩ := weakStar_separate hDclosed hDconv hfnotD
    have hu_pos : 0 < u := by
      have h := hDy 0 h0D
      simpa using h
    have hyP : u⁻¹ • y ∈ P := by
      intro g hg
      rw [map_smul, smul_eq_mul]
      exact (inv_mul_le_iff₀ hu_pos).mpr (by linarith [hDy g hg])
    have hfy := hf_on_P (u⁻¹ • y) hyP
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hu_pos] at hfy
    linarith
  have hxstar_ne : xstar ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf₀xstar
    nlinarith
  have hsupp : ∀ g ∈ D, g xstar ≤ f xstar := by
    intro g hg
    have hgx : g xstar ≤ 1 := hxstarP g hg
    have hfx : f xstar = 1 := by
      change M⁻¹ * M = 1
      exact inv_mul_cancel₀ hM_pos.ne'
    linarith
  have hdist : ‖f - f₀‖ < ε := by
    have hsplit : f - f₀ = (M⁻¹ - 1) • f₁ - h := by
      ext v
      simp [f, f₁]
      ring
    have h1 : ‖f - f₀‖ ≤ |M⁻¹ - 1| * ‖f₁‖ + ‖h‖ := by
      rw [hsplit]
      calc ‖(M⁻¹ - 1) • f₁ - h‖ ≤ ‖(M⁻¹ - 1) • f₁‖ + ‖h‖ := norm_sub_le _ _
        _ = |M⁻¹ - 1| * ‖f₁‖ + ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : |M⁻¹ - 1| ≤ 2 * (δ ^ 2 + δ / r') := by
      have heq : M⁻¹ - 1 = (1 - M) / M := by field_simp [hM_pos.ne']
      rw [heq, abs_div, abs_of_pos hM_pos, abs_sub_comm]
      rw [div_le_iff₀ hM_pos]
      have hpos : 0 ≤ δ ^ 2 + δ / r' := by positivity
      nlinarith
    have h3 : ‖f₁‖ ≤ ‖f₀‖ + 1 := by
      dsimp [f₁]
      calc ‖f₀ - h‖ ≤ ‖f₀‖ + ‖h‖ := norm_sub_le _ _
        _ ≤ ‖f₀‖ + δ := by linarith
        _ ≤ ‖f₀‖ + 1 := by linarith
    have h4 : |M⁻¹ - 1| * ‖f₁‖ + ‖h‖ ≤ δ * C := by
      have h2' : |M⁻¹ - 1| ≤ 2 * (δ * (1 + 1 / r')) := by
        have : δ ^ 2 + δ / r' ≤ δ * (1 + 1 / r') := by
          have : δ * (1 + 1 / r') = δ + δ / r' := by ring
          linarith
        linarith
      have hmul : |M⁻¹ - 1| * ‖f₁‖ ≤ (2 * (δ * (1 + 1 / r'))) * (‖f₀‖ + 1) :=
        mul_le_mul h2' h3 (norm_nonneg _) (by positivity)
      dsimp [C]
      nlinarith
    have h5 : δ * C ≤ ε / 2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hδ3 |> fun hk => by linarith
    linarith
  exact ⟨f, hfD, ⟨xstar, hxstar_ne, hsupp⟩, hdist⟩

end Helpers

end OMA.Proof_mo_391043

theorem OMA.solution : type_of% @OMA.S_mo_391043.main := by
  intro X _ _ _ D hDclosed hDconv hDint
  let S : Set (X →L[ℝ] ℝ) := {f : X →L[ℝ] ℝ | f ∈ D ∧ ∃ x : X, x ≠ 0 ∧ ∀ g ∈ D, g x ≤ f x}
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_frontier
    rintro f ⟨hfD, x, hxne, hmax⟩
    refine ⟨subset_closure hfD, ?_⟩
    intro hfint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hfint)
    obtain ⟨h, hhnorm, hhx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hxne)
    let g : X →L[ℝ] ℝ := f + (r / 2) • h
    have hgD : g ∈ D := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : g - f = (r / 2) • h := by dsimp [g]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (half_pos hr).le, hhnorm, mul_one]
      linarith
    have hle := hmax g hgD
    have hgx : g x = f x + (r / 2) * ‖x‖ := by
      simp [g, hhx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    nlinarith
  · intro f₀ hf₀
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c, hcint⟩ := hDint
    let D' : Set (X →L[ℝ] ℝ) := (fun g => g + c) ⁻¹' D
    have hD'closed : IsClosed ((fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D') := by
      have hcont : Continuous (fun f : WeakDual ℝ X => f + StrongDual.toWeakDual c) :=
        continuous_id.add continuous_const
      exact hDclosed.preimage hcont
    have hD'conv : Convex ℝ D' := by
      intro g₁ hg₁ g₂ hg₂ a b ha hb hab
      show a • g₁ + b • g₂ + c ∈ D
      have heq : a • g₁ + b • g₂ + c = a • (g₁ + c) + b • (g₂ + c) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [heq]
      exact hDconv hg₁ hg₂ ha hb hab
    let hhomeo : Homeomorph (X →L[ℝ] ℝ) (X →L[ℝ] ℝ) := Homeomorph.addRight c
    have hD'_eq : D' = hhomeo ⁻¹' D := rfl
    have h0int' : (0 : X →L[ℝ] ℝ) ∈ interior D' := by
      rw [hD'_eq, ← hhomeo.preimage_interior]
      simpa [hhomeo] using hcint
    have hf₀' : f₀ - c ∈ frontier D' := by
      rw [hD'_eq, ← hhomeo.preimage_frontier]
      simpa [hhomeo] using hf₀
    obtain ⟨f', hf'D', ⟨x, hxne, hmax'⟩, hdist'⟩ :=
      OMA.Proof_mo_391043.support_points_dense_of_zero_mem_interior hD'closed hD'conv h0int' hf₀' hε
    refine ⟨f' + c, ⟨hf'D', x, hxne, ?_⟩, ?_⟩
    · intro g hg
      have hg' : g - c ∈ D' := by show g - c + c ∈ D; simpa using hg
      have h := hmax' (g - c) hg'
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply] at h ⊢
      linarith
    · rw [dist_eq_norm, norm_sub_rev]
      have heq : (f' + c) - f₀ = f' - (f₀ - c) := by abel
      rw [heq]
      exact hdist'
