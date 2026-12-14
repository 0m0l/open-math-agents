import OMAStatements.S_mo_231663

/-!
# Solution for MathOverflow 231663

We prove `OMA.S_mo_231663.main` in five steps:
1. Express `Laplacian.laplacian f x` on `EuclideanSpace ℝ (Fin n)` via `stdOrthonormalBasis`,
   yielding linearity for `C²` differences and the exact Laplacian `-2 * n * c` of the
   quadratic radial barrier `w ↦ c * (r^2 - ‖w - z‖^2)`.
2. Prove nonnegativity of `Laplacian.laplacian w x₀` at an interior local minimum of a `C²`
   function `w`, and deduce the elliptic minimum principle on bounded open sets.
3. Deduce `0 ≤ u` on `closure Ω` from `Δ u = -K < 0` and `u = 0` on `frontier Ω`.
4. Prove the Euclidean collinearity identity for two disjoint open balls whose closures
   meet at a boundary point `y`.
5. For `x ∈ Ω` with `d = infDist x (frontier Ω)`, compare `u` against the quadratic barrier on
   the interior ball `ball z r ⊆ Ω` (when `d < r`) or on `ball x r ⊆ Ω` (when `r ≤ d`).
-/

namespace OMA.S_mo_231663_Proof

open scoped InnerProductSpace
open Filter Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma laplacian_eq_sum {n : ℕ} (f : E n → ℝ) (x : E n) :
    Laplacian.laplacian f x =
      ∑ i : Fin (Module.finrank ℝ (E n)),
        fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ (E n) i)
          (stdOrthonormalBasis ℝ (E n) i) := by
  change (TensorProduct.lift (bilinearIteratedFDerivTwo ℝ f x))
    (∑ i, stdOrthonormalBasis ℝ (E n) i ⊗ₜ[ℝ] stdOrthonormalBasis ℝ (E n) i) = _
  simp [map_sum, TensorProduct.lift.tmul, bilinearIteratedFDerivTwo]

private lemma laplacian_sub_at {n : ℕ} {f g : E n → ℝ} {U : Set (E n)} (hU : IsOpen U)
    {x : E n} (hx : x ∈ U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    Laplacian.laplacian (f - g) x = Laplacian.laplacian f x - Laplacian.laplacian g x := by
  have hf_at : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hg_at : ∀ y ∈ U, DifferentiableAt ℝ g y := fun y hy =>
    (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hev : fderiv ℝ (f - g) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ g := by
    refine Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ?_
    exact fderiv_sub (hf_at y hy) (hg_at y hy)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hfd2 : fderiv ℝ (fderiv ℝ (f - g)) x = fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
    rw [hev.fderiv_eq, fderiv_sub hdf hdg]
  simp only [laplacian_eq_sum, hfd2, sub_apply, Finset.sum_sub_distrib]

private noncomputable def barrier {n : ℕ} (z : E n) (r c : ℝ) (w : E n) : ℝ :=
  c * (r ^ 2 - ‖w - z‖ ^ 2)

private lemma contDiff_barrier {n : ℕ} (z : E n) (r c : ℝ) :
    ContDiff ℝ 2 (barrier z r c) := by
  unfold barrier
  exact contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))

private lemma laplacian_barrier {n : ℕ} (z : E n) (r c : ℝ) (x : E n) :
    Laplacian.laplacian (barrier z r c) x = -2 * (n : ℝ) * c := by
  have hf1 : ∀ y : E n,
      HasFDerivAt (barrier z r c) ((-2 * c : ℝ) • (innerSL ℝ) (y - z)) y := by
    intro y
    have hns : HasFDerivAt (fun w : E n => ‖w - z‖ ^ 2) (2 • (innerSL ℝ) (y - z)) y :=
      ((hasFDerivAt_id y).sub_const z).norm_sq
    have hsub : HasFDerivAt (fun w : E n => r ^ 2 - ‖w - z‖ ^ 2)
        (0 - 2 • (innerSL ℝ) (y - z)) y :=
      (hasFDerivAt_const (r ^ 2) y).sub hns
    have hmul := hsub.const_mul c
    refine hmul.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  have hfderiv1 : fderiv ℝ (barrier z r c) =
      fun y : E n => (-2 * c : ℝ) • (innerSL ℝ) (y - z) := by
    funext y
    exact (hf1 y).fderiv
  have hlin : (fun y : E n => (-2 * c : ℝ) • (innerSL ℝ) (y - z)) =
      fun y : E n => ((-2 * c : ℝ) • (innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ)) (y - z) := by
    funext y; rfl
  have hf2 : HasFDerivAt (fderiv ℝ (barrier z r c))
      ((-2 * c : ℝ) • (innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ)) x := by
    rw [hfderiv1, hlin]
    have hc : HasFDerivAt (fun y : E n => y - z) (ContinuousLinearMap.id ℝ (E n)) x :=
      (hasFDerivAt_id x).sub_const z
    have hcomp := (((-2 * c : ℝ) • (innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ)).hasFDerivAt).comp x hc
    exact hcomp.congr_fderiv (ContinuousLinearMap.comp_id _)
  rw [laplacian_eq_sum, hf2.fderiv]
  have hterm : ∀ i : Fin (Module.finrank ℝ (E n)),
      ((-2 * c : ℝ) • (innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ))
          (stdOrthonormalBasis ℝ (E n) i) (stdOrthonormalBasis ℝ (E n) i) = -2 * c := by
    intro i
    have horth := (stdOrthonormalBasis ℝ (E n)).orthonormal.1 i
    change (-2 * c) * ⟪stdOrthonormalBasis ℝ (E n) i, stdOrthonormalBasis ℝ (E n) i⟫_ℝ = -2 * c
    rw [real_inner_self_eq_norm_sq, horth, one_pow, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, finrank_euclideanSpace_fin]
  ring

private lemma deriv_nonneg_of_isLocalMin_second {h : ℝ → ℝ} {L : ℝ}
    (hmin : IsLocalMin h 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h t)
    (hd0 : deriv h 0 = 0)
    (hd2 : HasDerivAt (deriv h) L 0) :
    0 ≤ L := by
  by_contra hL
  push Not at hL
  have hslope : Tendsto (fun t : ℝ => (deriv h t - deriv h 0) / (t - 0)) (𝓝[≠] 0) (𝓝 L) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).congr fun t => slope_def_field (deriv h) 0 t
  have hneg_nhd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (deriv h t - deriv h 0) / (t - 0) < 0 :=
    hslope.eventually (Iio_mem_nhds hL)
  rw [eventually_nhdsWithin_iff] at hneg_nhd
  rcases Metric.eventually_nhds_iff.mp (hmin.and (hdiff.and hneg_nhd)) with ⟨δ, hδ_pos, hδ⟩
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < δ := by dsimp [t]; linarith
  have hcont : ContinuousOn h (Set.Icc 0 t) := by
    intro s hs
    have hsd : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 ht_lt
    exact (hδ hsd).2.1.continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ h (Set.Ioo 0 t) := by
    intro s hs
    have hsd : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hs.1)]
      exact lt_trans hs.2 ht_lt
    exact (hδ hsd).2.1.differentiableWithinAt
  rcases exists_deriv_eq_slope h ht_pos hcont hdiff_on with ⟨c, hc_mem, hc_eq⟩
  have hcd : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hc_mem.1)]
    exact lt_trans hc_mem.2 ht_lt
  have hderiv_neg : deriv h c < 0 := by
    have hq := (hδ hcd).2.2 (ne_of_gt hc_mem.1)
    rw [hd0, sub_zero, sub_zero] at hq
    exact (div_neg_iff.mp hq).elim
      (fun h => absurd hc_mem.1 (not_lt.mpr (le_of_lt h.2))) (fun h => h.1)
  have hle : h 0 ≤ h t := by
    have htd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt ht_pos)]
      exact ht_lt
    exact (hδ htd).1
  have hslope_nonneg : 0 ≤ (h t - h 0) / (t - 0) :=
    div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (le_of_lt ht_pos))
  linarith

private lemma laplacian_nonneg_of_isLocalMin {n : ℕ} {w : E n → ℝ} {U : Set (E n)}
    (hU : IsOpen U) {x₀ : E n} (hx₀ : x₀ ∈ U) (hw : ContDiffOn ℝ 2 w U)
    (hmin : IsLocalMin w x₀) :
    0 ≤ Laplacian.laplacian w x₀ := by
  rw [laplacian_eq_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  let e : E n := stdOrthonormalBasis ℝ (E n) i
  let φ : ℝ → ℝ := fun t => w (x₀ + t • e)
  have hline_cont : Continuous (fun t : ℝ => x₀ + t • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline_nhd : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • e ∈ U := by
    refine hline_cont.continuousAt.preimage_mem_nhds ?_
    simpa using hU.mem_nhds hx₀
  have hφ_min : IsLocalMin φ 0 := by
    have hmin0 : IsLocalMin w (x₀ + (0 : ℝ) • e) := by simpa using hmin
    exact hmin0.comp_tendsto (g := fun t : ℝ => x₀ + t • e)
      (hline_cont.continuousAt (x := (0 : ℝ))).tendsto
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • e) e t := by
    intro t
    have h1 := ((hasDerivAt_id t).smul_const e).const_add x₀
    simpa using h1
  have hφ_deriv_nhd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (fderiv ℝ w (x₀ + t • e) e) t := by
    refine hline_nhd.mono fun t ht => ?_
    have hdw : DifferentiableAt ℝ w (x₀ + t • e) :=
      (hw.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    exact hdw.hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
  have hφ_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t :=
    hφ_deriv_nhd.mono fun _ ht => ht.differentiableAt
  have hd0 : deriv φ 0 = 0 := hφ_min.deriv_eq_zero
  have hd_eq : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ w (x₀ + t • e) e :=
    hφ_deriv_nhd.mono fun _ ht => ht.deriv
  have hd2_w : DifferentiableAt ℝ (fderiv ℝ w) x₀ :=
    ((hw.contDiffAt (hU.mem_nhds hx₀)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hd2_g : HasDerivAt (fun t : ℝ => fderiv ℝ w (x₀ + t • e) e)
      (fderiv ℝ (fderiv ℝ w) x₀ e e) 0 := by
    have hline0 : HasDerivAt (fun t : ℝ => x₀ + t • e) e 0 := hline_deriv 0
    have h0 : x₀ + (0 : ℝ) • e = x₀ := by simp
    have hd2_w0 : DifferentiableAt ℝ (fderiv ℝ w) (x₀ + (0 : ℝ) • e) := h0.symm ▸ hd2_w
    have hfd := hd2_w0.hasFDerivAt.comp_hasDerivAt 0 hline0
    have happ := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt
      (x := fderiv ℝ w (x₀ + (0 : ℝ) • e))
    have hcomp := happ.comp_hasDerivAt 0 hfd
    change HasDerivAt (fun t : ℝ => fderiv ℝ w (x₀ + t • e) e)
      (fderiv ℝ (fderiv ℝ w) (x₀ + (0 : ℝ) • e) e e) 0 at hcomp
    rwa [h0] at hcomp
  have hd2 : HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ w) x₀ e e) 0 :=
    hd2_g.congr_of_eventuallyEq hd_eq
  exact deriv_nonneg_of_isLocalMin_second hφ_min hφ_diff hd0 hd2

private lemma min_principle {n : ℕ} {U : Set (E n)} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {w : E n → ℝ}
    (hw_cont : ContinuousOn w (closure U)) (hw_c2 : ContDiffOn ℝ 2 w U)
    (hw_bdry : ∀ y ∈ frontier U, 0 ≤ w y)
    (hw_lap : ∀ y ∈ U, Laplacian.laplacian w y < 0) :
    ∀ x ∈ closure U, 0 ≤ w x := by
  by_cases hUne : U.Nonempty
  · have hcl_ne : (closure U).Nonempty := hUne.closure
    have hcl_cmp : IsCompact (closure U) := hU_bdd.isCompact_closure
    rcases hcl_cmp.exists_isMinOn hcl_ne hw_cont with ⟨x₀, hx₀_cl, hx₀_min⟩
    have hx₀_nonneg : 0 ≤ w x₀ := by
      by_cases hx₀_fr : x₀ ∈ frontier U
      · exact hw_bdry x₀ hx₀_fr
      · have hx₀_U : x₀ ∈ U := by
          by_contra hx₀_notU
          exact hx₀_fr ⟨hx₀_cl, by simpa [hU_open.interior_eq] using hx₀_notU⟩
        have hloc : IsLocalMin w x₀ :=
          Filter.Eventually.mono (hU_open.mem_nhds hx₀_U) fun y hy =>
            hx₀_min (subset_closure hy)
        have hlap_nonneg := laplacian_nonneg_of_isLocalMin hU_open hx₀_U hw_c2 hloc
        have hlap_neg := hw_lap x₀ hx₀_U
        linarith
    intro x hx
    exact le_trans hx₀_nonneg (hx₀_min hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    subst hUne
    intro x hx
    simp at hx

private lemma frontier_nonempty_of_open_bounded {n : ℕ} (hn : 0 < n) {Ω : Set (E n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  by_contra hfr
  rw [Set.not_nonempty_iff_eq_empty] at hfr
  have hcl_sub : closure Ω ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    have : x ∈ frontier Ω := ⟨hx, by simpa [hΩ_open.interior_eq] using hxΩ⟩
    rw [hfr] at this
    exact this
  have hΩ_closed : IsClosed Ω := closure_subset_iff_isClosed.mp hcl_sub
  have hclopen : IsClopen Ω := ⟨hΩ_closed, hΩ_open⟩
  have huniv : Ω = Set.univ := (isClopen_iff.mp hclopen).resolve_left hΩ_ne.ne_empty
  rw [huniv] at hΩ_bdd
  rcases hΩ_bdd.exists_norm_le with ⟨R, hR⟩
  let e0 : E n := stdOrthonormalBasis ℝ (E n) ⟨0, by simpa [finrank_euclideanSpace_fin] using hn⟩
  have he0 : ‖e0‖ = 1 := (stdOrthonormalBasis ℝ (E n)).orthonormal.1 _
  have hbig := hR ((max R 0 + 1) • e0) (Set.mem_univ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [le_max_right R 0]), he0, mul_one] at hbig
  linarith [le_max_left R 0]

private lemma ball_infDist_subset_open {n : ℕ} {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {x : E n} (hx : x ∈ Ω) :
    Metric.ball x (Metric.infDist x (frontier Ω)) ⊆ Ω := by
  intro w hw
  rw [Metric.mem_ball, dist_comm] at hw
  let d : ℝ := Metric.infDist x (frontier Ω)
  let γ : ℝ → E n := fun t => (1 - t) • x + t • w
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_no_fr : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ frontier Ω := by
    intro t ht hfr
    have hdist : dist x (γ t) = t * dist x w := by
      have hsub : γ t - x = t • (w - x) := by
        dsimp [γ]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, norm_sub_rev, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
        ← norm_sub_rev, ← dist_eq_norm]
    have hinf : Metric.infDist x (frontier Ω) ≤ dist x (γ t) :=
      Metric.infDist_le_dist_of_mem hfr
    have hmul_le : t * dist x w ≤ dist x w :=
      mul_le_of_le_one_left dist_nonneg ht.2
    linarith
  have hsub_union : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' Ω ∪ γ ⁻¹' (closure Ω)ᶜ := by
    intro t ht
    by_cases hmem : γ t ∈ Ω
    · exact Or.inl hmem
    · right
      intro hcl
      have hfr : γ t ∈ frontier Ω := ⟨hcl, by simpa [hΩ_open.interior_eq] using hmem⟩
      exact hγ_no_fr t ht hfr
  have hdisj : Disjoint (γ ⁻¹' Ω) (γ ⁻¹' (closure Ω)ᶜ) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact ht2 (subset_closure ht1)
  have h0 : (0 : ℝ) ∈ γ ⁻¹' Ω := by simpa [γ] using hx
  have hconn : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' Ω :=
    isPreconnected_Icc.subset_left_of_subset_union
      (hΩ_open.preimage hγ_cont) (isClosed_closure.isOpen_compl.preimage hγ_cont)
      hdisj hsub_union ⟨0, Set.left_mem_Icc.mpr zero_le_one, h0⟩
  simpa [γ] using hconn (Set.right_mem_Icc.mpr zero_le_one)

private lemma disjoint_balls_collinear {n : ℕ} {a b y : E n} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hdisj : Disjoint (Metric.ball a R₁) (Metric.ball b R₂))
    (ha : dist a y = R₁) (hb : dist b y = R₂) :
    R₂ • (a - y) = R₁ • (y - b) := by
  have hdist_ge : R₁ + R₂ ≤ dist a b := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := R₁ / (R₁ + R₂)
    let w : E n := (1 - t) • a + t • b
    have hwa : w - a = t • (b - a) := by
      dsimp [w]; rw [sub_smul, one_smul, smul_sub]; abel
    have hwb : w - b = -((1 - t) • (b - a)) := by
      dsimp [w]; rw [sub_smul, one_smul, smul_sub]; module
    have ht_pos : 0 < t := div_pos hR₁ (add_pos hR₁ hR₂)
    have h1t : 1 - t = R₂ / (R₁ + R₂) := by
      dsimp [t]; field_simp; ring
    have h1t_pos : 0 < 1 - t := by rw [h1t]; exact div_pos hR₂ (add_pos hR₁ hR₂)
    have hwa_mem : w ∈ Metric.ball a R₁ := by
      rw [Metric.mem_ball, dist_eq_norm, hwa, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt ht_pos), ← dist_eq_norm, dist_comm]
      dsimp [t]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (add_pos hR₁ hR₂)).mpr (mul_lt_mul_of_pos_left hlt hR₁)
    have hwb_mem : w ∈ Metric.ball b R₂ := by
      rw [Metric.mem_ball, dist_eq_norm, hwb, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt h1t_pos), ← dist_eq_norm, dist_comm, h1t]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (add_pos hR₁ hR₂)).mpr (mul_lt_mul_of_pos_left hlt hR₂)
    exact Set.disjoint_left.mp hdisj hwa_mem hwb_mem
  have hyb : dist y b = R₂ := by rw [dist_comm, hb]
  have hdist_le : dist a b ≤ R₁ + R₂ := by
    calc dist a b ≤ dist a y + dist y b := dist_triangle a y b
    _ = R₁ + R₂ := by rw [ha, hyb]
  have hdist_eq : dist a b = R₁ + R₂ := le_antisymm hdist_le hdist_ge
  have hnorm_sum : ‖(a - y) + (y - b)‖ = ‖a - y‖ + ‖y - b‖ := by
    have h1 : (a - y) + (y - b) = a - b := by abel
    rw [h1, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ha, hyb, hdist_eq]
  have hsq : ‖(a - y) + (y - b)‖ ^ 2 = (‖a - y‖ + ‖y - b‖) ^ 2 := by rw [hnorm_sum]
  rw [norm_add_sq_real, add_sq] at hsq
  have hinner : ⟪a - y, y - b⟫_ℝ = R₁ * R₂ := by
    have ha' : ‖a - y‖ = R₁ := by rw [← dist_eq_norm]; exact ha
    have hb' : ‖y - b‖ = R₂ := by rw [← dist_eq_norm, dist_comm]; exact hb
    rw [ha', hb'] at hsq
    linarith
  have hdiff_sq : ‖R₂ • (a - y) - R₁ • (y - b)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hR₂, abs_of_pos hR₁, real_inner_smul_left, real_inner_smul_right, hinner]
    have ha' : ‖a - y‖ = R₁ := by rw [← dist_eq_norm]; exact ha
    have hb' : ‖y - b‖ = R₂ := by rw [← dist_eq_norm, dist_comm]; exact hb
    rw [ha', hb']
    ring
  have hzero : ‖R₂ • (a - y) - R₁ • (y - b)‖ = 0 := by
    nlinarith [norm_nonneg (R₂ • (a - y) - R₁ • (y - b))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma ball_barrier_bound {n : ℕ} (hn : 0 < n) {Ω : Set (E n)}
    (_hΩ_open : IsOpen Ω) {u : E n → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hu_nonneg : ∀ w ∈ closure Ω, 0 ≤ u w)
    {K r : ℝ} (hK : 0 < K) (_hr : 0 < r)
    (hu_lap : ∀ w ∈ Ω, Laplacian.laplacian u w = -K)
    (z : E n) (hz_sub : Metric.ball z r ⊆ Ω) :
    ∀ x ∈ Metric.ball z r, (K / (4 * (n : ℝ))) * (r ^ 2 - ‖x - z‖ ^ 2) ≤ u x := by
  let c : ℝ := K / (4 * (n : ℝ))
  let v : E n → ℝ := barrier z r c
  have hB_open : IsOpen (Metric.ball z r) := Metric.isOpen_ball
  have hB_bdd : Bornology.IsBounded (Metric.ball z r) := Metric.isBounded_ball
  have hcl_sub : closure (Metric.ball z r) ⊆ closure Ω := closure_mono hz_sub
  have hw_cont : ContinuousOn (u - v) (closure (Metric.ball z r)) :=
    (hu_cont.mono hcl_sub).sub (contDiff_barrier z r c).continuous.continuousOn
  have hw_c2 : ContDiffOn ℝ 2 (u - v) (Metric.ball z r) :=
    (hu_c2.mono hz_sub).sub (contDiff_barrier z r c).contDiffOn
  have hw_bdry : ∀ y ∈ frontier (Metric.ball z r), 0 ≤ (u - v) y := by
    intro y hy
    have hdist : dist y z = r := by
      have hy_cl : y ∈ Metric.closedBall z r :=
        Metric.closure_ball_subset_closedBall hy.1
      have hy_not : y ∉ Metric.ball z r := by
        simpa [frontier, hB_open.interior_eq] using hy.2
      rw [Metric.mem_closedBall] at hy_cl
      rw [Metric.mem_ball, not_lt] at hy_not
      exact le_antisymm hy_cl hy_not
    have hv0 : v y = 0 := by
      dsimp [v, barrier]
      rw [← dist_eq_norm, hdist, sub_self, mul_zero]
    have hu0 : 0 ≤ u y := hu_nonneg y (hcl_sub hy.1)
    simp only [Pi.sub_apply, hv0, sub_zero]
    exact hu0
  have hw_lap : ∀ y ∈ Metric.ball z r, Laplacian.laplacian (u - v) y < 0 := by
    intro y hy
    rw [laplacian_sub_at hB_open hy (hu_c2.mono hz_sub) (contDiff_barrier z r c).contDiffOn,
      hu_lap y (hz_sub hy)]
    change -K - Laplacian.laplacian (barrier z r c) y < 0
    rw [laplacian_barrier]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hval : -2 * (n : ℝ) * c = -(K / 2) := by
      dsimp [c]
      field_simp
      ring
    rw [hval]
    linarith
  have hmin := min_principle hB_open hB_bdd hw_cont hw_c2 hw_bdry hw_lap
  intro x hx
  have h0 := hmin x (subset_closure hx)
  simpa [Pi.sub_apply, v, barrier, c] using sub_nonneg.mp h0

end OMA.S_mo_231663_Proof

theorem OMA.solution : type_of% @OMA.S_mo_231663.main := by
  intro n hn Ω K r hK hr hΩ_open hΩ_bdd hball u hu_cont hu_c2 hu_bdry hu_lap
  by_cases hΩ_ne : Ω.Nonempty
  · have hfr_ne := OMA.S_mo_231663_Proof.frontier_nonempty_of_open_bounded hn hΩ_open hΩ_bdd hΩ_ne
    have hu_nonneg : ∀ w ∈ closure Ω, 0 ≤ u w :=
      OMA.S_mo_231663_Proof.min_principle hΩ_open hΩ_bdd hu_cont hu_c2
        (fun y hy => by rw [hu_bdry y hy])
        (fun y hy => by rw [hu_lap y hy]; linarith)
    rcases hfr_ne with ⟨y₀, hy₀⟩
    rcases hΩ_bdd.exists_norm_le with ⟨M₀, hM₀⟩
    let R₀ : ℝ := max (M₀ + ‖y₀‖) 0 + 1
    have hR₀ : 0 < R₀ := by
      dsimp [R₀]
      linarith [le_max_right (M₀ + ‖y₀‖) 0]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let α : ℝ := min (K * r / (4 * (n : ℝ))) (K * r ^ 2 / (4 * (n : ℝ) * R₀))
    have hα : 0 < α := lt_min (by positivity) (by positivity)
    refine ⟨α, hα, fun x hx => ?_⟩
    let d : ℝ := Metric.infDist x (frontier Ω)
    have hd_pos : 0 < d := by
      dsimp [d]
      rw [← isClosed_frontier.notMem_iff_infDist_pos ⟨y₀, hy₀⟩]
      intro hxfr
      have hnot : x ∉ Ω := by simpa [frontier, hΩ_open.interior_eq] using hxfr.2
      exact hnot hx
    have hd_le_R₀ : d ≤ R₀ := by
      calc d ≤ dist x y₀ := Metric.infDist_le_dist_of_mem hy₀
      _ ≤ ‖x‖ + ‖y₀‖ := dist_le_norm_add_norm x y₀
      _ ≤ M₀ + ‖y₀‖ := add_le_add (hM₀ x hx) le_rfl
      _ ≤ R₀ := by dsimp [R₀]; linarith [le_max_left (M₀ + ‖y₀‖) 0]
    have hball_x : Metric.ball x d ⊆ Ω :=
      OMA.S_mo_231663_Proof.ball_infDist_subset_open hΩ_open hx
    by_cases hdr : d < r
    · have hfr_cmp : IsCompact (frontier Ω) :=
        hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
      rcases hfr_cmp.exists_isMinOn ⟨y₀, hy₀⟩
          (continuous_const.dist continuous_id).continuousOn with ⟨y, hy_fr, hy_min⟩
      have hxy_eq : dist x y = d := by
        refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hy_fr)
        exact (Metric.le_infDist ⟨y₀, hy₀⟩).mpr fun w hw => hy_min hw
      rcases hball y hy_fr with ⟨⟨z, hzy, hz_sub⟩, ⟨z', hz'y, hz'_sub⟩⟩
      have hdisj1 : Disjoint (Metric.ball x d) (Metric.ball z' r) :=
        Set.disjoint_left.mpr fun w hw1 hw2 => hz'_sub hw2 (hball_x hw1)
      have hdisj2 : Disjoint (Metric.ball z r) (Metric.ball z' r) :=
        Set.disjoint_left.mpr fun w hw1 hw2 => hz'_sub hw2 (hz_sub hw1)
      have hcol1 := OMA.S_mo_231663_Proof.disjoint_balls_collinear hd_pos hr hdisj1 hxy_eq hz'y
      have hcol2 := OMA.S_mo_231663_Proof.disjoint_balls_collinear hr hr hdisj2 hzy hz'y
      have hz_eq : z - y = y - z' := smul_right_injective _ hr.ne' hcol2
      have hx_col : r • (x - y) = d • (z - y) := by rw [hcol1, hz_eq]
      have hxz_smul : x - z = (1 - d / r) • (y - z) := by
        apply smul_right_injective _ hr.ne'
        dsimp only
        have hlhs : r • (x - z) = r • (x - y) + r • (y - z) := by
          rw [← smul_add]
          congr 1
          abel
        rw [hlhs, hx_col, ← smul_assoc, smul_eq_mul]
        have hcoef : r * (1 - d / r) = r - d := by field_simp
        rw [hcoef]
        module
      have hxz_norm : ‖x - z‖ = r - d := by
        rw [hxz_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hdr.le hr.le)),
          ← dist_eq_norm, dist_comm, hzy]
        field_simp
      have hx_ball_z : x ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm, hxz_norm]
        linarith
      have hbound := OMA.S_mo_231663_Proof.ball_barrier_bound hn hΩ_open hu_cont hu_c2 hu_nonneg
        hK hr hu_lap z hz_sub x hx_ball_z
      rw [hxz_norm] at hbound
      have hineq : α * d ≤ (K / (4 * (n : ℝ))) * (r ^ 2 - (r - d) ^ 2) := by
        have h1 : α ≤ K * r / (4 * (n : ℝ)) := min_le_left _ _
        have h2 : K * r / (4 * (n : ℝ)) * d ≤ (K / (4 * (n : ℝ))) * (r ^ 2 - (r - d) ^ 2) := by
          have hr2 : r ^ 2 - (r - d) ^ 2 = d * (2 * r - d) := by ring
          rw [hr2]
          have hmul_eq : K * r / (4 * (n : ℝ)) * d = (K / (4 * (n : ℝ))) * (d * r) := by ring
          rw [hmul_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hd_pos.le)
            (by positivity)
        exact le_trans (mul_le_mul_of_nonneg_right h1 hd_pos.le) h2
      exact le_trans hineq hbound
    · have hrd : r ≤ d := le_of_not_gt hdr
      have hx_sub : Metric.ball x r ⊆ Ω := (Metric.ball_subset_ball hrd).trans hball_x
      have hbound := OMA.S_mo_231663_Proof.ball_barrier_bound hn hΩ_open hu_cont hu_c2 hu_nonneg
        hK hr hu_lap x hx_sub x (Metric.mem_ball_self hr)
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] at hbound
      have hineq : α * d ≤ (K / (4 * (n : ℝ))) * r ^ 2 := by
        have h1 : α ≤ K * r ^ 2 / (4 * (n : ℝ) * R₀) := min_le_right _ _
        have h2 : (K * r ^ 2 / (4 * (n : ℝ) * R₀)) * d ≤ (K / (4 * (n : ℝ))) * r ^ 2 := by
          rw [show K * r ^ 2 / (4 * (n : ℝ) * R₀) * d = ((K / (4 * (n : ℝ))) * r ^ 2) * (d / R₀)
            by ring]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one hR₀).mpr hd_le_R₀)
        exact le_trans (mul_le_mul_of_nonneg_right h1 hd_pos.le) h2
      exact le_trans hineq hbound
  · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hΩ_ne⟩
