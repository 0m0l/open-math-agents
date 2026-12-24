import OMAReductions.R_mo_309734_R1_H2_R1
import Mathlib

/-!
General position of the vertices of a fine fat triangulation with respect to a closed submanifold `M` of `ℝ^N`.

The vertices are placed one after the other along a well-order. At the scale `d` of the triangulation, `M` is within
`ε d` of an affine subspace `T` of dimension at most `n`. The new position of a vertex `v` keeps a distance `κ d` from
the affine subspaces spanned by `T` and the earlier vertices of each simplex at `v` that has at most `N - n` vertices.
These are proper subspaces, and their number is bounded in terms of `N` and `θ`, so `κ` depends only on `N`, `θ`, `δ`.
By induction on the number `k` of vertices, such a simplex keeps a distance `a^k d` from `M`.
-/

-- Credit: @nlhoahiep

open scoped Manifold ContDiff Topology
open Set Function Metric Geometry

/-- At a small scale, depending continuously on the place, a closed submanifold of `ℝ^N` is close to an affine
subspace of dimension at most `n`. -/
theorem exists_flat_scale {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (i : M → EuclideanSpace ℝ (Fin N)) (hi : ContMDiff (𝓡 n) (𝓡 N) ∞ i)
    (hic : Topology.IsClosedEmbedding i)
    (hid : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) i x)) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g ∧ (∀ x, 0 < g x) ∧
      ∀ p d, 0 < d → d ≤ g p → ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
        (q : EuclideanSpace ℝ (Fin N)), Module.finrank ℝ W ≤ n ∧
        ∀ m, dist (i m) p ≤ K * d → ∃ w ∈ W, ‖i m - q - w‖ ≤ ε * d := by
  classical
  let P : EuclideanSpace ℝ (Fin N) → ℝ → Prop := fun p d =>
    ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
        (q : EuclideanSpace ℝ (Fin N)), Module.finrank ℝ W ≤ n ∧
        ∀ m, dist (i m) p ≤ K * d → ∃ w ∈ W, ‖i m - q - w‖ ≤ ε * d
  have hempty : ∀ p d, (∀ m, ¬ dist (i m) p ≤ K * d) → P p d := fun p d h =>
    ⟨⊥, 0, by simp, fun m hm => absurd hm (h m)⟩
  suffices hloc : ∀ p₀, ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 p₀, ∀ d, 0 < d → d ≤ r → P p d by
    obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
      (t := fun p => {r : ℝ | 0 < r ∧ ∀ d, 0 < d → d ≤ r → P p d})
      (fun p => by
        refine OrdConnected.convex ⟨?_⟩
        rintro a ⟨ha, _⟩ b ⟨_, hb⟩ c hc
        exact ⟨ha.trans_le hc.1, fun d hd hdc => hb d hd (hdc.trans hc.2)⟩)
      (fun p₀ => by
        obtain ⟨r, hr, h⟩ := hloc p₀
        exact ⟨r, h.mono fun p hp => ⟨hr, hp⟩⟩)
    exact ⟨g, g.continuous, fun x => (hg x).1, fun p d hd hdg => (hg p).2 d hd hdg⟩
  intro p₀
  by_cases hp : p₀ ∈ range i
  swap
  · obtain ⟨s, hs, hsb⟩ := Metric.isOpen_iff.1 hic.isClosed_range.isOpen_compl p₀ hp
    refine ⟨s / (2 * K), by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds p₀ (half_pos hs)] with p hp d hd hdr
    refine hempty p d fun m hm => hsb (?_ : i m ∈ ball p₀ s) (mem_range_self m)
    have h1 : K * d ≤ s / 2 := by
      calc K * d ≤ K * (s / (2 * K)) := by gcongr
        _ = s / 2 := by field_simp
    have h2 := dist_triangle (i m) p p₀
    rw [mem_ball] at hp ⊢
    linarith
  obtain ⟨m₀, rfl⟩ := hp
  set c := chartAt (EuclideanSpace ℝ (Fin n)) m₀ with hc
  have hx₀ : m₀ ∈ c.source := mem_chart_source _ _
  have hu₀ : c m₀ ∈ c.target := c.map_source hx₀
  have hct : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target := contMDiffOn_chart_symm
  set ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun u => i (c.symm u) with hψ
  have hψs : ContDiffOn ℝ ∞ ψ c.target :=
    contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn hct)
  have hψx : ∀ x ∈ c.source, ψ (c x) = i x := fun x hx => congrArg i (c.left_inv hx)
  have hψinj : Injective (fderiv ℝ ψ (c m₀)) := by
    have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (c m₀) :=
      (hct.contMDiffAt (c.open_target.mem_nhds hu₀)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 n) (𝓡 N) i (c.symm (c m₀)) :=
      hi.mdifferentiableAt (by simp)
    have h3 : mfderiv (𝓡 n) (𝓡 N) ψ (c m₀)
        = (mfderiv (𝓡 n) (𝓡 N) i (c.symm (c m₀))).comp (mfderiv (𝓡 n) (𝓡 n) c.symm (c m₀)) :=
      mfderiv_comp (c m₀) h2 h1
    rw [← mfderiv_eq_fderiv, h3]
    exact (hid _).comp ((mdifferentiable_chart m₀).symm.mfderiv_injective hu₀)
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ ψ (c m₀) := ⟨_, rfl⟩
  have hstrict : HasStrictFDerivAt ψ A (c m₀) := by
    rw [hA]
    exact (hψs.contDiffAt (c.open_target.mem_nhds hu₀)).hasStrictFDerivAt (by simp)
  obtain ⟨k, hk, hkA⟩ := (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin N)).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (by rw [hA]; exact hψinj))
  have hk0 : (0 : ℝ) < k := hk
  have hkA' : ∀ u, ‖u‖ ≤ k * ‖A u‖ := fun u => by
    have := hkA.le_mul_dist u 0
    simpa using this
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ k * η ≤ 1 / 2 ∧ 4 * k * η * K ≤ ε := by
    refine ⟨min (1 / (2 * k)) (ε / (4 * k * K)), by positivity, ?_, ?_⟩
    · have e : (k : ℝ) * (1 / (2 * k)) = 1 / 2 := by field_simp
      refine le_of_le_of_eq ?_ e
      gcongr
      exact min_le_left _ _
    · have e : 4 * (k : ℝ) * (ε / (4 * k * K)) * K = ε := by field_simp
      refine le_of_le_of_eq ?_ e
      gcongr
      exact min_le_right _ _
  obtain ⟨s, hs, hsA⟩ := hstrict.approximates_deriv_on_nhds (c := ⟨η, hη.le⟩) (Or.inr hη)
  have hnhds : {m | m ∈ c.source ∧ c m ∈ s} ∈ 𝓝 m₀ :=
    Filter.inter_mem (c.open_source.mem_nhds hx₀) ((c.continuousAt hx₀) hs)
  rw [hic.isInducing.nhds_eq_comap, Filter.mem_comap] at hnhds
  obtain ⟨O, hO, hOs⟩ := hnhds
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨r / (2 * K), by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (i m₀) (half_pos hr)] with p hp d hd hdr
  have hmem : ∀ m, dist (i m) p ≤ K * d → m ∈ c.source ∧ c m ∈ s := by
    intro m hm
    refine hOs (hrO (?_ : i m ∈ ball (i m₀) r))
    have h1 : K * d ≤ r / 2 := by
      calc K * d ≤ K * (r / (2 * K)) := by gcongr
        _ = r / 2 := by field_simp
    have h2 := dist_triangle (i m) p (i m₀)
    rw [mem_ball] at hp ⊢
    linarith
  by_cases hm₁ : ∃ m₁, dist (i m₁) p ≤ K * d
  swap
  · exact hempty p d fun m hm => hm₁ ⟨m, hm⟩
  obtain ⟨m₁, hm₁⟩ := hm₁
  refine ⟨LinearMap.range (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)), i m₁,
    (LinearMap.finrank_range_le _).trans (by simp), fun m hm =>
    ⟨A (c m - c m₁), ⟨c m - c m₁, rfl⟩, ?_⟩⟩
  have h1 := hsA (c m) (hmem m hm).2 (c m₁) (hmem m₁ hm₁).2
  rw [hψx m (hmem m hm).1, hψx m₁ (hmem m₁ hm₁).1] at h1
  change ‖i m - i m₁ - A (c m - c m₁)‖ ≤ η * ‖c m - c m₁‖ at h1
  have h2 := hkA' (c m - c m₁)
  have h3 : ‖i m - i m₁‖ ≤ 2 * (K * d) := by
    rw [← dist_eq_norm]
    have := dist_triangle_right (i m) (i m₁) p
    linarith
  have h4 : ‖A (c m - c m₁)‖ ≤ ‖i m - i m₁‖ + ‖i m - i m₁ - A (c m - c m₁)‖ := by
    have := norm_sub_le (i m - i m₁) (i m - i m₁ - A (c m - c m₁))
    rwa [sub_sub_cancel] at this
  set X := ‖c m - c m₁‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have h5 : X ≤ k * (2 * (K * d) + η * X) := h2.trans (by gcongr; linarith)
  have h6 : X ≤ 4 * k * (K * d) := by nlinarith
  calc _ ≤ η * X := h1
    _ ≤ η * (4 * k * (K * d)) := by gcongr
    _ = 4 * k * η * K * d := by ring
    _ ≤ ε * d := by gcongr

/-- The number of top simplices of a fat triangulation around a vertex is bounded in terms of `N` and `θ`. -/
theorem star_bound (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℕ, ∀ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
      (∀ t ∈ L.faces, t.card = N + 1 →
        ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
          ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) →
      (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 → (∃ v ∈ t, v ∈ t') →
        θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤
          diam (t' : Set (EuclideanSpace ℝ (Fin N)))) →
      ∀ v, ∀ 𝒯 : Finset (Finset (EuclideanSpace ℝ (Fin N))),
        (∀ t ∈ 𝒯, t ∈ L.faces ∧ t.card = N + 1 ∧ v ∈ t) → 𝒯.card ≤ B := by
  classical
  obtain ⟨A, -, hAf, hAc⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
    (1 / θ)).finite_cover_balls (e := θ * θ / 2) (by positivity)
  refine ⟨hAf.toFinset.card + 1, fun L hfat hgr v 𝒯 h𝒯 => ?_⟩
  rcases 𝒯.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  obtain ⟨h0, h0c, h0v⟩ := h𝒯 t₀ ht₀
  rcases (diam_nonneg (s := (t₀ : Set (EuclideanSpace ℝ (Fin N))))).eq_or_lt with hD | hD
  · -- a top simplex of diameter `0` is a point
    have h1 : t₀.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      have := dist_le_diam_of_mem t₀.finite_toSet.isBounded ha hb
      rw [← hD] at this
      exact dist_le_zero.1 this
    have h2 : 𝒯.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      obtain ⟨_, hac, hav⟩ := h𝒯 a ha
      obtain ⟨_, hbc, hbv⟩ := h𝒯 b hb
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (show a.card = 1 by omega)
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 (show b.card = 1 by omega)
      rw [← Finset.mem_singleton.1 hav, ← Finset.mem_singleton.1 hbv]
    omega
  set D := diam (t₀ : Set (EuclideanSpace ℝ (Fin N))) with hDdef
  have hc : ∀ t : Finset (EuclideanSpace ℝ (Fin N)), ∃ c, t ∈ 𝒯 →
      closedBall c (θ * θ * D) ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro t
    by_cases ht : t ∈ 𝒯
    · obtain ⟨h1, h2, h3⟩ := h𝒯 t ht
      obtain ⟨c, hc⟩ := hfat t h1 h2
      refine ⟨c, fun _ => (closedBall_subset_closedBall ?_).trans hc⟩
      have := hgr t₀ h0 t h1 h0c h2 ⟨v, h0v, h3⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this hθ.le
    · exact ⟨0, fun h => absurd h ht⟩
  choose c hc using hc
  have hrad : 0 < θ * θ * D := by positivity
  -- the centres are separated
  have hsep : ∀ t ∈ 𝒯, ∀ t' ∈ 𝒯, dist (c t) (c t') < θ * θ * D → t = t' := by
    intro t ht t' ht' hlt
    obtain ⟨h1, h2, -⟩ := h𝒯 t ht
    obtain ⟨h1', h2', -⟩ := h𝒯 t' ht'
    have hne : (interior (convexHull ℝ (((t ∩ t' : Finset _)) :
        Set (EuclideanSpace ℝ (Fin N))))).Nonempty := by
      refine ⟨c t', mem_interior.2 ⟨ball (c t) (θ * θ * D) ∩ ball (c t') (θ * θ * D), ?_,
        isOpen_ball.inter isOpen_ball, ?_, mem_ball_self hrad⟩⟩
      · rw [Finset.coe_inter]
        exact fun x hx => L.inter_subset_convexHull h1 h1'
          ⟨hc t ht (ball_subset_closedBall hx.1), hc t' ht' (ball_subset_closedBall hx.2)⟩
      · rw [mem_ball, dist_comm]; exact hlt
    have htop := interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hne
    have hind : AffineIndependent ℝ ((↑) : (t ∩ t' : Finset _) → EuclideanSpace ℝ (Fin N)) :=
      (L.indep h1).mono (Finset.coe_subset.2 Finset.inter_subset_left)
    have hcard := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.1
      (by rw [Subtype.range_coe_subtype]; exact htop)
    simp only [Fintype.card_coe, finrank_euclideanSpace, Fintype.card_fin] at hcard
    have e1 : t ∩ t' = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have e2 : t ∩ t' = t' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact e1.symm.trans e2
  -- rescale and compare with a finite net
  have hnet : ∀ t : Finset (EuclideanSpace ℝ (Fin N)), ∃ a, t ∈ 𝒯 →
      a ∈ A ∧ dist (D⁻¹ • (c t - v)) a < θ * θ / 2 := by
    intro t
    by_cases ht : t ∈ 𝒯
    · obtain ⟨h1, h2, h3⟩ := h𝒯 t ht
      have h4 : dist (c t) v ≤ diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
        rw [← convexHull_diam]
        exact dist_le_diam_of_mem (isBounded_convexHull.2 t.finite_toSet.isBounded)
          (hc t ht (mem_closedBall_self hrad.le)) (subset_convexHull ℝ _ h3)
      have h5 := hgr t h1 t₀ h0 h2 h0c ⟨v, h3, h0v⟩
      have h6 : D⁻¹ • (c t - v) ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / θ) := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hD.le,
          ← dist_eq_norm, inv_mul_le_iff₀ hD, mul_one_div, le_div_iff₀ hθ]
        calc _ ≤ diam (t : Set (EuclideanSpace ℝ (Fin N))) * θ := by gcongr
          _ ≤ D := by rw [mul_comm]; exact h5
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hAc h6)
      exact ⟨a, fun _ => ⟨ha, hxa⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose a ha using hnet
  refine (Finset.card_le_card_of_injOn a (fun t ht => hAf.mem_toFinset.2 (ha t ht).1) ?_).trans
    (Nat.le_succ _)
  intro t ht t' ht' haa
  refine hsep t ht t' ht' ?_
  have h1 := (ha t ht).2
  have h2 := (ha t' ht').2
  rw [← haa] at h2
  have h3 := dist_triangle_right (D⁻¹ • (c t - v)) (D⁻¹ • (c t' - v)) (a t)
  have h4 : dist (D⁻¹ • (c t - v)) (D⁻¹ • (c t' - v)) = D⁻¹ * dist (c t) (c t') := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hD.le]
  rw [h4] at h3
  have h5 : D⁻¹ * dist (c t) (c t') < θ * θ := by linarith
  rwa [inv_mul_lt_iff₀ hD, mul_comm] at h5

/-- A point can be moved by at most `r` away from finitely many hyperplanes, by an amount that depends only on
their number. -/
theorem avoid_hyperplanes {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Finset ι) (q : V) (u : ι → V) (hu : ∀ j ∈ S, ‖u j‖ = 1) (x : V) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x', dist x' x + r / 4 ^ S.card ≤ r ∧ ∀ y, dist y x' ≤ r / 4 ^ S.card →
      ∀ j ∈ S, r / 4 ^ S.card ≤ |inner ℝ (y - q) (u j)| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp⟩
  | insert j S hj ih =>
    obtain ⟨x', h1, h2⟩ := ih fun k hk => hu k (Finset.mem_insert_of_mem hk)
    have huj := hu j (Finset.mem_insert_self _ _)
    set R := r / 4 ^ S.card with hR
    have hR0 : 0 ≤ R := by positivity
    have hR' : r / 4 ^ (insert j S).card = R / 4 := by
      rw [Finset.card_insert_of_notMem hj, pow_succ, ← div_div]
    rw [hR']
    obtain ⟨σ, hσ, hσa⟩ : ∃ σ : ℝ, |σ| = R / 2 ∧ R / 2 ≤ |inner ℝ (x' - q) (u j) + σ| := by
      rcases le_total 0 (inner ℝ (x' - q) (u j) : ℝ) with h | h
      · refine ⟨R / 2, abs_of_nonneg (by positivity), ?_⟩
        rw [abs_of_nonneg (by positivity)]; linarith
      · refine ⟨-(R / 2), by rw [abs_neg, abs_of_nonneg (by positivity)], ?_⟩
        rw [abs_of_nonpos (by linarith)]; linarith
    have hd : dist (x' + σ • u j) x' = R / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, huj, mul_one, Real.norm_eq_abs, hσ]
    refine ⟨x' + σ • u j, ?_, fun y hy k hk => ?_⟩
    · have := dist_triangle (x' + σ • u j) x' x
      linarith
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · have h3 : inner ℝ (y - q) (u k) = inner ℝ (y - (x' + σ • u k)) (u k)
            + (inner ℝ (x' - q) (u k) + σ) := by
          have : y - q = (y - (x' + σ • u k)) + ((x' - q) + σ • u k) := by abel
          rw [this, inner_add_left, inner_add_left (x' - q), real_inner_smul_left,
            real_inner_self_eq_norm_sq, huj]
          ring
        have h4 : |inner ℝ (y - (x' + σ • u k)) (u k)| ≤ R / 4 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [huj, mul_one, ← dist_eq_norm]
          exact hy
        rw [h3]
        have h5 := abs_sub_abs_le_abs_sub (inner ℝ (x' - q) (u k) + σ)
          (-(inner ℝ (y - (x' + σ • u k)) (u k)))
        rw [abs_neg, sub_neg_eq_add, add_comm (inner ℝ (x' - q) (u k) + σ)] at h5
        linarith
      · have h3 := dist_triangle y (x' + σ • u j) x'
        have h4 := h2 y (by linarith) k hk
        linarith

/-- Recursion on a well-order, stated for a property of the new value and of the earlier values. -/
theorem exists_recursive {V : Type*} [Zero V] [LinearOrder V] [WellFoundedLT V]
    (P : V → (V → V) → V → Prop) (h : ∀ v f, ∃ y, P v f y) :
    ∃ f : V → V, ∀ v, P v (fun w => if w < v then f w else 0) (f v) := by
  classical
  choose F hF using h
  let f : V → V := (wellFounded_lt (α := V)).fix
    fun v ih => F v fun w => if hw : w < v then ih w hw else 0
  refine ⟨f, fun v => ?_⟩
  have h1 : f v = F v fun w => if w < v then f w else 0 := by
    have := (wellFounded_lt (α := V)).fix_eq
      (fun v ih => F v fun w => if hw : w < v then ih w hw else 0) v
    refine this.trans ?_
    congr 1
  rw [h1]
  exact hF _ _

/-- The vertices can be placed one after the other so that each avoids the subspaces spanned by the earlier
neighbours and a given subspace of dimension at most `n`. -/
theorem placement {n C : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (S : V → Finset (Finset V)) (hS : ∀ v, (S v).card ≤ C)
    (W : V → Submodule ℝ V) (hW : ∀ v, Module.finrank ℝ (W v) ≤ n) (q : V → V) (r : V → ℝ)
    (hr : ∀ v, 0 ≤ r v) :
    ∃ f : V → V, (∀ v, dist (f v) v ≤ r v) ∧
      ∀ s : Finset V, s.Nonempty → s.card + n ≤ Module.finrank ℝ V → ∃ v ∈ s,
        ∀ s' : Finset V, (s' : Set V) = (s : Set V) \ {v} → s' ∈ S v →
        ∀ z ∈ W v ⊔ Submodule.span ℝ ((fun w => f w - q v) '' (s' : Set V)),
          r v / 4 ^ C ≤ ‖f v - q v - z‖ := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT V
  obtain ⟨f, hf⟩ := exists_recursive (V := V) (fun v f₀ y => dist y v ≤ r v ∧
    ∀ s' ∈ S v, s'.card + n < Module.finrank ℝ V →
      ∀ z ∈ W v ⊔ Submodule.span ℝ ((fun w => f₀ w - q v) '' (s' : Set V)),
        r v / 4 ^ C ≤ ‖y - q v - z‖) (by
    intro v f₀
    have hnormal : ∀ s' : Finset V, ∃ u : V, s'.card + n < Module.finrank ℝ V → ‖u‖ = 1 ∧
        ∀ z ∈ W v ⊔ Submodule.span ℝ ((fun w => f₀ w - q v) '' (s' : Set V)), inner ℝ z u = (0 : ℝ) := by
      intro s'
      by_cases hs' : s'.card + n < Module.finrank ℝ V
      swap
      · exact ⟨0, fun h => absurd h hs'⟩
      set Z := W v ⊔ Submodule.span ℝ ((fun w => f₀ w - q v) '' (s' : Set V)) with hZ
      have h1 : Module.finrank ℝ Z < Module.finrank ℝ V := by
        have h2 := Submodule.finrank_add_le_finrank_add_finrank (W v)
          (Submodule.span ℝ ((fun w => f₀ w - q v) '' (s' : Set V)))
        have h3 : Module.finrank ℝ (Submodule.span ℝ ((fun w => f₀ w - q v) '' (s' : Set V)))
            ≤ s'.card := by
          rw [← Finset.coe_image]
          exact (finrank_span_finset_le_card _).trans Finset.card_image_le
        have := hW v
        rw [← hZ] at h2
        omega
      have h4 : Zᗮ ≠ ⊥ := fun h => by
        rw [Submodule.orthogonal_eq_bot_iff] at h
        rw [h, finrank_top] at h1
        exact lt_irrefl _ h1
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
      refine ⟨‖u‖⁻¹ • u, fun _ => ⟨?_, fun z hz => ?_⟩⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
      · rw [real_inner_smul_right, (Submodule.mem_orthogonal Z u).1 hu z hz, mul_zero]
    choose u hu using hnormal
    obtain ⟨y, hy1, hy2⟩ := avoid_hyperplanes
      ((S v).filter fun s' => s'.card + n < Module.finrank ℝ V) (q v) u
      (fun j hj => (hu j (Finset.mem_filter.1 hj).2).1) v (hr v)
    have hpos : 0 ≤ r v / 4 ^ ((S v).filter fun s' => s'.card + n < Module.finrank ℝ V).card :=
      div_nonneg (hr v) (by positivity)
    refine ⟨y, by linarith, fun s' hs' hc z hz => ?_⟩
    have h1 := hy2 y (by rw [dist_self]; exact hpos) s' (Finset.mem_filter.2 ⟨hs', hc⟩)
    have h2 : r v / 4 ^ C ≤
        r v / 4 ^ ((S v).filter fun s' => s'.card + n < Module.finrank ℝ V).card := by
      refine div_le_div_of_nonneg_left (hr v) (by positivity) ?_
      exact pow_le_pow_right₀ (by norm_num) ((Finset.card_filter_le _ _).trans (hS v))
    have h3 : inner ℝ (y - q v) (u s') = inner ℝ (y - q v - z) (u s') := by
      rw [inner_sub_left _ z, (hu s' hc).2 z hz, sub_zero]
    have h4 := abs_real_inner_le_norm (y - q v - z) (u s')
    rw [(hu s' hc).1, mul_one, ← h3] at h4
    exact h2.trans (h1.trans h4))
  refine ⟨f, fun v => (hf v).1, fun s hs hc => ⟨s.max' hs, s.max'_mem hs, ?_⟩⟩
  intro s' he hs' z hz
  have he' : s' = s.erase (s.max' hs) := Finset.coe_injective (by rw [he, Finset.coe_erase])
  refine (hf (s.max' hs)).2 s' hs' ?_ z ?_
  · have h1 := Finset.card_erase_lt_of_mem (s.max'_mem hs)
    rw [he']; omega
  · convert hz using 3
    refine image_congr fun w hw => ?_
    have : w < s.max' hs := s.lt_max'_of_mem_erase_max' hs (he' ▸ hw)
    simp [this]

/-- The estimate that carries the induction on the number of vertices of a simplex. -/
theorem cone_estimate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Z : Submodule ℝ V) (x y v q p w : V) {l d D ρ ρ' κ θ ε : ℝ} (hl : 0 ≤ l) (hd : 0 < d)
    (hx : x = y + l • (v - y)) (hy : y - q ∈ Z) (hw : w ∈ Z) (hp : ‖p - q - w‖ ≤ ε * D)
    (hv : ∀ z ∈ Z, κ * D ≤ ‖v - q - z‖) (hvy : ‖v - y‖ ≤ 4 * d) (hyp : ρ' * d ≤ dist y p)
    (h1 : θ * d ≤ D) (h2 : θ * D ≤ d) (hθ : 0 < θ) (hε : 0 ≤ ε) (hκ : 0 < κ) (hρ' : 0 < ρ')
    (hρ : ρ ≤ ρ' / 2) (hsmall : ρ + ε / θ ≤ ρ' * κ * θ / 16) : ρ * d ≤ dist x p := by
  by_contra! hlt
  have hl8 : ρ' / 8 ≤ l := by
    have h3 := dist_triangle_left y p x
    have h4 : dist x y = l * ‖v - y‖ := by
      rw [dist_eq_norm, hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl]
    have h5 : l * ‖v - y‖ ≤ l * (4 * d) := by gcongr
    have h6 : ρ * d ≤ ρ' / 2 * d := by gcongr
    have h7 : ρ' / 8 * d ≤ l * d := by linarith
    exact le_of_mul_le_mul_right h7 hd
  have hl0 : 0 < l := by linarith
  have hz : l⁻¹ • (w - (1 - l) • (y - q)) ∈ Z :=
    Z.smul_mem _ (Z.sub_mem hw (Z.smul_mem _ hy))
  have h3 := hv _ hz
  have h4 : l • (v - q - l⁻¹ • (w - (1 - l) • (y - q))) = (x - p) + (p - q - w) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul, hx]
    module
  have h5 : l * (κ * D) ≤ ρ * d + ε * D := by
    calc l * (κ * D) ≤ l * ‖v - q - l⁻¹ • (w - (1 - l) • (y - q))‖ := by gcongr
      _ = ‖(x - p) + (p - q - w)‖ := by rw [← h4, norm_smul, Real.norm_of_nonneg hl]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by rw [← dist_eq_norm]; exact hlt.le) hp)
  have h6 : ε * D ≤ ε / θ * d := by
    calc ε * D = ε / θ * (θ * D) := by field_simp
      _ ≤ _ := by gcongr
  have h7 : ρ' / 8 * (κ * (θ * d)) ≤ l * (κ * D) := by gcongr
  have h8 : (ρ + ε / θ) * d ≤ ρ' * κ * θ / 16 * d := by gcongr
  have h9 : 0 < ρ' * κ * θ * d := by positivity
  linarith

theorem hull_sub_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Z : Submodule ℝ V) (q : V) (A : Set V) (h : ∀ a ∈ A, a - q ∈ Z) :
    ∀ y ∈ convexHull ℝ A, y - q ∈ Z := by
  have hc : Convex ℝ {y | y - q ∈ Z} := by
    intro x hx y hy a b _ _ hab
    have : a • x + b • y - q = a • (x - q) + b • (y - q) := by
      have hb : b = 1 - a := by linarith
      rw [hb]; module
    rw [mem_ofPred_eq, this]
    exact Z.add_mem (Z.smul_mem _ hx) (Z.smul_mem _ hy)
  exact fun y hy => convexHull_min (fun a ha => h a ha) hc hy

theorem general_position (n N : ℕ) (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (i : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 n) (𝓡 N) ∞ i →
    Topology.IsClosedEmbedding i → (∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) i x)) →
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g ∧ (∀ x, 0 < g x) ∧
    ∀ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) →
    (∀ x, ∃ O ∈ nhds x,
      {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) →
    (∀ t ∈ L.faces, t.card = N + 1 →
      ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
        ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 → (∃ v ∈ t, v ∈ t') →
      θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤
        diam (t' : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ x ∈ t,
      diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ g x) →
    ∃ f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
    ∀ t ∈ L.faces, t.card = N + 1 →
    (∀ v ∈ t, dist (f v) v ≤ δ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    ∀ s ⊆ t, s.Nonempty → s.card + n ≤ N →
    ∀ x ∈ convexHull ℝ (f '' (s : Set (EuclideanSpace ℝ (Fin N)))), ∀ m : M,
    ρ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ dist x (i m) := by
  classical
  obtain ⟨B, hB⟩ := star_bound N hθ
  -- the constants
  set C : ℕ := B * 2 ^ (N + 1) with hC
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = θ * min δ 1 / 4 ^ C := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ κ * θ / 32 ∧ a ≤ 1 / 2 :=
    ⟨min (κ * θ / 32) (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have ha3 : a ≤ 1 := by linarith
  refine ⟨a ^ N, by positivity, ?_⟩
  intro M _ _ _ i hi hic hid
  obtain ⟨g, hgc, hgp, hg⟩ := exists_flat_scale i hi hic hid (K := 3 / θ) (ε := θ * a ^ (N + 1))
    (by positivity) (by positivity)
  refine ⟨g, hgc, hgp, fun L hpure hlf hfat hgr hmesh => ?_⟩
  -- the finite sets of neighbours
  have hstar : ∀ v, ∃ S : Finset (Finset (EuclideanSpace ℝ (Fin N))), S.card ≤ C ∧
      ∀ s ∈ L.faces, v ∈ s → s.erase v ∈ S := by
    intro v
    obtain ⟨O, hO, hfin⟩ := hlf v
    have hfin' : {t | t ∈ L.faces ∧ t.card = N + 1 ∧ v ∈ t}.Finite :=
      hfin.subset fun t ht => ⟨ht.1, v, subset_convexHull ℝ _ ht.2.2, mem_of_mem_nhds hO⟩
    refine ⟨hfin'.toFinset.biUnion Finset.powerset, ?_, fun s hs hv => ?_⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ (2 ^ (N + 1)) fun t ht => ?_).trans ?_
      · rw [Finset.card_powerset, ((hfin'.mem_toFinset).1 ht).2.1]
      · exact Nat.mul_le_mul_right _ (hB L hfat hgr v _ fun t ht => (hfin'.mem_toFinset).1 ht)
    · obtain ⟨t, ht, hst, htc⟩ := hpure s hs
      exact Finset.mem_biUnion.2 ⟨t, hfin'.mem_toFinset.2 ⟨ht, htc, hst hv⟩,
        Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hst)⟩
  choose S hSC hS using hstar
  -- the scale at a vertex
  have hscale : ∀ v, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ L.faces, t.card = N + 1 → v ∈ t →
      θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ D ∧
      θ * D ≤ diam (t : Set (EuclideanSpace ℝ (Fin N))) ∧ D ≤ g v := by
    intro v
    by_cases hv : ∃ t ∈ L.faces, t.card = N + 1 ∧ v ∈ t
    · obtain ⟨t, ht, htc, hvt⟩ := hv
      exact ⟨diam (t : Set (EuclideanSpace ℝ (Fin N))), diam_nonneg, fun t' ht' htc' hvt' =>
        ⟨hgr t' ht' t ht htc' htc ⟨v, hvt', hvt⟩, hgr t ht t' ht' htc htc' ⟨v, hvt, hvt'⟩,
          hmesh t ht htc v hvt⟩⟩
    · exact ⟨0, le_rfl, fun t ht htc hvt => absurd ⟨t, ht, htc, hvt⟩ hv⟩
  choose D hD0 hD using hscale
  have hflat : ∀ v, ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
      (q : EuclideanSpace ℝ (Fin N)), Module.finrank ℝ W ≤ n ∧ (0 < D v → D v ≤ g v →
        ∀ m, dist (i m) v ≤ 3 / θ * D v → ∃ w ∈ W, ‖i m - q - w‖ ≤ θ * a ^ (N + 1) * D v) := by
    intro v
    by_cases h : 0 < D v ∧ D v ≤ g v
    · obtain ⟨W, q, h1, h2⟩ := hg v (D v) h.1 h.2
      exact ⟨W, q, h1, fun _ _ => h2⟩
    · exact ⟨⊥, 0, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose W q hWn hWq using hflat
  obtain ⟨f, hf1, hf2⟩ := placement S hSC W hWn q (fun v => θ * min δ 1 * D v)
    (fun v => mul_nonneg (by positivity) (hD0 v))
  have hκD : ∀ v, θ * min δ 1 * D v / 4 ^ C = κ * D v := fun v => by rw [hκ]; ring
  have hmove : ∀ t ∈ L.faces, t.card = N + 1 → ∀ v ∈ t,
      dist (f v) v ≤ min δ 1 * diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro t ht htc v hv
    calc dist (f v) v ≤ θ * min δ 1 * D v := hf1 v
      _ = min δ 1 * (θ * D v) := by ring
      _ ≤ _ := by gcongr; exact (hD v t ht htc hv).2.1
  -- induction on the number of vertices
  have key : ∀ k, ∀ s ∈ L.faces, s.card = k → k + n ≤ N → ∀ t ∈ L.faces, t.card = N + 1 → s ⊆ t →
      ∀ x ∈ convexHull ℝ (f '' (s : Set (EuclideanSpace ℝ (Fin N)))), ∀ m : M,
        a ^ k * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ dist x (i m) := by
    intro k
    induction k with
    | zero =>
      intro s hs hc
      exact absurd (Finset.card_eq_zero.1 hc) (L.nonempty_of_mem_faces hs).ne_empty
    | succ k ih =>
      intro s hs hsc hkn t ht htc hst x hx m
      set d := diam (t : Set (EuclideanSpace ℝ (Fin N))) with hd
      rcases (diam_nonneg (s := (t : Set (EuclideanSpace ℝ (Fin N))))).eq_or_lt with h0 | hd0
      · rw [hd, ← h0, mul_zero]; exact dist_nonneg
      rw [← hd] at hd0
      by_contra! hlt
      obtain ⟨v, hv, hvZ⟩ := hf2 s (L.nonempty_of_mem_faces hs) (by simpa [hsc] using hkn)
      have hvt := hst hv
      obtain ⟨hD1, hD2, hD3⟩ := hD v t ht htc hvt
      rw [← hd] at hD1 hD2
      have hDv : 0 < D v := lt_of_lt_of_le (by positivity) hD1
      have hvZ' := hvZ (s.erase v) (Finset.coe_erase _ _) (hS v s hs hv)
      simp only [hκD] at hvZ'
      have hball : ∀ w ∈ s, dist (f w) v ≤ 2 * d := by
        intro w hw
        have h1 := hmove t ht htc w (hst hw)
        have h2 := dist_le_diam_of_mem t.finite_toSet.isBounded (hst hw) hvt
        have h3 := dist_triangle (f w) w v
        have h4 : min δ 1 * d ≤ 1 * d := by gcongr; exact min_le_right _ _
        linarith
      have hhull : ∀ A : Finset (EuclideanSpace ℝ (Fin N)), A ⊆ s →
          convexHull ℝ (f '' (A : Set (EuclideanSpace ℝ (Fin N)))) ⊆ closedBall v (2 * d) := by
        intro A hA
        refine convexHull_min ?_ (convex_closedBall _ _)
        rintro _ ⟨w, hw, rfl⟩
        exact hball w (hA hw)
      have hak : a ^ (k + 1) ≤ 1 := pow_le_one₀ ha0.le ha3
      have hm : dist (i m) v ≤ 3 / θ * D v := by
        have h1 := mem_closedBall.1 (hhull s Subset.rfl hx)
        have h2 := dist_triangle_left (i m) v x
        have h3 : a ^ (k + 1) * d ≤ 1 * d := by gcongr
        have h4 : 3 * d ≤ 3 / θ * D v := by
          calc 3 * d = 3 / θ * (θ * d) := by field_simp
            _ ≤ _ := by gcongr
        linarith
      obtain ⟨w, hwW, hwm⟩ := hWq v hDv hD3 m hm
      have hZw : w ∈ W v ⊔ Submodule.span ℝ ((fun w => f w - q v) ''
        ((s.erase v : Finset _) : Set (EuclideanSpace ℝ (Fin N)))) := Submodule.mem_sup_left hwW
      have hεa : θ * a ^ (N + 1) / θ = a ^ (N + 1) := by field_simp
      have haN : a ^ (N + 1) ≤ a ^ (k + 1) := pow_le_pow_of_le_one ha0.le ha3 (by omega)
      rcases (s.erase v).eq_empty_or_nonempty with he | hne
      · -- a single vertex
        have hs1 : s = {v} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩
          by_contra hwv
          have : w ∈ s.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
          rw [he] at this
          exact absurd this (Finset.notMem_empty _)
        rw [hs1, Finset.coe_singleton, image_singleton, convexHull_singleton, mem_singleton_iff] at hx
        have h1 := hvZ' w hZw
        have h2 : f v - q v - w = (x - i m) + (i m - q v - w) := by rw [hx]; abel
        have h3 := norm_add_le (x - i m) (i m - q v - w)
        rw [← h2, ← dist_eq_norm x (i m)] at h3
        have h4 : κ * (θ * d) ≤ κ * D v := by gcongr
        have h5 : θ * a ^ (N + 1) * D v ≤ a ^ (N + 1) * d := by
          calc _ = a ^ (N + 1) * (θ * D v) := by ring
            _ ≤ _ := by gcongr
        have h6 : a ^ (k + 1) ≤ a := by
          calc a ^ (k + 1) = a ^ k * a := pow_succ _ _
            _ ≤ 1 * a := by gcongr; exact pow_le_one₀ ha0.le ha3
            _ = a := one_mul a
        have h7 : a ^ (k + 1) * d ≤ κ * θ / 32 * d := by gcongr; linarith
        have h8 : a ^ (N + 1) * d ≤ κ * θ / 32 * d := by gcongr; linarith
        have h9 : 0 < κ * θ * d := by positivity
        linarith
      · have hsf : s.erase v ∈ L.faces := L.down_closed hs (Finset.erase_subset _ _) hne
        have hins : f '' (s : Set (EuclideanSpace ℝ (Fin N))) = insert (f v)
            (f '' ((s.erase v : Finset _) : Set (EuclideanSpace ℝ (Fin N)))) := by
          rw [← image_insert_eq, ← Finset.coe_insert, Finset.insert_erase hv]
        rw [hins, convexHull_insert ((Finset.coe_nonempty.2 hne).image f), mem_convexJoin] at hx
        obtain ⟨_, rfl, y, hy, hxy⟩ := hx
        rw [segment_symm, segment_eq_image'] at hxy
        obtain ⟨l, hl, hlx⟩ := hxy
        have hyim := ih (s.erase v) hsf (by rw [Finset.card_erase_of_mem hv, hsc]; rfl) (by omega)
          t ht htc ((Finset.erase_subset _ _).trans hst) y hy m
        rw [← hd] at hyim
        have hyZ : y - q v ∈ W v ⊔ Submodule.span ℝ ((fun w => f w - q v) ''
            ((s.erase v : Finset _) : Set (EuclideanSpace ℝ (Fin N)))) := by
          refine Submodule.mem_sup_right ?_
          refine hull_sub_mem _ (q v) _ ?_ y hy
          rintro _ ⟨w, hw, rfl⟩
          exact Submodule.subset_span ⟨w, hw, rfl⟩
        have hvy : ‖f v - y‖ ≤ 4 * d := by
          rw [← dist_eq_norm]
          have h1 := hball v hv
          have h2 := mem_closedBall.1 (hhull _ (Finset.erase_subset _ _) hy)
          have h3 := dist_triangle_right (f v) y v
          linarith
        refine absurd (cone_estimate _ x y (f v) (q v) (i m) w hl.1 hd0 hlx.symm hyZ hZw hwm hvZ' hvy
          hyim hD1 hD2 hθ (by positivity) hκ0 (by positivity) ?_ ?_) (not_le.2 hlt)
        · rw [pow_succ]
          have : 0 < a ^ k := by positivity
          nlinarith
        · rw [hεa]
          have h1 : a ^ (k + 1) ≤ a ^ k * (κ * θ / 32) := by rw [pow_succ]; gcongr
          linarith
  refine ⟨f, fun t ht htc => ⟨fun v hv => (hmove t ht htc v hv).trans (by
    gcongr; exact min_le_left _ _), fun s hst hs hsn x hx m => ?_⟩⟩
  refine le_trans ?_ (key s.card s (L.down_closed ht hst hs) rfl hsn t ht htc hst x hx m)
  gcongr ?_ * _
  exact pow_le_pow_of_le_one ha0.le ha3 (by omega)

theorem OMA.solution : OMA.R_mo_309734_R1_H2_R1.H3 := by
  intro n N θ δ hθ hδ
  obtain ⟨ρ, hρ, h⟩ := general_position n N θ δ hθ hδ
  refine ⟨ρ, hρ, ?_⟩
  intro M _ _ _ _ _ i hi hic hid
  obtain ⟨g, hg, hp, hL⟩ := h M i hi hic hid
  refine ⟨g, hg, hp, ?_⟩
  rintro L ⟨_, h2, h3, h4, h5⟩ h6
  exact hL L h2 h3 h4 h5 h6
