import OMAReductions.R_mo_309734_R1_H2_R1
import Mathlib

/-!
Moving the vertices of a fat triangulation of `ℝ^N` slightly gives a fat triangulation again.

Let `F` be the map that is affine on each simplex and equals `f` at the vertices. On a simplex of diameter `d` that
contains a ball of radius `θ d`, an affine map moving the vertices by at most `θ d / 2` differs from the identity by a
`1/2`-Lipschitz map. The simplices form a locally finite closed cover, so `F - id` is `1/2`-Lipschitz on `ℝ^N`, and `F`
is a homeomorphism. The new triangulation is the image of the old one under `F`.
-/

-- Credit: @nlhoahiep

open scoped Topology
open Set Function Metric Geometry

/-- A map that is `C`-Lipschitz on each member of a locally finite closed cover of a normed space
is `C`-Lipschitz (follow the segment between two points and bound the right slope). -/
theorem lipschitz_of_pieces {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ι → Set V) (hA : LocallyFinite A) (hcov : ⋃ i, A i = univ) (hcl : ∀ i, IsClosed (A i))
    (φ : V → V) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ‖φ x - φ y‖ ≤ C * ‖x - y‖) (x y : V) :
    ‖φ x - φ y‖ ≤ C * ‖x - y‖ := by
  have hφ : Continuous φ := by
    refine hA.continuous hcov hcl fun i => ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun a ha b hb => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    exact h i a ha b hb
  let γ : ℝ → V := fun s => y + s • (x - y)
  have hγ : Continuous γ := by fun_prop
  have hγs : ∀ s z, γ z - γ s = (z - s) • (x - y) := fun s z => by
    simp only [γ]; rw [sub_smul]; abel
  have key := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun s => ‖φ (γ s) - φ y‖) (a := 0) (b := 1) (B := fun s => C * ‖x - y‖ * s)
    (B' := fun _ => C * ‖x - y‖) (by fun_prop) (by simp [γ]) (by fun_prop)
    (fun s _ => by simpa using ((hasDerivAt_id s).const_mul (C * ‖x - y‖)).hasDerivWithinAt)
    ?_ (right_mem_Icc.2 zero_le_one)
  · simpa [γ] using key
  intro s _ r hr
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ z in 𝓝[>] s, γ z ∈ A i := by
    by_contra hno
    simp only [not_exists, Filter.not_frequently] at hno
    obtain ⟨O, hO, hfin⟩ := hA (γ s)
    have h1 : ∀ᶠ z in 𝓝[>] s, γ z ∈ O :=
      (hγ.tendsto s).mono_left nhdsWithin_le_nhds hO
    have h2 : ∀ᶠ z in 𝓝[>] s, ∀ i ∈ {i | (A i ∩ O).Nonempty}, γ z ∉ A i :=
      (Filter.eventually_all_finite hfin).2 fun i _ => hno i
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ (γ z) : γ z ∈ ⋃ i, A i)
    exact hz2 i ⟨_, hi, hz1⟩ hi
  have hs : γ s ∈ A i := (hcl i).mem_of_frequently_of_tendsto hi
    ((hγ.tendsto s).mono_left nhdsWithin_le_nhds)
  refine (hi.and_eventually self_mem_nhdsWithin).mono ?_
  rintro z ⟨hz, hsz⟩
  have hsz' : 0 < z - s := sub_pos.2 hsz
  refine lt_of_le_of_lt ?_ hr
  rw [slope_def_field, div_le_iff₀ hsz']
  have h1 := h i _ hz _ hs
  rw [hγs, norm_smul, Real.norm_of_nonneg hsz'.le] at h1
  have h2 := norm_sub_norm_le (φ (γ z) - φ y) (φ (γ s) - φ y)
  rw [sub_sub_sub_cancel_right] at h2
  calc _ ≤ _ := h2
    _ ≤ _ := h1
    _ = _ := by ring

/-- Values at the vertices of a top-dimensional simplex extend to an affine map. -/
theorem affine_extension {N : ℕ} (t : Finset (EuclideanSpace ℝ (Fin N)))
    (hind : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin N))) (hcard : t.card = N + 1)
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    ∃ g : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N), ∀ v ∈ t, g v = f v := by
  classical
  let b : AffineBasis t ℝ (EuclideanSpace ℝ (Fin N)) :=
    ⟨(↑), hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hcard])⟩
  let k : t → EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N) := fun i =>
    (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin N)) (f i)).toAffineMap.comp (b.coord i)
  have hk : ∀ i x, k i x = b.coord i x • f i := fun i x => rfl
  have hsum : ∀ (s : Finset t) x, (∑ i ∈ s, k i) x = ∑ i ∈ s, k i x := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  refine ⟨∑ i, k i, fun v hv => ?_⟩
  rw [hsum, Finset.sum_eq_single (⟨v, hv⟩ : t)]
  · rw [hk]
    have : b.coord ⟨v, hv⟩ v = 1 := b.coord_apply_eq ⟨v, hv⟩
    rw [this, one_smul]
  · intro i _ hi
    have : b.coord i v = 0 := b.coord_apply_ne (j := ⟨v, hv⟩) hi
    rw [hk, this, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An affine map that moves the vertices of a fat simplex slightly is close to the identity. -/
theorem affine_near_id {N : ℕ} (t : Finset (EuclideanSpace ℝ (Fin N))) (hcard : t.card = N + 1)
    {θ : ℝ} (hθ : 0 < θ) (c : EuclideanSpace ℝ (Fin N))
    (hfat : closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ⊆
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))))
    (g : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))
    (hg : ∀ v ∈ t, dist (g v) v ≤ θ / 2 * diam (t : Set (EuclideanSpace ℝ (Fin N))))
    (x y : EuclideanSpace ℝ (Fin N)) : ‖(g x - x) - (g y - y)‖ ≤ 1 / 2 * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set D := diam (t : Set (EuclideanSpace ℝ (Fin N))) with hD
  have hD0 : 0 < D := by
    refine lt_of_le_of_ne diam_nonneg fun h0 => hxy ?_
    have h1 : t.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      have := dist_le_diam_of_mem t.finite_toSet.isBounded ha hb
      rw [← hD, ← h0] at this
      exact dist_le_zero.1 this
    have h2 : N = 0 := by omega
    subst h2
    exact Subsingleton.elim x y
  let ψ : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N) := g - AffineMap.id ℝ _
  have hψ : ∀ z, ψ z = g z - z := fun z => rfl
  have hhull : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ⊆ ψ ⁻¹' closedBall 0 (θ / 2 * D) := by
    refine convexHull_min (fun v hv => ?_) ((convex_closedBall _ _).affine_preimage ψ)
    rw [mem_preimage, mem_closedBall_zero_iff, hψ, ← dist_eq_norm]
    exact hg v hv
  have hu : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set a : ℝ := θ * D / ‖x - y‖ with ha
  have ha0 : 0 < a := by positivity
  have hau : a * ‖x - y‖ = θ * D := by rw [ha]; field_simp
  have h1 : c + a • (x - y) ∈ closedBall c (θ * D) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha0.le, hau]
  have h2 : c - a • (x - y) ∈ closedBall c (θ * D) := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ha0.le, hau]
  have h3 := mem_closedBall_zero_iff.1 (hhull (hfat h1))
  have h4 := mem_closedBall_zero_iff.1 (hhull (hfat h2))
  have h5 : ψ (c + a • (x - y)) - ψ (c - a • (x - y)) = (2 * a) • (ψ x - ψ y) := by
    have e1 := ψ.linearMap_vsub (c + a • (x - y)) (c - a • (x - y))
    have e2 := ψ.linearMap_vsub x y
    simp only [vsub_eq_sub] at e1 e2
    rw [← e1, ← e2, ← map_smul]
    congr 1
    rw [mul_smul, two_smul]
    abel
  have h6 := (norm_sub_le _ _).trans (add_le_add h3 h4)
  rw [h5, norm_smul, Real.norm_of_nonneg (by positivity)] at h6
  rw [← hψ, ← hψ]
  have h7 : 2 * a * ‖ψ x - ψ y‖ ≤ 2 * a * (1 / 2 * ‖x - y‖) := by
    calc _ ≤ _ := h6
      _ = a * ‖x - y‖ := by rw [hau]; ring
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- A finite subset of the image of a finite set is the image of a subset. -/
theorem subset_image_eq {V : Type*} (f : V → V) (s b : Finset V) (h : (b : Set V) ⊆ f '' s) :
    ∃ u ⊆ s, (b : Set V) = f '' u := by
  classical
  refine ⟨s.filter fun v => f v ∈ b, Finset.filter_subset _ _, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨v, hv, rfl⟩ := h hy
    exact ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hv, hy⟩), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2

theorem stability (N : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (hsp : L.space = univ)
    (hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1)
    (hlf : ∀ x, ∃ O ∈ nhds x,
      {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite)
    (hfat : ∀ t ∈ L.faces, t.card = N + 1 →
      ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
        ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))))
    (hgr : ∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 →
      (∃ v ∈ t, v ∈ t') →
      θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N))))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hf : ∀ t ∈ L.faces, t.card = N + 1 → ∀ v ∈ t,
      dist (f v) v ≤ θ / 2 * diam (t : Set (EuclideanSpace ℝ (Fin N)))) :
    InjOn f {v | {v} ∈ L.faces} ∧ ∃ L' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
    (∀ s' : Finset (EuclideanSpace ℝ (Fin N)), s' ∈ L'.faces ↔
      ∃ s ∈ L.faces, (s' : Set (EuclideanSpace ℝ (Fin N))) = f '' s) ∧
    L'.space = univ ∧
    (∀ s ∈ L'.faces, ∃ t ∈ L'.faces, s ⊆ t ∧ t.card = N + 1) ∧
    (∀ x, ∃ O ∈ nhds x,
      {s ∈ L'.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ t ∈ L'.faces, t.card = N + 1 →
      ∃ c, closedBall c ((θ / 4) * diam (t : Set (EuclideanSpace ℝ (Fin N))))
        ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∀ t ∈ L'.faces, ∀ t' ∈ L'.faces, t.card = N + 1 → t'.card = N + 1 →
      (∃ v ∈ t, v ∈ t') → (θ / 4) * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤
        diam (t' : Set (EuclideanSpace ℝ (Fin N)))) := by
  classical
  -- the affine map on each top simplex
  have hG : ∀ t : Finset (EuclideanSpace ℝ (Fin N)),
      ∃ g : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N),
      t ∈ L.faces → t.card = N + 1 → (∀ v ∈ t, g v = f v) ∧
        ∀ x y, ‖(g x - x) - (g y - y)‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro t
    by_cases ht : t ∈ L.faces ∧ t.card = N + 1
    · obtain ⟨g, hg⟩ := affine_extension t (L.indep ht.1) ht.2 f
      obtain ⟨c, hc⟩ := hfat t ht.1 ht.2
      exact ⟨g, fun _ _ => ⟨hg, affine_near_id t ht.2 hθ c hc g fun v hv => by
        rw [hg v hv]; exact hf t ht.1 ht.2 v hv⟩⟩
    · exact ⟨AffineMap.id ℝ _, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose G hG using hG
  have hcov : ∀ x, ∃ t, t ∈ L.faces ∧ t.card = N + 1 ∧
      x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro x
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 (hsp ▸ mem_univ x : x ∈ L.space)
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs
    exact ⟨t, ht, hc, convexHull_mono (Finset.coe_subset.2 hst) hx⟩
  choose T hT hTc hTx using hcov
  obtain ⟨F, hF⟩ : ∃ F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ∀ t ∈ L.faces, t.card = N + 1 →
        ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), F x = G t x := by
    refine ⟨fun x => G (T x) x, fun t ht htc x hx => ?_⟩
    have h1 := L.inter_subset_convexHull (hT x) ht ⟨hTx x, hx⟩
    have h2 : convexHull ℝ ((T x : Set (EuclideanSpace ℝ (Fin N))) ∩ t) ⊆
        (G (T x) - G t) ⁻¹' {0} := by
      refine convexHull_min (fun v hv => ?_) ((convex_singleton _).affine_preimage _)
      show G (T x) v - G t v = 0
      rw [(hG _ (hT x) (hTc x)).1 v hv.1, (hG t ht htc).1 v hv.2, sub_self]
    exact sub_eq_zero.1 (h2 h1)
  -- `F` is a perturbation of the identity, hence a homeomorphism
  have hLip : ∀ x y, ‖(F x - x) - (F y - y)‖ ≤ 1 / 2 * ‖x - y‖ := by
    refine lipschitz_of_pieces
      (fun t : {t : Finset (EuclideanSpace ℝ (Fin N)) // t ∈ L.faces ∧ t.card = N + 1} =>
        convexHull ℝ ((t : Finset (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))))
      ?_ ?_ ?_ (fun x => F x - x) (1 / 2) (by norm_num) ?_
    · intro x
      obtain ⟨O, hO, hfin⟩ := hlf x
      exact ⟨O, hO, (hfin.preimage Subtype.val_injective.injOn).subset
        fun t ht => ⟨t.2.1, ht⟩⟩
    · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨T x, hT x, hTc x⟩, hTx x⟩
    · intro t
      exact (t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    · intro t x hx y hy
      show ‖(F x - x) - (F y - y)‖ ≤ _
      rw [hF t.1 t.2.1 t.2.2 x hx, hF t.1 t.2.1 t.2.2 y hy]
      exact (hG t.1 t.2.1 t.2.2).2 x y
  have hup : ∀ x y, dist (F x) (F y) ≤ 3 / 2 * dist x y := by
    intro x y
    have h1 := hLip x y
    have h2 : F x - F y = ((F x - x) - (F y - y)) + (x - y) := by abel
    have h3 := norm_add_le ((F x - x) - (F y - y)) (x - y)
    rw [← h2] at h3
    rw [dist_eq_norm, dist_eq_norm]
    linarith
  have hlow : ∀ x y, dist x y ≤ 2 * dist (F x) (F y) := by
    intro x y
    have h1 := hLip x y
    have h2 : x - y = (F x - F y) - ((F x - x) - (F y - y)) := by abel
    have h3 := norm_sub_le (F x - F y) ((F x - x) - (F y - y))
    rw [← h2] at h3
    rw [dist_eq_norm, dist_eq_norm]
    linarith
  have hinj : Injective F := fun x y hxy => by
    have := hlow x y
    rw [hxy, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N), ⇑Φ = F := by
    have h1 : ApproximatesLinearOn F ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N)) :
        _ ≃L[ℝ] _) : _ →L[ℝ] _) univ (1 / 2) := by
      intro x _ y _
      have h2 : F x - F y - (x - y) = (F x - x) - (F y - y) := by abel
      show ‖F x - F y - (x - y)‖ ≤ _
      rw [h2]
      simpa using hLip x y
    refine ⟨h1.toHomeomorph F ?_, rfl⟩
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin N)) with h | h
    · exact Or.inl h
    · right
      have h3 : ‖((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))).symm :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖₊ = 1 :=
        ContinuousLinearMap.nnnorm_id
      rw [h3, inv_one]
      exact NNReal.half_lt_self one_ne_zero
  have hGinj : ∀ t ∈ L.faces, t.card = N + 1 → Injective (G t) := by
    intro t ht htc x y hxy
    have h1 := (hG t ht htc).2 x y
    rw [hxy, sub_sub_sub_cancel_left, norm_sub_rev] at h1
    have h2 := norm_nonneg (x - y)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have himg : ∀ s ∈ L.faces, ∀ A : Set (EuclideanSpace ℝ (Fin N)), A ⊆ s →
      F '' convexHull ℝ A = convexHull ℝ (f '' A) := by
    intro s hs A hA
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    have hAt : A ⊆ t := hA.trans (Finset.coe_subset.2 hst)
    rw [image_congr fun x hx => hF t ht htc x (convexHull_mono hAt hx), AffineMap.image_convexHull,
      image_congr fun v hv => (hG t ht htc).1 v (hAt hv)]
  have hFv : ∀ s ∈ L.faces, ∀ v ∈ s, F v = f v := by
    intro s hs v hv
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    rw [hF t ht htc v (subset_convexHull ℝ _ (hst hv)), (hG t ht htc).1 v (hst hv)]
  have hfinj : InjOn f {v | {v} ∈ L.faces} := by
    intro v hv w hw hvw
    refine hinj ?_
    rw [hFv _ hv v (Finset.mem_singleton_self v), hFv _ hw w (Finset.mem_singleton_self w), hvw]
  have hfinjt : ∀ t ∈ L.faces, InjOn f (t : Set (EuclideanSpace ℝ (Fin N))) := fun t ht =>
    hfinj.mono fun v hv => L.down_closed ht (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
  let L' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)) :=
    { faces := {s' | ∃ s ∈ L.faces, (s' : Set (EuclideanSpace ℝ (Fin N))) = f '' s}
      isRelLowerSet_faces := by
        rintro a ⟨s, hs, ha⟩
        refine ⟨?_, fun b hb hne => ?_⟩
        · rw [← Finset.coe_nonempty, ha]
          exact (Finset.coe_nonempty.2 (L.nonempty_of_mem_faces hs)).image f
        · obtain ⟨u, hu, hbu⟩ := subset_image_eq f s b (ha ▸ Finset.coe_subset.2 hb)
          refine ⟨u, L.down_closed hs hu ?_, hbu⟩
          rw [← Finset.coe_nonempty, hbu, image_nonempty] at hne
          exact Finset.coe_nonempty.1 hne
      indep := by
        rintro s' ⟨s, hs, he⟩
        obtain ⟨t, ht, hst, htc⟩ := hpure s hs
        have h1 := ((L.indep hs).map' (G t) (hGinj t ht htc)).range
        have h2 : range (G t ∘ ((↑) : s → EuclideanSpace ℝ (Fin N))) =
            (s' : Set (EuclideanSpace ℝ (Fin N))) := by
          rw [he, range_comp, Subtype.range_coe]
          exact image_congr fun v hv => (hG t ht htc).1 v (hst hv)
        rw [h2] at h1
        exact h1
      inter_subset_convexHull := by
        rintro a b ⟨s, hs, ha⟩ ⟨u, hu, hb⟩
        rw [ha, hb, ← himg s hs _ Subset.rfl, ← himg u hu _ Subset.rfl]
        rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
        obtain rfl := hinj hyx
        have h1 := mem_image_of_mem F (L.inter_subset_convexHull hs hu ⟨hx, hy⟩)
        rw [himg s hs _ inter_subset_left] at h1
        exact convexHull_mono (image_inter_subset _ _ _) h1 }
  have hL' : ∀ s' : Finset (EuclideanSpace ℝ (Fin N)), s' ∈ L'.faces ↔
      ∃ s ∈ L.faces, (s' : Set (EuclideanSpace ℝ (Fin N))) = f '' s := fun s' => Iff.rfl
  have hcoe : ∀ s : Finset (EuclideanSpace ℝ (Fin N)),
      ((s.image f : Finset _) : Set (EuclideanSpace ℝ (Fin N))) = f '' s := fun s => Finset.coe_image
  have hmem : ∀ s ∈ L.faces, s.image f ∈ L'.faces := fun s hs => ⟨s, hs, hcoe s⟩
  have htop : ∀ t' ∈ L'.faces, t'.card = N + 1 → ∃ t ∈ L.faces, t.card = N + 1 ∧
      (t' : Set (EuclideanSpace ℝ (Fin N))) = f '' t := by
    rintro t' ⟨t, ht, he⟩ hc'
    refine ⟨t, ht, ?_, he⟩
    have h5 : t' = t.image f := Finset.coe_injective (he.trans (hcoe t).symm)
    rw [← hc', h5, Finset.card_image_of_injOn (hfinjt t ht)]
  have hdup : ∀ t ∈ L.faces, diam (f '' (t : Set (EuclideanSpace ℝ (Fin N)))) ≤
      3 / 2 * diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro t ht
    refine diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg) ?_
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [← hFv t ht v hv, ← hFv t ht w hw]
    have := dist_le_diam_of_mem t.finite_toSet.isBounded hv hw
    linarith [hup v w]
  have hdlow : ∀ t ∈ L.faces, diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤
      2 * diam (f '' (t : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro t ht
    refine diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg) fun v hv w hw => ?_
    have h1 := dist_le_diam_of_mem (t.finite_toSet.image f).isBounded (mem_image_of_mem f hv)
      (mem_image_of_mem f hw)
    rw [← hFv t ht v hv, ← hFv t ht w hw] at h1
    linarith [hlow v w]
  refine ⟨hfinj, L', hL', ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ : ∃ x, F x = y := by rw [← hΦ]; exact Φ.surjective y
    refine SimplicialComplex.mem_space_iff.2 ⟨_, hmem _ (hT x), ?_⟩
    rw [hcoe, ← himg _ (hT x) _ Subset.rfl]
    exact mem_image_of_mem F (hTx x)
  · rintro s' ⟨s, hs, he⟩
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    refine ⟨t.image f, hmem t ht, ?_, by rw [Finset.card_image_of_injOn (hfinjt t ht), htc]⟩
    rw [← Finset.coe_subset, he, hcoe]
    exact image_mono (Finset.coe_subset.2 hst)
  · intro y
    obtain ⟨O, hO, hfin⟩ := hlf (Φ.symm y)
    refine ⟨Φ.symm ⁻¹' O, Φ.symm.continuous.continuousAt hO,
      (hfin.image fun s => s.image f).subset ?_⟩
    rintro s' ⟨⟨s, hs, he⟩, z, hz, hzO⟩
    refine ⟨s, ⟨hs, ?_⟩, Finset.coe_injective ((hcoe s).trans he.symm)⟩
    rw [he, ← himg s hs _ Subset.rfl] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨x, hx, ?_⟩
    have : Φ.symm (F x) = x := by rw [← hΦ]; exact Φ.symm_apply_apply x
    rw [mem_preimage, this] at hzO
    exact hzO
  · intro t' ht' hc'
    obtain ⟨t, ht, htc, he⟩ := htop t' ht' hc'
    obtain ⟨c, hc⟩ := hfat t ht htc
    refine ⟨F c, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, F x = y := by rw [← hΦ]; exact Φ.surjective y
    rw [he, ← himg t ht _ Subset.rfl]
    refine mem_image_of_mem F (hc ?_)
    rw [mem_closedBall, he] at hy
    rw [mem_closedBall]
    have h1 := hlow x c
    have h2 := mul_le_mul_of_nonneg_left (hdup t ht) hθ.le
    have h3 : 0 ≤ θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) := mul_nonneg hθ.le diam_nonneg
    linarith
  · intro t₁ h₁ t₂ h₂ hc₁ hc₂ hv
    obtain ⟨s₁, hs₁, hsc₁, he₁⟩ := htop t₁ h₁ hc₁
    obtain ⟨s₂, hs₂, hsc₂, he₂⟩ := htop t₂ h₂ hc₂
    obtain ⟨w, hw₁, hw₂⟩ := hv
    obtain ⟨a, ha, rfl⟩ : w ∈ f '' (s₁ : Set (EuclideanSpace ℝ (Fin N))) := he₁ ▸ hw₁
    obtain ⟨b, hb, hba⟩ : f a ∈ f '' (s₂ : Set (EuclideanSpace ℝ (Fin N))) := he₂ ▸ hw₂
    rw [← hFv s₁ hs₁ a ha, ← hFv s₂ hs₂ b hb] at hba
    obtain rfl := hinj hba
    have h1 := hgr s₁ hs₁ s₂ hs₂ hsc₁ hsc₂ ⟨b, ha, hb⟩
    have h2 := mul_le_mul_of_nonneg_left (hdup s₁ hs₁) hθ.le
    have h3 := hdlow s₂ hs₂
    have h4 : 0 ≤ diam (s₂ : Set (EuclideanSpace ℝ (Fin N))) := diam_nonneg
    rw [he₁, he₂]
    linarith

theorem OMA.solution : OMA.R_mo_309734_R1_H2_R1.H2 := by
  intro N θ hθ
  refine ⟨θ / 2, half_pos hθ, ?_⟩
  rintro L ⟨h1, h2, h3, h4, h5⟩ f hf
  exact stability N θ hθ L h1 h2 h3 h4 h5 f hf
