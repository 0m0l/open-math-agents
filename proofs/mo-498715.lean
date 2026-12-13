import OMAStatements.S_mo_498715

/-
Crux. For every finite-dimensional real model E and second-countable smooth
Riemannian manifold M modeled on E, every unit tangent vector v, all reals
a, b, t, T and every curve γ : ℝ → M, assume a < 0 ≤ t < T < b,
IsUnitSpeedGeodesicOn γ (Ioo a b), γ has initial tangent v, and
pathELength 𝓘(ℝ, E) γ 0 T = edist (γ 0) (γ T). Then for all w in a
neighborhood of v in the unit tangent bundle, there are reals a' < 0 and b' > t
and a curve η : ℝ → M such that IsUnitSpeedGeodesicOn η (Ioo a' b'), η has
initial tangent w, and pathELength 𝓘(ℝ, E) η 0 t = edist (η 0) (η t).

For the second variation, for every real vector space V, every natural n,
and every symmetric positive semidefinite bilinear form B on (Fin (n + 1) → V),
suppose that for all i, j with i + 1 < j and all u, w ∈ V the (i,j) block satisfies
B (Pi.single i u) (Pi.single j w) = 0. Suppose also that for all adjacent i, j
with i + 1 = j and all u ∈ V, if the same pairing vanishes for every w ∈ V,
then u = 0. For every nonzero x with x (Fin.last n) = 0, prove 0 < B x x.

The form to which this applies is the Hessian of the discrete energy of an extended
minimizing geodesic. The last free vertex is the endpoint of the shorter segment.
The blocks for adjacent vertices come from the mixed derivative of squared distance.
-/

namespace OMA.S_mo_498715Proof


open scoped BigOperators

private theorem bilinear_apply_eq_zero_of_diag_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsPosSemidef)
    {x : V} (hx : B x x = 0) (y : V) : B x y = 0 := by
  by_contra hne
  have hsq : 0 < (B x y)^2 := sq_pos_of_ne_zero hne
  have hp := hB.isNonneg.nonneg ((B y y + 1) • x - (B x y) • y)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hx, mul_zero, zero_sub, hB.isSymm.eq y x] at hp
  nlinarith [mul_nonneg (hB.isNonneg.nonneg y) hsq.le]

private theorem pos_of_trailing_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (B : LinearMap.BilinForm ℝ (Fin (n + 1) → V)) (hB : B.IsPosSemidef)
    (hfar : ∀ (i j : Fin (n + 1)), i.val + 1 < j.val →
      ∀ u w : V, B (Pi.single i u) (Pi.single j w) = 0)
    (hnext : ∀ (i j : Fin (n + 1)), i.val + 1 = j.val →
      ∀ u : V, (∀ w : V, B (Pi.single i u) (Pi.single j w) = 0) → u = 0)
    (x : Fin (n + 1) → V) (hlast : x (Fin.last n) = 0) (hx : x ≠ 0) :
    0 < B x x := by
  classical
  by_contra h
  have hdiag : B x x = 0 := le_antisymm (le_of_not_gt h) (hB.isNonneg.nonneg x)
  have hx' : ∃ i, x i ≠ 0 := by
    contrapose! hx
    exact funext hx
  let s := Finset.univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, by simp [s, hi]⟩
  let k := s.max' hs
  have hk : x k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hklt : k.val < n := by
    have hkne : k ≠ Fin.last n := by
      intro heq
      exact hk (heq ▸ hlast)
    have hne : k.val ≠ n := fun heq => hkne (Fin.ext heq)
    omega
  let j : Fin (n + 1) := ⟨k.val + 1, by omega⟩
  apply hk
  apply hnext k j rfl (x k)
  intro w
  have hsum : (∑ i : Fin (n + 1), Pi.single i (x i)) = x := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i x
  have hz := bilinear_apply_eq_zero_of_diag_eq_zero B hB hdiag (Pi.single j w)
  rw [← hsum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single k] at hz
  · exact hz
  · intro i _ hik
    have hlt : i < k ∨ k < i := lt_or_gt_of_ne hik
    rcases hlt with hi | hi
    · apply hfar
      simp only [j]
      exact Nat.add_lt_add_right hi 1
    · have hzero : x i = 0 := by
        by_contra hne
        have himem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact (not_lt_of_ge (Finset.le_max' s i himem)) hi
      simp [hzero]
  · simp

open Bundle Manifold Set Filter
open scoped Bundle ContDiff ENNReal Manifold Topology

private theorem near_pair_short_sets_stay_inside
    {X : Type*} [EMetricSpace X] {K : Set X} (hK : IsCompact K) {x y : X}
    (hx : x ∈ interior K) (hxy : edist x y < ⊤)
    (hstrict : ∀ z ∈ frontier K, edist x y < edist x z + edist z y) :
    ∃ r : ℝ≥0∞, edist x y < r ∧
      ∀ᶠ p : X × X in 𝓝 (x, y), edist p.1 p.2 < r ∧
        p.1 ∈ interior K ∧ (∀ z ∈ frontier K, r < edist p.1 z + edist z p.2) ∧
        ∀ s : Set X, IsPreconnected s → p.1 ∈ s →
          (∀ z ∈ s, edist p.1 z + edist z p.2 ≤ r) → s ⊆ interior K := by
  have hfront : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans hK.isClosed.closure_eq.subset)
  obtain ⟨r, hr, hgap⟩ : ∃ r : ℝ≥0∞, edist x y < r ∧
      ∀ z ∈ frontier K, r < edist x z + edist z y := by
    rcases (frontier K).eq_empty_or_nonempty with h | h
    · exact ⟨⊤, hxy, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hfront.exists_isMinOn h
          (f := fun z => edist x z + edist z y) (by fun_prop)
      obtain ⟨r, h₁, h₂⟩ := exists_between (hstrict z hz)
      exact ⟨r, h₁, fun w hw => h₂.trans_le (hmin hw)⟩
  have hnear : ∀ᶠ p : X × X in 𝓝 (x, y),
      ∀ z ∈ frontier K, r < edist p.1 z + edist z p.2 := by
    apply hfront.eventually_forall_of_forall_eventually
    intro z hz
    have hc : Continuous (fun q : (X × X) × X => edist q.1.1 q.2 + edist q.2 q.1.2) := by
      fun_prop
    exact (continuousAt_const.eventually_lt hc.continuousAt) (hgap z hz)
  refine ⟨r, hr, ?_⟩
  have hfirst : ∀ᶠ p : X × X in 𝓝 (x, y), p.1 ∈ interior K :=
    continuous_fst.continuousAt (isOpen_interior.mem_nhds hx)
  have hed : ∀ᶠ p : X × X in 𝓝 (x, y), edist p.1 p.2 < r :=
    (continuous_edist.continuousAt.eventually_lt continuousAt_const) hr
  filter_upwards [hfirst, hed, hnear] with p hp₁ hp₂ hp₃
  refine ⟨hp₂, hp₁, hp₃, ?_⟩
  intro s hs hps hbound
  have hcover : s ⊆ interior K ∪ Kᶜ := by
    intro z hz
    by_cases hz' : z ∈ interior K
    · exact Or.inl hz'
    · right
      intro hzK
      have hzfront : z ∈ frontier K := ⟨subset_closure hzK, hz'⟩
      exact (hp₃ z hzfront).not_ge (hbound z hz)
  apply hs.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl _ hcover
  · exact ⟨p.1, hps, hp₁⟩
  · exact disjoint_compl_right_iff_subset.mpr interior_subset

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [hR : IsRiemannianManifold 𝓘(ℝ, E) M]

private theorem path_length_bounds_via
    {a b : ℝ} {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    edist (γ a) (γ t) + edist (γ t) (γ b) ≤ pathELength 𝓘(ℝ, E) γ a b := by
  rw [← pathELength_add ht.1 ht.2]
  apply add_le_add
  · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl ht.1
  · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_left ht.1)) rfl rfl ht.2

section
include hR

private theorem exists_approximate_split
    {x y : M} {r L : ℝ≥0∞} (hr : r ≤ edist x y) (hL : edist x y < L) :
    ∃ z : M, edist x z = r ∧ r + edist z y < L := by
  have hL' : riemannianEDist 𝓘(ℝ, E) x y < L := by
    rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  obtain ⟨γ, h₀, h₁, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hL'
  have hc : ContinuousOn (fun t => edist x (γ t)) (Icc (0 : ℝ) 1) := by
    exact (continuous_const.edist continuous_id).comp_continuousOn hγ.continuousOn
  have hmem : r ∈ Icc (edist x (γ 0)) (edist x (γ 1)) := by
    simpa [h₀, h₁] using hr
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hc hmem
  change edist x (γ t) = r at heq
  refine ⟨γ t, heq, ?_⟩
  have hbound := path_length_bounds_via hγ ht
  rw [h₀, h₁, heq] at hbound
  exact hbound.trans_lt hlen

private theorem exists_exact_split
    {x y : M} {r : ℝ≥0∞} (hr : r ≤ edist x y) (hxy : edist x y < ⊤)
    (hK : IsCompact (Metric.closedEBall x r)) :
    ∃ z : M, edist x z = r ∧ r + edist z y = edist x y := by
  let S := {z | edist x z = r}
  have hS : IsCompact S := by
    apply hK.of_isClosed_subset (isClosed_eq (continuous_const.edist continuous_id)
      continuous_const)
    intro z hz
    exact Metric.mem_closedEBall.mpr (by rw [edist_comm, show edist x z = r from hz])
  obtain ⟨z, hz, _⟩ := exists_approximate_split (E := E) hr hxy
  obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn ⟨z, hz⟩
    (f := fun z => r + edist z y) ((continuous_const.add (continuous_id.edist continuous_const)).continuousOn)
  refine ⟨w, hw, le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨v, hv, hlt⟩ := exists_approximate_split (E := E) hr h
    exact hlt.not_ge (hmin hv)
  · rw [← show edist x w = r from hw]
    exact edist_triangle ..

end

private theorem small_compact_closedEBalls
    {X : Type*} [EMetricSpace X] [WeaklyLocallyCompactSpace X] (x : X) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ r < ε, IsCompact (Metric.closedEBall x r) := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds x
  obtain ⟨ε, hε, hεK⟩ := EMetric.mem_nhds_iff.mp hKn
  refine ⟨ε, hε, fun r hr => hK.of_isClosed_subset Metric.isClosed_closedEBall ?_⟩
  intro z hz
  exact hεK (lt_of_le_of_lt hz hr)

private theorem edist_add_of_extension
    {X : Type*} [EMetricSpace X] {x z p q : X}
    (h₁ : edist x z + edist z p = edist x p)
    (h₂ : edist x p + edist p q = edist x q) (hf : edist x z ≠ ⊤) :
    edist z p + edist p q = edist z q := by
  refine le_antisymm (ENNReal.le_of_add_le_add_left hf ?_) (edist_triangle ..)
  calc
    edist x z + (edist z p + edist p q) = edist x q := by
      rw [← add_assoc, h₁, h₂]
    _ ≤ edist x z + edist z q := edist_triangle ..

section
variable [WeaklyLocallyCompactSpace M]
include hR

private theorem mem_segment_of_triangle_eq
    {γ : ℝ → M} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hc : ContinuousOn γ (Icc 0 T))
    (hd : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u → u ≤ T →
      edist (γ s) (γ u) = ENNReal.ofReal (u - s))
    (hcorner : ∀ p ∈ Icc 0 t, ∃ ε > 0, p + ε ≤ T ∧
      ∀ u ∈ Icc 0 p, p - u < ε → ∀ w : M,
        edist w (γ p) = ENNReal.ofReal (p - u) →
        edist w (γ p) + edist (γ p) (γ (p + ε)) = edist w (γ (p + ε)) →
        w = γ u)
    {z : M} (hz : edist (γ 0) z + edist z (γ t) = edist (γ 0) (γ t)) :
    z ∈ γ '' Icc 0 t := by
  have hz' : edist (γ 0) z + edist z (γ t) = ENNReal.ofReal t := by
    simpa only [hd le_rfl ht.1 ht.2.le, sub_zero] using hz
  have hf := ENNReal.add_ne_top.mp (hz' ▸ ENNReal.ofReal_ne_top :
    edist (γ 0) z + edist z (γ t) ≠ ⊤)
  let d := (edist z (γ t)).toReal
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have hsum := congrArg ENNReal.toReal hz'
  rw [ENNReal.toReal_add hf.1 hf.2, ENNReal.toReal_ofReal ht.1] at hsum
  have hdt : d ≤ t := by
    dsimp only [d]
    linarith [ENNReal.toReal_nonneg (a := edist (γ 0) z)]
  have hxz : edist (γ 0) z = ENNReal.ofReal (t - d) := by
    rw [← ENNReal.ofReal_toReal hf.1]
    congr 1
    dsimp [d]
    linarith
  let S : Set ℝ := {s | edist (γ (t - s)) z = ENNReal.ofReal (d - s)}
  have hclosed : IsClosed (S ∩ Icc 0 d) := by
    have hc₁ : ContinuousOn (fun s => edist (γ (t - s)) z) (Icc 0 d) :=
      (continuous_id.edist continuous_const).comp_continuousOn
        (hc.comp (continuous_const.sub continuous_id).continuousOn
          (fun s hs => ⟨sub_nonneg.mpr (hs.2.trans hdt), by linarith [hs.1, ht.2]⟩))
    have hc₂ : ContinuousOn (fun s => ENNReal.ofReal (d - s)) (Icc 0 d) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    rw [inter_comm]
    exact (hc₁.prodMk hc₂).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_eq continuous_fst continuous_snd)
  have hstart : 0 ∈ S := by
    simp only [S, mem_setOf_eq, sub_zero, d, ENNReal.ofReal_toReal hf.2]
    exact edist_comm _ _
  have hall := hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart ?_
  · have hlast := hall ⟨hd₀, le_rfl⟩
    change edist (γ (t - d)) z = ENNReal.ofReal (d - d) at hlast
    simp only [sub_self, ENNReal.ofReal_zero] at hlast
    exact ⟨t - d, ⟨sub_nonneg.mpr hdt, sub_le_self _ hd₀⟩, (edist_eq_zero.mp hlast)⟩
  · rintro s ⟨hs, hs₀, hsd⟩
    let p := t - s
    have hp : p ∈ Icc 0 t := ⟨sub_nonneg.mpr (hsd.le.trans hdt), sub_le_self _ hs₀⟩
    change edist (γ p) z = ENNReal.ofReal (d - s) at hs
    obtain ⟨ε, hε, hpT, hrigid⟩ := hcorner p hp
    have hleg₁ : edist (γ 0) z + edist z (γ p) = edist (γ 0) (γ p) := by
      rw [hxz, edist_comm z (γ p), hs, hd le_rfl hp.1 (hp.2.trans ht.2.le),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hdt) (sub_nonneg.mpr hsd.le)]
      congr 1
      dsimp [p]
      ring
    have hleg₂ : edist (γ 0) (γ p) + edist (γ p) (γ (p + ε)) =
        edist (γ 0) (γ (p + ε)) := by
      have hpp : p ≤ p + ε := le_add_of_nonneg_right hε.le
      rw [hd le_rfl hp.1 (hp.2.trans ht.2.le), hd hp.1 hpp hpT,
        hd le_rfl (hp.1.trans hpp) hpT, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.1)
          (sub_nonneg.mpr hpp)]
      congr 1
      ring
    have hleg := edist_add_of_extension hleg₁ hleg₂ hf.1
    obtain ⟨δ, hδ, hcompact⟩ := small_compact_closedEBalls (γ p)
    have hδ' : ∀ᶠ u : ℝ in 𝓝[>] s, ENNReal.ofReal (u - s) < δ := by
      apply mem_nhdsWithin_of_mem_nhds
      have hcδ : Continuous (fun u : ℝ => ENNReal.ofReal (u - s)) :=
        ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const)
      exact (hcδ.continuousAt.eventually_lt continuousAt_const) (by simpa using hδ)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsd),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right s hε)), hδ']
      with u hsu₀ hud₀ huε₀ huδ
    have hsu : s < u := hsu₀
    have hud : u < d := hud₀
    have huε : u < s + ε := huε₀
    have hu : t - u ∈ Icc 0 p :=
      ⟨sub_nonneg.mpr (hud.le.trans hdt), sub_le_sub_left hsu.le _⟩
    have hr : ENNReal.ofReal (u - s) ≤ edist (γ p) z := by
      rw [hs]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hud.le _)
    have hfin : edist (γ p) z < ⊤ := hs ▸ ENNReal.ofReal_lt_top
    obtain ⟨w, hw, hsplit⟩ := exists_exact_split (E := E) hr hfin (hcompact _ huδ)
    have hx : edist z w + edist w (γ p) = edist z (γ p) := by
      rw [edist_comm z w, edist_comm w (γ p), hw, add_comm, hsplit, edist_comm (γ p) z]
    have hzw : edist z w ≠ ⊤ := by
      have hfinite : edist z w + edist w (γ p) ≠ ⊤ := by
        rw [hx, edist_comm z (γ p), hs]
        exact ENNReal.ofReal_ne_top
      exact (ENNReal.add_ne_top.mp hfinite).1
    have hwp : edist w (γ p) = ENNReal.ofReal (p - (t - u)) := by
      rw [edist_comm w (γ p), hw]
      congr 1
      dsimp [p]
      ring
    have heq := hrigid _ hu (by dsimp [p]; linarith) w hwp
      (edist_add_of_extension hx hleg hzw)
    change edist (γ (t - u)) z = ENNReal.ofReal (d - u)
    rw [← heq]
    apply (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp
    rw [hsplit, hs, ← ENNReal.ofReal_add (sub_nonneg.mpr hsu.le) (sub_nonneg.mpr hud.le)]
    congr 1
    ring

end

section
variable [WeaklyLocallyCompactSpace M]
include hR

private theorem near_minimizing_curves_in_compact
    {γ : ℝ → M} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hc : ContinuousOn γ (Icc 0 T))
    (hd : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u → u ≤ T →
      edist (γ s) (γ u) = ENNReal.ofReal (u - s))
    (hcorner : ∀ p ∈ Icc 0 t, ∃ ε > 0, p + ε ≤ T ∧
      ∀ u ∈ Icc 0 p, p - u < ε → ∀ w : M,
        edist w (γ p) = ENNReal.ofReal (p - u) →
        edist w (γ p) + edist (γ p) (γ (p + ε)) = edist w (γ (p + ε)) →
        w = γ u) :
    ∃ K : Set M, IsCompact K ∧ γ '' Icc 0 t ⊆ interior K ∧
      ∃ r : ℝ≥0∞, edist (γ 0) (γ t) < r ∧
        ∀ᶠ p : M × M in 𝓝 (γ 0, γ t), edist p.1 p.2 < r ∧
          p.1 ∈ interior K ∧ (∀ z ∈ frontier K, r < edist p.1 z + edist z p.2) ∧
          ∀ (η : ℝ → M) {a b : ℝ}, a ≤ b →
            ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc a b) →
            η a = p.1 → η b = p.2 → pathELength 𝓘(ℝ, E) η a b ≤ r →
            η '' Icc a b ⊆ interior K := by
  obtain ⟨K, hK, hγK⟩ := exists_compact_superset
    (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right ht.2.le)))
  have hdtop : edist (γ 0) (γ t) < ⊤ := by
    rw [hd le_rfl ht.1 ht.2.le]
    exact ENNReal.ofReal_lt_top
  have hgap : ∀ z ∈ frontier K, edist (γ 0) (γ t) < edist (γ 0) z + edist z (γ t) := by
    intro z hz
    refine lt_of_le_of_ne (edist_triangle ..) ?_
    intro heq
    exact hz.2 (hγK (mem_segment_of_triangle_eq (E := E) ht hc hd hcorner heq.symm))
  obtain ⟨r, hr, hpair⟩ := near_pair_short_sets_stay_inside hK
    (hγK ⟨0, left_mem_Icc.mpr ht.1, rfl⟩) hdtop hgap
  refine ⟨K, hK, hγK, r, hr, ?_⟩
  filter_upwards [hpair] with p hp
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  intro η a b hab hη ha hb hlen
  apply hp.2.2.2 _ (isPreconnected_Icc.image _ hη.continuousOn)
    ⟨a, left_mem_Icc.mpr hab, ha⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [← ha, ← hb]
  exact (path_length_bounds_via hη hu).trans hlen

end

section

open Bundle Manifold Set Filter OMA.S_mo_498715
open scoped Bundle ContDiff ENNReal Manifold Topology

private theorem edist_le_of_local_isometries
    {X : Type*} [EMetricSpace X] {γ : ℝ → X} {D : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ D) (hcont : ContinuousOn γ D)
    (hlocal : ∀ t ∈ D, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U, edist (γ s) (γ t) = edist s t) :
    edist (γ a) (γ b) ≤ ENNReal.ofReal (b - a) := by
  let S : Set ℝ := {t | edist (γ a) (γ t) ≤ ENNReal.ofReal (t - a)}
  have hc : IsClosed (S ∩ Icc a b) := by
    have h : ContinuousOn (fun t => (edist (γ a) (γ t), ENNReal.ofReal (t - a)))
        (Icc a b) := by
      exact (continuous_const.edist continuous_id).comp_continuousOn (hcont.mono hsub) |>.prodMk
        (ENNReal.continuous_ofReal.comp_continuousOn (continuous_id.sub continuous_const).continuousOn)
    rw [inter_comm]
    exact h.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le continuous_fst continuous_snd)
  have hstart : a ∈ S := by simp [S]
  have hs : Icc a b ⊆ S := by
    apply hc.Icc_subset_of_forall_mem_nhdsWithin hstart
    rintro t ⟨htS, ht⟩
    obtain ⟨U, hU, htU, hUdist⟩ := hlocal t (hsub (Ico_subset_Icc_self ht))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU), self_mem_nhdsWithin]
      with u hu htu
    have htu' : t ≤ u := (show t < u from htu).le
    change edist (γ a) (γ t) ≤ ENNReal.ofReal (t - a) at htS
    change edist (γ a) (γ u) ≤ ENNReal.ofReal (u - a)
    calc
      edist (γ a) (γ u) ≤ edist (γ a) (γ t) + edist (γ t) (γ u) := edist_triangle .. 
      _ = edist (γ a) (γ t) + ENNReal.ofReal (u - t) := by
        rw [hUdist _ htU _ hu, edist_comm t u, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu')]
      _ ≤ ENNReal.ofReal (t - a) + ENNReal.ofReal (u - t) := add_le_add htS le_rfl
      _ = ENNReal.ofReal (u - a) := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.1) (sub_nonneg.mpr htu')]
        congr 1
        ring
  exact hs ⟨hab, le_rfl⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

private theorem minimizing_prefix
    {a b : ℝ} {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (hmin : pathELength 𝓘(ℝ, E) γ a b = edist (γ a) (γ b))
    (hfinite : edist (γ a) (γ b) < ⊤) {u : ℝ} (hu : u ∈ Icc a b) :
    pathELength 𝓘(ℝ, E) γ a u = edist (γ a) (γ u) := by
  have hleft : edist (γ a) (γ u) ≤ pathELength 𝓘(ℝ, E) γ a u := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_right hu.2)) rfl rfl hu.1
  have hright : edist (γ u) (γ b) ≤ pathELength 𝓘(ℝ, E) γ u b := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_left hu.1)) rfl rfl hu.2
  have hfin : pathELength 𝓘(ℝ, E) γ u b ≠ ⊤ :=
    ((pathELength_mono hu.1 (le_refl b)).trans_lt (hmin.symm ▸ hfinite)).ne
  refine le_antisymm (ENNReal.le_of_add_le_add_right hfin ?_) hleft
  calc
    pathELength 𝓘(ℝ, E) γ a u + pathELength 𝓘(ℝ, E) γ u b
      = edist (γ a) (γ b) := (pathELength_add hu.1 hu.2).trans hmin
    _ ≤ edist (γ a) (γ u) + edist (γ u) (γ b) := edist_triangle ..
    _ ≤ edist (γ a) (γ u) + pathELength 𝓘(ℝ, E) γ u b := add_le_add le_rfl hright

private theorem dist_eq_add_of_minimizes
    {a b : ℝ} {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (hmin : pathELength 𝓘(ℝ, E) γ a b = edist (γ a) (γ b))
    {u : ℝ} (hu : u ∈ Icc a b) :
    edist (γ a) (γ b) = edist (γ a) (γ u) + edist (γ u) (γ b) := by
  refine le_antisymm (edist_triangle ..) ?_
  rw [← hmin, ← pathELength_add hu.1 hu.2]
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (γ a) (γ u),
    IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (γ u) (γ b)]
  exact add_le_add
    (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right hu.2)) rfl rfl hu.1)
    (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_left hu.1)) rfl rfl hu.2)

private theorem edist_eq_at_endpoint_of_minimizing_local_isometry
    {a b : ℝ} {γ : ℝ → M} {D : Set ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ D)
    (hgeo : IsUnitSpeedGeodesicOn (E := E) γ D)
    (hmin : pathELength 𝓘(ℝ, E) γ a b = edist (γ a) (γ b)) :
    ∀ u ∈ Icc a b, edist (γ a) (γ u) = ENNReal.ofReal (u - a) := by
  have hcont : ContinuousOn γ (Icc a b) := hgeo.1.continuousOn.mono hsub
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) :=
    (hgeo.1.of_le (by norm_num)).mono hsub
  have hfinite : edist (γ a) (γ b) < ⊤ :=
    (edist_le_of_local_isometries hab hsub hgeo.1.continuousOn
      (fun t ht => let ⟨U, hU, htU, _, hd⟩ := hgeo.2 t ht; ⟨U, hU, htU, hd⟩)).trans_lt
      ENNReal.ofReal_lt_top
  let S : Set ℝ := {t | edist (γ a) (γ t) = ENNReal.ofReal (t - a)}
  have hc : IsClosed (S ∩ Icc a b) := by
    have h : ContinuousOn (fun t => (edist (γ a) (γ t), ENNReal.ofReal (t - a)))
        (Icc a b) :=
      ((continuous_const.edist continuous_id).comp_continuousOn hcont).prodMk
        (ENNReal.continuous_ofReal.comp_continuousOn (continuous_id.sub continuous_const).continuousOn)
    rw [inter_comm]
    exact h.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_eq continuous_fst continuous_snd)
  apply hc.Icc_subset_of_forall_mem_nhdsWithin (by simp [S])
  rintro t ⟨htS, ht⟩
  obtain ⟨U, hU, htU, _, hdist⟩ := hgeo.2 t (hsub (Ico_subset_Icc_self ht))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with u huU hub htu
  have htu' : t ≤ u := (show t < u from htu).le
  have hu : u ∈ Icc a b := ⟨ht.1.trans htu', (show u < b from hub).le⟩
  have hmin' := minimizing_prefix hγ hmin hfinite hu
  have hadd := dist_eq_add_of_minimizes (hγ.mono (Icc_subset_Icc_right hu.2)) hmin'
    ⟨ht.1, htu'⟩
  change edist (γ a) (γ t) = ENNReal.ofReal (t - a) at htS
  change edist (γ a) (γ u) = ENNReal.ofReal (u - a)
  rw [hadd, htS, hdist _ htU _ huU, edist_comm t u, edist_dist, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr htu'), ← ENNReal.ofReal_add
      (sub_nonneg.mpr ht.1) (sub_nonneg.mpr htu')]
  congr 1
  ring

private theorem edist_eq_of_minimizing_local_isometry
    {a b : ℝ} {γ : ℝ → M} {D : Set ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ D)
    (hgeo : IsUnitSpeedGeodesicOn (E := E) γ D)
    (hmin : pathELength 𝓘(ℝ, E) γ a b = edist (γ a) (γ b))
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    edist (γ s) (γ t) = ENNReal.ofReal (t - s) := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) :=
    (hgeo.1.of_le (by norm_num)).mono hsub
  have hd := edist_eq_at_endpoint_of_minimizing_local_isometry hab hsub hgeo hmin
  have ht' : t ∈ Icc a b := ⟨hs.trans hst, ht⟩
  have hfinite : edist (γ a) (γ b) < ⊤ := by
    rw [hd b ⟨hab, le_rfl⟩]
    exact ENNReal.ofReal_lt_top
  have hmin' := minimizing_prefix hγ hmin hfinite ht'
  have hadd := dist_eq_add_of_minimizes (hγ.mono (Icc_subset_Icc_right ht)) hmin' ⟨hs, hst⟩
  rw [hd _ ht', hd _ ⟨hs, hst.trans ht⟩] at hadd
  have heq : ENNReal.ofReal (t - a) = ENNReal.ofReal (s - a) + ENNReal.ofReal (t - s) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hs) (sub_nonneg.mpr hst)]
    congr 1
    ring
  exact ENNReal.add_right_inj ENNReal.ofReal_ne_top |>.mp (hadd.symm.trans heq)

end
section

open Bundle Manifold Set Filter
open scoped Bundle ContDiff ENNReal Manifold Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
private theorem exists_smooth_coordinate_metric (p : M) :
    ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) p).target ∧
      ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target, ∀ u v : E,
        let x := (extChartAt 𝓘(ℝ, E) p).symm y
        let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
        g y u v = inner ℝ (e.symmL ℝ x u) (e.symmL ℝ x v) := by
  obtain ⟨G, hG, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (B := M) (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (E := TangentSpace 𝓘(ℝ, E))
  let t := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) p
  let φ := extChartAt 𝓘(ℝ, E) p
  let g₀ : M → E →L[ℝ] E →L[ℝ] ℝ := fun x => (t ⟨x, G x⟩).2
  have hbase : t.baseSet = φ.source := by
    simp [t, φ, extChartAt_source, Bundle.Trivial.trivialization]
  have hg₀ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ g₀ t.baseSet :=
    (t.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp hG.contMDiffOn
  refine ⟨g₀ ∘ φ.symm, ?_, ?_⟩
  · have hs : MapsTo φ.symm φ.target t.baseSet := hbase ▸ φ.mapsTo_symm
    exact (hg₀.comp (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p) hs).contDiffOn
  · intro y hy u v
    dsimp only [Function.comp_apply, g₀, t]
    rw [hom_trivializationAt_apply]
    let x := φ.symm y
    have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
      change φ.symm y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet
      simpa [extChartAt_source, φ] using φ.map_target hy
    have htriv : x ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by
      simp [Bundle.Trivial.trivialization]
    rw [inCoordinates_apply_eq₂ hx hx htriv]
    change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ x _ = _
    rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
    exact (hinner x _ _).symm.trans (congrArg₂ (inner ℝ)
      ((Trivialization.symmL_apply _ hx u).symm) ((Trivialization.symmL_apply _ hx v).symm))

end

open Set Filter
open scoped ContDiff ENNReal Topology

section

open scoped BigOperators

include hR in
private theorem exists_exact_split_in_compact
    {K : Set M} (hK : IsCompact K) {x y u : M}
    (hu : u ∈ interior K) {R r : ℝ≥0∞} (hRxy : edist x y < R)
    (hfront : ∀ w ∈ frontier K, R < edist x w + edist w y)
    (hxu : edist x u + edist u y = edist x y) (hr : r ≤ edist u y) :
    ∃ z ∈ interior K, edist u z = r ∧ r + edist z y = edist u y ∧
      edist x z + edist z y = edist x y := by
  have hlt : edist x u + edist u y < R := hxu ▸ hRxy
  obtain ⟨L₁, hL₁, L₂, hL₂, hL⟩ := ENNReal.exists_add_lt_of_add_lt hlt
  have happrox (L : ℝ≥0∞) (hL' : edist u y < L) :
      ∃ z ∈ interior K, edist u z = r ∧ r + edist z y < L := by
    have hmin : riemannianEDist 𝓘(ℝ, E) u y < min L L₂ := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact lt_min hL' hL₂
    obtain ⟨γ, h₀, h₁, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hmin
    have hγK : γ '' Icc (0 : ℝ) 1 ⊆ interior K := by
      have hcon := isPreconnected_Icc.image _ hγ.continuousOn
      have hcover : γ '' Icc (0 : ℝ) 1 ⊆ interior K ∪ Kᶜ := by
        rintro z ⟨t, ht, rfl⟩
        by_cases hin : γ t ∈ interior K
        · exact Or.inl hin
        · right
          intro hz
          have hfront' := hfront (γ t) ⟨subset_closure hz, hin⟩
          have hlen' := path_length_bounds_via hγ ht
          rw [h₀, h₁] at hlen'
          apply hfront'.not_ge
          calc
            edist x (γ t) + edist (γ t) y ≤ (edist x u + edist u (γ t)) + edist (γ t) y :=
              add_le_add_left (edist_triangle ..) _
            _ = edist x u + (edist u (γ t) + edist (γ t) y) := add_assoc ..
            _ ≤ L₁ + L₂ := add_le_add hL₁.le (hlen'.trans (hlen.trans_le (min_le_right _ _)).le)
            _ ≤ R := hL.le
      apply hcon.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl _ hcover
      · exact ⟨u, ⟨0, left_mem_Icc.mpr zero_le_one, h₀⟩, hu⟩
      · exact disjoint_compl_right_iff_subset.mpr interior_subset
    have hc : ContinuousOn (fun t => edist u (γ t)) (Icc (0 : ℝ) 1) :=
      (continuous_const.edist continuous_id).comp_continuousOn hγ.continuousOn
    have hmem : r ∈ Icc (edist u (γ 0)) (edist u (γ 1)) := by
      simpa [h₀, h₁] using hr
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hc hmem
    change edist u (γ t) = r at heq
    refine ⟨γ t, hγK ⟨t, ht, rfl⟩, heq, ?_⟩
    have hbound := path_length_bounds_via hγ ht
    rw [h₀, h₁, heq] at hbound
    exact hbound.trans_lt (hlen.trans_le (min_le_left _ _))
  let S := {z | edist u z = r} ∩ K
  have hS : IsCompact S := hK.inter_left (isClosed_eq
    (continuous_const.edist continuous_id) continuous_const)
  have hfin : edist u y < ⊤ := by
    apply lt_of_le_of_lt _ (hRxy.trans_le le_top)
    rw [← hxu]
    exact le_add_self
  obtain ⟨z, hz, hz', _⟩ := happrox ⊤ hfin
  obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn ⟨z, hz', interior_subset hz⟩
    (f := fun z => r + edist z y) ((continuous_const.add (continuous_id.edist continuous_const)).continuousOn)
  have hw' : edist u w = r := hw.1
  have hweq : r + edist w y = edist u y := by
    refine le_antisymm ?_ ?_
    · by_contra! h
      obtain ⟨z, hz, hz', hlt⟩ := happrox _ h
      exact hlt.not_ge (hmin ⟨hz', interior_subset hz⟩)
    · rw [← hw']
      exact edist_triangle ..
  have hsum : edist x w + edist w y = edist x y := by
    refine le_antisymm ?_ (edist_triangle ..)
    calc
      edist x w + edist w y ≤ (edist x u + edist u w) + edist w y :=
        add_le_add_left (edist_triangle ..) _
      _ = edist x y := by rw [add_assoc, hw', hweq, hxu]
  have hwK : w ∈ interior K := by
    by_contra h
    exact (hfront w ⟨subset_closure hw.2, h⟩).not_ge (hsum ▸ hRxy.le)
  exact ⟨w, hwK, hw', hweq, hsum⟩

end

section

open scoped BigOperators

include hR in
private theorem exists_exact_polygon_in_compact
    {K : Set M} (hK : IsCompact K) {x y : M} {R : ℝ≥0∞}
    (hRxy : edist x y < R)
    (hfront : ∀ w ∈ frontier K, R < edist x w + edist w y)
    (n : ℕ) (r : Fin n → ℝ≥0∞) {u : M} (hu : u ∈ interior K)
    (hxu : edist x u + edist u y = edist x y) (hr : ∑ i, r i = edist u y) :
    ∃ q : Fin (n + 1) → M, q 0 = u ∧ q (Fin.last n) = y ∧
      (∀ i, q i ∈ interior K ∧ edist x (q i) + edist (q i) y = edist x y) ∧
      ∀ i : Fin n, edist (q i.castSucc) (q i.succ) = r i := by
  induction n generalizing u with
  | zero =>
    have he : u = y := edist_eq_zero.mp (by simpa using hr.symm)
    exact ⟨fun _ => u, rfl, he, fun _ => ⟨hu, hxu⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hr
    have hr₀ : r 0 ≤ edist u y := hr ▸ le_self_add
    obtain ⟨z, hz, huz, hzy, hxz⟩ := exists_exact_split_in_compact
      (E := E) (M := M) hK hu hRxy hfront hxu hr₀
    have hfin : edist u y < ⊤ := by
      calc
        edist u y ≤ edist x u + edist u y := le_add_self
        _ = edist x y := hxu
        _ < ⊤ := hRxy.trans_le le_top
    have htail : (∑ i : Fin n, r i.succ) = edist z y :=
      (ENNReal.add_right_inj (hr₀.trans_lt hfin).ne).mp (hr.trans hzy.symm)
    obtain ⟨q, hq₀, hq₁, hqK, hq⟩ := ih (fun i => r i.succ) hz hxz htail
    refine ⟨Fin.cons u q, Fin.cons_zero .., ?_, ?_, ?_⟩
    · rw [← show (Fin.last n).succ = Fin.last (n + 1) from rfl, Fin.cons_succ]
      exact hq₁
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using And.intro hu hxu
      · intro j
        simpa using hqK j
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [hq₀] using huz
      · intro j
        simpa only [Fin.castSucc_succ, Fin.cons_succ] using hq j

end

private theorem near_exact_split_mem
    {X : Type*} [EMetricSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    {x y : X} {r : ℝ≥0∞}
    (hunique : ∀ z ∈ K, edist x z = r →
      edist x z + edist z y = edist x y → z ∈ U) :
    ∀ᶠ p : (X × X) × ℝ≥0∞ in 𝓝 ((x, y), r),
      ∀ z ∈ K, edist p.1.1 z = p.2 →
        edist p.1.1 z + edist z p.1.2 = edist p.1.1 p.1.2 → z ∈ U := by
  have hbad : IsCompact (K \ U) := hK.diff hU
  have H : ∀ᶠ p : (X × X) × ℝ≥0∞ in 𝓝 ((x, y), r),
      ∀ z ∈ K \ U, ¬(edist p.1.1 z = p.2 ∧
        edist p.1.1 z + edist z p.1.2 = edist p.1.1 p.1.2) := by
    apply hbad.eventually_forall_of_forall_eventually
    intro z hz
    let C : Set (((X × X) × ℝ≥0∞) × X) := {q |
      edist q.1.1.1 q.2 = q.1.2 ∧
        edist q.1.1.1 q.2 + edist q.2 q.1.1.2 = edist q.1.1.1 q.1.1.2}
    have hC : IsClosed C := by
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
    exact hC.isOpen_compl.mem_nhds (fun he => hz.2 (hunique z hz.1 he.1 he.2))
  filter_upwards [H] with p hp
  intro z hz hr' hs
  by_contra hu
  exact hp z ⟨hz, hu⟩ ⟨hr', hs⟩

end OMA.S_mo_498715Proof


namespace OMA.S_mo_498715Proof.LocalFlow

open Filter Set
open scoped ContDiff Topology

universe u v

section
variable {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private noncomputable def pointwiseApplyLinear (A : C(K, V →L[ℝ] W)) : C(K, V) →ₗ[ℝ] C(K, W) where
  toFun := fun b => ⟨fun k => A k (b k), A.continuous.clm_apply b.continuous⟩
  map_add' := fun b c => ContinuousMap.ext fun k => map_add (A k) (b k) (c k)
  map_smul' := fun r b => ContinuousMap.ext fun k => map_smul (A k) r (b k)

private theorem pointwiseApplyLinear_bound (A : C(K, V →L[ℝ] W)) (b : C(K, V)) :
    ‖pointwiseApplyLinear A b‖ ≤ ‖A‖ * ‖b‖ := by
  apply (ContinuousMap.norm_le (pointwiseApplyLinear A b)
    (mul_nonneg (norm_nonneg A) (norm_nonneg b))).mpr
  intro k
  change ‖A k (b k)‖ ≤ _
  exact ((A k).le_opNorm (b k)).trans
    (mul_le_mul (A.norm_coe_le_norm k) (b.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))

private noncomputable def pointwiseApply (A : C(K, V →L[ℝ] W)) : C(K, V) →L[ℝ] C(K, W) :=
  (pointwiseApplyLinear A).mkContinuous ‖A‖ (pointwiseApplyLinear_bound A)

private noncomputable def pointwiseApplyBilinear : C(K, V →L[ℝ] W) →ₗ[ℝ] (C(K, V) →L[ℝ] C(K, W)) where
  toFun := fun a => pointwiseApply a
  map_add' := fun a b => ContinuousLinearMap.ext fun h =>
    ContinuousMap.ext fun k => rfl
  map_smul' := fun r b => ContinuousLinearMap.ext fun h =>
    ContinuousMap.ext fun k => rfl

private noncomputable def pointwiseApplyCLM : C(K, V →L[ℝ] W) →L[ℝ] (C(K, V) →L[ℝ] C(K, W)) := by
  let L : C(K, V →L[ℝ] W) →ₗ[ℝ] (C(K, V) →L[ℝ] C(K, W)) :=
    pointwiseApplyBilinear
  have hL (a : C(K, V →L[ℝ] W)) : ‖L a‖ ≤ ‖a‖ := by
    change ‖pointwiseApply a‖ ≤ ‖a‖
    unfold pointwiseApply
    exact LinearMap.mkContinuous_norm_le (pointwiseApplyLinear a) (norm_nonneg a)
      (pointwiseApplyLinear_bound a)
  have hLip : LipschitzWith 1 (fun a : C(K, V →L[ℝ] W) => L a) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hdist : dist a b = ‖a - b‖ := dist_eq_norm a b
    rw [NNReal.coe_one, one_mul, hdist]
    simpa only [dist_eq_norm, map_sub] using hL (a - b)
  exact ⟨L, hLip.continuous⟩

private theorem hasFDerivAt_postcompose (f : C(V, W)) (hf : ContDiff ℝ 1 f) (b : C(K, V)) :
    HasFDerivAt (fun c : C(K, V) => f.comp c)
      (pointwiseApply ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ :
        C(V, V →L[ℝ] W)).comp b)) b := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hunif : ∀ᶠ h : C(K, V) in 𝓝 0, ∀ k : K,
      ‖f (b k + h k) - f (b k) - fderiv ℝ f (b k) (h k)‖ ≤ ε * ‖h k‖ := by
    suffices hh : ∀ᶠ h : C(K, V) in 𝓝 0, ∀ k ∈ (univ : Set K),
        ‖f (b k + h k) - f (b k) - fderiv ℝ f (b k) (h k)‖ ≤ ε * ‖h k‖ by
      exact hh.mono fun h hh k => hh k (mem_univ k)
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    have hs := (hf.contDiffAt (x := b k)).hasStrictFDerivAt one_ne_zero
    have hrem := (Asymptotics.isLittleO_iff.mp hs.isLittleO) (half_pos hε)
    have hc₁ : Continuous (fun q : C(K, V) × K => b q.2) :=
      b.continuous.comp continuous_snd
    have hc₂ : Continuous (fun q : C(K, V) × K => q.1 q.2) := continuous_eval
    have hp : Tendsto (fun q : C(K, V) × K => (b q.2 + q.1 q.2, b q.2))
        (𝓝 (0, k)) (𝓝 (b k, b k)) := by
      have hh := ((hc₁.add hc₂).prodMk hc₁).continuousAt (x := (0, k))
      change Tendsto (fun q : C(K, V) × K => (b q.2 + q.1 q.2, b q.2))
        (𝓝 (0, k)) (𝓝 (b k + (0 : C(K, V)) k, b k)) at hh
      simpa only [ContinuousMap.zero_apply, add_zero] using hh
    have ht : ∀ᶠ q : C(K, V) × K in 𝓝 (0, k),
        ‖fderiv ℝ f (b k) - fderiv ℝ f (b q.2)‖ < ε / 2 := by
      have hh : Continuous (fun q : C(K, V) × K =>
          ‖fderiv ℝ f (b k) - fderiv ℝ f (b q.2)‖) := (continuous_const.sub ((hf.continuous_fderiv one_ne_zero).comp hc₁)).norm
      exact (hh.continuousAt.eventually_lt continuousAt_const) (by simpa using half_pos hε)
    filter_upwards [hp.eventually hrem, ht] with q h₁ h₂
    have h₁' : ‖f (b q.2 + q.1 q.2) - f (b q.2) -
        fderiv ℝ f (b k) (q.1 q.2)‖ ≤ ε / 2 * ‖q.1 q.2‖ := by
      simpa using h₁
    have h₂' : ‖(fderiv ℝ f (b k) - fderiv ℝ f (b q.2)) (q.1 q.2)‖ ≤ ε / 2 * ‖q.1 q.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h₂.le (norm_nonneg _))
    calc
      _ ≤ (ε / 2) * ‖q.1 q.2‖ + (ε / 2) * ‖q.1 q.2‖ := by
        apply le_trans _ (add_le_add h₁' h₂')
        have heq : f (b q.2 + q.1 q.2) - f (b q.2) - fderiv ℝ f (b q.2) (q.1 q.2) =
            (f (b q.2 + q.1 q.2) - f (b q.2) - fderiv ℝ f (b k) (q.1 q.2)) +
              (fderiv ℝ f (b k) - fderiv ℝ f (b q.2)) (q.1 q.2) := by
          rw [ContinuousLinearMap.sub_apply]
          abel
        rw [heq]
        exact norm_add_le _ _
      _ = ε * ‖q.1 q.2‖ := by ring
  filter_upwards [hunif] with h hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro k
  change ‖f (b k + h k) - f (b k) - fderiv ℝ f (b k) (h k)‖ ≤ _
  exact (hh k).trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm k) hε.le)

private theorem contDiff_postcompose_nat (n : ℕ) (f : C(V, W)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ n (fun b : C(K, V) => f.comp b) := by
  induction n generalizing W with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun b =>
      (hasFDerivAt_postcompose f (hf.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp))) b).continuousAt)
  | succ n ih =>
    have hder := fun b : C(K, V) => hasFDerivAt_postcompose f (hf.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp))) b
    have hder' := fun b => (hder b).fderiv
    have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
    change ContDiff ℝ ((n : ℕ∞ω) + 1) _
    apply contDiff_succ_iff_fderiv.mpr
    refine ⟨fun b => (hder b).differentiableAt, by simp, ?_⟩
    let fd : C(V, V →L[ℝ] W) := ⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩
    have hr : fderiv ℝ (fun c : C(K, V) => f.comp c) =
        (fun b => pointwiseApplyCLM (fd.comp b)) := by
      funext b
      change _ = pointwiseApply (fd.comp b)
      exact hder' b
    rw [hr]
    exact pointwiseApplyCLM.contDiff.comp (ih fd hfd)

private theorem contDiff_postcompose (f : C(V, W)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun b : C(K, V) => f.comp b) :=
  contDiff_infty.mpr (fun n => contDiff_postcompose_nat n f hf)

end

section
open MeasureTheory
open scoped Interval

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private abbrev Time01 := Icc (-1 : ℝ) 1

private theorem time_bounds : (-1 : ℝ) ≤ 1 := by norm_num

private theorem continuous_clamped_path (b : C(Time01, V)) :
    Continuous (fun t : ℝ => b (projIcc (-1) 1 time_bounds t)) :=
  b.continuous.comp continuous_projIcc

private noncomputable def integratePath : C(Time01, V) →L[ℝ] C(Time01, V) :=
  LinearMap.mkContinuous
    { toFun := fun b =>
        ⟨fun t => ∫ s in 0..(t : ℝ), b (projIcc (-1) 1 time_bounds s),
          (intervalIntegral.differentiable_integral_of_continuous
            (continuous_clamped_path b)).continuous.comp continuous_subtype_val⟩
      map_add' := fun b c => ContinuousMap.ext fun t =>
        intervalIntegral.integral_add
          ((continuous_clamped_path b).intervalIntegrable _ _)
          ((continuous_clamped_path c).intervalIntegrable _ _)
      map_smul' := fun c b => ContinuousMap.ext fun t =>
        intervalIntegral.integral_smul c (fun s => b (projIcc (-1) 1 time_bounds s)) }
    1 (fun b => (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg _))).mpr
      fun t => by
        have ht : ‖(∫ s in 0..(t : ℝ), b (projIcc (-1) 1 time_bounds s))‖ ≤
            |(t : ℝ) - 0| * ‖b‖ :=
          mul_comm ‖b‖ _ ▸ intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ =>
            b.norm_coe_le_norm (projIcc (-1) 1 time_bounds s))
        refine ht.trans ?_
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr t.2) (norm_nonneg _))

private noncomputable def constPath : V →L[ℝ] C(Time01, V) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const Time01
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg _))).mpr
      fun _ => by change ‖v‖ ≤ 1 * ‖v‖; rw [one_mul])

private noncomputable def scaleTime (r : Time01) : C(Time01, Time01) :=
  ⟨fun t => ⟨(r : ℝ) * (t : ℝ), abs_le.mp (by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.mpr r.2) (abs_nonneg _) (abs_le.mpr t.2))⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

private theorem integratePath_comp_scale (b : C(Time01, V)) (r : Time01) (t : Time01) :
    integratePath b (scaleTime r t) =
      (r : ℝ) • integratePath (b.comp (scaleTime r)) t := by
  change (∫ s in 0..(r : ℝ) * (t : ℝ), b (projIcc (-1) 1 time_bounds s)) =
    (r : ℝ) • ∫ s in 0..(t : ℝ), b (scaleTime r (projIcc (-1) 1 time_bounds s))
  rw [← mul_zero (r : ℝ), ← intervalIntegral.smul_integral_comp_mul_left]
  simp only [mul_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (-1 : ℝ) 1 := by
    rw [uIcc] at hx
    exact ⟨(le_min (by norm_num) t.2.1).trans hx.1, hx.2.trans (max_le (by norm_num) t.2.2)⟩
  dsimp only
  rw [projIcc_of_mem time_bounds hx']
  have hmul : (r : ℝ) * x ∈ Icc (-1 : ℝ) 1 := (scaleTime r ⟨x, hx'⟩).2
  rw [projIcc_of_mem time_bounds hmul]
  rfl

private theorem path_comp_scale_dist_le (b : C(Time01, V)) (p : V) (r : Time01) :
    dist (b.comp (scaleTime r)) (constPath p) ≤ dist b (constPath p) := by
  rw [ContinuousMap.dist_le (dist_nonneg : 0 ≤ dist b (constPath p))]
  intro t
  change dist (b (scaleTime r t)) p ≤ dist b (constPath p)
  exact ContinuousMap.dist_apply_le_dist (f := b) (g := constPath p) (scaleTime r t)

private lemma constant_path_at (p : V) (t : Time01) : constPath p t = p := rfl

private theorem exists_smooth_local_flow (f : C(V, V)) (hf : ContDiff ℝ ∞ f) (p : V) :
    ∃ F : ℝ × V → V, (∀ᶠ q : ℝ × V in 𝓝 (0, p), ContDiffAt ℝ ∞ F q) ∧
      (∀ᶠ x : V in 𝓝 p, F (0, x) = x) ∧
      ∀ᶠ q : ℝ × V in 𝓝 (0, p),
        HasDerivAt (fun t => F (t, q.2)) (f (F q)) q.1 := by
  let B := C(Time01, V)
  let A : B → B := fun b => integratePath (f.comp b)
  have hA : ContDiff ℝ ∞ A := integratePath.contDiff.comp (contDiff_postcompose f hf)
  let Φ : ℝ × B → ℝ × B := fun q => (q.1, q.2 - q.1 • A q.2)
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul (hA.comp contDiff_snd)))
  let i : ℝ × B := (0, constPath p)
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  let L' : B ≃L[ℝ] B := ContinuousLinearEquiv.refl ℝ B
  let D := L.skewProd L' (-(ContinuousLinearMap.id ℝ ℝ).smulRight (A i.2))
  have hD : HasFDerivAt Φ (D : (ℝ × B) →L[ℝ] ℝ × B) i := by
    have hAd := ((hA.comp contDiff_snd).differentiable (by simp) i).hasFDerivAt
    refine ((hasFDerivAt_fst (p := i)).prodMk
      ((hasFDerivAt_snd (p := i)).sub ((hasFDerivAt_fst (p := i)).smul hAd))).congr_fderiv ?_
    ext q <;> simp [D, ContinuousLinearEquiv.skewProd, i, L, L', sub_eq_add_neg]
  let e := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hD (by simp)
  let j : ℝ × V → ℝ × B := fun q => (q.1, constPath q.2)
  have hj : ContDiff ℝ ∞ j :=
    contDiff_fst.prodMk ((constPath (V := V)).contDiff.comp contDiff_snd)
  have hji : j (0, p) = Φ i := by simp [j, Φ, i]
  have hi : i ∈ e.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ.contDiffAt hD (by simp)
  have htarget : j (0, p) ∈ e.target := hji ▸ e.map_source hi
  have he' : ContDiffAt ℝ ∞ e.symm (j (0, p)) := by
    rw [hji]
    exact ContDiffAt.to_localInverse hΦ.contDiffAt hD (by simp)
  let β : ℝ × V → B := fun q => (e.symm (j q)).2
  have hβ : ContDiffAt ℝ ∞ β (0, p) := (he'.comp _ hj.contDiffAt).snd
  have hβ₀ : β (0, p) = constPath p := by
    change (e.symm (j (0, p))).2 = constPath p
    rw [hji]
    exact congrArg Prod.snd (e.left_inv hi)
  have hβeq (q : ℝ × V) (hq : j q ∈ e.target) :
      β q = constPath q.2 + q.1 • A (β q) := by
    have heq : Φ (e.symm (j q)) = j q := e.right_inv hq
    have h₁ : (e.symm (j q)).1 = q.1 := congrArg Prod.fst heq
    have h₂ : β q - q.1 • A (β q) = constPath q.2 := by
      simpa only [Φ, j, h₁, β] using congrArg Prod.snd heq
    exact sub_eq_iff_eq_add.mp h₂
  let one : Time01 := ⟨1, by norm_num⟩
  let F : ℝ × V → V := fun q => β q one
  let ev : B →L[ℝ] V := ContinuousMap.evalCLM ℝ one
  refine ⟨F, ?_, ?_, ?_⟩
  · have hnhds := D.nhds
    rw [← hD.fderiv] at hnhds
    have hr := ((hΦ.fderiv_right (m := 0) (by simp)).continuous.continuousAt.preimage_mem_nhds
      hnhds)
    have heq : e.symm (j (0, p)) = i := hji ▸ e.left_inv hi
    have hj' : ContinuousAt (fun q => e.symm (j q)) (0, p) := he'.continuousAt.comp
      hj.continuous.continuousAt
    rw [← heq] at hr
    filter_upwards [hj.continuous.continuousAt (e.open_target.mem_nhds htarget),
      hj' hr] with q hq hn
    obtain ⟨Lq, hLq⟩ := hn
    have hqD : HasFDerivAt (e : ℝ × B → ℝ × B) (Lq : (ℝ × B) →L[ℝ] ℝ × B)
        (e.symm (j q)) := by
      rw [hLq]
      exact (hΦ.differentiable (by simp) _).hasFDerivAt
    have hEq := e.contDiffAt_symm hq hqD hΦ.contDiffAt
    change ContDiffAt ℝ ∞ (ev ∘ fun x => (e.symm (j x)).2) q
    exact ev.contDiff.contDiffAt.comp q ((hEq.comp q hj.contDiffAt).snd)
  · have htarget' : ∀ᶠ x : V in 𝓝 p, j (0, x) ∈ e.target :=
      (hj.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        (e.open_target.mem_nhds htarget)
    filter_upwards [htarget'] with x hx
    change β (0, x) one = x
    have hh := hβeq (0, x) hx
    simp only [Prod.fst, Prod.snd, zero_smul, add_zero] at hh
    rw [hh, constant_path_at]
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hi)
  have hshrunk : ∀ᶠ q : ℝ × V in 𝓝 (0, p),
      j q ∈ e.target ∧ |q.1| < δ ∧ dist (β q) (constPath p) < δ := by
    have h₁ := hj.continuous.continuousAt (e.open_target.mem_nhds htarget)
    have h₂ : ∀ᶠ q : ℝ × V in 𝓝 (0, p), |q.1| < δ :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simpa using hδ)
    have h₃ : ∀ᶠ q : ℝ × V in 𝓝 (0, p), dist (β q) (constPath p) < δ :=
      (hβ.continuousAt.dist continuousAt_const).eventually_lt continuousAt_const
        (by simpa [hβ₀] using hδ)
    filter_upwards [h₁, h₂, h₃] with q h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  rw [nhds_prod_eq] at hshrunk
  obtain ⟨S, hS, U, hU, hSU⟩ := Filter.mem_prod_iff.mp hshrunk
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
  let H := ε / 2
  have hH : 0 < H := half_pos hε
  have hHS : H ∈ S := hεS (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hH]
    exact half_lt_self hε)
  have hscale (x : V) (hx : x ∈ U) (r : Time01) :
      F (H * (r : ℝ), x) = β (H, x) r := by
    let b := β (H, x)
    let c := b.comp (scaleTime r)
    have hh := hSU (show (H, x) ∈ S ×ˢ U from ⟨hHS, hx⟩)
    have hc : (H * (r : ℝ), c) ∈ e.source := by
      apply hs
      change max (dist (H * (r : ℝ)) 0) (dist c (constPath p)) < δ
      rw [max_lt_iff, Real.dist_eq, sub_zero, abs_mul]
      exact ⟨(mul_le_of_le_one_right (abs_nonneg H) (abs_le.mpr r.2)).trans_lt hh.2.1,
        (path_comp_scale_dist_le b p r).trans_lt hh.2.2⟩
    have hc' : Φ (H * (r : ℝ), c) = j (H * (r : ℝ), x) := by
      apply Prod.ext
      · rfl
      · change c - (H * (r : ℝ)) • A c = constPath x
        apply sub_eq_iff_eq_add.mpr
        apply ContinuousMap.ext
        intro t
        change b (scaleTime r t) = x +
          (H * (r : ℝ)) • integratePath (f.comp c) t
        have heq := congrArg (fun g : B => g (scaleTime r t)) (hβeq (H, x) hh.1)
        change b (scaleTime r t) =
          x + H • integratePath (f.comp b) (scaleTime r t) at heq
        rw [integratePath_comp_scale, smul_smul] at heq
        exact heq
    have hh' : e (H * (r : ℝ), c) = j (H * (r : ℝ), x) := hc'
    have heq := congrArg (fun q : ℝ × B => q.2 one) (e.left_inv hc)
    rw [hh'] at heq
    change F (H * (r : ℝ), x) = b (scaleTime r one) at heq
    rw [show scaleTime r one = r from Subtype.ext (mul_one (r : ℝ))] at heq
    exact heq
  have hproduct : Ioo (-H) H ×ˢ U ∈ 𝓝 ((0 : ℝ), p) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Ioo_mem_nhds (by linarith) hH) hU
  filter_upwards [hproduct] with q hq
  let b := β (H, q.2)
  let g : ℝ → V := fun s => q.2 + H •
    ∫ u in 0..(s / H), f (b (projIcc (-1) 1 time_bounds u))
  have hident (s : ℝ) (hs' : s ∈ Ioo (-H) H) : g s = F (s, q.2) := by
    have hratio : s / H ∈ Icc (-1 : ℝ) 1 := by
      exact ⟨(le_div_iff₀ hH).2 (by linarith [hs'.1]),
        (div_le_iff₀ hH).2 (by linarith [hs'.2])⟩
    let r : Time01 := ⟨s / H, hratio⟩
    have hrs : H * (r : ℝ) = s := by
      change H * (s / H) = s
      field_simp
    have h₁ := hscale q.2 hq.2 r
    rw [hrs] at h₁
    have hh := hSU (show (H, q.2) ∈ S ×ˢ U from ⟨hHS, hq.2⟩)
    have hp := congrArg (fun b : B => b r) (hβeq _ hh.1)
    exact hp.symm.trans h₁.symm
  have hd : HasDerivAt g (f (F q)) q.1 := by
    have hcont : Continuous (fun u => f (b (projIcc (-1) 1 time_bounds u))) :=
      f.continuous.comp (continuous_clamped_path b)
    have hf' := intervalIntegral.integral_hasDerivAt_right
      (a := 0) (b := q.1 / H) (hcont.intervalIntegrable _ _) (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt
    have hquot : HasDerivAt (fun s : ℝ => s / H) (1 / H) q.1 :=
      (hasDerivAt_id q.1).div_const H
    have hd' := ((hf'.scomp q.1 hquot).const_smul H).const_add q.2
    have hratio : q.1 / H ∈ Ioo (-1 : ℝ) 1 := by
      exact ⟨(lt_div_iff₀ hH).2 (by linarith [hq.1.1]),
        (div_lt_iff₀ hH).2 (by linarith [hq.1.2])⟩
    let r : Time01 := ⟨q.1 / H, Ioo_subset_Icc_self hratio⟩
    have hrs : H * (r : ℝ) = q.1 := by
      change H * (q.1 / H) = q.1
      field_simp
    have hb := hscale q.2 hq.2 r
    rw [hrs] at hb
    change F q = b r at hb
    have hh : H * (1 / H) = 1 := by field_simp
    have hclamp : projIcc (-1) 1 time_bounds (q.1 / H) = r :=
      projIcc_of_mem time_bounds r.2
    simpa only [g, Pi.smul_apply, Function.comp_apply, smul_smul, hh, one_smul, hclamp, ← hb] using hd'
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1.1 hq.1.2] with s hs'
  exact (hident s hs').symm

end

end OMA.S_mo_498715Proof.LocalFlow

namespace OMA.S_mo_498715Proof.MetricVariation

open Filter Set
open scoped ContDiff Topology


private noncomputable def positiveDefiniteEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ v ≠ 0, 0 < B v v) : V ≃L[ℝ] (V →L[ℝ] ℝ) := by
  have hker : (B : V →ₗ[ℝ] V →L[ℝ] ℝ).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hne
    have hh := hB v hne
    rw [show B v = 0 from hv, ContinuousLinearMap.zero_apply] at hh
    exact (lt_irrefl 0) hh
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm
  have hrange := (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker
  exact ContinuousLinearEquiv.ofBijective B hker hrange

private theorem locally_unique_stationary_point
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : P × V → (V →L[ℝ] ℝ)} {p : P} {v : V}
    (hG : ContDiffAt ℝ 1 G (p, v))
    {D : (P × V) →L[ℝ] V →L[ℝ] ℝ} (hD : HasFDerivAt G D (p, v))
    (hpos : ∀ w ≠ 0, 0 < D (0, w) w) :
    ∃ U ∈ 𝓝 (p, v), ∀ q : P, ∀ x y : V,
      (q, x) ∈ U → (q, y) ∈ U → G (q, x) = G (q, y) → x = y := by
  let B := D.comp (ContinuousLinearMap.inr ℝ P V)
  have hB : ∀ w ≠ 0, 0 < B w w := hpos
  let L := (ContinuousLinearEquiv.refl ℝ P).skewProd (positiveDefiniteEquiv B hB)
    (D.comp (ContinuousLinearMap.inl ℝ P V))
  let F : P × V → P × (V →L[ℝ] ℝ) := fun z => (z.1, G z)
  have hF : ContDiffAt ℝ 1 F (p, v) := contDiff_fst.contDiffAt.prodMk hG
  have hFD : HasFDerivAt F (L : (P × V) →L[ℝ] P × (V →L[ℝ] ℝ)) (p, v) := by
    refine ((hasFDerivAt_fst (p := (p, v))).prodMk hD).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    change (z.1, D z) = (z.1, D (0, z.2) + D (z.1, 0))
    rw [← map_add]
    simp
  let e := hF.toOpenPartialHomeomorph F hFD (by simp)
  have hz : (p, v) ∈ e.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hF hFD (by simp)
  refine ⟨e.source, e.open_source.mem_nhds hz, fun q x y hx hy heq => ?_⟩
  exact congrArg Prod.snd (e.injOn hx hy (congrArg (Prod.mk q) heq))

section

open ContinuousLinearMap


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def metricAcceleration (g : V → V →L[ℝ] V →L[ℝ] ℝ) (x v : V) : V :=
  - (g x).inverse
    ((fderiv ℝ g x v) v - (1 / 2 : ℝ) • ((fderiv ℝ g x).flip v).flip v)


end

section
open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem hasDerivAt_metric_speed_sq_zero
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x v : ℝ → V} {s : ℝ}
    (hg : DifferentiableAt ℝ g (x s))
    (hsymm : ∀ a b, g (x s) a b = g (x s) b a)
    (hpos : ∀ a ≠ 0, 0 < g (x s) a a)
    (hx : HasDerivAt x (v s) s)
    (hv : HasDerivAt v (metricAcceleration g (x s) (v s)) s) :
    HasDerivAt (fun r => g (x r) (v r) (v r)) 0 s := by
  let a := metricAcceleration g (x s) (v s)
  have ha : g (x s) a = -((fderiv ℝ g (x s) (v s)) (v s) -
      (1 / 2 : ℝ) • ((fderiv ℝ g (x s)).flip (v s)).flip (v s)) := by
    have hi : (g (x s)).IsInvertible := ⟨positiveDefiniteEquiv (g (x s)) hpos, rfl⟩
    simp [a, metricAcceleration, hi.self_apply_inverse]
  have hA := congrArg (fun F : V →L[ℝ] ℝ => F (v s)) ha
  simp only [neg_apply, sub_apply, smul_apply, smul_eq_mul, flip_apply] at hA
  have hc : HasDerivAt (fun t => g (x t)) (fderiv ℝ g (x s) (v s)) s :=
    HasFDerivAt.comp_hasDerivAt s (l := g) hg.hasFDerivAt hx
  have hd := (hc.clm_apply hv).clm_apply hv
  apply hd.congr_deriv
  change _ = 0
  change ((fderiv ℝ g (x s) (v s)) (v s) + g (x s) a) (v s) + g (x s) (v s) a = 0
  rw [add_apply, hsymm (v s) a, hA]
  ring

end

section

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem metricAcceleration_apply
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x v : V}
    (hpos : ∀ a ≠ 0, 0 < g x a a) (w : V) :
    g x (metricAcceleration g x v) w =
      -(fderiv ℝ g x v) v w + (1 / 2 : ℝ) * (fderiv ℝ g x w) v v := by
  have hi : (g x).IsInvertible := ⟨positiveDefiniteEquiv (g x) hpos, rfl⟩
  change g x (-(g x).inverse _) w = _
  rw [map_neg, neg_apply, hi.self_apply_inverse]
  simp only [neg_apply, sub_apply, smul_apply, smul_eq_mul, flip_apply]
  ring

private theorem hasDerivAt_first_variation_pairing
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x v w : ℝ → V} {s : ℝ} {z : V}
    (hg : DifferentiableAt ℝ g (x s))
    (hpos : ∀ a ≠ 0, 0 < g (x s) a a)
    (hx : HasDerivAt x (v s) s)
    (hv : HasDerivAt v (metricAcceleration g (x s) (v s)) s)
    (hw : HasDerivAt w z s) :
    HasDerivAt (fun r => g (x r) (v r) (w r))
      ((1 / 2 : ℝ) * fderiv ℝ g (x s) (w s) (v s) (v s) + g (x s) (v s) z) s := by
  have hg' := HasFDerivAt.comp_hasDerivAt s (l := g) hg.hasFDerivAt hx
  refine ((hg'.clm_apply hv).clm_apply hw).congr_deriv ?_
  simp only [Function.comp_apply, add_apply, metricAcceleration_apply hpos]
  ring

private theorem hasDerivAt_energy_variation
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x v : ℝ → V} {s : ℝ} {w z : V}
    (hg : DifferentiableAt ℝ g (x s))
    (hsymm : ∀ a b, g (x s) a b = g (x s) b a)
    (hx : HasDerivAt x w s) (hv : HasDerivAt v z s) :
    HasDerivAt (fun r => g (x r) (v r) (v r))
      (fderiv ℝ g (x s) w (v s) (v s) + 2 * g (x s) (v s) z) s := by
  have hg' := HasFDerivAt.comp_hasDerivAt s (l := g) hg.hasFDerivAt hx
  refine ((hg'.clm_apply hv).clm_apply hv).congr_deriv ?_
  simp only [Function.comp_apply, add_apply, hsymm z (v s)]
  ring

private theorem hasDerivAt_partialDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → V} {q : ℝ} {l : ℝ → X} {a b : X}
    (hf : ContDiffAt ℝ 2 f (l q)) (hl : HasDerivAt l a q) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (l t) b)
      (fderiv ℝ (fderiv ℝ f) (l q) b a) q := by
  have hfd := hf.fderiv_right (m := 1) (by norm_num)
  have hdiff := hfd.differentiableAt (by norm_num)
  have hd := HasFDerivAt.comp_hasDerivAt q (l := fderiv ℝ f) hdiff.hasFDerivAt hl
  have hd' := hd.clm_apply (hasDerivAt_const q (c := b))
  simp only [map_zero, zero_add, add_zero] at hd'
  exact hd'.congr_deriv (hf.isSymmSndFDerivAt (by norm_num) a b)

end

section

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private noncomputable def timeVelocity (F : ℝ × P → V) (q : ℝ × P) : V :=
  fderiv ℝ F q (1, 0)

private noncomputable def parameterVelocity (F : ℝ × P → V) (w : P) (q : ℝ × P) : V :=
  fderiv ℝ F q (0, w)

private theorem hasDerivAt_timeVelocity
    {F : ℝ × P → V} {q : ℝ × P} (hF : DifferentiableAt ℝ F q) :
    HasDerivAt (fun t => F (t, q.2)) (timeVelocity F q) q.1 := by
  have h := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (c := q.2))
  exact HasFDerivAt.comp_hasDerivAt q.1 (l := F) hF.hasFDerivAt h

private theorem parameterVelocity_eq
    {F : ℝ × P → V} {q : ℝ × P} (hF : DifferentiableAt ℝ F q) (w : P) :
    fderiv ℝ (fun x => F (q.1, x)) q.2 w = parameterVelocity F w q := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) q.2 (c := q.1)).prodMk (hasFDerivAt_id q.2)
  have h' := (HasFDerivAt.comp q.2 (g := F) hF.hasFDerivAt h).fderiv
  exact congrArg (fun l : P →L[ℝ] V => l w) h'

private theorem boundary_first_variation
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {U : Set V} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) (hsymm : ∀ x ∈ U, ∀ v w, g x v w = g x w v)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {W : Set P} (hW : IsOpen W) {p : P} (hp : p ∈ W)
    {F : ℝ × P → V} (hF : ContDiffOn ℝ 2 F (Ioo a b ×ˢ W))
    (hmap : MapsTo F (Ioo a b ×ˢ W) U)
    (hode : ∀ q ∈ Ioo a b ×ˢ W, HasDerivAt (fun t => timeVelocity F (t, q.2))
      (metricAcceleration g (F q) (timeVelocity F q)) q.1)
    (w : P) :
    g (F (1, p)) (timeVelocity F (1, p)) (parameterVelocity F w (1, p)) -
      g (F (0, p)) (timeVelocity F (0, p)) (parameterVelocity F w (0, p)) =
      (1 / 2 : ℝ) * fderiv ℝ
        (fun y => g (F (0, y)) (timeVelocity F (0, y)) (timeVelocity F (0, y))) p w := by
  let S := Ioo a b ×ˢ W
  have hS : IsOpen S := isOpen_Ioo.prod hW
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
  have h1 : (1 : ℝ) ∈ Ioo a b := ⟨by linarith, hb⟩
  have hf (q : ℝ × P) (hq : q ∈ S) : ContDiffAt ℝ 2 F q :=
    hF.contDiffAt (hS.mem_nhds hq)
  have hgd (q : ℝ × P) (hq : q ∈ S) : DifferentiableAt ℝ g (F q) :=
    (hg.contDiffAt (hU.mem_nhds (hmap hq))).differentiableAt (by norm_num)
  let e : ℝ × P → ℝ := fun q => g (F q) (timeVelocity F q) (timeVelocity F q)
  have henergy (y : P) (hy : y ∈ W) (t : ℝ) (ht : t ∈ Ioo a b) :
      e (t, y) = e (0, y) := by
    have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (fun r => e (r, y)) 0 s := by
      have hq : (s, y) ∈ S := ⟨hs, hy⟩
      exact hasDerivAt_metric_speed_sq_zero (hgd _ hq) (hsymm _ (hmap hq)) (hpos _ (hmap hq))
        (hasDerivAt_timeVelocity ((hf _ hq).differentiableAt (by norm_num))) (hode _ hq)
    have heq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s _ => (hasDerivAt_const s (c := e (0, y))).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv.trans (deriv_const s _).symm) h0 rfl
    exact heq ht
  let c : ℝ := fderiv ℝ (fun y => e (0, y)) p w
  let m : ℝ → ℝ := fun t => g (F (t, p)) (timeVelocity F (t, p)) (parameterVelocity F w (t, p))
  have hm (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt m ((1 / 2 : ℝ) * c) t := by
    have hq : (t, p) ∈ S := ⟨ht, hp⟩
    have hf' := (hf _ hq).differentiableAt (by norm_num)
    let z := fderiv ℝ (fderiv ℝ F) (t, p) (0, w) (1, 0)
    have htime : HasDerivAt (fun s => (s, p)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (c := p))
    have hpar (u : ℝ) : HasDerivAt (fun s : ℝ => (t, p + s • w)) (0, w) u := by
      simpa using (hasDerivAt_const u (c := t)).prodMk
        (((hasDerivAt_id u).smul_const w).const_add p)
    have hw : HasDerivAt (fun s => parameterVelocity F w (s, p)) z t :=
      hasDerivAt_partialDeriv (hf _ hq) htime
    have hh := hasDerivAt_first_variation_pairing (x := fun s => F (s, p))
      (v := fun s => timeVelocity F (s, p)) (hgd _ hq) (hpos _ (hmap hq))
      (hasDerivAt_timeVelocity hf') (hode _ hq) hw
    have hpx : HasDerivAt (fun s : ℝ => F (t, p + s • w))
        (parameterVelocity F w (t, p)) 0 := by
      have h' := HasFDerivAt.comp_hasDerivAt 0 (l := F)
        (by simpa using hf'.hasFDerivAt) (hpar 0)
      exact h'
    have hpv : HasDerivAt (fun s : ℝ => timeVelocity F (t, p + s • w)) z 0 := by
      have h' := hasDerivAt_partialDeriv (f := F) (b := (1, 0))
        (by simpa using hf _ hq) (hpar 0)
      have he := (hf _ hq).isSymmSndFDerivAt (by norm_num) (1, 0) (0, w)
      simpa only [zero_smul, add_zero, z, timeVelocity, he] using h'
    have he := hasDerivAt_energy_variation
      (by simpa using hgd _ hq) (by simpa using hsymm _ (hmap hq)) hpx hpv
    have hclin : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hcd (u : ℝ) (hu : u ∈ Ioo a b) : DifferentiableAt ℝ (fun y => e (u, y)) p := by
      have hf' := hf (u, p) ⟨hu, hp⟩
      have hline : DifferentiableAt ℝ (fun y : P => (u, y)) p :=
        (differentiableAt_const u).prodMk differentiableAt_id
      have hv : DifferentiableAt ℝ (fun y : P => timeVelocity F (u, y)) p := by
        have hfd := (hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        exact (hfd.comp p hline).clm_apply (differentiableAt_const (1, 0))
      have hx : DifferentiableAt ℝ (fun y => F (u, y)) p :=
        (hf'.differentiableAt (by norm_num)).comp p hline
      have hmetric : DifferentiableAt ℝ (g ∘ fun y => F (u, y)) p :=
        DifferentiableAt.comp (G := V →L[ℝ] V →L[ℝ] ℝ) p (hgd (u, p) ⟨hu, hp⟩) hx
      exact (hmetric.clm_apply hv).clm_apply hv
    have hcs := HasFDerivAt.comp_hasDerivAt 0 (l := fun y => e (0, y))
      (by simpa using (hcd 0 h0).hasFDerivAt) hclin
    have hE : (fun s : ℝ => e (t, p + s • w)) =ᶠ[𝓝 0] (fun s => e (0, p + s • w)) := by
      have hW' : ∀ᶠ s : ℝ in 𝓝 0, p + s • w ∈ W :=
        hclin.continuousAt (by simpa using hW.mem_nhds hp)
      filter_upwards [hW'] with s hs
      exact henergy _ hs _ ht
    have hc : _ = c := he.unique (hcs.congr_of_eventuallyEq hE)
    apply hh.congr_deriv
    dsimp only [timeVelocity, parameterVelocity] at *
    simp only [zero_smul, add_zero] at hc
    linarith
  let l : ℝ → ℝ := fun t => m 0 + t * ((1 / 2 : ℝ) * c)
  have hl (t : ℝ) : HasDerivAt l ((1 / 2 : ℝ) * c) t := by
    simpa [l] using ((hasDerivAt_id t).mul_const ((1 / 2 : ℝ) * c)).const_add (m 0)
  have heq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
    (fun s hs => (hm s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hl s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hm s hs).deriv.trans (hl s).deriv.symm) h0 (by simp [l])
  have h := heq h1
  change m 1 - m 0 = _
  dsimp only [l] at h
  linarith

end

section
open ContinuousLinearMap MeasureTheory
open scoped Interval
noncomputable section


open OMA.S_mo_498715Proof.LocalFlow

private theorem exists_contDiff_extension_near
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set V} {p : V} (hS : IsOpen S) (hp : p ∈ S) {f : V → W}
    (hf : ContDiffOn ℝ ∞ f S) :
    ∃ g : C(V, W), ContDiff ℝ ∞ g ∧ (g : V → W) =ᶠ[𝓝 p] f ∧
      HasCompactSupport (g : V → W) := by
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hp)
  let B : ContDiffBump p := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let g : V → W := fun x => B x • f x
  have hsub : tsupport (B : V → ℝ) ⊆ S := by
    rw [B.tsupport_eq]
    intro x hx
    apply hδS
    exact lt_of_le_of_lt hx (half_lt_self hδ)
  have hz : ∀ x ∉ tsupport (B : V → ℝ), g x = 0 := by
    intro x hx
    have hB : B x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    simp [g, hB]
  have hsm : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ S
    · exact B.contDiffAt.smul (hf.contDiffAt (hS.mem_nhds hx))
    · have hx' : x ∉ tsupport (B : V → ℝ) := fun h => hx (hsub h)
      apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (B : V → ℝ)).isOpen_compl.mem_nhds hx'] with y hy
      exact hz y hy
  refine ⟨⟨g, hsm.continuous⟩, hsm, ?_, ?_⟩
  · filter_upwards [B.eventuallyEq_one] with x hx
    change B x • f x = f x
    rw [show B x = 1 from hx, one_smul]
  · apply (isCompact_closedBall p B.rOut).of_isClosed_subset (isClosed_tsupport g)
    rw [← B.tsupport_eq]
    apply closure_minimal _ (isClosed_tsupport (B : V → ℝ))
    intro x hx
    by_contra h
    exact hx (hz _ h)

private theorem ode_eqOn_of_initial_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → V} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {x y : ℝ → V}
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t)) t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t)
    (heq : x t₀ = y t₀) : EqOn x y (Ioo a b) := by
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hfc one_ne_zero
  exact ODE_solution_unique_of_mem_Ioo (K := K) (v := fun _ => f) (s := fun _ => univ)
    (fun _ _ => hK.lipschitzOnWith) ht₀
    (fun t ht => ⟨hx t ht, mem_univ _⟩) (fun t ht => ⟨hy t ht, mem_univ _⟩) heq


private theorem contDiff_flip
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    ContDiff ℝ ∞ (fun L : X →L[ℝ] Y →L[ℝ] Z => L.flip) := by
  let e : (X →L[ℝ] Y →L[ℝ] Z) ≃L[ℝ] (Y →L[ℝ] X →L[ℝ] Z) :=
    (flipₗᵢ ℝ X Y Z).toContinuousLinearEquiv
  change ContDiff ℝ ∞ (e : (X →L[ℝ] Y →L[ℝ] Z) → Y →L[ℝ] X →L[ℝ] Z)
  exact ContinuousLinearEquiv.contDiff (𝕜 := ℝ)
    (E := X →L[ℝ] Y →L[ℝ] Z) (F := Y →L[ℝ] X →L[ℝ] Z) e

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiffOn_metricAcceleration
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {U : Set V}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) :
    ContDiffOn ℝ ∞ (fun p : V × V => metricAcceleration g p.1 p.2)
      (U ×ˢ (univ : Set V)) := by
  have hfd := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hg |>.2
  intro p hp
  have h₀ := (hfd.contDiffAt (hU.mem_nhds hp.1)).comp p contDiff_fst.contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun q : V × V => q.2) p := contDiff_snd.contDiffAt
  have h₁ := (h₀.clm_apply hv).clm_apply hv
  have h₂ := (contDiff_flip.contDiffAt.comp p h₀).clm_apply hv
  have h₃ := (contDiff_flip.contDiffAt.comp p h₂).clm_apply hv
  have hi : (g p.1).IsInvertible := ⟨positiveDefiniteEquiv (g p.1) (hpos p.1 hp.1), rfl⟩
  have hgi : ContDiffAt ℝ ∞ (inverse ∘ g) p.1 :=
    hi.contDiffAt_map_inverse.comp p.1 (hg.contDiffAt (hU.mem_nhds hp.1))
  have hinv := hgi.comp p contDiff_fst.contDiffAt
  exact (hinv.clm_apply (h₁.sub ((contDiffAt_const (c := (1 / 2 : ℝ))).smul h₃))).neg.contDiffWithinAt

end

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem metricAcceleration_smul
    (g : V → V →L[ℝ] V →L[ℝ] ℝ) (x v : V) (c : ℝ) :
    metricAcceleration g x (c • v) = (c * c) • metricAcceleration g x v := by
  unfold metricAcceleration
  have heval : ((fderiv ℝ g x).flip (c • v)).flip (c • v) =
      (c * c) • ((fderiv ℝ g x).flip v).flip v := by
    ext w
    simp only [ContinuousLinearMap.flip_apply, map_smul, ContinuousLinearMap.smul_apply]
    rw [smul_smul]
  have hleft : (fderiv ℝ g x (c • v)) (c • v) =
      (c * c) • (fderiv ℝ g x v) v := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul]
  rw [heval, hleft, smul_comm (1 / 2 : ℝ) (c * c)]
  have he : (c * c) • ((fderiv ℝ g x v) v) -
      (c * c) • ((1 / 2 : ℝ) • ((fderiv ℝ g x).flip v).flip v) =
      (c * c) • (((fderiv ℝ g x v) v) - (1 / 2 : ℝ) • ((fderiv ℝ g x).flip v).flip v) :=
    (smul_sub (c * c) _ _).symm
  rw [he, map_smul, smul_neg]

end

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_local_metric_flow
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {U : Set V} {x : V}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hpos : ∀ y ∈ U, ∀ v ≠ 0, 0 < g y v v) :
    ∃ C : ℝ × (V × V) → V × V,
      (∀ᶠ q : ℝ × (V × V) in 𝓝 (0, (x, 0)), ContDiffAt ℝ ∞ C q) ∧
      (∀ᶠ y : V × V in 𝓝 (x, 0), C (0, y) = y) ∧
      (∀ᶠ q : ℝ × (V × V) in 𝓝 (0, (x, 0)),
        q.2.2 = 0 → C q = q.2) ∧
      ∀ᶠ q : ℝ × (V × V) in 𝓝 (0, (x, 0)),
        (C q).1 ∈ U ∧ HasDerivAt (fun t => C (t, q.2))
          ((C q).2, metricAcceleration g (C q).1 (C q).2) q.1 := by
  let p : V × V := (x, 0)
  let f : V × V → V × V := fun q => (q.2, metricAcceleration g q.1 q.2)
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ univ) :=
    contDiff_snd.contDiffOn.prodMk (contDiffOn_metricAcceleration hU hg hpos)
  obtain ⟨f', hfs, hfg, hfc⟩ := exists_contDiff_extension_near (p := p)
    (hU.prod isOpen_univ) ⟨hx, mem_univ _⟩ hf
  obtain ⟨C, hCs, hCinit, hCode⟩ := exists_smooth_local_flow f' hfs p
  have hCi : C (0, p) = p := hCinit.self_of_nhds
  have hcc := hCs.self_of_nhds.continuousAt
  refine ⟨C, hCs, hCinit, ?_, ?_⟩
  · obtain ⟨A, B, hA, hA₀, hB, hpB, hAB⟩ := mem_nhds_prod_iff'.mp hCode
    obtain ⟨r, hr, hsubset⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hA₀)
    have hr₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
    have hrA : Ioo (-r) r ⊆ A := by
      intro t ht
      apply hsubset
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hnear : ∀ᶠ y in 𝓝 p, y ∈ B ∧ C (0, y) = y ∧ f' y = f y := by
      filter_upwards [hB.mem_nhds hpB, hCinit, hfg] with y h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
    have hnear' := continuous_snd.continuousAt (x := ((0 : ℝ), p)) hnear
    have htime := continuous_fst.continuousAt (x := ((0 : ℝ), p))
      (isOpen_Ioo.mem_nhds hr₀)
    filter_upwards [hnear', htime] with q hq ht
    intro hv
    have hz : f' q.2 = 0 := by
      rw [hq.2.2]
      simp [f, hv, metricAcceleration]
    exact ode_eqOn_of_initial_eq (hfs.of_le (by simp)) hfc hr₀
      (x := fun t => C (t, q.2)) (y := fun _ => q.2)
      (fun t ht => hAB (show (t, q.2) ∈ A ×ˢ B from ⟨hrA ht, hq.1⟩))
      (fun t _ => hz.symm ▸ hasDerivAt_const t (c := q.2)) hq.2.1 ht
  · have hfg' : ∀ᶠ q : ℝ × (V × V) in 𝓝 (0, p), f' (C q) = f (C q) :=
      hcc.eventually (hCi.symm ▸ hfg)
    have hmap : ∀ᶠ q : ℝ × (V × V) in 𝓝 (0, p), (C q).1 ∈ U :=
      hcc.fst (by simpa [hCi, p] using hU.mem_nhds hx)
    filter_upwards [hCode, hfg', hmap] with q h₁ h₂ h₃
    exact ⟨h₃, by simpa only [h₂, f] using h₁⟩

end


private theorem hessian_nonnegative_of_isLocalMin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {p : V} (hf : ContDiffAt ℝ 2 f p) (hmin : IsLocalMin f p) (v : V) :
    0 ≤ fderiv ℝ (fderiv ℝ f) p v v := by
  let l : ℝ → V := fun t => p + t • v
  have hld (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using ((hasDerivAt_id t).smul_const v).const_add p
  have h0 : l 0 = p := by simp [l]
  let F := f ∘ l
  have hF : IsLocalMin F 0 := by
    exact (h0 ▸ hmin : IsLocalMin f (l 0)).comp_continuous (hld 0).continuousAt
  have hdiff : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ f (l t) := by
    have h := hf.eventually (by norm_num)
    have h' : ∀ᶠ y in 𝓝 (l 0), DifferentiableAt ℝ f y := by
      rw [h0]
      exact h.mono fun _ hv => hv.differentiableAt (by norm_num)
    exact (hld 0).continuousAt.eventually h' 
  have hdeq : deriv F =ᶠ[𝓝 0] fun t => fderiv ℝ f (l t) v := by
    filter_upwards [hdiff] with t ht
    exact (HasFDerivAt.comp_hasDerivAt t (l := f) ht.hasFDerivAt (hld t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (l 0) := by
    rw [h0]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd' := HasFDerivAt.comp_hasDerivAt 0 (l := fderiv ℝ f) hfd.hasFDerivAt (hld 0)
  have hd := hd'.clm_apply (hasDerivAt_const 0 (c := v))
  have he : deriv (deriv F) 0 = fderiv ℝ (fderiv ℝ f) p v v := by
    refine hdeq.deriv_eq.trans ?_
    simpa only [Function.comp_apply, map_zero, add_zero, h0] using hd.deriv
  by_contra! hn
  have hFc : ContinuousAt F 0 := by
    apply ContinuousAt.comp _ (hld 0).continuousAt
    rw [h0]
    exact hf.continuousAt
  have hmax := isLocalMax_of_deriv_deriv_neg (f := F) (x₀ := 0)
    (he.symm ▸ hn : deriv (deriv F) 0 < 0) hF.deriv_eq_zero
    hFc
  have hconstant : F =ᶠ[𝓝 0] fun _ => F 0 := by
    filter_upwards [hF, hmax] with t h₁ h₂
    exact le_antisymm h₂ h₁
  have hdd : deriv F =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hconstant.deriv] with t ht
    exact ht.trans (deriv_const t (F 0))
  exact (ne_of_lt hn) (he.symm.trans (hdd.deriv_eq.trans (deriv_const 0 0)))

private theorem hessian_isPosSemidef_of_isLocalMin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {p : V} (hf : ContDiffAt ℝ 2 f p) (hmin : IsLocalMin f p) :
    (fderiv ℝ (fderiv ℝ f) p).toBilinForm.IsPosSemidef := by
  exact ⟨⟨fun v w => hf.isSymmSndFDerivAt (by norm_num) v w⟩,
    ⟨fun v => hessian_nonnegative_of_isLocalMin hf hmin v⟩⟩

private theorem velocity_derivative_invertible_of_initial_data
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : ℝ × (X × V) → V} {x : X} {v z : V}
    (hF : ContDiffAt ℝ 2 F (0, (x, v)))
    (hinit : ∀ᶠ w in 𝓝 v, F (0, (x, w)) = z)
    (hvel : ∀ᶠ w in 𝓝 v, fderiv ℝ F (0, (x, w)) (1, 0) = w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      IsInvertible (t⁻¹ • ((fderiv ℝ F (t, (x, v))).comp
        ((inr ℝ ℝ (X × V)).comp (inr ℝ X V)))) := by
  let Q := ℝ × (X × V)
  let j : V →L[ℝ] Q := (inr ℝ ℝ (X × V)).comp (inr ℝ X V)
  let L : (Q →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := (compL ℝ V Q V).flip j
  let J : ℝ → V →L[ℝ] V := fun t => L (fderiv ℝ F (t, (x, v)))
  have ht : HasDerivAt (fun t : ℝ => (t, (x, v))) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (c := (x, v)))
  have hw : HasFDerivAt (fun w : V => ((0 : ℝ), (x, w))) j v := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) v (c := (0 : ℝ))).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) v (c := x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    simp [j]
  have hd := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hinit' : (fun w => F (0, (x, w))) =ᶠ[𝓝 v] (fun _ => z) := hinit
  have hlin := (HasFDerivAt.comp v (g := F)
    (hF.differentiableAt (by norm_num)).hasFDerivAt hw).congr_of_eventuallyEq hinit'.symm
  have hz : J 0 = 0 := (hasFDerivAt_const (𝕜 := ℝ) v (c := z)).unique hlin |>.symm
  let ev : (Q →L[ℝ] V) →L[ℝ] V := apply ℝ V (1, 0)
  have hvel' : (fun w => ev (fderiv ℝ F (0, (x, w)))) =ᶠ[𝓝 v] id := hvel
  have hvelDeriv := (ev.hasFDerivAt.comp v (hd.comp v hw)).congr_of_eventuallyEq hvel'.symm
  have hD (w : V) : fderiv ℝ (fderiv ℝ F) (0, (x, v)) (j w) (1, 0) = w :=
    congrArg (fun a : V →L[ℝ] V => a w) (hvelDeriv.unique (hasFDerivAt_id (𝕜 := ℝ) v))
  have hJ : HasDerivAt J (ContinuousLinearMap.id ℝ V) 0 := by
    have h := L.hasFDerivAt.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt 0 (l := fderiv ℝ F) hd ht)
    apply h.congr_deriv
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (fderiv ℝ F) (0, (x, v)) (1, 0) (j w) = w
    rw [hF.isSymmSndFDerivAt (by norm_num) (1, 0) (j w), hD]
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, IsInvertible (t⁻¹ • (J (0 + t) - J 0)) :=
    hJ.tendsto_slope_zero_right ((ContinuousLinearEquiv.refl ℝ V).nhds)
  rw [hz] at hi
  simpa only [zero_add, sub_zero, J, L, flip_apply, compL_apply] using hi

private theorem exists_local_endpoint_coordinates
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : ℝ × (V × V) → V} {x : V}
    {R : ℝ} (hR : 0 < R)
    (hF : ∀ᶠ q : ℝ × (V × V) in 𝓝 (0, (x, 0)), ContDiffAt ℝ ∞ F q)
    (hinit : ∀ᶠ w : V in 𝓝 0, F (0, (x, w)) = x)
    (hvel : ∀ᶠ w : V in 𝓝 0, fderiv ℝ F (0, (x, w)) (1, 0) = w)
    (hrest : ∀ᶠ t : ℝ in 𝓝 0, F (t, (x, 0)) = x) :
    ∃ H : ℝ, 0 < H ∧ H < R ∧
      ∃ e : OpenPartialHomeomorph (V × V) (V × V),
        (x, 0) ∈ e.source ∧ (x, x) ∈ e.target ∧ e.symm (x, x) = (x, 0) ∧
        (∀ z, e z = (z.1, F (H, (z.1, H⁻¹ • z.2)))) ∧
        ContDiffAt ℝ ∞ e.symm (x, x) := by
  have hF0 := (hF.self_of_nhds).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hi := velocity_derivative_invertible_of_initial_data hF0 hinit hvel
  have hF' : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ ∞ F (t, (x, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt hF
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < R ∧ ContDiffAt ℝ ∞ F (t, (x, 0)) ∧ F (t, (x, 0)) = x ∧
      IsInvertible (t⁻¹ • (fderiv ℝ F (t, (x, 0))).comp
        ((inr ℝ ℝ (V × V)).comp (inr ℝ V V))) := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR), hF'.filter_mono nhdsWithin_le_nhds, hrest.filter_mono nhdsWithin_le_nhds, hi] with t ht hlt hFd hr hi
    exact ⟨ht, hlt, hFd, hr, hi⟩
  obtain ⟨H, hH, hHR, hFH, hr, B, hB⟩ := hevent.exists
  let q : V × V := (x, 0)
  let C : (V × V) →L[ℝ] (V × V) :=
    (fst ℝ V V).prod (H⁻¹ • snd ℝ V V)
  let A : V × V → ℝ × (V × V) := fun z => (H, C z)
  have hAq : A q = (H, (x, 0)) := by simp [A, q, C]
  let φ : V × V → V × V := fun z => (z.1, F (A z))
  have hA : ContDiff ℝ ∞ A := contDiff_const.prodMk C.contDiff
  have hφ : ContDiffAt ℝ ∞ φ q :=
    contDiff_fst.contDiffAt.prodMk ((hAq.symm ▸ hFH).comp q hA.contDiffAt)
  let D := (fderiv ℝ F (H, (x, 0))).comp ((inr ℝ ℝ (V × V)).comp C)
  have hD : HasFDerivAt (fun z => F (A z)) D q := by
    have hd : HasFDerivAt A ((inr ℝ ℝ (V × V)).comp C) q := by
      refine ((hasFDerivAt_const (𝕜 := ℝ) q (c := H)).prodMk C.hasFDerivAt).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro z
      simp
    exact (HasFDerivAt.comp q (g := F)
      (hAq.symm ▸ (hFH.differentiableAt (by simp)).hasFDerivAt) hd)
  have hvert (w : V) : D (0, w) = B w := by
    change fderiv ℝ F (H, (x, 0)) (0, (0, H⁻¹ • w)) = B w
    rw [← ContinuousLinearEquiv.coe_coe, hB]
    change _ = H⁻¹ • fderiv ℝ F (H, (x, 0)) (0, (0, w))
    rw [← map_smul]
    simp
  let L := (ContinuousLinearEquiv.refl ℝ V).skewProd B (D.comp (inl ℝ V V))
  have hφD : HasFDerivAt φ (L : (V × V) →L[ℝ] (V × V)) q := by
    refine ((hasFDerivAt_fst (p := q)).prodMk hD).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    change (z.1, D z) = (z.1, B z.2 + D (z.1, 0))
    rw [← hvert, ← map_add]
    simp
  let e := hφ.toOpenPartialHomeomorph φ hφD (by simp)
  have hq : q ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hφ hφD (by simp)
  have hφq : φ q = (x, x) := by
    change (x, F (A q)) = (x, x)
    rw [hAq, hr]
  refine ⟨H, hH, hHR, e, hq, ?_, ?_, fun _ => rfl, ?_⟩
  · exact hφq ▸ e.map_source hq
  · rw [← hφq]
    exact e.left_inv hq
  · rw [← hφq]
    exact ContDiffAt.to_localInverse hφ hφD (by simp)

private theorem bilinear_cauchy_schwarz_sq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ v w, g v w = g w v)
    (hp : ∀ v ≠ 0, 0 < g v v) (v w : V) :
    (g v w)^2 ≤ g v v * g w w := by
  by_cases hw : w = 0
  · simp [hw]
  have hww := hp w hw
  let u := g w w • v - g v w • w
  have hu : 0 ≤ g u u := by
    by_cases huz : u = 0
    · simp [huz]
    · exact (hp u huz).le
  have h : 0 ≤ g w w * (g v v * g w w - (g v w)^2) := by
    dsimp [u] at hu
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs w v] at hu
    nlinarith only [hu]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hww)

private theorem radial_endpoint_bound
    {a b : ℝ} (hab : a ≤ b) {e m k : ℝ → ℝ}
    (hec : ContinuousOn e (Icc a b))
    (he : ∀ t ∈ Ioo a b, HasDerivAt e (2 * m t) t)
    (hm : ContinuousOn m (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (he0 : ∀ t ∈ Icc a b, 0 ≤ e t) (hk0 : ∀ t ∈ Icc a b, 0 ≤ k t)
    (hbound : ∀ t ∈ Icc a b, (m t)^2 ≤ e t * (k t)^2) :
    Real.sqrt (e b) - Real.sqrt (e a) ≤ ∫ t in a..b, k t := by
  let R : ℝ → ℝ := fun ε => Real.sqrt (e b + ε) - Real.sqrt (e a + ε)
  have hlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (e b) - Real.sqrt (e a))) := by
    have hR : Continuous R :=
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).sub
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    have hR0 : ContinuousAt R 0 := hR.continuousAt
    have h0 : R 0 = Real.sqrt (e b) - Real.sqrt (e a) := by simp [R]
    rw [← h0]
    exact hR0.continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < e t + ε := add_pos_of_nonneg_of_pos (he0 t ht) hε'
  let j : ℝ → ℝ := fun t => 2 * m t / (2 * Real.sqrt (e t + ε))
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => Real.sqrt (e s + ε)) (j t) t :=
    ((he t ht).add_const ε).sqrt (hpos t (Ioo_subset_Icc_self ht)).ne'
  have hjc : ContinuousOn j (Icc a b) :=
    (continuousOn_const.mul hm).div
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (hec.add continuousOn_const)))
      (fun t ht => mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hpos t ht)).ne')
  have hji : IntervalIntegrable j volume a b := hjc.intervalIntegrable_of_Icc hab
  have hki : IntervalIntegrable k volume a b := hk.intervalIntegrable_of_Icc hab
  have hdiff : (∫ t in a..b, j t) = R ε := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (Real.continuous_sqrt.comp_continuousOn (hec.add continuousOn_const)) hder hji
  rw [← hdiff]
  apply intervalIntegral.integral_mono_on hab hji hki
  intro t ht
  have hroot := Real.sqrt_pos.2 (hpos t ht)
  have hsquare : (m t)^2 ≤ (k t * Real.sqrt (e t + ε))^2 := by
    rw [mul_pow, Real.sq_sqrt (hpos t ht).le]
    exact (hbound t ht).trans (by nlinarith [mul_nonneg hε'.le (sq_nonneg (k t))])
  have hmb := le_of_sq_le_sq hsquare (mul_nonneg (hk0 t ht) hroot.le)
  exact (div_le_iff₀ (mul_pos two_pos hroot)).2 (by nlinarith)

section

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem endpoint_energy_identity
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {U : Set V} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hsymm : ∀ x ∈ U, ∀ v w, g x v w = g x w v)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {W : Set (V × V)} (hW : IsOpen W)
    {F : ℝ × (V × V) → V} {S : ℝ × (V × V) → V}
    (hF : ContDiffOn ℝ 2 F (Ioo a b ×ˢ W))
    (hmap : MapsTo F (Ioo a b ×ˢ W) U)
    (hode : ∀ q ∈ Ioo a b ×ˢ W, HasDerivAt (fun t => S (t, q.2))
      (metricAcceleration g (F q) (S q)) q.1)
    (hvel : ∀ q ∈ Ioo a b ×ˢ W, HasDerivAt (fun t => F (t, q.2)) (S q) q.1)
    (hinit : ∀ p ∈ W, F (0, p) = p.1) (hfin : ∀ p ∈ W, F (1, p) = p.2)
    {p : V × V} (hp : p ∈ W) (w : V × V) :
    fderiv ℝ (fun y => g y.1 (S (0, y)) (S (0, y))) p w =
      2 * (g p.2 (S (1, p)) w.2 - g p.1 (S (0, p)) w.1) := by
  let D := Ioo a b ×ˢ W
  have hD : IsOpen D := isOpen_Ioo.prod hW
  have hzero : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
  have hone : (1 : ℝ) ∈ Ioo a b := ⟨by linarith, hb⟩
  have hf (q : ℝ × (V × V)) (hq : q ∈ D) : DifferentiableAt ℝ F q :=
    (hF.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)
  have hs (q : ℝ × (V × V)) (hq : q ∈ D) : timeVelocity F q = S q :=
    (hasDerivAt_timeVelocity (hf q hq)).unique (hvel q hq)
  have hh (q : ℝ × (V × V)) (hq : q ∈ D) :
      HasDerivAt (fun t => timeVelocity F (t, q.2))
        (metricAcceleration g (F q) (timeVelocity F q)) q.1 := by
    rw [hs q hq]
    apply (hode q hq).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hq.1] with t ht
    exact hs (t, q.2) ⟨ht, hq.2⟩
  have hinit' : (fun y => F (0, y)) =ᶠ[𝓝 p] Prod.fst :=
    Filter.mem_of_superset (hW.mem_nhds hp) hinit
  have hfin' : (fun y => F (1, y)) =ᶠ[𝓝 p] Prod.snd :=
    Filter.mem_of_superset (hW.mem_nhds hp) hfin
  have hp₀ : parameterVelocity F w (0, p) = w.1 := by
    rw [← parameterVelocity_eq (hf (0, p) ⟨hzero, hp⟩) w, hinit'.fderiv_eq]
    rw [fderiv_fst]
    rfl
  have hp₁ : parameterVelocity F w (1, p) = w.2 := by
    rw [← parameterVelocity_eq (hf (1, p) ⟨hone, hp⟩) w, hfin'.fderiv_eq]
    rw [fderiv_snd]
    rfl
  have hE : (fun y => g (F (0, y)) (timeVelocity F (0, y)) (timeVelocity F (0, y))) =ᶠ[𝓝 p]
       (fun y => g y.1 (S (0, y)) (S (0, y))) := by
    filter_upwards [hW.mem_nhds hp] with y hy
    rw [hinit y hy, hs _ ⟨hzero, hy⟩]
  have he := boundary_first_variation hU (hg.of_le (by norm_num)) hsymm hpos
    ha hb hW hp hF hmap hh w
  rw [hinit p hp, hfin p hp, hs (0, p) ⟨hzero, hp⟩, hs (1, p) ⟨hone, hp⟩, hp₀, hp₁,
    hE.fderiv_eq] at he
  linarith

private theorem endpoint_energy_eq_at_time
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {U : Set V} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hsymm : ∀ x ∈ U, ∀ v w, g x v w = g x w v)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v)
    {a b : ℝ} (hzero : (0 : ℝ) ∈ Ioo a b)
    {x v : ℝ → V} (hmap : MapsTo x (Ioo a b) U)
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (metricAcceleration g (x t) (v t)) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    g (x t) (v t) (v t) = g (x 0) (v 0) (v 0) := by
  let e : ℝ → ℝ := fun s => g (x s) (v s) (v s)
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt e 0 s :=
    hasDerivAt_metric_speed_sq_zero
      ((hg.contDiffAt (hU.mem_nhds (hmap hs))).differentiableAt (by simp))
      (hsymm _ (hmap hs)) (hpos _ (hmap hs)) (hx s hs) (hv s hs)
  exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hasDerivAt_const s (c := e 0)).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv.trans (deriv_const s _).symm) hzero rfl ht

end

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem metric_flow_rescale
    {g : V → V →L[ℝ] V →L[ℝ] ℝ}
    {C : ℝ × (V × V) → V × V} {p : V × V} {H t : ℝ}
    (h : HasDerivAt (fun s => C (s, p))
      ((C (H * t, p)).2, metricAcceleration g (C (H * t, p)).1 (C (H * t, p)).2) (H * t)) :
    HasDerivAt (fun s => ((C (H * s, p)).1, H • (C (H * s, p)).2))
      (H • (C (H * t, p)).2, metricAcceleration g (C (H * t, p)).1
        (H • (C (H * t, p)).2)) t := by
  have hc : HasDerivAt (fun s : ℝ => H * s) H t := by
    simpa using (hasDerivAt_id t).const_mul H
  have hd := h.scomp t hc
  have h₁ := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t hd
  have h₂ := ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t hd).const_smul H
  rw [metricAcceleration_smul]
  have h₁' : HasDerivAt (fun s => (C (H * s, p)).1) (H • (C (H * t, p)).2) t := h₁
  have h₂' : HasDerivAt (fun s => H • (C (H * s, p)).2)
      (H • H • metricAcceleration g (C (H * t, p)).1 (C (H * t, p)).2) t := h₂
  simpa only [smul_smul] using h₁'.prodMk h₂'

private theorem exists_endpoint_flow
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {U : Set V} {x : V}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hpos : ∀ y ∈ U, ∀ v ≠ 0, 0 < g y v v) :
    ∃ a b : ℝ, a < 0 ∧ 1 < b ∧
      ∃ (W : Set (V × V)) (Z : ℝ × (V × V) → V × V)
        (e : OpenPartialHomeomorph (V × V) (V × V)),
        IsOpen W ∧ (x, x) ∈ W ∧ W ⊆ e.target ∧
        ContDiffOn ℝ 2 e.symm W ∧
        (∀ p ∈ W, ContDiffAt ℝ ∞ e (e.symm p)) ∧
        ContDiffOn ℝ 2 Z (Ioo a b ×ˢ W) ∧
        (∀ p ∈ W, ContDiffOn ℝ ∞ (fun t => Z (t, p)) (Ioo a b)) ∧
        (∀ p ∈ W, Z (0, p) = e.symm p ∧ (Z (0, p)).1 = p.1 ∧ (Z (1, p)).1 = p.2) ∧
        (∀ y, (y, y) ∈ W → (Z (0, (y, y))).2 = 0) ∧
        ∀ q ∈ Ioo a b ×ˢ W, (Z q).1 ∈ U ∧
          HasDerivAt (fun t => Z (t, q.2))
            ((Z q).2, metricAcceleration g (Z q).1 (Z q).2) q.1 := by
  obtain ⟨C, hCs, hCinit, hCrest, hCode⟩ := exists_local_metric_flow hU hx hg hpos
  obtain ⟨A, B, hA, hA₀, hB, hB₀, hAB⟩ := mem_nhds_prod_iff'.mp (hCs.and (hCode.and hCrest))
  obtain ⟨R, hR, hRA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hA₀)
  let F : ℝ × (V × V) → V := fun q => (C q).1
  have hF : ∀ᶠ q : ℝ × (V × V) in 𝓝 (0, (x, 0)), ContDiffAt ℝ ∞ F q :=
    hCs.mono fun q hq => hq.fst
  have hinit : ∀ᶠ w : V in 𝓝 0, C (0, (x, w)) = (x, w) :=
    (continuous_const.prodMk continuous_id).continuousAt hCinit
  have hvel : ∀ᶠ w : V in 𝓝 0, fderiv ℝ F (0, (x, w)) (1, 0) = w := by
    have h := (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
      (hCs.and hCode)
    filter_upwards [h, hinit] with w hw hi
    have hd := hasDerivAt_timeVelocity ((hw.1.fst).differentiableAt (by simp))
    have h := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt 0 hw.2.2
    have hh : HasDerivAt (fun t => F (t, (x, w))) (C (0, (x, w))).2 0 := h
    rw [hi] at hh
    exact hd.unique hh
  obtain ⟨H, hH, hHR, e, hsource, htarget, hes₀, he, hes⟩ :=
    exists_local_endpoint_coordinates hR hF (hinit.mono fun w h => congrArg Prod.fst h)
      hvel (by
        have h : ∀ᶠ t : ℝ in 𝓝 0, (0 : V) = 0 → C (t, (x, 0)) = (x, 0) :=
          (continuous_id.prodMk continuous_const).continuousAt hCrest
        exact h.mono fun t ht => congrArg Prod.fst (ht rfl))
  let D : V × V → V × V := fun p => ((e.symm p).1, H⁻¹ • (e.symm p).2)
  have hD₀ : D (x, x) = (x, 0) := by simp [D, hes₀]
  have hDc : ContDiffAt ℝ ∞ D (x, x) :=
    hes.fst.prodMk ((contDiffAt_const (c := H⁻¹)).smul hes.snd)
  have hB' : ∀ᶠ p in 𝓝 (x, x), D p ∈ B := by
    apply hDc.continuousAt
    rw [hD₀]
    exact hB.mem_nhds hB₀
  have hI' : ∀ᶠ p in 𝓝 (x, x), C (0, D p) = D p :=
    hDc.continuousAt.eventually (hD₀.symm ▸ hCinit)
  have hWn : ∀ᶠ p in 𝓝 (x, x),
      p ∈ e.target ∧ ContDiffAt ℝ 2 e.symm p ∧ D p ∈ B ∧ C (0, D p) = D p ∧
      (p.1, (0 : V)) ∈ e.source ∧ (p.1, (0 : V)) ∈ B := by
    have hj : Continuous (fun p : V × V => (p.1, (0 : V))) :=
      continuous_fst.prodMk continuous_const
    have hS' : ∀ᶠ p : V × V in 𝓝 (x, 0), p ∈ e.source := e.open_source.mem_nhds hsource
    have hB'₀ : ∀ᶠ p : V × V in 𝓝 (x, 0), p ∈ B := hB.mem_nhds hB₀
    have hSB : ∀ᶠ p : V × V in 𝓝 (x, x), (p.1, (0 : V)) ∈ e.source ∧ (p.1, (0 : V)) ∈ B :=
      (hj.continuousAt (x := (x, x))).eventually (hS'.and hB'₀)
    have hs₂ : ContDiffAt ℝ 2 e.symm (x, x) := hes.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    filter_upwards [e.open_target.mem_nhds htarget, hs₂.eventually (by norm_num), hB', hI', hSB] with p h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp hWn
  let a := -R / H
  let b := R / H
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hR) hH
  have hb : 1 < b := (lt_div_iff₀ hH).mpr (by simpa using hHR)
  have hAB' (q : ℝ × (V × V)) (hq : q ∈ Ioo a b ×ˢ W) : (H * q.1, D q.2) ∈ A ×ˢ B := by
    refine ⟨hRA ?_, (hWsub hq.2).2.2.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [(div_lt_iff₀ hH).mp hq.1.1],
      by linarith [(lt_div_iff₀ hH).mp hq.1.2]⟩
  let Z : ℝ × (V × V) → V × V := fun q =>
    ((C (H * q.1, D q.2)).1, H • (C (H * q.1, D q.2)).2)
  have hZinit (p) (hp : p ∈ W) : Z (0, p) = e.symm p := by
    have h₀ := (hWsub hp).2.2.2.1
    change ((C (H * 0, D p)).1, H • (C (H * 0, D p)).2) = e.symm p
    rw [mul_zero, h₀]
    change ((e.symm p).1, H • H⁻¹ • (e.symm p).2) = e.symm p
    rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
  refine ⟨a, b, ha, hb, W, Z, e, hW, hxW, fun p hp => (hWsub hp).1,
    fun p hp => (hWsub hp).2.1.contDiffWithinAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h₁ : (1 : ℝ) ∈ Ioo a b := ⟨by linarith, hb⟩
    have hp₁ : (H, D p) ∈ A ×ˢ B := by
      simpa [mul_one] using hAB' (1, p) ⟨h₁, hp⟩
    have hC := (hAB hp₁).1.fst
    have hA : ContDiff ℝ ∞ (fun z : V × V => (H, (z.1, H⁻¹ • z.2))) :=
      contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.smul contDiff_snd))
    rw [show (e : V × V → V × V) = _ from funext he]
    exact contDiffAt_fst.prodMk (hC.comp (f := fun q : V × V => (H, (q.1, H⁻¹ • q.2))) (e.symm p) hA.contDiffAt)
  · intro q hq
    have hc : ContDiffAt ℝ 2 C (H * q.1, D q.2) := (hAB (hAB' q hq)).1.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    have he' : ContDiffAt ℝ 2 e.symm q.2 := (hWsub hq.2).2.1
    have hd : ContDiffAt ℝ 2 D q.2 :=
      he'.fst.prodMk ((contDiffAt_const (c := H⁻¹)).smul he'.snd)
    have hj : ContDiffAt ℝ 2 (fun r : ℝ × (V × V) => (H * r.1, D r.2)) q :=
      (contDiffAt_const.mul contDiff_fst.contDiffAt).prodMk
        (hd.comp q contDiff_snd.contDiffAt)
    have h := hc.comp q hj
    exact (h.fst.prodMk ((contDiffAt_const (c := H)).smul h.snd)).contDiffWithinAt
  · intro p hp t ht
    have hc := (hAB (hAB' (t, p) ⟨ht, hp⟩)).1
    have hj : ContDiffAt ℝ ∞ (fun r : ℝ => (H * r, D p)) t :=
      (contDiffAt_const.mul contDiff_id.contDiffAt).prodMk contDiffAt_const
    have h := hc.comp t hj
    exact (h.fst.prodMk ((contDiffAt_const (c := H)).smul h.snd)).contDiffWithinAt
  · intro p hp
    have h₁ := e.right_inv (hWsub hp).1
    rw [he] at h₁
    have h₁₁ := congrArg Prod.fst h₁
    have h₁₂ := congrArg Prod.snd h₁
    refine ⟨hZinit p hp, (congrArg Prod.fst (hZinit p hp)).trans h₁₁, ?_⟩
    change (C (H * 1, D p)).1 = p.2
    rw [mul_one]
    exact h₁₂
  · intro y hy
    -- The point (y, 0) also lies in the inverse function neighborhood after shrinking W.
    have hys : (y, (0 : V)) ∈ e.source := (hWsub hy).2.2.2.2.1
    have hyB : (y, (0 : V)) ∈ B := (hWsub hy).2.2.2.2.2
    have hHA : H ∈ A := hRA (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hH])
    have hstation : C (H, (y, 0)) = (y, 0) :=
      (hAB (show (H, (y, (0 : V))) ∈ A ×ˢ B from ⟨hHA, hyB⟩)).2.2 rfl
    have hey : e (y, 0) = (y, y) := by
      rw [he]
      simp [F, hstation]
    rw [hZinit (y, y) hy, ← hey, e.left_inv hys]
  · intro q hq
    have h := (hAB (hAB' q hq)).2.1
    exact ⟨h.1, metric_flow_rescale h.2⟩

end

end
end

section
open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem mixed_endpoint_hessian_nondegenerate
    {W : Set (V × V)} (hW : IsOpen W)
    {e : OpenPartialHomeomorph (V × V) (V × V)} (hWe : W ⊆ e.target)
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {f : V × V → ℝ} {p : V × V}
    (hp : p ∈ W) (hf : ContDiffAt ℝ 2 f p)
    (he : DifferentiableAt ℝ e (e.symm p)) (hes : DifferentiableAt ℝ e.symm p)
    (hfirst : ∀ z ∈ W, (e.symm z).1 = z.1)
    (hder : ∀ z ∈ W, ∀ u : V, fderiv ℝ f z (u, 0) =
      -2 * g z.1 (e.symm z).2 u)
    (hpos : ∀ u ≠ 0, 0 < g p.1 u u)
    (u : V) (hu : ∀ w : V, fderiv ℝ (fderiv ℝ f) p (u, 0) (0, w) = 0) :
    u = 0 := by
  let A := fderiv ℝ e (e.symm p)
  let B := fderiv ℝ e.symm p
  have h₁ : (fun z => e.symm (e z)) =ᶠ[𝓝 (e.symm p)] id := by
    filter_upwards [e.open_source.mem_nhds (e.map_target (hWe hp))] with z hz
    exact e.left_inv hz
  have hi : B.comp A = ContinuousLinearMap.id ℝ (V × V) := by
    have h := hes.hasFDerivAt
    rw [← e.right_inv (hWe hp)] at h
    simpa only [A, B, e.right_inv (hWe hp)] using
      ((h.comp (e.symm p) he.hasFDerivAt).congr_of_eventuallyEq h₁.symm).unique
        (hasFDerivAt_id _)
  let z : V × V := A (0, u)
  have hz : B z = (0, u) := congrArg (fun C : (V × V) →L[ℝ] (V × V) => C (0, u)) hi
  have hfirst' : (fun q => (e.symm q).1) =ᶠ[𝓝 p] Prod.fst :=
    Filter.mem_of_superset (hW.mem_nhds hp) hfirst
  have hB : (B z).1 = z.1 := by
    have h := ((fst ℝ V V).hasFDerivAt.comp p hes.hasFDerivAt).congr_of_eventuallyEq hfirst'.symm
    exact congrArg (fun C : (V × V) →L[ℝ] V => C z) (h.unique (hasFDerivAt_fst (p := p)))
  have hz' : z = (0, z.2) := Prod.ext (by rw [← hB, hz]) rfl
  let k : V → V × V := fun w => (p.1, w)
  have hk : HasFDerivAt k (inr ℝ V V) p.2 := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) p.2 (c := p.1)).prodMk (hasFDerivAt_id p.2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    rfl
  have hkW : ∀ᶠ w in 𝓝 p.2, k w ∈ W :=
    (hk.continuousAt.eventually (show ∀ᶠ z in 𝓝 (k p.2), z ∈ W from hW.mem_nhds hp))
  let L : ((V × V) →L[ℝ] ℝ) →L[ℝ] ℝ := apply ℝ ℝ (u, 0)
  let Q : V →L[ℝ] ℝ := (-2 : ℝ) • (g p.1).flip u
  have hder' : (fun w => L (fderiv ℝ f (k w))) =ᶠ[𝓝 p.2]
      (fun w => Q (e.symm (k w)).2) := by
    filter_upwards [hkW] with w hw
    simpa [L, Q, k] using hder (k w) hw u
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hdl := L.hasFDerivAt.comp p.2 (hd.comp p.2 hk)
  have hdr := Q.hasFDerivAt.comp p.2
    ((snd ℝ V V).hasFDerivAt.comp p.2 (hes.hasFDerivAt.comp p.2 hk))
  have hc := (hdl.congr_of_eventuallyEq hder'.symm).unique hdr
  have h := congrArg (fun C : V →L[ℝ] ℝ => C z.2) hc
  change fderiv ℝ (fderiv ℝ f) p (0, z.2) (u, 0) = -2 * g p.1 (B (0, z.2)).2 u at h
  have hz'' : B (0, z.2) = (0, u) := hz' ▸ hz
  rw [hz'', hf.isSymmSndFDerivAt (by norm_num) (0, z.2) (u, 0), hu] at h
  by_contra H
  have := hpos u H
  linarith

end

section

open ContinuousLinearMap OMA.S_mo_498715Proof
open scoped BigOperators

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem hessian_comp_clm {f : Y → ℝ} {p : X} (L : X →L[ℝ] Y)
    (hf : ContDiffAt ℝ 2 f (L p)) (u v : X) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) p u v =
      fderiv ℝ (fderiv ℝ f) (L p) (L u) (L v) := by
  let C : (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) := (compL ℝ X Y ℝ).flip L
  have h : (fderiv ℝ (f ∘ L)) =ᶠ[𝓝 p] C ∘ (fderiv ℝ f) ∘ L := by
    have H : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 f (L x) :=
      L.continuous.continuousAt.eventually (hf.eventually (by norm_num))
    filter_upwards [H] with x hx
    simpa only [L.fderiv, Function.comp_apply, C, flip_apply, compL_apply] using
      fderiv_comp x (hx.differentiableAt (by norm_num)) L.differentiableAt
  rw [h.fderiv_eq]
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact congrArg (fun A : X →L[ℝ] (X →L[ℝ] ℝ) => A u v)
    ((C.hasFDerivAt.comp p (hd.hasFDerivAt.comp p L.hasFDerivAt)).fderiv)

private theorem hessian_sum {ι : Type*} {s : Finset ι} {f : ι → X → ℝ}
    {p : X} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) p) (u v : X) :
    fderiv ℝ (fderiv ℝ (fun q => ∑ i ∈ s, f i q)) p u v =
      ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) p u v := by
  have h : (fderiv ℝ (fun q => ∑ i ∈ s, f i q)) =ᶠ[𝓝 p]
      (fun q => ∑ i ∈ s, fderiv ℝ (f i) q) := by
    have H : ∀ᶠ q in 𝓝 p, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) q :=
      (Filter.eventually_all_finset s).mpr (fun i hi => (hf i hi).eventually (by norm_num))
    filter_upwards [H] with q hq
    exact fderiv_fun_sum fun i hi => (hq i hi).differentiableAt (by norm_num)
  rw [h.fderiv_eq, fderiv_fun_sum]
  · simp [sum_apply]
  · intro i hi
    exact ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private theorem hessian_add {f g : X → ℝ} {p : X}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (u v : X) :
    fderiv ℝ (fderiv ℝ (fun q => f q + g q)) p u v =
      fderiv ℝ (fderiv ℝ f) p u v + fderiv ℝ (fderiv ℝ g) p u v := by
  have h : (fderiv ℝ (fun q => f q + g q)) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ f q + fderiv ℝ g q) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with q hqf hqg
    exact fderiv_add (hqf.differentiableAt (by norm_num)) (hqg.differentiableAt (by norm_num))
  rw [h.fderiv_eq, fderiv_fun_add]
  · simp
  · exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  · exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private def polygonEdge {n : ℕ} (i : Fin n) :
    (Fin (n + 1) → V) →L[ℝ] (V × V) :=
  (proj i.castSucc).prod (proj i.succ)

private theorem hessian_polygon_energy
    {n : ℕ} {p : Fin (n + 1) → V} {first : V → ℝ} {edge : Fin n → V × V → ℝ}
    (hfirst : ContDiffAt ℝ 2 first (p 0))
    (hedge : ∀ i, ContDiffAt ℝ 2 (edge i) (p i.castSucc, p i.succ))
    (u v : Fin (n + 1) → V) :
    fderiv ℝ (fderiv ℝ (fun q => first (q 0) +
      ∑ i, edge i (q i.castSucc, q i.succ))) p u v =
      fderiv ℝ (fderiv ℝ first) (p 0) (u 0) (v 0) +
        ∑ i, fderiv ℝ (fderiv ℝ (edge i)) (p i.castSucc, p i.succ)
          (u i.castSucc, u i.succ) (v i.castSucc, v i.succ) := by
  let L : (Fin (n + 1) → V) →L[ℝ] V := proj 0
  have hf : ContDiffAt ℝ 2 (first ∘ L) p := hfirst.comp p L.contDiff.contDiffAt
  have he (i : Fin n) : ContDiffAt ℝ 2 (edge i ∘ polygonEdge i) p :=
    (hedge i).comp p ((polygonEdge (V := V) i).contDiff.contDiffAt)
  have hs : ContDiffAt ℝ 2 (fun q => ∑ i, (edge i ∘ polygonEdge i) q) p :=
    ContDiffAt.sum fun i _ => he i
  change fderiv ℝ (fderiv ℝ (fun q => (first ∘ L) q +
    ∑ i, (edge i ∘ polygonEdge i) q)) p u v = _
  rw [hessian_add hf hs, hessian_comp_clm L hfirst, hessian_sum (fun i _ => he i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact hessian_comp_clm (polygonEdge i) (hedge i) u v

private theorem positive_polygon_hessian
    {n : ℕ} {p : Fin (n + 1) → V} {first : V → ℝ} {edge : Fin n → V × V → ℝ}
    (hfirst : ContDiffAt ℝ 2 first (p 0))
    (hedge : ∀ i, ContDiffAt ℝ 2 (edge i) (p i.castSucc, p i.succ))
    (hmix : ∀ (i : Fin n) (u : V), (∀ v : V,
      fderiv ℝ (fderiv ℝ (edge i)) (p i.castSucc, p i.succ) (u, 0) (0, v) = 0) → u = 0)
    (hmin : IsLocalMin (fun q => first (q 0) +
      ∑ i, edge i (q i.castSucc, q i.succ)) p)
    (u : Fin (n + 1) → V) (hulast : u (Fin.last n) = 0) (hu : u ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (fun q => first (q 0) +
      ∑ i, edge i (q i.castSucc, q i.succ))) p u u := by
  classical
  let J : (Fin (n + 1) → V) → ℝ := fun q => first (q 0) +
    ∑ i, edge i (q i.castSucc, q i.succ)
  have hJ : ContDiffAt ℝ 2 J p :=
    (hfirst.comp p (proj (R := ℝ) (φ := fun _ : Fin (n + 1) => V) 0).contDiff.contDiffAt).add
      (ContDiffAt.sum fun i _ => (hedge i).comp p ((polygonEdge (V := V) i).contDiff.contDiffAt))
  have hB := hessian_isPosSemidef_of_isLocalMin hJ hmin
  have hblock (i j : Fin (n + 1)) (hij : i < j) (a b : V) :
      fderiv ℝ (fderiv ℝ J) p (Pi.single i a) (Pi.single j b) =
        ∑ k : Fin n, if i = k.castSucc ∧ j = k.succ then
          fderiv ℝ (fderiv ℝ (edge k)) (p k.castSucc, p k.succ) (a, 0) (0, b)
        else 0 := by
    have hj : j ≠ 0 := by
      intro h
      have : j.val = 0 := congrArg Fin.val h
      exact (Nat.not_lt_zero i.val) (this ▸ hij)
    rw [show J = _ from rfl, hessian_polygon_energy hfirst hedge]
    simp only [Pi.single_eq_of_ne hj.symm, map_zero, add_zero, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : i = k.castSucc
    · subst i
      have hn : k.castSucc ≠ k.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      by_cases hjk : j = k.succ
      · subst j
        simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hn.symm]
      · have hj' : j ≠ k.castSucc := ne_of_gt hij
        simp [Pi.single_eq_of_ne hn.symm, Pi.single_eq_of_ne hj'.symm,
          Pi.single_eq_of_ne (Ne.symm hjk), hjk, ← Prod.zero_eq_mk]
    · have hik' : i ≠ k.succ ∨ (j ≠ k.castSucc ∧ j ≠ k.succ) := by
        by_cases h : i = k.succ
        · right
          subst i
          refine ⟨?_, ne_of_gt hij⟩
          intro h
          subst j
          exact Nat.not_succ_lt_self hij
        · exact Or.inl h
      rcases hik' with h | ⟨h, h'⟩
      · simp [Pi.single_eq_of_ne (Ne.symm hik), Pi.single_eq_of_ne h.symm, hik, ← Prod.zero_eq_mk]
      · simp [Pi.single_eq_of_ne h.symm, Pi.single_eq_of_ne h'.symm, hik, ← Prod.zero_eq_mk]
  refine pos_of_trailing_zero _ hB ?_ ?_ u hulast hu
  · intro i j hij a b
    change fderiv ℝ (fderiv ℝ J) p (Pi.single i a) (Pi.single j b) = 0
    rw [hblock i j (by omega)]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h
    · have h₁ := congrArg Fin.val h.1
      have h₂ := congrArg Fin.val h.2
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      omega
    · rfl
  · intro i j hij a h
    have hi : i.val < n := by omega
    let k : Fin n := ⟨i.val, hi⟩
    have hik : k.castSucc = i := Fin.ext rfl
    have hjk : k.succ = j := Fin.ext hij
    apply hmix k a
    intro b
    have hz := h b
    change fderiv ℝ (fderiv ℝ J) p (Pi.single i a) (Pi.single j b) = 0 at hz
    rw [hblock i j (by omega), Finset.sum_eq_single k] at hz
    · simpa [hik, hjk] using hz
    · intro l _ hl
      have hn : i ≠ l.castSucc := by
        intro hh
        exact hl (Fin.ext (congrArg Fin.val hh).symm)
      simp [hn]
    · simp

end


section

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem mixed_hessian_separate_comp
    {f : V × V → ℝ} {A B : V → V} {x y : V}
    (hf : ContDiffAt ℝ 2 f (A x, B y))
    (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B y) (u v : V) :
    fderiv ℝ (fderiv ℝ (fun p : V × V => f (A p.1, B p.2))) (x, y) (u, 0) (0, v) =
      fderiv ℝ (fderiv ℝ f) (A x, B y) (fderiv ℝ A x u, 0) (0, fderiv ℝ B y v) := by
  let T : V × V → V × V := fun p => (A p.1, B p.2)
  let G : V × V → ℝ := f ∘ T
  let k : V → V × V := fun w => (x, w)
  let j : V → V × V := fun w => (A x, B w)
  let L : ((V × V) →L[ℝ] ℝ) →L[ℝ] ℝ := apply ℝ ℝ (u, 0)
  let R : ((V × V) →L[ℝ] ℝ) →L[ℝ] ℝ := apply ℝ ℝ (fderiv ℝ A x u, 0)
  have hT : ContDiffAt ℝ 2 T (x, y) :=
    (hA.comp (x, y) contDiff_fst.contDiffAt).prodMk
      (hB.comp (x, y) contDiff_snd.contDiffAt)
  have hG : ContDiffAt ℝ 2 G (x, y) := hf.comp (x, y) hT
  have hk : HasFDerivAt k (inr ℝ V V) y := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) y (c := x)).prodMk
      (hasFDerivAt_id y)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    rfl
  have hj : HasFDerivAt j ((inr ℝ V V).comp (fderiv ℝ B y)) y := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) y (c := A x)).prodMk
      (hB.differentiableAt (by norm_num)).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    rfl
  have hf' : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ 2 f (j w) :=
    hj.continuousAt.eventually (hf.eventually (by norm_num))
  have H : (fun w => L (fderiv ℝ G (k w))) =ᶠ[𝓝 y]
      (fun w => R (fderiv ℝ f (j w))) := by
    filter_upwards [hf', hB.eventually (by norm_num)] with w hw hwB
    have hwA := hA.differentiableAt (by norm_num)
    have hwB' := hwB.differentiableAt (by norm_num)
    have ha : HasFDerivAt (A ∘ Prod.fst) ((fderiv ℝ A x).comp (fst ℝ V V)) (k w) :=
      hwA.hasFDerivAt.comp (k w) (hasFDerivAt_fst (p := k w))
    have hb : HasFDerivAt (B ∘ Prod.snd) ((fderiv ℝ B w).comp (snd ℝ V V)) (k w) :=
      hwB'.hasFDerivAt.comp (k w) (hasFDerivAt_snd (p := k w))
    have hTd := ha.prodMk hb
    have h := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp (k w) hTd
    have he := congrArg (fun C : (V × V) →L[ℝ] ℝ => C (u, 0)) h.fderiv
    change L (fderiv ℝ G (k w)) = fderiv ℝ f (j w) (fderiv ℝ A x u, fderiv ℝ B w 0) at he
    simpa only [map_zero, R, apply_apply] using he
  have hDG := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hDf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hL := L.hasFDerivAt.comp y (hDG.comp y hk)
  have hR := R.hasFDerivAt.comp y (hDf.comp y hj)
  have h := congrArg (fun C : V →L[ℝ] ℝ => C v)
    ((hL.congr_of_eventuallyEq H.symm).unique hR)
  change fderiv ℝ (fderiv ℝ G) (x, y) (0, v) (u, 0) =
    fderiv ℝ (fderiv ℝ f) (A x, B y) (0, fderiv ℝ B y v) (fderiv ℝ A x u, 0) at h
  rw [hG.isSymmSndFDerivAt (by norm_num) (0, v) (u, 0),
    hf.isSymmSndFDerivAt (by norm_num) (0, fderiv ℝ B y v) (fderiv ℝ A x u, 0)] at h
  exact h

private theorem mixed_hessian_separate_comp_nondegenerate
    {f : V × V → ℝ} {A B : V → V} {x y : V}
    (hf : ContDiffAt ℝ 2 f (A x, B y))
    (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B y)
    (hAi : Function.Injective (fderiv ℝ A x))
    (hBs : Function.Surjective (fderiv ℝ B y))
    (hmix : ∀ u : V,
      (∀ v : V, fderiv ℝ (fderiv ℝ f) (A x, B y) (u, 0) (0, v) = 0) → u = 0)
    (u : V)
    (hu : ∀ v : V, fderiv ℝ (fderiv ℝ (fun p : V × V => f (A p.1, B p.2)))
      (x, y) (u, 0) (0, v) = 0) : u = 0 := by
  apply hAi
  rw [map_zero]
  apply hmix
  intro v
  obtain ⟨w, rfl⟩ := hBs v
  rw [← mixed_hessian_separate_comp hf hA hB]
  exact hu w

end

section

open Bundle Manifold MeasureTheory ContinuousLinearMap
open scoped Bundle ENNReal Manifold Interval

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev metricRepresents (p : M) (g : E → E →L[ℝ] E →L[ℝ] ℝ) :=
  ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target, ∀ u v : E,
    g y u v = inner ℝ
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ
        ((extChartAt 𝓘(ℝ, E) p).symm y) u)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ
        ((extChartAt 𝓘(ℝ, E) p).symm y) v)

private theorem metricRepresents_nonneg
    {p : M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : metricRepresents p g)
    {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).target) (v : E) :
    0 ≤ g x v v := by
  rw [hg x hx v v]
  exact real_inner_self_nonneg

private theorem metricRepresents_pos
    {p : M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : metricRepresents p g)
    {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).target) (v : E) (hv : v ≠ 0) :
    0 < g x v v := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let φ := extChartAt 𝓘(ℝ, E) p
  have hx' : φ.symm x ∈ e.baseSet := by
    simpa [e, φ, extChartAt_source] using φ.map_target hx
  rw [hg x hx v v, real_inner_self_eq_norm_sq]
  apply sq_pos_of_pos
  rw [norm_pos_iff]
  intro h
  apply hv
  change e.symmL ℝ (φ.symm x) v = 0 at h
  have he := e.continuousLinearMapAt_symmL (R := ℝ) hx' v
  rw [h, map_zero] at he
  exact he.symm

private theorem chart_pathELength
    {p : M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : metricRepresents p g)
    (hgc : ContinuousOn g (extChartAt 𝓘(ℝ, E) p).target)
    {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hmap : MapsTo γ (Icc a b) (extChartAt 𝓘(ℝ, E) p).target) :
    pathELength 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm ∘ γ) a b =
      ENNReal.ofReal (∫ t in a..b, Real.sqrt
        (g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t))) := by
  let φ := extChartAt 𝓘(ℝ, E) p
  let v : ℝ → E := fun t => derivWithin γ (Icc a b) t
  let k : ℝ → ℝ := fun t => Real.sqrt (g (γ t) (v t) (v t))
  have hγm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) := hγ.contMDiffOn
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hv : ContinuousOn v (Icc a b) := hγ.continuousOn_derivWithin hu le_rfl
  have hk : ContinuousOn k (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn
      (((hgc.comp hγ.continuousOn hmap).clm_apply hv).clm_apply hv)
  have hi : IntegrableOn k (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp (hk.intervalIntegrable_of_Icc hab.le)
  have hk₀ : 0 ≤ᵐ[volume.restrict (Icc a b)] k :=
    (ae_restrict_mem measurableSet_Icc).mono (fun t ht => Real.sqrt_nonneg _)
  change pathELength 𝓘(ℝ, E) (φ.symm ∘ γ) a b = ENNReal.ofReal (∫ t in a..b, k t)
  rw [intervalIntegral.integral_of_le hab.le, restrict_Ioc_eq_restrict_Icc,
    ofReal_integral_eq_lintegral_ofReal hi hk₀, pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  let z := φ.symm (γ t)
  have hz : z ∈ (chartAt E p).source := by simpa [z, φ, extChartAt_source] using φ.map_target (hmap ht)
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (γ t) := by
    simpa only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) (x := p) (hmap ht))
  have hdφ : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (γ t) := by
    have H := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hz
    rw [← show φ z = γ t from φ.right_inv (hmap ht)]
    simpa only [φ, ModelWithCorners.range_eq_univ, mfderivWithin_univ] using H
  change ‖(mfderiv[Icc a b] (φ.symm ∘ γ) t) 1‖ₑ = ENNReal.ofReal (k t)
  have hde : (mfderiv[Icc a b] γ t) 1 = v t := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [mfderiv_comp_mfderivWithin (f := γ) (g := φ.symm) t hφ (hγm.mdifferentiableOn (by norm_num) t ht)
      ((hu t ht).uniqueMDiffWithinAt), ContinuousLinearMap.comp_apply,
    hde, ← hdφ]
  change ‖_‖ₑ = ENNReal.ofReal (Real.sqrt (g (γ t) (v t) (v t)))
  rw [hg _ (hmap ht), real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact (ofReal_norm _).symm

end

section

open MeasureTheory ContinuousLinearMap
open scoped Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem radial_path_bound
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {U : Set V} {W : Set (V × V)}
    (_hU : IsOpen U) (hW : IsOpen W) (hg : ContinuousOn g U)
    (hs : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hp : ∀ x ∈ U, ∀ u ≠ 0, 0 < g x u u)
    {e : V × V → ℝ} {v : V × V → V}
    (he : DifferentiableOn ℝ e W) (hv : ContinuousOn v W)
    (hder : ∀ p ∈ W, ∀ w : V, fderiv ℝ e p (0, w) = 2 * g p.2 (v p) w)
    (hen : ∀ p ∈ W, g p.2 (v p) (v p) = e p)
    {a b : ℝ} (hab : a < b) {x : V} {γ : ℝ → V}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hγU : MapsTo γ (Icc a b) U)
    (hγW : MapsTo (fun s => (x, γ s)) (Icc a b) W) :
    Real.sqrt (e (x, γ b)) - Real.sqrt (e (x, γ a)) ≤
      ∫ t in a..b, Real.sqrt (g (γ t) (derivWithin γ (Icc a b) t)
        (derivWithin γ (Icc a b) t)) := by
  let vγ : ℝ → V := fun t => derivWithin γ (Icc a b) t
  let l : ℝ → V × V := fun t => (x, γ t)
  let m : ℝ → ℝ := fun t => g (γ t) (v (l t)) (vγ t)
  let k : ℝ → ℝ := fun t => Real.sqrt (g (γ t) (vγ t) (vγ t))
  have hnonneg (p : V) (hp' : p ∈ U) (u : V) : 0 ≤ g p u u := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp p hp' u hu).le
  have hγc := hγ.continuousOn
  have hlc : ContinuousOn l (Icc a b) := continuousOn_const.prodMk hγc
  have hvγ : ContinuousOn vγ (Icc a b) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hgc := hg.comp hγc hγU
  have hkc : ContinuousOn k (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn ((hgc.clm_apply hvγ).clm_apply hvγ)
  have hmc : ContinuousOn m (Icc a b) :=
    (hgc.clm_apply (hv.comp hlc hγW)).clm_apply hvγ
  have hec := he.continuousOn.comp hlc hγW
  have hed (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (e ∘ l) (2 * m t) t := by
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hnt := Icc_mem_nhds ht.1 ht.2
    have hd := (hγ.contDiffAt hnt).differentiableAt (by norm_num)
    have hv' : HasDerivAt γ (vγ t) t := by
      simpa only [vγ, derivWithin_of_mem_nhds hnt] using hd.hasDerivAt
    have hld : HasDerivAt l (0, vγ t) t := (hasDerivAt_const t (c := x)).prodMk hv'
    have hD := (he _ (hγW ht')).differentiableAt (hW.mem_nhds (hγW ht'))
    have H := hD.hasFDerivAt.comp_hasDerivAt t hld
    exact H.congr_deriv (hder _ (hγW ht') _)
  have he₀ (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ (e ∘ l) t := by
    rw [Function.comp_apply, ← hen _ (hγW ht)]
    exact hnonneg _ (hγU ht) _
  apply radial_endpoint_bound hab.le hec hed hmc hkc he₀ (fun t _ => Real.sqrt_nonneg _)
  intro t ht
  change (g (γ t) (v (l t)) (vγ t)) ^ 2 ≤ e (l t) *
    (Real.sqrt (g (γ t) (vγ t) (vγ t))) ^ 2
  rw [← hen _ (hγW ht), Real.sq_sqrt (hnonneg _ (hγU ht) _)]
  exact bilinear_cauchy_schwarz_sq (g (γ t)) (hs _ (hγU ht)) (hp _ (hγU ht)) _ _

end

section

open Bundle Manifold MeasureTheory ContinuousLinearMap OMA.S_mo_498715Proof
open scoped Bundle ENNReal Manifold Interval

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]

private theorem edist_eq_of_endpoint_flow
    {p : M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hrep : metricRepresents p g)
    (hg : ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) p).target)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {W : Set (E × E)} (hW : IsOpen W)
    (hp : let y := extChartAt 𝓘(ℝ, E) p p; (y, y) ∈ W)
    {Z : ℝ × (E × E) → E × E}
    (hZ : ContDiffOn ℝ 2 Z (Ioo a b ×ˢ W))
    (hinit : ∀ p ∈ W, (Z (0, p)).1 = p.1 ∧ (Z (1, p)).1 = p.2)
    (hdiag : ∀ y, (y, y) ∈ W → (Z (0, (y, y))).2 = 0)
    (hode : ∀ q ∈ Ioo a b ×ˢ W, (Z q).1 ∈ (extChartAt 𝓘(ℝ, E) p).target ∧
      HasDerivAt (fun t => Z (t, q.2))
        ((Z q).2, metricAcceleration g (Z q).1 (Z q).2) q.1) :
    ∀ᶠ q : M × M in 𝓝 (p, p), let v := (Z (0, (extChartAt 𝓘(ℝ, E) p q.1,
      extChartAt 𝓘(ℝ, E) p q.2))).2
      edist q.1 q.2 = ENNReal.ofReal (Real.sqrt (g (extChartAt 𝓘(ℝ, E) p q.1) v v)) := by
  let φ := extChartAt 𝓘(ℝ, E) p
  let F : ℝ × (E × E) → E := fun q => (Z q).1
  let S : ℝ × (E × E) → E := fun q => (Z q).2
  let v : E × E → E := fun q => S (1, q)
  let e : E × E → ℝ := fun q => g q.1 (S (0, q)) (S (0, q))
  have hU : IsOpen φ.target := isOpen_extChartAt_target p
  have hϕ : p ∈ φ.source := mem_extChartAt_source p
  have h₀ : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
  have h₁ : (1 : ℝ) ∈ Ioo a b := ⟨by linarith, hb⟩
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b := fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hsymm : ∀ x ∈ φ.target, ∀ u v, g x u v = g x v u := by
    intro y hy u w
    rw [hrep y hy u w, hrep y hy w u, real_inner_comm]
  have hpos : ∀ x ∈ φ.target, ∀ u ≠ 0, 0 < g x u u :=
    fun x hx u hu => metricRepresents_pos hrep hx u hu
  have hX : MapsTo F (Ioo a b ×ˢ W) φ.target := fun q hq => (hode q hq).1
  have hF (q : ℝ × (E × E)) (hq : q ∈ Ioo a b ×ˢ W) :
      HasDerivAt (fun t => F (t, q.2)) (S q) q.1 :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt q.1 (hode q hq).2
  have hS (q : ℝ × (E × E)) (hq : q ∈ Ioo a b ×ˢ W) :
      HasDerivAt (fun t => S (t, q.2)) (metricAcceleration g (F q) (S q)) q.1 :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt q.1 (hode q hq).2
  have hconst (q : E × E) (hq : q ∈ W) (t : ℝ) (ht : t ∈ Ioo a b) :
      g (F (t, q)) (S (t, q)) (S (t, q)) = e q := by
    have hh := endpoint_energy_eq_at_time hU hg hsymm hpos h₀
      (fun s hs => hX (show (s, q) ∈ _ from ⟨hs, hq⟩))
      (fun s hs => hF (s, q) ⟨hs, hq⟩) (fun s hs => hS (s, q) ⟨hs, hq⟩) ht
    exact hh.trans (by rw [show F (0, q) = q.1 from (hinit q hq).1])
  have hxW : MapsTo Prod.fst W φ.target := by
    intro q hq
    rw [← (hinit q hq).1]
    exact hX (show (0, q) ∈ _ from ⟨h₀, hq⟩)
  have hvc (t : ℝ) (ht : t ∈ Ioo a b) :
      ContDiffOn ℝ 2 (fun q => S (t, q)) W :=
    hZ.snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun q hq => ⟨ht, hq⟩)
  have he : ContDiffOn ℝ 2 e W :=
    ((((hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp contDiffOn_fst hxW).clm_apply
      (hvc 0 h₀)).clm_apply (hvc 0 h₀))
  have hder (q : E × E) (hq : q ∈ W) (w : E) :
      fderiv ℝ e q (0, w) = 2 * g q.2 (v q) w := by
    simpa [e, v, F, S] using endpoint_energy_identity hU hg hsymm hpos ha hb hW
      hZ.fst hX hS hF (fun q hq => (hinit q hq).1) (fun q hq => (hinit q hq).2)
      hq (0, w)
  have hen (q : E × E) (hq : q ∈ W) : g q.2 (v q) (v q) = e q := by
    simpa only [show F (1, q) = q.2 from (hinit q hq).2] using hconst q hq 1 h₁
  obtain ⟨A, B, hA, hpA, hB, hpB, hAB⟩ := mem_nhds_prod_iff'.mp (hW.mem_nhds hp)
  have hφc := continuousAt_extChartAt (I := 𝓘(ℝ, E)) p
  have hnear : ∀ᶠ z in 𝓝 p, z ∈ φ.source ∧ φ z ∈ A ∩ B := by
    have hAB' : ∀ᶠ x in 𝓝 (φ p), x ∈ A ∩ B :=
      inter_mem (hA.mem_nhds hpA) (hB.mem_nhds hpB)
    have hs : ∀ᶠ z in 𝓝 p, z ∈ φ.source := (isOpen_extChartAt_source p).mem_nhds hϕ
    exact hs.and (hφc.eventually hAB')
  obtain ⟨δ, hδ, hδsub⟩ := EMetric.mem_nhds_iff.mp hnear
  have hδ₂ : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hnear' : ∀ᶠ q : M × M in 𝓝 (p, p),
      q.1 ∈ Metric.eball p (δ / 2) ∧ q.2 ∈ Metric.eball p (δ / 2) ∧ edist q.1 q.2 < δ / 2 := by
    have hZB : ∀ᶠ y in 𝓝 p, y ∈ Metric.eball p (δ / 2) := Metric.eball_mem_nhds p hδ₂
    have hE : ∀ᶠ q : M × M in 𝓝 (p, p), edist q.1 q.2 < δ / 2 :=
      (continuous_edist.continuousAt.eventually_lt continuousAt_const) (by simpa using hδ₂)
    exact ((continuous_fst.continuousAt (x := (p, p))).eventually hZB).and
      (((continuous_snd.continuousAt (x := (p, p))).eventually hZB).and hE)
  filter_upwards [hnear'] with q hq
  have hhalf : δ / 2 ≤ δ := ENNReal.half_le_self
  have hq₀ := hδsub (show q.1 ∈ Metric.eball p δ from hq.1.trans_le hhalf)
  have hq₁ := hδsub (show q.2 ∈ Metric.eball p δ from hq.2.1.trans_le hhalf)
  let z := (φ q.1, φ q.2)
  have hz : z ∈ W := hAB ⟨hq₀.2.1, hq₁.2.2⟩
  change edist q.1 q.2 = ENNReal.ofReal (Real.sqrt (e z))
  refine le_antisymm ?_ ?_
  · let γ : ℝ → E := fun t => F (t, z)
    have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) :=
      (hZ.fst.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun t ht => ⟨h01 ht, hz⟩)
    have hγm : MapsTo γ (Icc 0 1) φ.target := fun t ht => hX (show (t, z) ∈ _ from ⟨h01 ht, hz⟩)
    have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (φ.symm ∘ γ) (Icc 0 1) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).comp hγ.contMDiffOn hγm
    have hzero : (φ.symm ∘ γ) 0 = q.1 := by
      change φ.symm ((Z (0, z)).1) = q.1
      rw [(hinit z hz).1]
      exact φ.left_inv hq₀.1
    have hone : (φ.symm ∘ γ) 1 = q.2 := by
      change φ.symm ((Z (1, z)).1) = q.2
      rw [(hinit z hz).2]
      exact φ.left_inv hq₁.1
    have hle : edist q.1 q.2 ≤ pathELength 𝓘(ℝ, E) (φ.symm ∘ γ) 0 1 := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact riemannianEDist_le_pathELength hcomp hzero hone zero_le_one
    rw [chart_pathELength hrep hg.continuousOn zero_lt_one hγ hγm] at hle
    refine hle.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (e z)) ?_,
      intervalIntegral.integral_const]
    · simp
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hd := hF (t, z) ⟨h01 ht, hz⟩
      have hde := (hd.hasDerivWithinAt (s := Icc 0 1)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      change Real.sqrt (g (F (t, z)) (derivWithin γ (Icc 0 1) t)
        (derivWithin γ (Icc 0 1) t)) = Real.sqrt (e z)
      change derivWithin γ (Icc 0 1) t = S (t, z) at hde
      rw [hde, hconst z hz t (h01 ht)]
  · by_contra! hbad
    have hlt : edist q.1 q.2 < min (δ / 2) (ENNReal.ofReal (Real.sqrt (e z))) :=
      lt_min hq.2.2 hbad
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))] at hlt
    obtain ⟨η, hη₀, hη₁, hη, hlen⟩ := exists_lt_of_riemannianEDist_lt hlt
    have hm (t : ℝ) (ht : t ∈ Icc 0 1) : η t ∈ Metric.eball p δ := by
      have hh := path_length_bounds_via hη ht
      rw [hη₀, hη₁] at hh
      have hd : edist q.1 (η t) < δ / 2 :=
        (le_self_add.trans hh).trans_lt (hlen.trans_le (min_le_left _ _))
      change edist (η t) p < δ
      rw [edist_comm (η t) p]
      refine (edist_triangle p q.1 (η t)).trans_lt ?_
      rw [edist_comm p q.1, ← ENNReal.add_halves δ]
      exact ENNReal.add_lt_add hq.1 hd
    have hsη : MapsTo η (Icc 0 1) φ.source := fun t ht => (hδsub (hm t ht)).1
    let γ := φ ∘ η
    have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := p)).comp hη
        (by intro t ht; simpa [φ, extChartAt_source] using hsη ht)).contDiffOn
    have hγU : MapsTo γ (Icc 0 1) φ.target := φ.mapsTo.comp hsη
    have hγW : MapsTo (fun s => (z.1, γ s)) (Icc 0 1) W :=
      fun t ht => hAB ⟨hq₀.2.1, (hδsub (hm t ht)).2.2⟩
    have hηγ : pathELength 𝓘(ℝ, E) η 0 1 = pathELength 𝓘(ℝ, E) (φ.symm ∘ γ) 0 1 :=
      pathELength_congr_Ioo (fun t ht => (φ.left_inv (hsη (Ioo_subset_Icc_self ht))).symm)
    have hrad := radial_path_bound hU hW hg.continuousOn hsymm hpos
      (he.differentiableOn (by norm_num)) (hvc 1 h₁).continuousOn hder hen zero_lt_one hγ hγU hγW
    have hstart : e (z.1, z.1) = 0 := by
      simp [e, S, hdiag z.1 (hAB ⟨hq₀.2.1, hq₀.2.2⟩)]
    change Real.sqrt (e (z.1, φ (η 1))) - Real.sqrt (e (z.1, φ (η 0))) ≤ _ at hrad
    rw [hη₀, hη₁, ← show z.1 = φ q.1 from rfl, ← show z.2 = φ q.2 from rfl,
      hstart, Real.sqrt_zero, sub_zero] at hrad
    apply (hlen.trans_le (min_le_right _ _)).not_ge
    rw [hηγ, chart_pathELength hrep hg.continuousOn zero_lt_one hγ hγU]
    exact ENNReal.ofReal_le_ofReal hrad

end

section

open Bundle Manifold ContinuousLinearMap OMA.S_mo_498715Proof
open scoped Bundle ENNReal Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

private theorem exists_squared_distance_chart (p : M) :
    let φ := extChartAt 𝓘(ℝ, E) p
    ∃ (D : Set E) (f : E × E → ℝ) (B : E × E → E)
      (g : E → E →L[ℝ] E →L[ℝ] ℝ),
      IsOpen D ∧ φ p ∈ D ∧ D ⊆ φ.target ∧
      ContDiffOn ℝ 2 f (D ×ˢ D) ∧
      (∀ z ∈ D ×ˢ D, edist (φ.symm z.1) (φ.symm z.2) =
        ENNReal.ofReal (Real.sqrt (f z)) ∧ 0 ≤ f z) ∧
      (∀ z ∈ D ×ˢ D, ∀ u : E, fderiv ℝ f z (u, 0) = -2 * g z.1 (B z) u) ∧
      (∀ x ∈ D, ∀ u ≠ 0, 0 < g x u u) ∧
      (∀ x ∈ D, Set.InjOn (fun y => B (x, y)) D) ∧
      (∀ z ∈ D ×ˢ D, ∀ u : E,
        (∀ w : E, fderiv ℝ (fderiv ℝ f) z (u, 0) (0, w) = 0) → u = 0) ∧
      metricRepresents p g ∧ ContDiffOn ℝ ∞ g φ.target ∧
      (∀ z, f z = g z.1 (B z) (B z)) ∧
      ∃ a b : ℝ, a < 0 ∧ 1 < b ∧
        ∃ (W : Set (E × E)) (Z : ℝ × (E × E) → E × E)
          (e : OpenPartialHomeomorph (E × E) (E × E)),
          IsOpen W ∧ (D ×ˢ D) ⊆ W ∧ W ⊆ e.target ∧
          (∀ z ∈ W, ContDiffAt ℝ ∞ e (e.symm z)) ∧
          ContDiffOn ℝ 2 Z (Ioo a b ×ˢ W) ∧
          (∀ z ∈ W, ContDiffOn ℝ ∞ (fun t => Z (t, z)) (Ioo a b)) ∧
          (∀ z ∈ W, Z (0, z) = e.symm z ∧ (Z (0, z)).1 = z.1 ∧ (Z (1, z)).1 = z.2) ∧
          (∀ z, B z = (Z (0, z)).2) ∧
          ∀ q ∈ Ioo a b ×ˢ W, (Z q).1 ∈ φ.target ∧
            HasDerivAt (fun t => Z (t, q.2))
              ((Z q).2, metricAcceleration g (Z q).1 (Z q).2) q.1 := by
  let φ := extChartAt 𝓘(ℝ, E) p
  change ∃ D f B g, IsOpen D ∧ φ p ∈ D ∧ D ⊆ φ.target ∧ _
  have hφ : φ p ∈ φ.target := mem_extChartAt_target p
  have hU : IsOpen φ.target := isOpen_extChartAt_target p
  obtain ⟨g, hg, hg'⟩ := exists_smooth_coordinate_metric (E := E) p
  have hrep : metricRepresents p g := hg'
  have hs (x : E) (hx : x ∈ φ.target) (u v : E) : g x u v = g x v u := by
    rw [hrep x hx u v, hrep x hx v u, real_inner_comm]
  have hpos : ∀ x ∈ φ.target, ∀ u ≠ 0, 0 < g x u u :=
    fun x hx u hu => metricRepresents_pos hrep hx u hu
  obtain ⟨a, b, ha, hb, W, Z, e, hW, hpW, hWe, he, hei, hZ, hZs, hin, hdiag, hode⟩ :=
    exists_endpoint_flow hU hφ hg hpos
  let B : E × E → E := fun z => (Z (0, z)).2
  let f : E × E → ℝ := fun z => g z.1 (B z) (B z)
  have h₀ : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
  have hxW : MapsTo Prod.fst W φ.target := by
    intro z hz
    rw [← (hin z hz).2.1]
    exact (hode (0, z) ⟨h₀, hz⟩).1
  have hBc : ContDiffOn ℝ 2 B W :=
    hZ.snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨h₀, hz⟩)
  have hf : ContDiffOn ℝ 2 f W :=
    ((((hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp
      contDiffOn_fst hxW).clm_apply hBc).clm_apply hBc)
  have hder (z : E × E) (hz : z ∈ W) (u : E) :
      fderiv ℝ f z (u, 0) = -2 * g z.1 (B z) u := by
    have h := endpoint_energy_identity hU hg hs hpos ha hb hW hZ.fst
      (fun q hq => (hode q hq).1)
      (fun q hq => (snd ℝ E E).hasFDerivAt.comp_hasDerivAt q.1 (hode q hq).2)
      (fun q hq => (fst ℝ E E).hasFDerivAt.comp_hasDerivAt q.1 (hode q hq).2)
      (fun q hq => (hin q hq).2.1) (fun q hq => (hin q hq).2.2) hz (u, 0)
    simpa [f, B, mul_comm, mul_assoc] using h
  have hdist := edist_eq_of_endpoint_flow hrep hg ha hb hW hpW hZ
    (fun z hz => (hin z hz).2) hdiag hode
  have hsymm : φ.symm (φ p) = p := φ.left_inv (mem_extChartAt_source p)
  have hc₀ : ContinuousAt φ.symm (φ p) :=
    continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) p
  have hc₁ : ContinuousAt (fun z : E × E => φ.symm z.1) (φ p, φ p) :=
    ContinuousAt.comp (f := Prod.fst) (x := (φ p, φ p)) hc₀ continuous_fst.continuousAt
  have hc₂ : ContinuousAt (fun z : E × E => φ.symm z.2) (φ p, φ p) :=
    ContinuousAt.comp (f := Prod.snd) (x := (φ p, φ p)) hc₀ continuous_snd.continuousAt
  have hc : ContinuousAt (fun z : E × E => (φ.symm z.1, φ.symm z.2)) (φ p, φ p) :=
    hc₁.prodMk hc₂
  have hdW : ∀ᶠ z : E × E in 𝓝 (φ p, φ p),
      edist (φ.symm z.1) (φ.symm z.2) = ENNReal.ofReal (Real.sqrt (f z)) ∧ z ∈ W ∧
      z.1 ∈ φ.target ∧ z.2 ∈ φ.target := by
    have h : ∀ᶠ q : M × M in 𝓝 (p, p),
        edist q.1 q.2 = ENNReal.ofReal (Real.sqrt (f (φ q.1, φ q.2))) := hdist
    have h' : ∀ᶠ z : E × E in 𝓝 (φ p, φ p),
        edist (φ.symm z.1) (φ.symm z.2) =
          ENNReal.ofReal (Real.sqrt (f (φ (φ.symm z.1), φ (φ.symm z.2)))) := by
      have hh : ∀ᶠ q : M × M in 𝓝 (φ.symm (φ p), φ.symm (φ p)),
          edist q.1 q.2 = ENNReal.ofReal (Real.sqrt (f (φ q.1, φ q.2))) := by
        simpa only [hsymm] using h
      exact hc.eventually hh
    have hW' : ∀ᶠ z : E × E in 𝓝 (φ p, φ p), z ∈ W := hW.mem_nhds hpW
    have ht : ∀ᶠ z : E × E in 𝓝 (φ p, φ p), z.1 ∈ φ.target ∧ z.2 ∈ φ.target :=
      (hU.prod hU).mem_nhds ⟨hφ, hφ⟩
    filter_upwards [h', hW', ht] with z hd hw hz
    rw [φ.right_inv hz.1, φ.right_inv hz.2] at hd
    exact ⟨hd, hw, hz⟩
  obtain ⟨A, C, hA, hAp, hC, hCp, hAC⟩ := mem_nhds_prod_iff'.mp hdW
  let D := A ∩ C
  have hpD : φ p ∈ D := ⟨hAp, hCp⟩
  have hD : IsOpen D := hA.inter hC
  have hDt : D ⊆ φ.target := fun z hz => (hAC (show (z, φ p) ∈ A ×ˢ C from ⟨hz.1, hCp⟩)).2.2.1
  have hDW (z : E × E) (hz : z ∈ D ×ˢ D) := hAC (show z ∈ A ×ˢ C from ⟨hz.1.1, hz.2.2⟩)
  refine ⟨D, f, B, g, hD, hpD, hDt, hf.mono (fun z hz => (hDW z hz).2.1),
    ?_, fun z hz => hder z (hDW z hz).2.1, fun x hx => hpos x (hDt hx), ?_, ?_, hrep, hg, fun _ => rfl,
    a, b, ha, hb, W, Z, e, hW, (fun z hz => (hDW z hz).2.1), hWe, hei, hZ, hZs, hin, fun _ => rfl, hode⟩
  · intro z hz
    exact ⟨(hDW z hz).1, metricRepresents_nonneg hrep (hDt hz.1) (B z)⟩
  · intro x hx y hy y' hy' h
    have h₁ := (hDW (x, y) ⟨hx, hy⟩).2.1
    have h₂ := (hDW (x, y') ⟨hx, hy'⟩).2.1
    have hh : e.symm (x, y) = e.symm (x, y') := by
      rw [← (hin (x, y) h₁).1, ← (hin (x, y') h₂).1]
      exact Prod.ext ((hin (x, y) h₁).2.1.trans (hin (x, y') h₂).2.1.symm) h
    exact congrArg Prod.snd (e.symm.injOn (hWe h₁) (hWe h₂) hh)
  · intro z hz
    have hzw := (hDW z hz).2.1
    refine mixed_endpoint_hessian_nondegenerate hW hWe hzw
      (hf.contDiffAt (hW.mem_nhds hzw)) ((hei z hzw).differentiableAt (by simp))
      ((he.contDiffAt (hW.mem_nhds hzw)).differentiableAt (by norm_num)) ?_ ?_
      (hpos z.1 (hDt hz.1))
    · intro q hq
      rw [← (hin q hq).1, (hin q hq).2.1]
    · intro q hq u
      rw [← (hin q hq).1]
      exact hder q hq u

end


section

open Bundle Manifold ContinuousLinearMap OMA.S_mo_498715Proof OMA.S_mo_498715
open scoped Bundle ENNReal Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [fd : FiniteDimensional ℝ E]
  [EMetricSpace M] [cs : ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [im : IsManifold 𝓘(ℝ, E) ∞ M] [irg : IsRiemannianManifold 𝓘(ℝ, E) M]
  [ic : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

private theorem local_corner_unique
    {D : Set E} (hD : IsOpen D) (ψ : E → M)
    {f : E × E → ℝ} (hf : ContDiffOn ℝ 2 f (D ×ˢ D))
    (hρ : ∀ q ∈ D ×ˢ D, edist (ψ q.1) (ψ q.2) =
      ENNReal.ofReal (Real.sqrt (f q)) ∧ 0 ≤ f q)
    {B : E × E → E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hder : ∀ q ∈ D ×ˢ D, ∀ u : E, fderiv ℝ f q (u, 0) = -2 * g q.1 (B q) u)
    {x y y' z : E} (hx : x ∈ D) (hy : y ∈ D) (hy' : y' ∈ D) (hz : z ∈ D)
    (hg : ∀ u ≠ 0, 0 < g x u u) (hi : Set.InjOn (fun y => B (x, y)) D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxy : edist (ψ x) (ψ y) = ENNReal.ofReal a)
    (hxy' : edist (ψ x) (ψ y') = ENNReal.ofReal a)
    (hxz : edist (ψ x) (ψ z) = ENNReal.ofReal b)
    (hyz : edist (ψ y) (ψ z) = ENNReal.ofReal (a + b))
    (hy'z : edist (ψ y') (ψ z) = ENNReal.ofReal (a + b)) :
    y = y' := by
  have hf' (u v : E) (hu : u ∈ D) (hv : v ∈ D) :
      f (u, v) = (edist (ψ u) (ψ v)).toReal ^ 2 := by
    have h := hρ (u, v) ⟨hu, hv⟩
    rw [h.1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt h.2]
  have hfinite (u v : E) (hu : u ∈ D) (hv : v ∈ D) :
      edist (ψ u) (ψ v) ≠ ⊤ := by
    rw [(hρ (u, v) ⟨hu, hv⟩).1]
    exact ENNReal.ofReal_ne_top
  have hd (u : E) (hu : u ∈ D) :
      HasFDerivAt (fun q => f (q, u))
        ((fderiv ℝ f (x, u)).comp (inl ℝ E E)) x := by
    have hA : HasFDerivAt (fun q : E => (q, u)) (inl ℝ E E) x := by
      refine ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) x (c := u))).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro w
      rfl
    have hc : ContDiffAt ℝ 2 f (x, u) := hf.contDiffAt ((hD.prod hD).mem_nhds ⟨hx, hu⟩)
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt.comp x hA
  have hstat (v : E) (hv : v ∈ D) (hxv : edist (ψ x) (ψ v) = ENNReal.ofReal a)
      (hvz : edist (ψ v) (ψ z) = ENNReal.ofReal (a + b)) (u : E) :
      (-2 * g x (B (x, v)) u) / a + (-2 * g x (B (x, z)) u) / b = 0 := by
    let F : E → ℝ := fun q => f (q, v) / a + f (q, z) / b
    have hmin : IsLocalMin F x := by
      filter_upwards [hD.mem_nhds hx] with q hq
      have hq' : q ∈ D := hq
      let c := (edist (ψ q) (ψ v)).toReal
      let d := (edist (ψ q) (ψ z)).toReal
      have htriangle := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfinite q v hq' hv, hfinite q z hq' hz⟩)
        (edist_triangle_left (ψ v) (ψ z) (ψ q))
      rw [hvz, ENNReal.toReal_ofReal (add_nonneg ha.le hb.le),
        ENNReal.toReal_add (hfinite q v hq' hv) (hfinite q z hq' hz)] at htriangle
      change a + b ≤ c + d at htriangle
      change f (x, v) / a + f (x, z) / b ≤ f (q, v) / a + f (q, z) / b
      rw [hf' x v hx hv, hf' x z hx hz, hf' q v hq' hv, hf' q z hq' hz,
        hxv, hxz, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
      have haux (r s : ℝ) (hr : 0 < r) : 0 ≤ s^2 / r - 2 * s + r := by
        have H : (s - r)^2 / r = s^2 / r - 2 * s + r := by
          field_simp
          ring
        rw [← H]
        exact div_nonneg (sq_nonneg _) hr.le
      have haa : a^2 / a = a := by field_simp
      have hbb : b^2 / b = b := by field_simp
      change a^2 / a + b^2 / b ≤ c^2 / a + d^2 / b
      rw [haa, hbb]
      linarith [haux a c ha, haux b d hb]
    have hdF := ((hd v hv).const_mul (a⁻¹)).add ((hd z hz).const_mul (b⁻¹))
    have Hz := fun h => IsLocalMin.hasFDerivAt_eq_zero h hdF
    have hIs : IsLocalMin
        ((fun q : E => a⁻¹ * f (q, v)) + (fun q : E => b⁻¹ * f (q, z))) x := by
      have he : ((fun q : E => a⁻¹ * f (q, v)) + (fun q : E => b⁻¹ * f (q, z))) = F := by
        funext q
        simp [F, div_eq_inv_mul]
      rwa [he]
    have hzero := Hz hIs
    have hzero' := congrArg (fun L : E →L[ℝ] ℝ => L u) hzero
    change a⁻¹ * fderiv ℝ f (x, v) (u, 0) + b⁻¹ * fderiv ℝ f (x, z) (u, 0) = 0 at hzero'
    rw [hder (x, v) ⟨hx, hv⟩, hder (x, z) ⟨hx, hz⟩] at hzero'
    simpa only [div_eq_inv_mul] using hzero'
  apply hi hy hy'
  suffices h : B (x, y) - B (x, y') = 0 from sub_eq_zero.mp h
  by_contra h
  let u := B (x, y) - B (x, y')
  have hsy := hstat y hy hxy hyz u
  have hsy' := hstat y' hy' hxy' hy'z u
  have H : (-2 * g x (B (x, y)) u) / a = (-2 * g x (B (x, y')) u) / a := by
    linarith
  have H' := (div_left_inj' ha.ne').mp H
  have hp := hg u h
  dsimp only [u] at hp
  have he : g x (B (x, y) - B (x, y')) u =
      g x (B (x, y)) u - g x (B (x, y')) u :=
    congrArg (fun L : E →L[ℝ] ℝ => L u) (map_sub (g x) _ _)
  change 0 < g x (B (x, y) - B (x, y')) u at hp
  rw [he] at hp
  linarith

include fd cs im irg ic in
private theorem locally_unique_corner
    {γ : ℝ → M} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hd : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u → u ≤ T →
      edist (γ s) (γ u) = ENNReal.ofReal (u - s)) :
    ∀ p ∈ Icc 0 t, ∃ ε > 0, p + ε ≤ T ∧
      ∀ u ∈ Icc 0 p, p - u < ε → ∀ w : M,
        edist w (γ p) = ENNReal.ofReal (p - u) →
        edist w (γ p) + edist (γ p) (γ (p + ε)) = edist w (γ (p + ε)) →
        w = γ u := by
  intro p hp
  let P := γ p
  let φ := extChartAt 𝓘(ℝ, E) P
  obtain ⟨D, f, B, g, hD, hPD, hDt, hf, hρ, hder, hg, hi, _⟩ :=
    exists_squared_distance_chart (E := E) P
  have hPD' : ∀ᶠ z : M in 𝓝 P, z ∈ φ.source ∧ φ z ∈ D := by
    have hsrc : ∀ᶠ z : M in 𝓝 P, z ∈ φ.source :=
      (isOpen_extChartAt_source P).mem_nhds (mem_extChartAt_source P)
    have hh : ∀ᶠ z : E in 𝓝 (φ P), z ∈ D := hD.mem_nhds hPD
    exact hsrc.and ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) P).eventually hh)
  obtain ⟨δ, hδ, hδD⟩ := EMetric.mem_nhds_iff.mp hPD'
  have hdistε : ∀ᶠ u : ℝ in 𝓝 0, ENNReal.ofReal u < δ :=
    (ENNReal.continuous_ofReal.continuousAt.eventually_lt continuousAt_const)
      (by simpa using hδ)
  have hpT : p < T := hp.2.trans_lt ht.2
  have hε' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < T - p ∧ ENNReal.ofReal ε < δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hpT)),
      hdistε.filter_mono nhdsWithin_le_nhds] with ε hε hεT hεδ
    exact ⟨hε, hεT, hεδ⟩
  obtain ⟨ε, hε, hεT, hεδ⟩ := hε'.exists
  have hpε : p ≤ p + ε := le_add_of_nonneg_right hε.le
  have hpεT : p + ε ≤ T := by linarith
  have hεdist : edist (γ p) (γ (p + ε)) = ENNReal.ofReal ε := by
    rw [hd hp.1 hpε hpεT, add_sub_cancel_left]
  refine ⟨ε, hε, hpεT, ?_⟩
  intro u hu huε w hwp htri
  by_cases hup : u = p
  · subst u
    rwa [sub_self, ENNReal.ofReal_zero, edist_eq_zero] at hwp
  have hl : 0 < p - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hup)
  have hup' : edist (γ u) (γ p) = ENNReal.ofReal (p - u) := hd hu.1 hu.2 hpT.le
  have hups : edist (γ u) (γ (p + ε)) = ENNReal.ofReal (p - u + ε) := by
    rw [hd hu.1 (hu.2.trans hpε) hpεT]
    congr 1
    ring
  have hws : edist w (γ (p + ε)) = ENNReal.ofReal (p - u + ε) := by
    rw [← htri, hwp, hεdist, ENNReal.ofReal_add hl.le hε.le]
  have hwD := hδD (show w ∈ Metric.eball P δ from
    by change edist w (γ p) < δ; rw [hwp]; exact (ENNReal.ofReal_le_ofReal huε.le).trans_lt hεδ)
  have huD := hδD (show γ u ∈ Metric.eball P δ from
    by change edist (γ u) (γ p) < δ; rw [hup']; exact (ENNReal.ofReal_le_ofReal huε.le).trans_lt hεδ)
  have hεD := hδD (show γ (p + ε) ∈ Metric.eball P δ from by
    change edist (γ (p + ε)) (γ p) < δ
    rwa [edist_comm, hεdist])
  have hP₀ : φ.symm (φ P) = P := φ.left_inv (mem_extChartAt_source P)
  have hw₀ : φ.symm (φ w) = w := φ.left_inv hwD.1
  have hu₀ : φ.symm (φ (γ u)) = γ u := φ.left_inv huD.1
  have hε₀ : φ.symm (φ (γ (p + ε))) = γ (p + ε) := φ.left_inv hεD.1
  have h := local_corner_unique hD φ.symm hf hρ hder hPD hwD.2 huD.2 hεD.2
    (hg _ hPD) (hi _ hPD) hl hε
    (by rw [hP₀, hw₀, edist_comm, hwp])
    (by rw [hP₀, hu₀, edist_comm, hup'])
    (by rw [hP₀, hε₀, hεdist])
    (by rw [hw₀, hε₀, hws])
    (by rw [hu₀, hε₀, hups])
  rw [← hw₀, ← hu₀, h]

end

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

noncomputable def appendZero : (Fin n → E) →L[ℝ] (Fin (n+1) → E) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 (fun i => proj i))

theorem appendZero_apply (z : Fin n → E) :
    appendZero z = Fin.snoc z 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendZero]
  · simp [appendZero]

theorem appendZero_single (i : Fin n) (v : E) :
    appendZero (Pi.single i v) = Pi.single i.castSucc v := by
  rw [appendZero_apply]
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Pi.single_eq_of_ne (Fin.ne_of_gt i.castSucc_lt_last)]
  · by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun he => h (Fin.castSucc_injective _ he))]

noncomputable def interiorGradient
    (J : E × (Fin (n+1) → E) → ℝ) :
    E × (Fin (n+1) → E) → (Fin n → E) →L[ℝ] ℝ :=
  fun z => (fderiv ℝ J z).comp ((inr ℝ E _).comp appendZero)

theorem interiorGradient_localMin
    {J : E × (Fin (n+1) → E) → ℝ} {x : E} {u : Fin (n+1) → E}
    (hJ : DifferentiableAt ℝ J (x,u))
    (hmin : IsLocalMin (fun v : Fin n → E => J (x, u + appendZero v)) 0) :
    interiorGradient J (x,u) = 0 := by
  have hA : HasFDerivAt (fun v : Fin n → E => (x, u + appendZero v))
      ((inr ℝ E _).comp appendZero) 0 := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) 0 (c := x)).prodMk
      (appendZero.hasFDerivAt.const_add u)).congr_fderiv ?_
    ext v <;> rfl
  have hd : HasFDerivAt J (fderiv ℝ J (x,u)) ((fun v : Fin n → E => (x, u + appendZero v)) 0) := by
    simpa using hJ.hasFDerivAt
  exact hmin.hasFDerivAt_eq_zero (hd.comp 0 hA)

theorem invertible_of_injective_of_finrank_eq
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (L : V →L[ℝ] W) (h : Module.finrank ℝ V = Module.finrank ℝ W)
    (hi : Function.Injective L) : L.IsInvertible := by
  have hker : (L : V →ₗ[ℝ] W).ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hrange := (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank h).mp hker
  exact ⟨ContinuousLinearEquiv.ofBijective L hker hrange, rfl⟩

theorem stationary_polygon_maps
    {J : E × (Fin (n+1) → E) → ℝ} {x : E} {p : Fin (n+1) → E}
    (hJ : ContDiffAt ℝ 2 J (x,p))
    (hstat : interiorGradient J (x,p) = 0)
    (hpos : ∀ u : Fin (n+1) → E, u (Fin.last n) = 0 → u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ J) (x,p) (0,u) (0,u))
    (hzero : ∀ (u : Fin (n+1) → E) (i : Fin n), (∀ j : Fin (n+1), j.val ≤ i.val → u j = 0) →
      ∀ v : E, fderiv ℝ (fderiv ℝ J) (x,p) (0,u) (0,Pi.single i.castSucc v) =
        fderiv ℝ (fderiv ℝ J) (x,p) (0,Pi.single i.succ (u i.succ)) (0,Pi.single i.castSucc v))
    (hmix : ∀ (i : Fin n) (u : E),
      (∀ v : E, fderiv ℝ (fderiv ℝ J) (x,p) (0,Pi.single i.succ u) (0,Pi.single i.castSucc v) = 0) →
      u = 0) :
    ∃ (U : Set (E × (Fin (n+1) → E))) (P : E × E → E × (Fin (n+1) → E)),
      U ∈ 𝓝 (x,p) ∧ ContinuousAt P (x,p 0) ∧ P (x,p 0) = (x,p) ∧
      (∀ᶠ q in 𝓝 (x,p 0), (P q).1 = q.1 ∧ (P q).2 0 = q.2 ∧ interiorGradient J (P q) = 0) ∧
      ∀ a ∈ U, ∀ b ∈ U, a.1 = b.1 → a.2 (Fin.last n) = b.2 (Fin.last n) →
        interiorGradient J a = interiorGradient J b → a = b := by
  let A := E × (Fin (n+1) → E)
  let B := (E × E) × ((Fin n → E) →L[ℝ] ℝ)
  let C : ((A →L[ℝ] ℝ)) →L[ℝ] ((Fin n → E) →L[ℝ] ℝ) :=
    (compL ℝ (Fin n → E) A ℝ).flip ((inr ℝ E _).comp appendZero)
  let H := fderiv ℝ (fderiv ℝ J) (x,p)
  have hdim : Module.finrank ℝ A = Module.finrank ℝ B := by
    have hdual : Module.finrank ℝ ((Fin n → E) →L[ℝ] ℝ) =
        Module.finrank ℝ (Fin n → E) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin n → E) (F' := ℝ)).finrank_eq]
      exact Subspace.dual_finrank_eq
    rw [show Module.finrank ℝ A = _ from Module.finrank_prod ..,
      show Module.finrank ℝ B = _ from Module.finrank_prod .., hdual, Module.finrank_prod]
    simp [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype, Nat.add_mul, Nat.add_assoc, Nat.add_comm]
  have make (i : Fin (n+1)) (hiend : i = 0 ∨ i = Fin.last n) :
      ∃ F : OpenPartialHomeomorph A B, (x,p) ∈ F.source ∧
        (∀ z : A, F z = ((z.1,z.2 i),interiorGradient J z)) := by
    let f : A → B := fun z => ((z.1,z.2 i),interiorGradient J z)
    have hf : ContDiffAt ℝ 1 f (x,p) :=
      (contDiff_fst.contDiffAt.prodMk ((proj (R := ℝ) i).contDiff.contDiffAt.comp _ contDiff_snd.contDiffAt)).prodMk
        (C.contDiff.contDiffAt.comp _ (hJ.fderiv_right (by norm_num)))
    let L : A →L[ℝ] B := ((fst ℝ _ _).prod ((proj i).comp (snd ℝ _ _))).prod (C.comp H)
    have hd : HasFDerivAt f L (x,p) :=
      (((fst ℝ E (Fin (n+1) → E)).prod ((proj i).comp (snd ℝ E (Fin (n+1) → E)))).hasFDerivAt).prodMk
        (C.hasFDerivAt.comp _ ((hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)
    by_cases hi : Function.Injective L
    · obtain ⟨e, he⟩ := invertible_of_injective_of_finrank_eq L hdim hi
      have hd' : HasFDerivAt f (e : A →L[ℝ] B) (x,p) := he ▸ hd
      exact ⟨hf.toOpenPartialHomeomorph f hd' (by simp),
        ContDiffAt.mem_toOpenPartialHomeomorph_source hf hd' (by simp), fun _ => rfl⟩
    · exfalso
      apply hi
      apply (LinearMap.ker_eq_bot.mp ?_)
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨v,u⟩ hu
      have hv : v = 0 := congrArg (fun b : B => b.1.1) hu
      subst v
      have hui : u i = 0 := congrArg (fun b : B => b.1.2) hu
      have hkernel : ∀ z : Fin n → E, H (0,u) (0,appendZero z) = 0 :=
        fun z => congrArg (fun b : B => b.2 z) hu
      suffices uz : u = 0 by subst u; rfl
      rcases hiend with rfl | rfl
      · funext j
        change u j = 0
        have hstep (k : ℕ) : ∀ j : Fin (n+1), j.val ≤ k → u j = 0 := by
          induction k with
          | zero =>
            intro j hj
            rwa [show j = 0 from Fin.ext (by simpa using Nat.eq_zero_of_le_zero hj)]
          | succ k ih =>
            intro j hj
            by_cases hj' : j.val ≤ k
            · exact ih j hj'
            · have hj0 : 0 < j.val := by omega
              let l : Fin n := ⟨j.val - 1, by omega⟩
              have hl : l.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
              rw [← hl]
              apply hmix
              intro v
              rw [← hzero u l (fun j' hj' => ih j' (by change j'.val ≤ j.val - 1 at hj'; omega)),
                ← appendZero_single]
              exact hkernel _
        exact hstep j.val j le_rfl
      · by_contra h
        have hp' := hpos u hui h
        have he : appendZero (Fin.init u) = u := by
          rw [appendZero_apply, ← hui, Fin.snoc_init_self]
        have hz := hkernel (Fin.init u)
        rw [he] at hz
        exact (ne_of_gt hp') hz
  obtain ⟨F, hF, hFf⟩ := make 0 (Or.inl rfl)
  obtain ⟨G, hG, hGf⟩ := make (Fin.last n) (Or.inr rfl)
  have htarget : ((x,p 0), (0 : (Fin n → E) →L[ℝ] ℝ)) ∈ F.target := by
    simpa only [hFf, hstat] using F.map_source hF
  have hF₀ : F (x,p) = ((x,p 0),0) := by rw [hFf, hstat]
  let S : E × E → B := fun q => (q,0)
  have hS : Continuous S := continuous_id.prodMk continuous_const
  let P : E × E → A := F.symm ∘ S
  have hP : ContinuousAt P (x,p 0) :=
    (F.continuousAt_symm (show S (x,p 0) ∈ F.target from htarget)).comp hS.continuousAt
  have hP₀ : P (x,p 0) = (x,p) := by
    change F.symm ((x,p 0),0) = _
    rw [← hF₀, F.left_inv hF]
  refine ⟨G.source, P, G.open_source.mem_nhds hG, hP, hP₀, ?_, ?_⟩
  · filter_upwards [hS.continuousAt.eventually (F.open_target.mem_nhds htarget)] with q hq
    have h := F.right_inv hq
    change F (P q) = (q,0) at h
    rw [hFf] at h
    exact ⟨congrArg (fun z : B => z.1.1) h, congrArg (fun z : B => z.1.2) h, congrArg Prod.snd h⟩
  · intro a ha b hb h₁ h₂ h₃
    exact G.injOn ha hb (by rw [hGf, hGf, h₁, h₂, h₃])

end
end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open OMA.S_mo_498715Proof Set Filter ContinuousLinearMap
open scoped ContDiff Topology ENNReal BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polygon_hessian_block
    {n : ℕ} {p : Fin (n+1) → E} {first : E → ℝ} {edge : Fin n → E × E → ℝ}
    (hfirst : ContDiffAt ℝ 2 first (p 0))
    (hedge : ∀ i, ContDiffAt ℝ 2 (edge i) (p i.castSucc, p i.succ))
    (i j : Fin (n+1)) (hij : i < j) (a b : E) :
      fderiv ℝ (fderiv ℝ (fun q => first (q 0) + ∑ k, edge k (q k.castSucc, q k.succ))) p (Pi.single i a) (Pi.single j b) =
        ∑ k : Fin n, if i = k.castSucc ∧ j = k.succ then
          fderiv ℝ (fderiv ℝ (edge k)) (p k.castSucc, p k.succ) (a, 0) (0, b)
        else 0 := by
    have hj : j ≠ 0 := by
      intro h
      have : j.val = 0 := congrArg Fin.val h
      exact (Nat.not_lt_zero i.val) (this ▸ hij)
    rw [hessian_polygon_energy hfirst hedge]
    simp only [Pi.single_eq_of_ne hj.symm, map_zero, add_zero, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : i = k.castSucc
    · subst i
      have hn : k.castSucc ≠ k.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      by_cases hjk : j = k.succ
      · subst j
        simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hn.symm]
      · have hj' : j ≠ k.castSucc := ne_of_gt hij
        simp [Pi.single_eq_of_ne hn.symm, Pi.single_eq_of_ne hj'.symm,
          Pi.single_eq_of_ne (Ne.symm hjk), hjk, ← Prod.zero_eq_mk]
    · have hik' : i ≠ k.succ ∨ (j ≠ k.castSucc ∧ j ≠ k.succ) := by
        by_cases h : i = k.succ
        · right
          subst i
          refine ⟨?_, ne_of_gt hij⟩
          intro h
          subst j
          exact Nat.not_succ_lt_self hij
        · exact Or.inl h
      rcases hik' with h | ⟨h, h'⟩
      · simp [Pi.single_eq_of_ne (Ne.symm hik), Pi.single_eq_of_ne h.symm, hik, ← Prod.zero_eq_mk]
      · simp [Pi.single_eq_of_ne h.symm, Pi.single_eq_of_ne h'.symm, hik, ← Prod.zero_eq_mk]

theorem hessian_fixed_start
    {J : E × (Fin (n+1) → E) → ℝ} {x : E} {p u v : Fin (n+1) → E}
    (hJ : ContDiffAt ℝ 2 J (x,p)) :
    fderiv ℝ (fderiv ℝ (fun u => J (x,u))) p u v =
      fderiv ℝ (fderiv ℝ J) (x,p) (0,u) (0,v) := by
  let V := Fin (n+1) → E
  let L := inr ℝ E V
  let A : V → E × V := fun u => (x,u)
  let C := (compL ℝ V (E × V) ℝ).flip L
  have hA (y : V) : HasFDerivAt A L y := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) y (c := x)).prodMk (hasFDerivAt_id y)).congr_fderiv ?_
    ext z <;> rfl
  have h : (fderiv ℝ (J ∘ A)) =ᶠ[𝓝 p] C ∘ (fderiv ℝ J) ∘ A := by
    have H : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 J (A y) :=
      (hA p).continuousAt.eventually (hJ.eventually (by norm_num))
    filter_upwards [H] with y hy
    change ContDiffAt ℝ 2 J (A y) at hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hA y)).fderiv
  change fderiv ℝ (fderiv ℝ (J ∘ A)) p u v = _
  rw [h.fderiv_eq]
  have hd := (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact congrArg (fun B : V →L[ℝ] (V →L[ℝ] ℝ) => B u v)
    ((C.hasFDerivAt.comp p (hd.hasFDerivAt.comp p (hA p))).fderiv)

section
variable [FiniteDimensional ℝ E]

theorem polygon_stationary_maps
    {n : ℕ} (first : E × E → ℝ) (edge : Fin n → E × E → ℝ)
    {x : E} {p : Fin (n+1) → E}
    (hfirst : ContDiffAt ℝ 2 first (x,p 0))
    (hedge : ∀ i, ContDiffAt ℝ 2 (edge i) (p i.castSucc,p i.succ))
    (hmix : ∀ (i : Fin n) (u : E), (∀ v : E,
      fderiv ℝ (fderiv ℝ (edge i)) (p i.castSucc,p i.succ) (u,0) (0,v) = 0) → u = 0)
    (hmin : IsLocalMin (fun v : Fin n → E =>
      first (x, (p + appendZero v) 0) +
        ∑ i, edge i ((p + appendZero v) i.castSucc,(p + appendZero v) i.succ)) 0)
    (hpos : ∀ u : Fin (n+1) → E, u (Fin.last n) = 0 → u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ
        (fun q => first (x,q 0) + ∑ i, edge i (q i.castSucc,q i.succ))) p u u) :
    let J : E × (Fin (n+1) → E) → ℝ := fun z =>
      first (z.1,z.2 0) + ∑ i, edge i (z.2 i.castSucc,z.2 i.succ)
    ∃ (U : Set (E × (Fin (n+1) → E))) (P : E × E → E × (Fin (n+1) → E)),
      U ∈ 𝓝 (x,p) ∧ ContinuousAt P (x,p 0) ∧ P (x,p 0) = (x,p) ∧
      (∀ᶠ q in 𝓝 (x,p 0), (P q).1 = q.1 ∧ (P q).2 0 = q.2 ∧ interiorGradient J (P q) = 0) ∧
      ∀ a ∈ U, ∀ b ∈ U, a.1 = b.1 → a.2 (Fin.last n) = b.2 (Fin.last n) →
        interiorGradient J a = interiorGradient J b → a = b := by
  intro J
  let f : E → ℝ := fun y => first (x,y)
  have hF : ContDiffAt ℝ 2 f (p 0) :=
    hfirst.comp (p 0) (contDiffAt_const.prodMk contDiffAt_id)
  let Q := E × (Fin (n+1) → E)
  have h₁ : ContDiffAt ℝ 2 (fun z : Q => first (z.1,z.2 0)) (x,p) := by
    have hP : ContDiffAt ℝ 2 (fun z : Q => (z.1,z.2 0)) (x,p) :=
      contDiffAt_fst.prodMk
        ((proj (R := ℝ) (φ := fun _ : Fin (n+1) => E) 0).contDiff.contDiffAt.comp
          (x,p) contDiffAt_snd)
    exact hfirst.comp (f := fun z : Q => (z.1,z.2 0)) (x,p) hP
  have h₂ (i : Fin n) : ContDiffAt ℝ 2
      (fun z : Q => edge i (z.2 i.castSucc,z.2 i.succ)) (x,p) := by
    exact (hedge i).comp (f := fun z : Q => (z.2 i.castSucc,z.2 i.succ)) (x,p)
      (((polygonEdge (V := E) i).contDiff.contDiffAt).comp
        (x,p) contDiffAt_snd)
  have hJ : ContDiffAt ℝ 2 J (x,p) :=
    h₁.add (ContDiffAt.sum fun i _ => h₂ i)
  have hstat : interiorGradient J (x,p) = 0 :=
    interiorGradient_localMin (hJ.differentiableAt (by norm_num)) hmin
  let H := fderiv ℝ (fderiv ℝ J) (x,p)
  have hblock (i j : Fin (n+1)) (hi : i < j) (a b : E) :
      H (0, Pi.single j b) (0, Pi.single i a) =
        ∑ k : Fin n, if i = k.castSucc ∧ j = k.succ then
          fderiv ℝ (fderiv ℝ (edge k)) (p k.castSucc,p k.succ) (a,0) (0,b) else 0 := by
    rw [show H (0, Pi.single j b) (0, Pi.single i a) =
      H (0, Pi.single i a) (0, Pi.single j b) from
      hJ.isSymmSndFDerivAt (by norm_num) _ _, ← hessian_fixed_start hJ]
    exact polygon_hessian_block hF hedge i j hi a b
  refine stationary_polygon_maps hJ hstat ?_ ?_ ?_
  · intro u hu hne
    rw [← hessian_fixed_start hJ]
    exact hpos u hu hne
  · intro u i hu v
    classical
    have hs : (∑ j : Fin (n+1), Pi.single j (u j)) = u := by
      funext j
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single j u
    have hsum : (∑ j : Fin (n+1), ((0 : E), Pi.single j (u j))) = (0,u) := by
      apply Prod.ext
      · change (fst ℝ E (Fin (n+1) → E)) (∑ j, (0, Pi.single j (u j))) = 0
        simp
      · change (snd ℝ E (Fin (n+1) → E)) (∑ j, (0, Pi.single j (u j))) = u
        rw [map_sum]
        exact hs
    rw [← hsum, map_sum, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i.succ]
    · intro j _ hj
      by_cases hj' : j.val ≤ i.val
      · simp only [hu j hj', Pi.single_zero, ← Prod.zero_eq_mk, map_zero, zero_apply]
      · change H (0, Pi.single j (u j)) (0, Pi.single i.castSucc v) = 0
        rw [hblock i.castSucc j (by exact Nat.lt_of_not_ge hj')]
        apply Finset.sum_eq_zero
        intro k _
        split_ifs with hk
        · exact False.elim (hj (hk.2.trans (congrArg Fin.succ (Fin.castSucc_injective _ hk.1.symm))))
        · rfl
    · simp
  · intro i u hu
    classical
    let B := fderiv ℝ (fderiv ℝ (edge i)) (p i.castSucc,p i.succ)
    let L : E →L[ℝ] (E →L[ℝ] ℝ) :=
      ((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)).comp (B.comp (inl ℝ E E))
    have hL (a b : E) : L a b = B (a,0) (0,b) := rfl
    have hLi : Function.Injective L := by
      apply (injective_iff_map_eq_zero L).2
      intro a ha
      exact hmix i a fun b => by rw [← hL, ha]; rfl
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
      exact Subspace.dual_finrank_eq.symm
    obtain ⟨A, hA⟩ := invertible_of_injective_of_finrank_eq L hdim hLi
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro l
    obtain ⟨v, rfl⟩ := A.surjective l
    change A.toContinuousLinearMap v u = 0
    rw [hA, hL]
    have hz := hu v
    change H (0, Pi.single i.succ u) (0, Pi.single i.castSucc v) = 0 at hz
    rw [hblock _ _ Fin.castSucc_lt_succ, Finset.sum_eq_single i] at hz
    · simpa [B] using hz
    · intro k _ hk
      simp [show i.castSucc ≠ k.castSucc from fun z => hk ((Fin.castSucc_injective _ z).symm)]
    · simp

end
end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open OMA.S_mo_498715Proof
open ContinuousLinearMap
open scoped ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem positive_prefix_hessian
    {n : ℕ} {p : Fin (n+1) → E} {first last : E → ℝ} {edge : Fin n → E × E → ℝ}
    (hfirst : ContDiffAt ℝ 2 first (p 0))
    (hlast : ContDiffAt ℝ 2 last (p (Fin.last n)))
    (hedge : ∀ i, ContDiffAt ℝ 2 (edge i) (p i.castSucc, p i.succ))
    (hmix : ∀ i u, (∀ v : E,
      fderiv ℝ (fderiv ℝ (edge i)) (p i.castSucc,p i.succ) (u,0) (0,v) = 0) → u = 0)
    (hmin : IsLocalMin (fun q => (first (q 0) +
      ∑ i, edge i (q i.castSucc,q i.succ)) + last (q (Fin.last n))) p)
    (u : Fin (n+1) → E) (hu : u (Fin.last n) = 0) (hne : u ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (fun q : Fin (n+1) → E =>
      first (q 0) + ∑ i : Fin n, edge i (q i.castSucc,q i.succ))) p u u := by
  classical
  let J : (Fin (n+1) → E) → ℝ := fun q =>
    first (q 0) + ∑ i, edge i (q i.castSucc,q i.succ)
  let L : (Fin (n+1) → E) →L[ℝ] E := proj (Fin.last n)
  have hJ : ContDiffAt ℝ 2 J p :=
    (hfirst.comp p (proj (R := ℝ) (φ := fun _ : Fin (n+1) => E) 0).contDiff.contDiffAt).add
      (ContDiffAt.sum fun i _ => (hedge i).comp p ((polygonEdge (V := E) i).contDiff.contDiffAt))
  have hl : ContDiffAt ℝ 2 (last ∘ L) p := hlast.comp p L.contDiff.contDiffAt
  let K := J + (last ∘ L)
  have hK : ContDiffAt ℝ 2 K p := hJ.add hl
  have hB := hessian_isPosSemidef_of_isLocalMin hK hmin
  have he (x y : Fin (n+1) → E) (hx : x (Fin.last n) = 0) :
      fderiv ℝ (fderiv ℝ K) p x y = fderiv ℝ (fderiv ℝ J) p x y := by
    change fderiv ℝ (fderiv ℝ (fun q => J q + (last ∘ L) q)) p x y = _
    rw [hessian_add hJ hl, hessian_comp_clm L hlast, show L x = 0 from hx, map_zero,
      zero_apply, add_zero]
  have hpos := pos_of_trailing_zero _ hB ?_ ?_ u hu hne
  · exact (he u u hu) ▸ hpos
  · intro i j hij x y
    change fderiv ℝ (fderiv ℝ K) p (Pi.single i x) (Pi.single j y) = 0
    have hi : i ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      have := j.isLt
      simp only [Fin.val_last] at *
      omega
    rw [he _ _ (Pi.single_eq_of_ne hi.symm x), polygon_hessian_block hfirst hedge i j (by omega)]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h
    · have h₁ := congrArg Fin.val h.1
      have h₂ := congrArg Fin.val h.2
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      omega
    · rfl
  · intro i j hij a h
    have hi : i.val < n := by omega
    let k : Fin n := ⟨i.val, hi⟩
    have hik : k.castSucc = i := Fin.ext rfl
    have hjk : k.succ = j := Fin.ext hij
    apply hmix k a
    intro b
    have hz := h b
    change fderiv ℝ (fderiv ℝ K) p (Pi.single i a) (Pi.single j b) = 0 at hz
    have hne : i ≠ Fin.last n := fun he => (Nat.ne_of_lt hi) (by simpa using congrArg Fin.val he)
    rw [he _ _ (Pi.single_eq_of_ne hne.symm a), polygon_hessian_block hfirst hedge i j (by omega),
      Finset.sum_eq_single k] at hz
    · simpa [hik, hjk] using hz
    · intro l _ hl
      have hn : i ≠ l.castSucc := by
        intro hh
        exact hl (Fin.ext (congrArg Fin.val hh).symm)
      simp [hn]
    · simp

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set
open scoped BigOperators Topology ENNReal

theorem polygon_edist_le_sum {X : Type*} [EMetricSpace X] :
    ∀ {n : ℕ} (p : Fin (n+1) → X),
      edist (p 0) (p (Fin.last n)) ≤ ∑ i : Fin n, edist (p i.castSucc) (p i.succ) := by
  intro n
  induction n with
  | zero =>
    intro p
    simp
  | succ n ih =>
    intro p
    rw [Fin.sum_univ_castSucc]
    refine (edist_triangle (p 0) (p (Fin.last n).castSucc) (p (Fin.last (n+1)))).trans
      (add_le_add ?_ le_rfl)
    simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using ih (fun i => p i.castSucc)

theorem sum_squared_polygon_min {X : Type*} [EMetricSpace X] {n : ℕ}
    (p q : Fin (n+1) → X) (h₀ : p 0 = q 0) (h₁ : p (Fin.last n) = q (Fin.last n))
    {c : ℝ} (hc : 0 ≤ c)
    (hmin : edist (p 0) (p (Fin.last n)) = ENNReal.ofReal (c * n))
    (hp : ∀ i : Fin n, edist (p i.castSucc) (p i.succ) = ENNReal.ofReal c)
    (hq : ∀ i : Fin n, edist (q i.castSucc) (q i.succ) ≠ ⊤) :
    (∑ i : Fin n, (edist (p i.castSucc) (p i.succ)).toReal ^ 2) ≤
      ∑ i : Fin n, (edist (q i.castSucc) (q i.succ)).toReal ^ 2 := by
  let d : Fin n → ℝ := fun i => (edist (q i.castSucc) (q i.succ)).toReal
  have h := polygon_edist_le_sum q
  rw [← h₀, ← h₁, hmin] at h
  have hs := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => hq i)) h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum (fun i _ => hq i)] at hs
  change c*n ≤ ∑ i, d i at hs
  have ht : 0 ≤ ∑ i, (d i - c)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (∑ i, (d i - c)^2) = (∑ i, d i ^ 2) - 2*c*(∑ i, d i) + n*c^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_comm (d _) c, mul_assoc, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [he] at ht
  simp only [hp, ENNReal.toReal_ofReal hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change n*c^2 ≤ ∑ i, d i ^ 2
  nlinarith [mul_nonneg hc (show 0 ≤ (∑ i, d i) - c*n by linarith)]

theorem exact_polygon_prefix {X : Type*} [EMetricSpace X] {n : ℕ}
    {q : Fin (n+1) → X} {c : ℝ} (hc : 0 ≤ c)
    (hmin : edist (q 0) (q (Fin.last n)) = ENNReal.ofReal (c * n))
    (h : ∀ i : Fin n, edist (q i.castSucc) (q i.succ) = ENNReal.ofReal c) :
    ∀ i : Fin (n+1), edist (q 0) (q i) = ENNReal.ofReal (c * i.val) := by
  have hbound (i j : Fin (n+1)) (hij : i ≤ j) :
      edist (q i) (q j) ≤ ENNReal.ofReal (c * ((j.val : ℝ) - i.val)) := by
    let Q (k : ℕ) : X := if hk : k < n+1 then q ⟨k,hk⟩ else q (Fin.last n)
    have h' {k : ℕ} (hi : i.val ≤ k) (hj : k < j.val) :
        edist (Q k) (Q (k+1)) ≤ ENNReal.ofReal c := by
      have hk : k < n := by have := j.isLt; omega
      have hk' : k < n+1 := by omega
      have hk'' : k+1 < n+1 := by omega
      let l : Fin n := ⟨k,hk⟩
      rw [show Q k = q l.castSucc from dif_pos hk',
        show Q (k+1) = q l.succ from dif_pos hk'']
      exact (h l).le
    have hb := edist_le_Ico_sum_of_edist_le (f := Q) (d := fun _ => ENNReal.ofReal c) hij h'
    rw [Finset.sum_const, Nat.card_Ico, ← ENNReal.ofReal_nsmul,
      nsmul_eq_mul, Nat.cast_sub (show i.val ≤ j.val from hij), mul_comm] at hb
    simpa only [Q, dif_pos i.isLt, dif_pos j.isLt, Fin.eta] using hb
  intro i
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have ha := hbound 0 i (Fin.zero_le _)
  have hb := hbound i (Fin.last n) (Fin.le_last _)
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_last] at ha hb
  refine le_antisymm ha (ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (c * (n - i.val))) ENNReal.ofReal_ne_top ?_)
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hc (sub_nonneg.mpr hi)),
    show c * (i.val : ℝ) + c * (n - i.val) = c * n by ring, ← hmin]
  exact (edist_triangle (q 0) (q i) (q (Fin.last n))).trans (add_le_add_right hb _)

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Set Filter Bundle Manifold OMA.S_mo_498715Proof
open scoped BigOperators Topology ENNReal Manifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [hR : IsRiemannianManifold 𝓘(ℝ, E) M]

include hR in
theorem near_minimizing_polygon
    {n : ℕ} {p : Fin (n+2) → M} {c : ℝ} (hc : 0 < c)
    {K : Set M} (hK : IsCompact K) {R : ℝ≥0∞}
    (hD : edist (p 0) (p (Fin.last (n+1))) = ENNReal.ofReal (c * (n+1)))
    (hKnear : ∀ᶠ xy : M × M in 𝓝 (p 0,p (Fin.last (n+1))),
      edist xy.1 xy.2 < R ∧ xy.1 ∈ interior K ∧
      ∀ z ∈ frontier K, R < edist xy.1 z + edist z xy.2)
    (huniq : ∀ (i : Fin (n+2)) z, z ∈ K →
      edist (p 0) z = ENNReal.ofReal (c*i.val) →
      edist (p 0) z + edist z (p (Fin.last (n+1))) = edist (p 0) (p (Fin.last (n+1))) →
      z = p i) :
    ∀ U : Fin (n+2) → Set M, (∀ i, IsOpen (U i)) → (∀ i, p i ∈ U i) →
    ∀ᶠ xy : M × M in 𝓝 (p 0,p (Fin.last (n+1))),
      ∃ q : Fin (n+2) → M, ∃ d > 0, q 0 = xy.1 ∧ q (Fin.last (n+1)) = xy.2 ∧
      (∀ i, q i ∈ U i) ∧ edist xy.1 xy.2 = ENNReal.ofReal (d*(n+1)) ∧
      ∀ i : Fin (n+1), edist (q i.castSucc) (q i.succ) = ENNReal.ofReal d := by
  intro U hU hUp
  let x := p 0
  let y := p (Fin.last (n+1))
  have hfinite : edist x y ≠ ⊤ := hD.trans_ne ENNReal.ofReal_ne_top
  let d : M × M → ℝ := fun q => (edist q.1 q.2).toReal / (n+1)
  have hdc : ContinuousAt d (x,y) := by
    have h : ContinuousAt ENNReal.toReal (edist x y) := ENNReal.continuousAt_toReal hfinite
    exact (h.comp (x := (x,y)) (continuous_edist.continuousAt : ContinuousAt (fun q : M × M => edist q.1 q.2) (x,y))).div_const _
  have hd₀ : d (x,y) = c := by
    change (edist x y).toReal / ((n : ℝ)+1) = c
    rw [hD, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  have hdpos : ∀ᶠ q in 𝓝 (x,y), 0 < d q :=
    (continuousAt_const.eventually_lt hdc) (hd₀.symm ▸ hc)
  have hin (i : Fin (n+2)) :
      ∀ᶠ xy : M × M in 𝓝 (x,y), ∀ z ∈ K,
        edist xy.1 z = ENNReal.ofReal (d xy*i.val) →
        edist xy.1 z + edist z xy.2 = edist xy.1 xy.2 → z ∈ U i := by
    let F : M × M → (M × M) × ℝ≥0∞ := fun q => (q,ENNReal.ofReal (d q*i.val))
    have hF : ContinuousAt F (x,y) := continuousAt_id.prodMk
      (ENNReal.continuous_ofReal.continuousAt.comp (hdc.mul_const _))
    have hF' : F (x,y) = ((x,y),ENNReal.ofReal (c*i.val)) := by simp [F,hd₀]
    have H := near_exact_split_mem hK (hU i) (x := x) (y := y)
      (r := ENNReal.ofReal (c*i.val))
      (fun z hz h₀ h₁ => huniq i z hz h₀ h₁ ▸ hUp i)
    exact hF.eventually (hF'.symm ▸ H)
  have hin' : ∀ᶠ xy : M × M in 𝓝 (x,y), ∀ (i : Fin (n+2)) z, z ∈ K →
        edist xy.1 z = ENNReal.ofReal (d xy*i.val) →
        edist xy.1 z + edist z xy.2 = edist xy.1 xy.2 → z ∈ U i :=
    Filter.eventually_all.mpr hin
  filter_upwards [hKnear, hdpos, hin'] with xy hxy hdpos hi
  have hd : edist xy.1 xy.2 = ENNReal.ofReal (d xy*(n+1)) := by
    have hh : d xy*(n+1) = (edist xy.1 xy.2).toReal := by
      change ((edist xy.1 xy.2).toReal / ((n : ℝ)+1))*((n : ℝ)+1) = _
      field_simp
    rw [hh, ENNReal.ofReal_toReal (hxy.1.trans_le le_top).ne]
  have hsum : (∑ _ : Fin (n+1), ENNReal.ofReal (d xy)) = edist xy.1 xy.2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.cast_succ, mul_comm, ← hd]
  obtain ⟨q,h₀,h₁,hint,he⟩ := exists_exact_polygon_in_compact (E := E)
    hK hxy.1 hxy.2.2 (n+1) (fun _ => ENNReal.ofReal (d xy)) hxy.2.1
    (by rw [edist_self, zero_add]) hsum
  refine ⟨q,d xy,hdpos,h₀,h₁,?_,hd,he⟩
  have H : ∀ i, edist (q 0) (q i) = ENNReal.ofReal (d xy*i.val) :=
    exact_polygon_prefix hdpos.le (by rw [h₀,h₁,hd]; norm_cast) he
  intro i
  exact hi i (q i) (interior_subset (hint i).1) (h₀ ▸ H i) (hint i).2

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology ENNReal BigOperators
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [EMetricSpace X]

section
variable {n : ℕ}

def firstAndVertices (ψ : Fin (n+2) → E → X) (z : E × (Fin (n+1) → E)) :
    Fin (n+2) → X := Fin.cons (ψ 0 z.1) (fun i => ψ i.succ (z.2 i))

theorem local_min_of_equal_polygon
    {J : E × (Fin (n+1) → E) → ℝ}
    {ψ : Fin (n+2) → E → X} {x : E} {p : Fin (n+1) → E}
    {c : ℝ} (hc : 0 ≤ c)
    (hJ : ∀ᶠ z in 𝓝 (x,p), J z =
      ∑ i : Fin (n+1), (edist
        (firstAndVertices ψ z i.castSucc) (firstAndVertices ψ z i.succ)).toReal ^ 2 ∧
      ∀ i : Fin (n+1), edist (firstAndVertices ψ z i.castSucc)
        (firstAndVertices ψ z i.succ) ≠ ⊤)
    (hmin : edist (firstAndVertices ψ (x,p) 0) (firstAndVertices ψ (x,p) (Fin.last (n+1))) =
      ENNReal.ofReal (c * (n+1)))
    (hd : ∀ i : Fin (n+1), edist (firstAndVertices ψ (x,p) i.castSucc)
      (firstAndVertices ψ (x,p) i.succ) = ENNReal.ofReal c) :
    IsLocalMin (fun v : Fin n → E => J (x,p + appendZero v)) 0 := by
  let A : (Fin n → E) → E × (Fin (n+1) → E) := fun v => (x,p + appendZero v)
  have hA : ContinuousAt A 0 := continuousAt_const.prodMk
    (continuousAt_const.add appendZero.continuous.continuousAt)
  have hA₀ : A 0 = (x,p) := by simp [A]
  have H : ∀ᶠ v in 𝓝 0, J (A v) = ∑ i : Fin (n+1), (edist
        (firstAndVertices ψ (A v) i.castSucc) (firstAndVertices ψ (A v) i.succ)).toReal ^ 2 ∧
      ∀ i : Fin (n+1), edist (firstAndVertices ψ (A v) i.castSucc)
        (firstAndVertices ψ (A v) i.succ) ≠ ⊤ := hA.eventually (hA₀.symm ▸ hJ)
  filter_upwards [H] with v hv
  change J (A 0) ≤ J (A v)
  rw [hA₀, hJ.self_of_nhds.1, hv.1]
  have hlast : (Fin.last n).succ = Fin.last (n+1) := rfl
  have hz : appendZero v (Fin.last n) = 0 := by rw [appendZero_apply, Fin.snoc_last]
  refine sum_squared_polygon_min _ _ rfl ?_ hc (by simpa using hmin) hd hv.2
  rw [← hlast]
  simp only [firstAndVertices, A, Fin.cons_succ, Pi.add_apply, hz, add_zero]

theorem exact_candidate_recovery
    {J : E × (Fin (n+1) → E) → ℝ}
    {ψ : Fin (n+2) → E → X} {x : E} {p : Fin (n+1) → E}
    {U : Set (E × (Fin (n+1) → E))}
    {P : E × E → E × (Fin (n+1) → E)}
    (hU : U ∈ 𝓝 (x,p))
    (hP : ContinuousAt P (x,p 0)) (hP₀ : P (x,p 0) = (x,p))
    (hstat : ∀ᶠ q in 𝓝 (x,p 0), interiorGradient J (P q) = 0)
    (huniq : ∀ a ∈ U, ∀ b ∈ U, a.1 = b.1 → a.2 (Fin.last n) = b.2 (Fin.last n) →
      interiorGradient J a = interiorGradient J b → a = b)
    (hcand : ∀ᶠ q : E × E in 𝓝 (x,p (Fin.last n)), ∃ (r : Fin (n+1) → E) (c : ℝ),
      (q.1,r) ∈ U ∧ r (Fin.last n) = q.2 ∧ 0 < c ∧
      DifferentiableAt ℝ J (q.1,r) ∧
      (∀ᶠ z in 𝓝 (q.1,r), J z =
        ∑ i : Fin (n+1), (edist (firstAndVertices ψ z i.castSucc)
          (firstAndVertices ψ z i.succ)).toReal ^ 2 ∧
        ∀ i : Fin (n+1), edist (firstAndVertices ψ z i.castSucc)
          (firstAndVertices ψ z i.succ) ≠ ⊤) ∧
      edist (firstAndVertices ψ (q.1,r) 0) (firstAndVertices ψ (q.1,r) (Fin.last (n+1))) =
        ENNReal.ofReal (c * (n+1)) ∧
      ∀ i : Fin (n+1), edist (firstAndVertices ψ (q.1,r) i.castSucc)
        (firstAndVertices ψ (q.1,r) i.succ) = ENNReal.ofReal c) :
    ∀ᶠ q in 𝓝 (x,p 0), ∃ c > 0,
      edist (firstAndVertices ψ (P q) 0) (firstAndVertices ψ (P q) (Fin.last (n+1))) =
        ENNReal.ofReal (c * (n+1)) ∧
      ∀ i : Fin (n+1), edist (firstAndVertices ψ (P q) i.castSucc)
        (firstAndVertices ψ (P q) i.succ) = ENNReal.ofReal c := by
  let F : E × (Fin (n+1) → E) → E × E := fun z => (z.1,z.2 (Fin.last n))
  have hF : ContinuousAt F (x,p) :=
    continuous_fst.continuousAt.prodMk ((continuous_apply _).comp continuous_snd).continuousAt
  have hnear : ∀ᶠ q in 𝓝 (x,p 0), P q ∈ U :=
    hP.eventually (hP₀.symm ▸ hU)
  have hFP : ContinuousAt (F ∘ P) (x,p 0) := ContinuousAt.comp (by rw [hP₀]; exact hF) hP
  have hd := hFP.eventually (show ∀ᶠ z in 𝓝 ((F ∘ P) (x,p 0)), _ from by
    simpa only [Function.comp_apply,hP₀] using hcand)
  filter_upwards [hnear, hd, hstat] with q hq hd hs
  obtain ⟨r,c,hr,hend,hc,hder,hE,hmin,hseg⟩ := hd
  have hst := interiorGradient_localMin hder (local_min_of_equal_polygon hc.le hE hmin hseg)
  have heq := huniq (P q) hq ((P q).1,r) hr rfl hend.symm (hs.trans hst.symm)
  exact ⟨c,hc,heq ▸ hmin,heq ▸ hseg⟩

end

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set ContinuousLinearMap OMA.S_mo_498715Proof
open scoped ContDiff Topology ENNReal BigOperators
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace X]

theorem isLocalMin_equal_edges {A : Type*} [TopologicalSpace A] {a : A} {k : ℕ}
    {F : A → Fin (k+1) → X} {J : A → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hJ : ∀ᶠ z in 𝓝 a, J z = ∑ i : Fin k, (edist (F z i.castSucc) (F z i.succ)).toReal ^ 2 ∧
      ∀ i : Fin k, edist (F z i.castSucc) (F z i.succ) ≠ ⊤)
    (hfix : ∀ᶠ z in 𝓝 a, F z 0 = F a 0 ∧ F z (Fin.last k) = F a (Fin.last k))
    (hd : edist (F a 0) (F a (Fin.last k)) = ENNReal.ofReal (c * k))
    (hs : ∀ i : Fin k, edist (F a i.castSucc) (F a i.succ) = ENNReal.ofReal c) :
    IsLocalMin J a := by
  filter_upwards [hJ, hfix] with z hz hf
  rw [hJ.self_of_nhds.1, hz.1]
  exact sum_squared_polygon_min _ _ hf.1.symm hf.2.symm hc hd hs hz.2

theorem isLocalMin_extended_energy
    {n : ℕ} {p : Fin (n+1) → E} {ψ : Fin (n+2) → E → X} {x : E} {y : X}
    {first : E × E → ℝ} {edge : Fin n → E × E → ℝ} {last : E → ℝ}
    {c : ℝ} (hc : 0 ≤ c)
    (hfirst : ∀ᶠ z in 𝓝 (x,p 0), first z = (edist (ψ 0 z.1) (ψ (0 : Fin (n+1)).succ z.2)).toReal ^ 2 ∧
      edist (ψ 0 z.1) (ψ (0 : Fin (n+1)).succ z.2) ≠ ⊤)
    (hedge : ∀ i : Fin n, ∀ᶠ z in 𝓝 (p i.castSucc,p i.succ),
      edge i z = (edist (ψ i.castSucc.succ z.1) (ψ i.succ.succ z.2)).toReal ^ 2 ∧
      edist (ψ i.castSucc.succ z.1) (ψ i.succ.succ z.2) ≠ ⊤)
    (hlast : ∀ᶠ z in 𝓝 (p (Fin.last n)), last z = (edist (ψ (Fin.last n).succ z) y).toReal ^ 2 ∧
      edist (ψ (Fin.last n).succ z) y ≠ ⊤)
    (hmin : edist (ψ 0 x) y = ENNReal.ofReal (c * (n+2)))
    (hd : ∀ i : Fin (n+1), edist (firstAndVertices ψ (x,p) i.castSucc)
      (firstAndVertices ψ (x,p) i.succ) = ENNReal.ofReal c)
    (hdl : edist (ψ (Fin.last n).succ (p (Fin.last n))) y = ENNReal.ofReal c) :
    IsLocalMin (fun q => (first (x,q 0) + ∑ i, edge i (q i.castSucc,q i.succ)) +
      last (q (Fin.last n))) p := by
  let F : (Fin (n+1) → E) → Fin (n+3) → X := fun q => Fin.snoc (firstAndVertices ψ (x,q)) y
  have hF (q : Fin (n+1) → E) (i : Fin (n+1)) :
      (F q i.castSucc.castSucc, F q i.castSucc.succ) =
      (firstAndVertices ψ (x,q) i.castSucc, firstAndVertices ψ (x,q) i.succ) := by
    rw [Fin.succ_castSucc]
    simp only [F, Fin.snoc_castSucc]
  have hFL (q : Fin (n+1) → E) :
      (F q (Fin.last (n+1)).castSucc, F q (Fin.last (n+1)).succ) =
      (ψ (Fin.last n).succ (q (Fin.last n)), y) := by
    change ((@Fin.snoc (n+2) (fun _ => X) (firstAndVertices ψ (x,q)) y) (Fin.last (n+1)).castSucc,
      (@Fin.snoc (n+2) (fun _ => X) (firstAndVertices ψ (x,q)) y) (Fin.last (n+2))) = _
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  have hF₀ (q : Fin (n+1) → E) : F q 0 = ψ 0 x := by
    change F q (0 : Fin (n+2)).castSucc = _
    simp [F, firstAndVertices]
  have hF₁ (q : Fin (n+1) → E) : F q (Fin.last (n+2)) = y := Fin.snoc_last ..
  refine isLocalMin_equal_edges (F := F) hc ?_ (Eventually.of_forall fun q => by simp [hF₀,hF₁])
    (by simpa [hF₀,hF₁] using hmin) ?_
  · have h₀ := (continuousAt_const.prodMk (continuous_apply (0 : Fin (n+1))).continuousAt
      (x := p)).eventually hfirst
    have h₁ := (Filter.eventually_all.mpr fun i =>
      (((continuous_apply (i.castSucc : Fin (n+1))).prodMk (continuous_apply i.succ)).continuousAt
        (x := p)).eventually (hedge i))
    have h₂ := (continuous_apply (Fin.last n)).continuousAt.eventually hlast
    filter_upwards [h₀,h₁,h₂] with q hq₀ hq₁ hq₂
    constructor
    · have hpair (i : Fin (n+1)) : (edist (F q i.castSucc.castSucc) (F q i.castSucc.succ)).toReal ^ 2 =
          (edist (firstAndVertices ψ (x,q) i.castSucc) (firstAndVertices ψ (x,q) i.succ)).toReal ^ 2 :=
        congrArg (fun z : X × X => (edist z.1 z.2).toReal ^ 2) (hF q i)
      have hpairL := congrArg (fun z : X × X => (edist z.1 z.2).toReal ^ 2) (hFL q)
      rw [Fin.sum_univ_castSucc]
      simp only [hpair]
      rw [Fin.sum_univ_succ]
      simp only [firstAndVertices, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.castSucc_zero]
      change _ = _ + _ + (edist (F q (Fin.last (n+1)).castSucc) (F q (Fin.last (n+1)).succ)).toReal ^ 2
      rw [show _ = (edist (ψ (Fin.last n).succ (q (Fin.last n))) y).toReal ^ 2 from hpairL, ← hq₂.1, ← hq₀.1]
      congr 2
      exact Finset.sum_congr rfl fun i _ => (hq₁ i).1
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (congrArg (fun z : X × X => edist z.1 z.2 ≠ ⊤) (hFL q)).mpr hq₂.2
      · rw [show edist (F q j.castSucc.castSucc) (F q j.castSucc.succ) =
          edist (firstAndVertices ψ (x,q) j.castSucc) (firstAndVertices ψ (x,q) j.succ) from
          congrArg (fun z : X × X => edist z.1 z.2) (hF q j)]
        refine Fin.cases ?_ (fun i => ?_) j
        · exact hq₀.2
        · simpa only [Fin.castSucc_succ, firstAndVertices, Fin.cons_succ] using (hq₁ i).2
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (congrArg (fun z : X × X => edist z.1 z.2 = ENNReal.ofReal c) (hFL p)).mpr hdl
    · exact (congrArg (fun z : X × X => edist z.1 z.2 = ENNReal.ofReal c) (hF p j)).mpr (hd j)

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap
open scoped ContDiff ENNReal Manifold Topology Interval

def ScaledArc {X : Type*} [EMetricSpace X] (γ : ℝ → X) (c a b : ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → edist (γ s) (γ t) = ENNReal.ofReal (c * (t-s))

theorem arc_distance_of_upper {X : Type*} [EMetricSpace X] {γ : ℝ → X} {c a b : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → edist (γ s) (γ t) ≤ ENNReal.ofReal (c * (t-s)))
    (he : edist (γ a) (γ b) = ENNReal.ofReal (c * (b-a))) :
    ScaledArc γ c a b := by
  intro s t hs hst ht
  apply le_antisymm (h hs hst ht)
  have hr : ENNReal.ofReal (c * (s-a)) + ENNReal.ofReal (c * (t-s)) +
      ENNReal.ofReal (c * (b-t)) = ENNReal.ofReal (c * (b-a)) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hc (sub_nonneg.mpr hs)) (mul_nonneg hc (sub_nonneg.mpr hst)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hc (sub_nonneg.mpr hs)) (mul_nonneg hc (sub_nonneg.mpr hst)))
        (mul_nonneg hc (sub_nonneg.mpr ht))]
    congr 1
    ring
  have ht' : ENNReal.ofReal (c * (s-a)) + ENNReal.ofReal (c * (t-s)) +
      ENNReal.ofReal (c * (b-t)) ≤ ENNReal.ofReal (c * (s-a)) +
        edist (γ s) (γ t) + ENNReal.ofReal (c * (b-t)) := by
    rw [hr, ← he]
    exact (edist_triangle (γ a) (γ t) (γ b)).trans
      (add_le_add ((edist_triangle (γ a) (γ s) (γ t)).trans
        (add_le_add (h le_rfl hs (hst.trans ht)) le_rfl)) (h (hs.trans hst) ht le_rfl))
  exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
    (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top ht')

theorem ScaledArc.continuousOn {X : Type*} [EMetricSpace X] {γ : ℝ → X} {c a b : ℝ}
    (hc : 0 ≤ c) (hγ : ScaledArc γ c a b) : ContinuousOn γ (Icc a b) := by
  apply LipschitzOnWith.continuousOn (K := Real.toNNReal c)
  intro s hs t ht
  have hsorted (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      edist (γ x) (γ y) ≤ (Real.toNNReal c : ℝ≥0∞) * edist x y := by
    rw [hγ hx.1 hxy hy.2, edist_comm x y, edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hxy), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (show 0 ≤ (Real.toNNReal c : ℝ) from NNReal.zero_le_coe),
      Real.coe_toNNReal c]
    exact hc
  rcases le_total s t with hst | hts
  · exact hsorted s t hs ht hst
  · rw [edist_comm (γ s) (γ t), edist_comm s t]
    exact hsorted t s ht hs hts

theorem concat_scaledArcs {X : Type*} [EMetricSpace X] {n : ℕ}
    (q : Fin (n+1) → X) (k : Fin n → ℝ → X) {c : ℝ} (hc : 0 ≤ c)
    (h₀ : ∀ i, k i 0 = q i.castSucc) (h₁ : ∀ i, k i 1 = q i.succ)
    (hgeo : ∀ i, ScaledArc (k i) c 0 1)
    (he : edist (q 0) (q (Fin.last n)) = ENNReal.ofReal (c * n)) :
    ∃ γ : ℝ → X, ScaledArc γ c 0 n ∧
      ∀ i : Fin n, ∀ s ∈ Icc (0 : ℝ) 1, γ (i.val + s) = k i s := by
  have make : ∃ γ : ℝ → X, γ 0 = q 0 ∧ γ n = q (Fin.last n) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ n → edist (γ s) (γ t) ≤ ENNReal.ofReal (c * (t-s))) ∧
      ∀ i : Fin n, ∀ s ∈ Icc (0 : ℝ) 1, γ (i.val + s) = k i s := by
    clear he
    induction n with
    | zero =>
      exact ⟨fun _ => q 0, rfl, rfl, fun _ _ _ => by simp, fun i => i.elim0⟩
    | succ n ih =>
      let q' : Fin (n+1) → X := fun i => q i.castSucc
      let k' : Fin n → ℝ → X := fun i => k i.castSucc
      have h₀' (i : Fin n) : k' i 0 = q' i.castSucc := h₀ i.castSucc
      have h₁' (i : Fin n) : k' i 1 = q' i.succ := by
        simpa only [k', q', Fin.succ_castSucc] using h₁ i.castSucc
      obtain ⟨β, hb₀, hbn, hb, hbk⟩ := ih q' k' h₀' h₁' (fun i => hgeo i.castSucc)
      let i := Fin.last n
      let γ : ℝ → X := fun s => if s ≤ n then β s else k i (s - n)
      have hjoin : β n = k i 0 := hbn.trans (h₀ i).symm
      have hge (s : ℝ) (hs : (n : ℝ) ≤ s) : γ s = k i (s-n) := by
        rcases hs.eq_or_lt with h | h
        · subst s; simpa [γ] using hjoin
        · exact if_neg h.not_ge
      refine ⟨γ, by simpa [γ, q'] using hb₀, ?_, ?_, ?_⟩
      · rw [hge _ (by push_cast; linarith), Nat.cast_succ, add_sub_cancel_left]
        exact h₁ i
      · intro s t hs hst ht
        rw [Nat.cast_succ] at ht
        by_cases ht' : t ≤ (n : ℝ)
        · simpa [γ, ht', hst.trans ht'] using hb hs hst ht'
        · have ht'' : (n : ℝ) < t := lt_of_not_ge ht'
          rw [hge _ ht''.le]
          by_cases hs' : (n : ℝ) ≤ s
          · rw [hge _ hs', hgeo i (by linarith) (by linarith) (by linarith)]
            apply le_of_eq
            congr 1
            ring
          · have hs'' : s ≤ (n : ℝ) := (lt_of_not_ge hs').le
            rw [show γ s = β s from if_pos hs'']
            refine (edist_triangle (β s) (β n) (k i (t-n))).trans ?_
            have h := add_le_add (hb hs hs'' le_rfl)
              ((hgeo i (by norm_num) (by linarith) (by linarith)).le :
                edist (k i 0) (k i (t-n)) ≤ _)
            rw [← hjoin] at h
            refine h.trans_eq ?_
            rw [sub_zero, ← ENNReal.ofReal_add (mul_nonneg hc (by linarith)) (mul_nonneg hc (by linarith))]
            congr 1
            ring
      · intro j s hs
        refine Fin.lastCases ?_ (fun l => ?_) j
        · change γ (n + s) = k i s
          rw [hge _ (by linarith [hs.1]), add_sub_cancel_left]
        · change γ (l.val + s) = k' l s
          have hv : (l.val : ℝ) + s ≤ n := by
            have hh : (l.val : ℝ) + 1 ≤ n := by exact_mod_cast l.isLt
            linarith [hs.2]
          simpa [γ, hv] using hbk l s hs
  obtain ⟨γ, h₀', h₁', hγ, hk⟩ := make
  exact ⟨γ, arc_distance_of_upper hc hγ (by rwa [h₀', h₁', sub_zero]), hk⟩

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap OMA.S_mo_498715 MeasureTheory
open scoped ContDiff ENNReal Manifold Topology Interval
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [fd : FiniteDimensional ℝ E]
  [EMetricSpace M] [cs : ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [im : IsManifold 𝓘(ℝ, E) ∞ M] [irg : IsRiemannianManifold 𝓘(ℝ, E) M]
  [ic : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem corner_balance
    {D : Set E} (hD : IsOpen D) (ψ : E → M)
    {f : E × E → ℝ} (hf : ContDiffOn ℝ 2 f (D ×ˢ D))
    (hρ : ∀ q ∈ D ×ˢ D, edist (ψ q.1) (ψ q.2) =
      ENNReal.ofReal (Real.sqrt (f q)) ∧ 0 ≤ f q)
    {B : E × E → E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hder : ∀ q ∈ D ×ˢ D, ∀ u : E, fderiv ℝ f q (u, 0) = -2 * g q.1 (B q) u)
    {x y z : E} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hg : ∀ u ≠ 0, 0 < g x u u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxy : edist (ψ x) (ψ y) = ENNReal.ofReal a)
    (hxz : edist (ψ x) (ψ z) = ENNReal.ofReal b)
    (hyz : edist (ψ y) (ψ z) = ENNReal.ofReal (a + b)) :
    B (x, y) = (-(a / b)) • B (x, z) := by
  have hf' (u v : E) (hu : u ∈ D) (hv : v ∈ D) :
      f (u, v) = (edist (ψ u) (ψ v)).toReal ^ 2 := by
    have h := hρ (u, v) ⟨hu, hv⟩
    rw [h.1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt h.2]
  have hfinite (u v : E) (hu : u ∈ D) (hv : v ∈ D) :
      edist (ψ u) (ψ v) ≠ ⊤ := by
    rw [(hρ (u, v) ⟨hu, hv⟩).1]
    exact ENNReal.ofReal_ne_top
  have hd (u : E) (hu : u ∈ D) :
      HasFDerivAt (fun q => f (q, u))
        ((fderiv ℝ f (x, u)).comp (inl ℝ E E)) x := by
    have hA : HasFDerivAt (fun q : E => (q, u)) (inl ℝ E E) x := by
      refine ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) x (c := u))).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro w
      rfl
    have hc : ContDiffAt ℝ 2 f (x, u) := hf.contDiffAt ((hD.prod hD).mem_nhds ⟨hx, hu⟩)
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt.comp x hA
  have hstat (v : E) (hv : v ∈ D) (hxv : edist (ψ x) (ψ v) = ENNReal.ofReal a)
      (hvz : edist (ψ v) (ψ z) = ENNReal.ofReal (a + b)) (u : E) :
      (-2 * g x (B (x, v)) u) / a + (-2 * g x (B (x, z)) u) / b = 0 := by
    let F : E → ℝ := fun q => f (q, v) / a + f (q, z) / b
    have hmin : IsLocalMin F x := by
      filter_upwards [hD.mem_nhds hx] with q hq
      have hq' : q ∈ D := hq
      let c := (edist (ψ q) (ψ v)).toReal
      let d := (edist (ψ q) (ψ z)).toReal
      have htriangle := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfinite q v hq' hv, hfinite q z hq' hz⟩)
        (edist_triangle_left (ψ v) (ψ z) (ψ q))
      rw [hvz, ENNReal.toReal_ofReal (add_nonneg ha.le hb.le),
        ENNReal.toReal_add (hfinite q v hq' hv) (hfinite q z hq' hz)] at htriangle
      change a + b ≤ c + d at htriangle
      change f (x, v) / a + f (x, z) / b ≤ f (q, v) / a + f (q, z) / b
      rw [hf' x v hx hv, hf' x z hx hz, hf' q v hq' hv, hf' q z hq' hz,
        hxv, hxz, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
      have haux (r s : ℝ) (hr : 0 < r) : 0 ≤ s^2 / r - 2 * s + r := by
        have H : (s - r)^2 / r = s^2 / r - 2 * s + r := by
          field_simp
          ring
        rw [← H]
        exact div_nonneg (sq_nonneg _) hr.le
      have haa : a^2 / a = a := by field_simp
      have hbb : b^2 / b = b := by field_simp
      change a^2 / a + b^2 / b ≤ c^2 / a + d^2 / b
      rw [haa, hbb]
      linarith [haux a c ha, haux b d hb]
    have hdF := ((hd v hv).const_mul (a⁻¹)).add ((hd z hz).const_mul (b⁻¹))
    have Hz := fun h => IsLocalMin.hasFDerivAt_eq_zero h hdF
    have hIs : IsLocalMin
        ((fun q : E => a⁻¹ * f (q, v)) + (fun q : E => b⁻¹ * f (q, z))) x := by
      have he : ((fun q : E => a⁻¹ * f (q, v)) + (fun q : E => b⁻¹ * f (q, z))) = F := by
        funext q
        simp [F, div_eq_inv_mul]
      rwa [he]
    have hzero := Hz hIs
    have hzero' := congrArg (fun L : E →L[ℝ] ℝ => L u) hzero
    change a⁻¹ * fderiv ℝ f (x, v) (u, 0) + b⁻¹ * fderiv ℝ f (x, z) (u, 0) = 0 at hzero'
    rw [hder (x, v) ⟨hx, hv⟩, hder (x, z) ⟨hx, hz⟩] at hzero'
    simpa only [div_eq_inv_mul] using hzero'
  apply sub_eq_zero.mp
  by_contra h
  let u := B (x, y) - (-(a / b)) • B (x, z)
  have hu := hg u h
  have hlin : g x u u = g x (B (x, y)) u + (a/b) * g x (B (x, z)) u := by
    change g x (B (x, y) - (-(a/b)) • B (x,z)) u = _
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hlin] at hu
  have he := hstat y hy hxy hyz u
  field_simp [ha.ne', hb.ne'] at he hu
  nlinarith

include fd cs im irg ic in
theorem ScaledArc.contMDiffOn_Ioo {γ : ℝ → M} {c a b : ℝ} (hc : 0 < c)
    (hγ : ScaledArc γ c a b) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Ioo a b) := by
  intro t ht
  apply ContMDiffAt.contMDiffWithinAt
  let φ := extChartAt 𝓘(ℝ, E) (γ t)
  obtain ⟨D,f,B,g,hD,hDt,hDsub,hf,hρ,hder,hg,_,_,_,_,_,
    a',b',_,_,W,Z,e,_,hDW,hWe,he,_,_,hin,hB,_⟩ :=
      exists_squared_distance_chart (E := E) (γ t)
  have hnear : ∀ᶠ s : ℝ in 𝓝 t, γ s ∈ φ.source ∧ φ (γ s) ∈ D ∧ s ∈ Ioo a b := by
    have hcont := (hγ.continuousOn hc.le t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hφc := continuousAt_extChartAt (I := 𝓘(ℝ, E)) (γ t)
    exact (hcont.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (γ t)).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, E)) (γ t)))).and
      (((hφc.comp hcont).eventually (hD.mem_nhds hDt)).and (Ioo_mem_nhds ht.1 ht.2))
  obtain ⟨δ,hδ,hsδ⟩ := Metric.mem_nhds_iff.mp hnear
  let p := t + δ / 3
  let q := t + 2 * δ / 3
  have htp : t < p := by dsimp [p]; linarith
  have hpq : p < q := by dsimp [p,q]; linarith
  have hp := hsδ (show p ∈ Metric.ball t δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; dsimp [p]; constructor <;> linarith)
  have hq := hsδ (show q ∈ Metric.ball t δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; dsimp [q]; constructor <;> linarith)
  let x := φ (γ p)
  let z := φ (γ q)
  let Q : ℝ → E × E := fun s => (x, (-(c*(p-s)/(c*(q-p)))) • B (x,z))
  have hQ : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
  have heq : ∀ᶠ s in 𝓝 t, e.symm (x,φ (γ s)) = Q s ∧ (x,φ (γ s)) ∈ W ∧ γ s ∈ φ.source := by
    filter_upwards [hnear, Iio_mem_nhds htp] with s hs hsp
    have hsp' : s < p := hsp
    have hw := hDW (show (x,φ (γ s)) ∈ D ×ˢ D from ⟨hp.2.1, hs.2.1⟩)
    refine ⟨?_, hw, hs.1⟩
    rw [← (hin _ hw).1]
    apply Prod.ext (show (Z (0,(x,φ (γ s)))).1 = (Q s).1 from (hin _ hw).2.1)
    change (Z (0,(x, φ (γ s)))).2 = _
    rw [← hB]
    refine corner_balance hD φ.symm hf hρ hder hp.2.1 hs.2.1 hq.2.1 (hg _ hp.2.1)
      (by positivity) (by positivity) ?_ ?_ ?_
    · rw [φ.left_inv hp.1, φ.left_inv hs.1, edist_comm]
      exact hγ hs.2.2.1.le hsp'.le hp.2.2.2.le
    · rw [φ.left_inv hp.1, φ.left_inv hq.1]
      exact hγ hp.2.2.1.le hpq.le hq.2.2.2.le
    · rw [φ.left_inv hs.1, φ.left_inv hq.1, hγ hs.2.2.1.le (hsp'.trans hpq).le hq.2.2.2.le]
      congr 1
      ring
  have hm : (e (Q t)).2 ∈ φ.target := by
    rw [← heq.self_of_nhds.1, e.right_inv (hWe heq.self_of_nhds.2.1)]
    exact hDsub hDt
  have hE : ContDiffAt ℝ ∞ (fun s => (e (Q s)).2) t := by
    have h := he _ heq.self_of_nhds.2.1
    rw [heq.self_of_nhds.1] at h
    exact (h.comp t hQ.contDiffAt).snd
  have hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm ((e (Q t)).2) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (γ t) _ hm).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (γ t)).mem_nhds hm)
  apply (hφ.comp t hE.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [heq] with s hs
  symm
  change φ.symm ((e (Q s)).2) = γ s
  rw [← hs.1, e.right_inv (hWe hs.2.1), φ.left_inv hs.2.2]

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap MeasureTheory
open scoped ContDiff ENNReal Manifold Topology Interval
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]

theorem chart_mfderiv_norm
    {p : M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : metricRepresents p g)
    {F : ℝ → E} {t : ℝ} {v : E} (hF : HasDerivAt F v t)
    (ht : F t ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm ∘ F) t) 1‖ =
      Real.sqrt (g (F t) v v) := by
  let φ := extChartAt 𝓘(ℝ, E) p
  let z := φ.symm (F t)
  have hz : z ∈ (chartAt E p).source := by
    simpa [z, φ, extChartAt_source] using φ.map_target ht
  have hdφ : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (F t) := by
    have H := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hz
    rw [← show φ z = F t from φ.right_inv ht]
    simpa only [φ, ModelWithCorners.range_eq_univ, mfderivWithin_univ] using H
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (F t) := by
    simpa only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) (x := p) ht)
  have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) F t) 1 = v := by
    rw [mfderiv_eq_fderiv]
    exact hF.deriv
  rw [mfderiv_comp t hφ hF.differentiableAt.mdifferentiableAt,
    ContinuousLinearMap.comp_apply, hv, ← hdφ, hg _ ht, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem scaledArc_of_radial
    {p : M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hrep : metricRepresents p g)
    (hg : ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) p).target)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {x v : ℝ → E}
    (hmap : MapsTo x (Ioo a b) (extChartAt 𝓘(ℝ, E) p).target)
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (metricAcceleration g (x t) (v t)) t)
    (hs : ContDiffOn ℝ ∞ x (Ioo a b))
    (hmin : edist ((extChartAt 𝓘(ℝ, E) p).symm (x 0))
      ((extChartAt 𝓘(ℝ, E) p).symm (x 1)) = ENNReal.ofReal (Real.sqrt (g (x 0) (v 0) (v 0)))) :
    let γ := (extChartAt 𝓘(ℝ, E) p).symm ∘ x
    let c := Real.sqrt (g (x 0) (v 0) (v 0))
    ScaledArc γ c 0 1 ∧
    ∀ t ∈ Ioo a b, ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) 1‖ = c := by
  intro γ c
  let φ := extChartAt 𝓘(ℝ, E) p
  have hU : IsOpen φ.target := isOpen_extChartAt_target p
  have hsymm (q : E) (hq : q ∈ φ.target) (u w : E) : g q u w = g q w u := by
    rw [hrep q hq, hrep q hq, real_inner_comm]
  have h₀ : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
  have hk (t : ℝ) (ht : t ∈ Ioo a b) :
      g (x t) (v t) (v t) = g (x 0) (v 0) (v 0) :=
    endpoint_energy_eq_at_time hU hg hsymm (fun _ h v h' => metricRepresents_pos hrep h v h')
      h₀ hmap hx hv ht
  have hvel (t : ℝ) (ht : t ∈ Ioo a b) : ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) 1‖ = c := by
    rw [chart_mfderiv_norm hrep (hx t ht) (hmap ht), hk t ht]
  have hmin' : edist (γ 0) (γ 1) = ENNReal.ofReal (c * (1 - 0)) := by
    rw [sub_zero, mul_one]
    exact hmin
  refine ⟨arc_distance_of_upper (show 0 ≤ c from Real.sqrt_nonneg _) ?_ hmin', hvel⟩
  intro r s hr hrs hs'
  rcases hrs.eq_or_lt with rfl | hrs
  · simp
  have hsub : Icc r s ⊆ Ioo a b := fun t ht => ⟨ha.trans_le (hr.trans ht.1),
    ht.2.trans_lt (hs'.trans_lt hb)⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc r s) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).comp
      (hs.contMDiffOn) hmap |>.of_le (by norm_num)).mono hsub
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  refine (riemannianEDist_le_pathELength hγ rfl rfl hrs.le).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have H : (∫⁻ t in Icc r s, ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) 1‖ₑ) =
      ∫⁻ _ in Icc r s, ENNReal.ofReal c := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) 1‖ₑ = ENNReal.ofReal c
    rw [← ofReal_norm, hvel t (hsub ht)]
  rw [H, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap MeasureTheory OMA.S_mo_498715Proof.LocalFlow
open scoped ContDiff ENNReal Manifold Topology Interval
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

structure NormalPatch (p : M) where
  D : Set E
  f : E × E → ℝ
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  Z : ℝ × (E × E) → E × E
  e : OpenPartialHomeomorph (E × E) (E × E)
  a : ℝ
  b : ℝ
  ha : a < 0
  hb : 1 < b
  open_D : IsOpen D
  mem_D : extChartAt 𝓘(ℝ, E) p p ∈ D
  sub_target : D ⊆ (extChartAt 𝓘(ℝ, E) p).target
  diff_f : ContDiffOn ℝ 2 f (D ×ˢ D)
  dist_f : ∀ z ∈ D ×ˢ D, edist ((extChartAt 𝓘(ℝ, E) p).symm z.1)
    ((extChartAt 𝓘(ℝ, E) p).symm z.2) = ENNReal.ofReal (Real.sqrt (f z)) ∧ 0 ≤ f z
  mix_f : ∀ z ∈ D ×ˢ D, ∀ u : E,
    (∀ w : E, fderiv ℝ (fderiv ℝ f) z (u,0) (0,w) = 0) → u = 0
  rep_g : metricRepresents p g
  diff_g : ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) p).target
  energy : ∀ z, f z = g z.1 (Z (0,z)).2 (Z (0,z)).2
  mem_e : D ×ˢ D ⊆ e.target
  diff_e : ∀ z ∈ D ×ˢ D, ContDiffAt ℝ ∞ e (e.symm z)
  diff_Z : ContDiffOn ℝ 2 Z (Ioo a b ×ˢ (D ×ˢ D))
  smooth_Z : ∀ z ∈ D ×ˢ D, ContDiffOn ℝ ∞ (fun t => Z (t,z)) (Ioo a b)
  endpoints : ∀ z ∈ D ×ˢ D, Z (0,z) = e.symm z ∧ (Z (0,z)).1 = z.1 ∧ (Z (1,z)).1 = z.2
  ode : ∀ q ∈ Ioo a b ×ˢ (D ×ˢ D), (Z q).1 ∈ (extChartAt 𝓘(ℝ, E) p).target ∧
    HasDerivAt (fun t => Z (t,q.2)) ((Z q).2, metricAcceleration g (Z q).1 (Z q).2) q.1

noncomputable def normalPatch (p : M) : NormalPatch (E := E) p := by
  classical
  let ex := exists_squared_distance_chart (E := E) p
  choose D f B g hD hpD hsub hf hdist hder hpos hinj hmix hrep hg henergy
    a b ha hb W Z e hW hDW hWe he hZ hZs hends hvol hode using ex
  exact ⟨D,f,g,Z,e,a,b,ha,hb,hD,hpD,hsub,hf,hdist,hmix,hrep,hg,
    fun z => by rw [henergy, hvol], hDW.trans hWe, fun z hz => he z (hDW hz),
    hZ.mono (Set.prod_mono_right hDW), fun z hz => hZs z (hDW hz),
    fun z hz => hends z (hDW hz), fun z hz => hode z ⟨hz.1,hDW hz.2⟩⟩

namespace NormalPatch

variable {p : M} (P : NormalPatch (E := E) p)

def U : Set M := (extChartAt 𝓘(ℝ, E) p).source ∩ (extChartAt 𝓘(ℝ, E) p) ⁻¹' P.D

theorem open_U : IsOpen P.U := by
  change IsOpen ((extChartAt 𝓘(ℝ, E) p).source ∩ (extChartAt 𝓘(ℝ, E) p) ⁻¹' P.D)
  exact (continuousOn_extChartAt (I := 𝓘(ℝ, E)) p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) P.open_D

theorem mem_U : p ∈ P.U := ⟨mem_extChartAt_source p, P.mem_D⟩

noncomputable def arc (z : E × E) (t : ℝ) : M := (extChartAt 𝓘(ℝ, E) p).symm (P.Z (t,z)).1

theorem arc_dist {z : E × E} (hz : z ∈ P.D ×ˢ P.D) :
    ScaledArc (P.arc z) (Real.sqrt (P.f z)) 0 1 ∧
    ∀ t ∈ Ioo P.a P.b, ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z) t) 1‖ =
      Real.sqrt (P.f z) := by
  have h := P.dist_f z hz
  rw [P.energy] at h ⊢
  have hZ0 := (P.endpoints z hz).2.1
  have H := scaledArc_of_radial P.rep_g P.diff_g P.ha P.hb
    (x := fun s => (P.Z (s,z)).1) (v := fun s => (P.Z (s,z)).2)
    (fun s hs => (P.ode (s,z) ⟨hs,hz⟩).1)
    (fun s hs => (P.ode (s,z) ⟨hs,hz⟩).2.fst)
    (fun s hs => (P.ode (s,z) ⟨hs,hz⟩).2.snd) (P.smooth_Z z hz).fst
    (by change edist (P.arc z 0) (P.arc z 1) = _
        simp only [arc, hZ0, (P.endpoints z hz).2.2]
        exact h.1)
  dsimp only at H
  rw [hZ0] at H
  exact H

theorem arc_length {z : E × E} (hz : z ∈ P.D ×ˢ P.D) :
    pathELength 𝓘(ℝ, E) (P.arc z) 0 1 = ENNReal.ofReal (Real.sqrt (P.f z)) := by
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  let c := Real.sqrt (P.f z)
  have h : (∫⁻ t in Icc (0 : ℝ) 1, ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z) t) 1‖ₑ) =
      ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal c := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z) t) 1‖ₑ = ENNReal.ofReal c
    rw [← ofReal_norm, (P.arc_dist hz).2 t ⟨P.ha.trans_le ht.1, ht.2.trans_lt P.hb⟩]
  rw [h, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  simp [c]

theorem arc_contMDiffOn {z : E × E} (hz : z ∈ P.D ×ˢ P.D) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (P.arc z) (Ioo P.a P.b) :=
  (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).comp (P.smooth_Z z hz).fst.contMDiffOn
    (fun t ht => (P.ode (t,z) ⟨ht,hz⟩).1)

theorem exists_pair_at_small_time {z : E × E} (hz : z ∈ P.D ×ˢ P.D)
    {U : Set (E × E)} (hU : U ∈ 𝓝 z) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ v in 𝓝 (P.Z (0,z)), ∃ q ∈ U ∩ (P.D ×ˢ P.D), P.Z (r,q) = v := by
  let V := E × E
  let y := P.e.symm z
  let A : ℝ × V → ℝ × V := fun q => (q.1,P.Z (q.1,P.e q.2))
  have hy : y ∈ P.e.source := P.e.map_target (P.mem_e hz)
  have hey : P.e y = z := P.e.right_inv (P.mem_e hz)
  have h₀ : (0 : ℝ) ∈ Ioo P.a P.b := ⟨P.ha, by linarith [P.hb]⟩
  have hZ : ContDiffAt ℝ 2 P.Z (0,z) :=
    P.diff_Z.contDiffAt ((isOpen_Ioo.prod (P.open_D.prod P.open_D)).mem_nhds ⟨h₀,hz⟩)
  have he : ContDiffAt ℝ 2 P.e y := (P.diff_e z hz).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hA₂ : ContDiffAt ℝ 2 A (0,y) := by
    apply contDiffAt_fst.prodMk
    have h := contDiffAt_fst.prodMk (he.comp ((0 : ℝ),y) contDiffAt_snd)
    exact (show ContDiffAt ℝ 2 P.Z ((fun q : ℝ × V => (q.1,P.e q.2)) (0,y)) by
      rw [show ((fun q : ℝ × V => (q.1,P.e q.2)) (0,y)) = (0,z) from congrArg (Prod.mk 0) hey]
      exact hZ).comp (0,y) h
  have hA : ContDiffAt ℝ 1 A (0,y) := hA₂.of_le (by norm_num)
  let G : ℝ × V → V := fun q => (A q).2
  have hG : DifferentiableAt ℝ G (0,y) := hA.snd.differentiableAt (by norm_num)
  let D := fderiv ℝ G (0,y)
  have hY : ∀ᶠ q in 𝓝 y, q ∈ P.e.source ∧ P.e q ∈ U ∩ (P.D ×ˢ P.D) := by
    exact (show ∀ᶠ q in 𝓝 y, q ∈ P.e.source from P.e.open_source.mem_nhds hy).and (he.continuousAt.eventually
      (hey.symm ▸ inter_mem hU ((P.open_D.prod P.open_D).mem_nhds hz)))
  have hic : (fun q : V => G (0,q)) =ᶠ[𝓝 y] id := by
    filter_upwards [hY] with q hq
    change P.Z (0,P.e q) = q
    rw [(P.endpoints _ hq.2.2).1, P.e.left_inv hq.1]
  have hA₀ : A (0,y) = (0,y) := congrArg (Prod.mk 0) hic.self_of_nhds
  have hin (v : V) : D (0,v) = v := by
    have hI : HasFDerivAt (fun q : V => ((0 : ℝ),q)) (inr ℝ ℝ V) y := by
      apply ((hasFDerivAt_const (𝕜 := ℝ) y (c := (0 : ℝ))).prodMk (hasFDerivAt_id y)).congr_fderiv
      rfl
    have h := (hG.hasFDerivAt.comp y hI).congr_of_eventuallyEq hic.symm
    exact congrArg (fun L : V →L[ℝ] V => L v) (h.unique (hasFDerivAt_id y))
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ V)
    (D.comp (inl ℝ ℝ V))
  have hAL : HasFDerivAt A (L : (ℝ × V) →L[ℝ] ℝ × V) (0,y) := by
    refine ((hasFDerivAt_fst (p := (0,y))).prodMk hG.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    change (q.1,D q) = (q.1,q.2 + D (q.1,0))
    congr 1
    calc
      D q = D ((0,q.2) + (q.1,0)) := by congr 1 <;> simp
      _ = _ := by rw [map_add, hin]
  let k := hA.toOpenPartialHomeomorph A hAL (by simp)
  have hk : (0,y) ∈ k.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hA hAL (by simp)
  have hk₀ : (0,y) ∈ k.target := hA₀ ▸ k.map_source hk
  have hk₁ : k.symm (0,y) = (0,y) := by
    have h := k.left_inv hk
    rwa [show k (0,y) = A (0,y) from rfl, hA₀] at h
  have hnear : ∀ᶠ rv : ℝ × V in 𝓝 (0,y), rv ∈ k.target ∧ P.e (k.symm rv).2 ∈ U ∩ (P.D ×ˢ P.D) :=
    (show ∀ᶠ rv in 𝓝 (0,y), rv ∈ k.target from k.open_target.mem_nhds hk₀).and
      ((k.continuousAt_symm hk₀).snd.eventually (by
        change ∀ᶠ q in 𝓝 (k.symm (0,y)).2, P.e q ∈ U ∩ (P.D ×ˢ P.D)
        rw [hk₁]
        exact hY.mono fun q hq => hq.2))
  have hw : ∀ᶠ rv : ℝ × V in 𝓝 (0,y), ∃ q ∈ U ∩ (P.D ×ˢ P.D), P.Z (rv.1,q) = rv.2 := by
    filter_upwards [hnear] with rv hr
    have eq : A (k.symm rv) = rv := k.right_inv hr.1
    exact ⟨_, hr.2, (congrArg Prod.fst eq) ▸ congrArg Prod.snd eq⟩
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_nhds_prod_iff.mp hw
  change J ∈ 𝓝 (P.e.symm z) at hJ
  rw [← (P.endpoints z hz).1] at hJ
  filter_upwards [hI] with r hr
  filter_upwards [hJ] with v hv
  exact hIJ (show (r,v) ∈ I ×ˢ J from ⟨hr,hv⟩)

end NormalPatch
end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap
open scoped ContDiff ENNReal Manifold Topology
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

private noncomputable abbrev extendedChart (p : M) := extChartAt 𝓘(ℝ, E) p

theorem chart_change_regular {a b : M} {u : E} (hu : u ∈ ((extendedChart (E := E)) a).target)
    (hb : ((extendedChart (E := E)) a).symm u ∈ ((extendedChart (E := E)) b).source) :
    ContDiffAt ℝ ∞ ((extendedChart (E := E)) b ∘ ((extendedChart (E := E)) a).symm) u ∧
      (fderiv ℝ ((extendedChart (E := E)) b ∘ ((extendedChart (E := E)) a).symm) u).IsInvertible := by
  have hA := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) a) u hu).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hu)
  have hB := contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (x := b)
    (by rwa [← extChartAt_source (I := 𝓘(ℝ, E))] )
  refine ⟨(hB.comp u hA).contDiffAt, ?_⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hB.mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp))]
  apply (isInvertible_mfderiv_extChartAt hb).comp
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hu
  rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h

namespace NormalPatch
variable {p : M} (P : NormalPatch (E := E) p)

def pairIn (a b : M) : Set (E × E) :=
  {z | z.1 ∈ ((extendedChart (E := E)) a).target ∧ z.2 ∈ ((extendedChart (E := E)) b).target ∧ ((extendedChart (E := E)) a).symm z.1 ∈ P.U ∧ ((extendedChart (E := E)) b).symm z.2 ∈ P.U}

theorem pairIn_open (a b : M) : IsOpen (P.pairIn a b) := by
  have H (x : M) : IsOpen (((extendedChart (E := E)) x).target ∩ ((extendedChart (E := E)) x).symm ⁻¹' P.U) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) P.open_U
  convert (H a).prod (H b) using 1
  ext z
  simp only [pairIn, mem_prod, mem_inter_iff,mem_preimage,mem_setOf_eq]
  tauto

noncomputable def pairCoord (_P : NormalPatch (E := E) p) (a b : M) (z : E × E) : E × E :=
  ((extendedChart (E := E)) p (((extendedChart (E := E)) a).symm z.1),(extendedChart (E := E)) p (((extendedChart (E := E)) b).symm z.2))

noncomputable def edgeCost (a b : M) : E × E → ℝ := P.f ∘ P.pairCoord a b

theorem pairCoord_mem {a b : M} {z : E × E} (hz : z ∈ P.pairIn a b) :
    P.pairCoord a b z ∈ P.D ×ˢ P.D := ⟨hz.2.2.1.2,hz.2.2.2.2⟩

theorem edgeCost_dist {a b : M} {z : E × E} (hz : z ∈ P.pairIn a b) :
    P.edgeCost a b z = (edist (((extendedChart (E := E)) a).symm z.1) (((extendedChart (E := E)) b).symm z.2)).toReal ^ 2 ∧
    edist (((extendedChart (E := E)) a).symm z.1) (((extendedChart (E := E)) b).symm z.2) ≠ ⊤ := by
  have he := P.dist_f _ (P.pairCoord_mem hz)
  change edist (((extendedChart (E := E)) p).symm ((extendedChart (E := E)) p (((extendedChart (E := E)) a).symm z.1)))
    (((extendedChart (E := E)) p).symm ((extendedChart (E := E)) p (((extendedChart (E := E)) b).symm z.2))) = _ ∧ _ at he
  rw [((extendedChart (E := E)) p).left_inv hz.2.2.1.1, ((extendedChart (E := E)) p).left_inv hz.2.2.2.1] at he
  rw [he.1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt he.2]
  exact ⟨rfl, ENNReal.ofReal_ne_top⟩

theorem edgeCost_regular {a b : M} {z : E × E} (hz : z ∈ P.pairIn a b) :
    ContDiffAt ℝ 2 (P.edgeCost a b) z ∧
    ∀ u : E, (∀ w : E, fderiv ℝ (fderiv ℝ (P.edgeCost a b)) z (u,0) (0,w) = 0) → u = 0 := by
  have ha := chart_change_regular hz.1 hz.2.2.1.1
  have hb := chart_change_regular hz.2.1 hz.2.2.2.1
  have hf := P.diff_f.contDiffAt ((P.open_D.prod P.open_D).mem_nhds (P.pairCoord_mem hz))
  have h₂ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have ha₂ : ContDiffAt ℝ 2 ((extendedChart (E := E)) p ∘ ((extendedChart (E := E)) a).symm) z.1 := ha.1.of_le h₂
  have hb₂ : ContDiffAt ℝ 2 ((extendedChart (E := E)) p ∘ ((extendedChart (E := E)) b).symm) z.2 := hb.1.of_le h₂
  refine ⟨hf.comp z ((ha₂.comp z contDiffAt_fst).prodMk (hb₂.comp z contDiffAt_snd)), ?_⟩
  exact mixed_hessian_separate_comp_nondegenerate hf ha₂ hb₂
    ha.2.injective hb.2.surjective (P.mix_f _ (P.pairCoord_mem hz))

end NormalPatch
end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap
open scoped ContDiff ENNReal Manifold Topology BigOperators
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]



set_option maxHeartbeats 950000 in
theorem stable_exact_polygon {n : ℕ} (p C : Fin (n+2) → M) (A : Fin (n+1) → M)
    (B y : M) {c : ℝ} (hc : 0 < c)
    (hC : ∀ i, p i ∈ ((extendedChart (E := E)) (C i)).source)
    (hA : ∀ i, p i.castSucc ∈ (normalPatch (E := E) (A i)).U ∧
      p i.succ ∈ (normalPatch (E := E) (A i)).U)
    (hB : p (Fin.last (n+1)) ∈ (normalPatch (E := E) B).U ∧ y ∈ (normalPatch (E := E) B).U)
    (hd : ∀ i : Fin (n+1), edist (p i.castSucc) (p i.succ) = ENNReal.ofReal c)
    (hdp : edist (p 0) (p (Fin.last (n+1))) = ENNReal.ofReal (c*(n+1)))
    (hdl : edist (p (Fin.last (n+1))) y = ENNReal.ofReal c)
    (hdf : edist (p 0) y = ENNReal.ofReal (c*(n+2)))
    (hnear : ∀ U : Fin (n+2) → Set M, (∀ i, IsOpen (U i)) → (∀ i, p i ∈ U i) →
      ∀ᶠ xy : M × M in 𝓝 (p 0,p (Fin.last (n+1))),
        ∃ q : Fin (n+2) → M, ∃ d > 0, q 0 = xy.1 ∧ q (Fin.last (n+1)) = xy.2 ∧
        (∀ i, q i ∈ U i) ∧ edist xy.1 xy.2 = ENNReal.ofReal (d*(n+1)) ∧
        ∀ i : Fin (n+1), edist (q i.castSucc) (q i.succ) = ENNReal.ofReal d) :
    ∀ᶠ z : E × E in 𝓝 ((extendedChart (E := E)) (C 0) (p 0),(extendedChart (E := E)) (C (0 : Fin (n+1)).succ) (p (0 : Fin (n+1)).succ)),
      ∃ q : Fin (n+2) → M, ∃ d > 0,
        q 0 = ((extendedChart (E := E)) (C 0)).symm z.1 ∧ q (0 : Fin (n+1)).succ = ((extendedChart (E := E)) (C (0 : Fin (n+1)).succ)).symm z.2 ∧
        edist (q 0) (q (Fin.last (n+1))) = ENNReal.ofReal (d*(n+1)) ∧
        ∀ i : Fin (n+1), q i.castSucc ∈ (normalPatch (E := E) (A i)).U ∧
          q i.succ ∈ (normalPatch (E := E) (A i)).U ∧ edist (q i.castSucc) (q i.succ) = ENNReal.ofReal d := by
  let ψ (i : Fin (n+2)) : E → M := ((extendedChart (E := E)) (C i)).symm
  let P i := normalPatch (E := E) (A i)
  let P' := normalPatch (E := E) B
  let G := E × (Fin (n+1) → E)
  let L : (Fin (n+2) → M) → G := fun q => ((extendedChart (E := E)) (C 0) (q 0), fun i => (extendedChart (E := E)) (C i.succ) (q i.succ))
  let x := (L p).1
  let u := (L p).2
  let F : G → Fin (n+2) → M := firstAndVertices ψ
  have hFL {q : Fin (n+2) → M} (hq : ∀ i, q i ∈ ((extendedChart (E := E)) (C i)).source) : F (L q) = q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ((extendedChart (E := E)) (C 0)).left_inv (hq 0)
    · exact ((extendedChart (E := E)) (C j.succ)).left_inv (hq j.succ)
  have hF₀ : F (x,u) = p := hFL hC
  let R : G → Fin (n+2) → E := fun z => Fin.cons z.1 z.2
  let S (i : Fin (n+1)) (z : G) := (R z i.castSucc,R z i.succ)
  have hS (i : Fin (n+1)) : Continuous (S i) := by
    have hR (j : Fin (n+2)) : Continuous (fun z => R z j) := by
      refine Fin.cases continuous_fst (fun k => (continuous_apply k).comp continuous_snd) j
    exact (hR _).prodMk (hR _)
  have hSR (q : Fin (n+2) → M) (j : Fin (n+2)) : R (L q) j = (extendedChart (E := E)) (C j) (q j) := by
    refine Fin.cases rfl (fun _ => rfl) j
  have hFR (z : G) (j : Fin (n+2)) : F z j = ψ j (R z j) := by
    refine Fin.cases rfl (fun _ => rfl) j
  let W : Set G := ⋂ i : Fin (n+1), (S i) ⁻¹' (P i).pairIn (C i.castSucc) (C i.succ)
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => ((P i).pairIn_open _ _).preimage (hS i)
  have hwq {q : Fin (n+2) → M} (hs : ∀ j, q j ∈ ((extendedChart (E := E)) (C j)).source)
      (hq : ∀ i, q i.castSucc ∈ (P i).U ∧ q i.succ ∈ (P i).U) : L q ∈ W := by
    refine mem_iInter.mpr fun i => ?_
    change S i (L q) ∈ (P i).pairIn _ _
    rw [show S i (L q) = ((extendedChart (E := E)) (C i.castSucc) (q i.castSucc),(extendedChart (E := E)) (C i.succ) (q i.succ)) from
      Prod.ext (hSR q i.castSucc) (hSR q i.succ)]
    exact ⟨((extendedChart (E := E)) _).map_source (hs _),((extendedChart (E := E)) _).map_source (hs _),
      (((extendedChart (E := E)) _).left_inv (hs _)).symm ▸ (hq i).1,(((extendedChart (E := E)) _).left_inv (hs _)).symm ▸ (hq i).2⟩
  have hWp : (x,u) ∈ W := hwq hC hA
  let cost (i : Fin (n+1)) := (P i).edgeCost (C i.castSucc) (C i.succ)
  let J : G → ℝ := fun z => ∑ i, cost i (S i z)
  let first := cost 0
  let edge (i : Fin n) := cost i.succ
  let last : E → ℝ := fun r => P'.edgeCost (C (Fin.last (n+1))) B (r,(extendedChart (E := E)) B y)
  have hlastp : (u (Fin.last n), (extendedChart (E := E)) B y) ∈ P'.pairIn (C (Fin.last (n+1))) B := by
    exact ⟨((extendedChart (E := E)) _).map_source (hC _), ((extendedChart (E := E)) _).map_source hB.2.1,
      (((extendedChart (E := E)) _).left_inv (hC _)).symm ▸ hB.1, (((extendedChart (E := E)) _).left_inv hB.2.1).symm ▸ hB.2⟩
  have hlast : ContDiffAt ℝ 2 last (u (Fin.last n)) :=
    (P'.edgeCost_regular hlastp).1.comp (f := fun r : E => (r,(extendedChart (E := E)) B y)) _ (contDiffAt_id.prodMk contDiffAt_const)
  have hlastE : ∀ᶠ r in 𝓝 (u (Fin.last n)), last r =
      (edist (ψ (Fin.last n).succ r) y).toReal ^ 2 ∧ edist (ψ (Fin.last n).succ r) y ≠ ⊤ := by
    have h := (continuous_id.prodMk (continuous_const (y := (extendedChart (E := E)) B y))).continuousAt
      (x := u (Fin.last n))
    filter_upwards [h.eventually ((P'.pairIn_open _ _).mem_nhds hlastp)] with r hr
    simpa only [last, ψ, Fin.succ_last, ((extendedChart (E := E)) B).left_inv hB.2.1] using P'.edgeCost_dist (show (r,(extendedChart (E := E)) B y) ∈ P'.pairIn _ _ from hr)
  have hJ : J = fun z => first (z.1,z.2 0) + ∑ i, edge i (z.2 i.castSucc,z.2 i.succ) := by
    funext z
    rw [show J z = ∑ i, cost i (S i z) from rfl, Fin.sum_univ_succ]
    simp only [first, edge, S, R, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
  have hcost {z : G} (hz : z ∈ W) (i : Fin (n+1)) :
      S i z ∈ (P i).pairIn (C i.castSucc) (C i.succ) := mem_iInter.mp hz i
  have hE {z : G} (hz : z ∈ W) (i : Fin (n+1)) :
      cost i (S i z) = (edist (F z i.castSucc) (F z i.succ)).toReal ^ 2 ∧
      edist (F z i.castSucc) (F z i.succ) ≠ ⊤ := by
    rw [hFR, hFR]
    exact (P i).edgeCost_dist (hcost hz i)
  have hJnear {z : G} (hz : z ∈ W) :
      ∀ᶠ w in 𝓝 z, J w = ∑ i : Fin (n+1), (edist (F w i.castSucc) (F w i.succ)).toReal ^ 2 ∧
        ∀ i : Fin (n+1), edist (F w i.castSucc) (F w i.succ) ≠ ⊤ := by
    filter_upwards [hW.mem_nhds hz] with w hw
    exact ⟨Finset.sum_congr rfl fun i _ => (hE hw i).1, fun i => (hE hw i).2⟩
  have hfirst := (P 0).edgeCost_regular (hcost hWp 0)
  have hedge (i : Fin n) := (P i.succ).edgeCost_regular (hcost hWp i.succ)
  have hfirstE : ∀ᶠ z in 𝓝 (x,u 0), first z =
      (edist (ψ 0 z.1) (ψ (0 : Fin (n+1)).succ z.2)).toReal ^ 2 ∧
      edist (ψ 0 z.1) (ψ (0 : Fin (n+1)).succ z.2) ≠ ⊤ :=
    by
      have H := ((P 0).pairIn_open _ _).mem_nhds (hcost hWp 0)
      exact Filter.Eventually.mono H fun z hz => (P 0).edgeCost_dist hz
  have hedgeE (i : Fin n) : ∀ᶠ z in 𝓝 (u i.castSucc,u i.succ),
      edge i z = (edist (ψ i.castSucc.succ z.1) (ψ i.succ.succ z.2)).toReal ^ 2 ∧
      edist (ψ i.castSucc.succ z.1) (ψ i.succ.succ z.2) ≠ ⊤ := by
    have h := ((P i.succ).pairIn_open _ _).mem_nhds (hcost hWp i.succ)
    exact Filter.Eventually.mono h fun z hz => by
      simpa only [edge, cost, Fin.castSucc_succ] using (P i.succ).edgeCost_dist hz
  have hmin : IsLocalMin (fun v : Fin n → E => J (x,u + appendZero v)) 0 :=
    local_min_of_equal_polygon hc.le (hJnear hWp) (by change edist (F (x,u) 0) (F (x,u) (Fin.last (n+1))) = _; rw [hF₀]; exact hdp)
      (by change ∀ i : Fin (n+1), edist (F (x,u) i.castSucc) (F (x,u) i.succ) = _; rw [hF₀]; exact hd)
  have he₀ : ψ 0 x = p 0 := congrFun hF₀ 0
  have he₁ : ψ (Fin.last n).succ (u (Fin.last n)) = p (Fin.last (n+1)) :=
    congrFun hF₀ (Fin.last (n+1))
  have hex := isLocalMin_extended_energy hc.le hfirstE hedgeE hlastE (he₀.symm ▸ hdf)
    (by change ∀ i : Fin (n+1), edist (F (x,u) i.castSucc) (F (x,u) i.succ) = _; rw [hF₀]; exact hd)
    (he₁.symm ▸ hdl)
  have hp := positive_prefix_hessian
    (hfirst.1.comp (u 0) (contDiffAt_const.prodMk contDiffAt_id)) hlast
    (fun i => (hedge i).1) (fun i => (hedge i).2) hex
  obtain ⟨U,Q,hU,hQ,hQ₀,hq,huniq⟩ := polygon_stationary_maps first edge hfirst.1
    (fun i => (hedge i).1) (fun i => (hedge i).2) (by rwa [hJ] at hmin) hp
  rw [← hJ] at hq huniq
  have hWQ : ∀ᶠ z in 𝓝 (x,u 0), Q z ∈ W := hQ.eventually (hQ₀.symm ▸ hW.mem_nhds hWp)
  have hCcont (i : Fin (n+2)) : ContinuousAt (fun q : Fin (n+2) → M => (extendedChart (E := E)) (C i) (q i)) p :=
    (continuousAt_extChartAt' (I := 𝓘(ℝ, E)) (hC i)).comp (f := fun q : Fin (n+2) → M => q i) (continuous_apply i).continuousAt
  have hLC : ContinuousAt L p := (hCcont 0).prodMk
    (continuousAt_pi.mpr fun i : Fin (n+1) => hCcont i.succ)
  have hNb : ∀ᶠ q in 𝓝 p, L q ∈ U ∩ W ∧ ∀ i, q i ∈ ((extendedChart (E := E)) (C i)).source := by
    exact (hLC.eventually (inter_mem hU (hW.mem_nhds hWp))).and
      (Filter.eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
        ((isOpen_extChartAt_source _).mem_nhds (hC i)))
  rw [nhds_pi] at hNb
  obtain ⟨I,hI,N,hN,hsub⟩ := Filter.mem_pi.mp hNb
  have hN' (i : Fin (n+2)) : p i ∈ interior (N i) := mem_interior_iff_mem_nhds.mpr (hN i)
  have hcand := hnear _ (fun i => isOpen_interior (s := N i)) hN'
  let B' : E × E → M × M := fun z => (ψ 0 z.1,ψ (Fin.last (n+1)) z.2)
  have hB' : ContinuousAt B' (x,u (Fin.last n)) :=
    (ContinuousAt.comp (f := Prod.fst) (continuousAt_extChartAt_symm' (I := 𝓘(ℝ, E)) (hC 0)) continuousAt_fst).prodMk
      (ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt_symm' (I := 𝓘(ℝ, E)) (hC (Fin.last (n+1)))) continuousAt_snd)
  have hB'₀ : B' (x,u (Fin.last n)) = (p 0,p (Fin.last (n+1))) := Prod.ext he₀ he₁
  have hT : ∀ᶠ z : E × E in 𝓝 (x,u (Fin.last n)),
      z.1 ∈ ((extendedChart (E := E)) (C 0)).target ∧ z.2 ∈ ((extendedChart (E := E)) (C (Fin.last (n+1)))).target :=
    (continuousAt_fst.eventually ((isOpen_extChartAt_target _).mem_nhds (((extendedChart (E := E)) _).map_source (hC 0)))).and
      (continuousAt_snd.eventually ((isOpen_extChartAt_target _).mem_nhds (((extendedChart (E := E)) _).map_source (hC (Fin.last (n+1))))))
  have hrec := exact_candidate_recovery (J := J) (ψ := ψ) hU hQ hQ₀
    (hq.mono fun z hz => hz.2.2) huniq ?_
  · filter_upwards [hrec,hWQ,hq] with z hz hzW hzQ
    obtain ⟨d,hd,he,hes⟩ := hz
    refine ⟨F (Q z),d,hd,by rw [hFR]; exact congrArg (ψ 0) hzQ.1,
      by rw [hFR]; exact congrArg (ψ _) hzQ.2.1,he,fun i => ?_⟩
    refine ⟨?_,?_,hes i⟩
    · rw [hFR]
      exact (hcost hzW i).2.2.1
    · rw [hFR]
      exact (hcost hzW i).2.2.2
  · filter_upwards [hT,hB'.eventually (hB'₀.symm ▸ hcand)] with z hzT hz
    obtain ⟨q,d,hd,h₀,h₁,hNq,hD,he⟩ := hz
    have hq := hsub (fun i _ => interior_subset (hNq i))
    have hq₀ : (L q).1 = z.1 := by
      change (extendedChart (E := E)) (C 0) (q 0) = _
      rw [h₀]
      exact ((extendedChart (E := E)) _).right_inv hzT.1
    have hq₁ : (L q).2 (Fin.last n) = z.2 := by
      change (extendedChart (E := E)) (C (Fin.last (n+1))) (q (Fin.last (n+1))) = _
      rw [h₁]
      exact ((extendedChart (E := E)) _).right_inv hzT.2
    have hJs : ContDiffAt ℝ 2 J (L q) := by
      apply ContDiffAt.sum
      intro i hi
      have hSi : ContDiffAt ℝ 2 (S i) (L q) := by
        have hRi (j : Fin (n+2)) : ContDiffAt ℝ 2 (fun z => R z j) (L q) := by
          refine Fin.cases contDiffAt_fst (fun k => ?_) j
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => E) k).contDiff.contDiffAt.comp _ contDiffAt_snd
        exact (hRi _).prodMk (hRi _)
      exact ((P i).edgeCost_regular (hcost hq.1.2 i)).1.comp _ hSi
    have hEq : (z.1,(L q).2) = L q := Prod.ext hq₀.symm rfl
    refine ⟨(L q).2,d, hEq.symm ▸ hq.1.1,hq₁,hd,
      hEq.symm ▸ hJs.differentiableAt (by norm_num),hEq.symm ▸ hJnear hq.1.2,?_ ,?_⟩
    · change edist (F (z.1,(L q).2) 0) (F (z.1,(L q).2) (Fin.last (n+1))) = _
      rw [hEq,hFL hq.2,h₀,h₁]
      exact hD
    · change ∀ i : Fin (n+1), edist (F (z.1,(L q).2) i.castSucc) (F (z.1,(L q).2) i.succ) = _
      rw [hEq,hFL hq.2]
      exact he

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold OMA.S_mo_498715Proof
open scoped ContDiff ENNReal Manifold Topology
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem subdivide_in_normal_patches {γ : ℝ → M} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hc : ContinuousOn γ (Icc 0 T))
    (hd : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u → u ≤ T →
      edist (γ s) (γ u) = ENNReal.ofReal (u - s)) :
    ∃ (n : ℕ) (c : ℝ) (A : Fin (n+2) → M),
      0 < c ∧ t < c*(n+1) ∧ c*(n+2) < T ∧ A 0 = γ 0 ∧
      ∀ i : Fin (n+2), γ (c*i.val) ∈ (normalPatch (E := E) (A i)).U ∧
        γ (c*(i.val+1 : ℕ)) ∈ (normalPatch (E := E) (A i)).U := by
  let U (p : M) := (normalPatch (E := E) p).U
  have hU (p : M) : U p ∈ 𝓝 p := (normalPatch p).open_U.mem_nhds (normalPatch p).mem_U
  obtain ⟨L,htL,hLT⟩ := exists_between ht.2
  have hL : 0 < L := ht.1.trans_lt htL
  let K := γ '' Icc 0 L
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right hLT.le))
  obtain ⟨δ,hδ,hcov⟩ := lebesgue_number_lemma_of_emetric_nhds hK (fun x _ => hU x)
  obtain ⟨ε,hε,hball⟩ := EMetric.mem_nhds_iff.mp (hU (γ 0))
  have hsmall : ∀ᶠ c : ℝ in 𝓝 0, c < L-t ∧ ENNReal.ofReal c < δ ∧ ENNReal.ofReal c < ε := by
    have hlt : ∀ᶠ c : ℝ in 𝓝 0, c < L-t := Iio_mem_nhds (sub_pos.mpr htL)
    exact hlt.and
      ((ENNReal.continuous_ofReal.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)).and
        (ENNReal.continuous_ofReal.continuousAt.eventually_lt continuousAt_const (by simpa using hε)))
  obtain ⟨κ,hκ,hκsub⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨n, hn⟩ := exists_nat_gt (L/κ)
  let c := L/(n+2)
  have hc₀ : 0 < c := div_pos hL (by positivity)
  have hcκ : c < κ := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n+2)).mpr
    have hh := (div_lt_iff₀ hκ).mp hn
    nlinarith
  have hκc : c < L-t ∧ ENNReal.ofReal c < δ ∧ ENNReal.ofReal c < ε := hκsub (show c ∈ Metric.ball 0 κ by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hc₀] using hcκ)
  have he : c*((n : ℝ)+2) = L := div_mul_cancel₀ _ (by positivity)
  have hct : t < c*(n+1) := by linarith [hκc.1]
  have hedge (i : Fin (n+2)) : ∃ p : M, γ (c*i.val) ∈ U p ∧ γ (c*(i.val+1 : ℕ)) ∈ U p := by
    have hii : c*(i.val+1 : ℕ) ≤ L := by
      rw [← he]
      apply mul_le_mul_of_nonneg_left _ hc₀.le
      exact_mod_cast i.isLt
    have his : c*i.val ≤ c*(i.val+1 : ℕ) := by
      apply mul_le_mul_of_nonneg_left _ hc₀.le
      exact_mod_cast Nat.le_succ i.val
    have hdi : edist (γ (c*i.val)) (γ (c*(i.val+1 : ℕ))) = ENNReal.ofReal c := by
      rw [hd (by positivity) his (hii.trans hLT.le)]
      congr 1
      push_cast
      ring
    obtain ⟨p,hp⟩ := hcov (γ (c*i.val)) ⟨_,⟨by positivity,his.trans hii⟩,rfl⟩
    have hstart : γ (c*i.val) ∈ Metric.eball (γ (c*i.val)) δ := by simpa using hδ
    have hend : γ (c*(i.val+1 : ℕ)) ∈ Metric.eball (γ (c*i.val)) δ := by
      change edist (γ (c*(i.val+1 : ℕ))) (γ (c*i.val)) < δ
      rw [edist_comm]
      rw [hdi]
      exact hκc.2.1
    exact ⟨p,hp hstart,hp hend⟩
  choose A hA using hedge
  let A' : Fin (n+2) → M := Fin.cases (γ 0) (fun i => A i.succ)
  refine ⟨n,c,A',hc₀,hct,he.trans_lt hLT,rfl,fun i => ?_⟩
  refine Fin.cases ?_ (fun j => hA j.succ) i
  have hcl : c ≤ T := by nlinarith
  have hcγ : edist (γ c) (γ 0) = ENNReal.ofReal c := by
    rw [edist_comm, hd le_rfl hc₀.le hcl, sub_zero]
  simpa only [A', Fin.cases_zero, Fin.val_zero, Nat.zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
    using (show γ 0 ∈ U (γ 0) ∧ γ c ∈ U (γ 0) from
      ⟨(normalPatch _).mem_U, hball (show edist (γ c) (γ 0) < ε by rw [hcγ]; exact hκc.2.2)⟩)

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap MeasureTheory OMA.S_mo_498715
open scoped ContDiff ENNReal Manifold Topology Interval
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem scaledArc_rescale {γ : ℝ → M} {b c σ t : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (ht : 0 ≤ t) (htb : σ + t/c < b)
    (hγ : ScaledArc γ c 0 b)
    (hlen : pathELength 𝓘(ℝ, E) γ σ (σ+t/c) = ENNReal.ofReal (c*((σ+t/c)-σ))) :
    let η : ℝ → M := fun r => γ (σ+r/c)
    let a' := -(c*σ)
    let b' := c*(b-σ)
    a' < 0 ∧ t < b' ∧ IsUnitSpeedGeodesicOn (E := E) η (Ioo a' b') ∧
      pathELength 𝓘(ℝ, E) η 0 t = edist (η 0) (η t) := by
  dsimp only
  have hb' : t < c*(b-σ) := by
    have h := (div_lt_iff₀ hc).mp (show t/c < b-σ by linarith)
    linarith
  have ha' : -(c*σ) < 0 := neg_lt_zero.mpr (mul_pos hc hσ)
  have hmaps : MapsTo (fun r => σ+r/c) (Ioo (-(c*σ)) (c*(b-σ))) (Ioo 0 b) := by
    intro r hr
    have h₁ := (lt_div_iff₀ hc).mpr (show (-σ)*c < r by linarith [hr.1])
    have h₂ := (div_lt_iff₀ hc).mpr (show r < (b-σ)*c by linarith [hr.2])
    exact ⟨by linarith, by linarith⟩
  have hSm := hγ.contMDiffOn_Ioo (E := E) hc
  have hF : ContDiff ℝ ∞ (fun r : ℝ => σ+r/c) := by fun_prop
  have hmono : Monotone (fun r : ℝ => σ+r/c) :=
    fun _ _ h => add_le_add_right (div_le_div_of_nonneg_right h hc.le) _
  have hsm := hSm.comp hF.contDiffOn.contMDiffOn hmaps
  have hdis (r s : ℝ) (hr : r ∈ Ioo (-(c*σ)) (c*(b-σ)))
      (hs : s ∈ Ioo (-(c*σ)) (c*(b-σ))) :
      edist (γ (σ+r/c)) (γ (σ+s/c)) = edist r s := by
    have H (x y : ℝ) (hx : x ∈ Ioo (-(c*σ)) (c*(b-σ)))
        (hy : y ∈ Ioo (-(c*σ)) (c*(b-σ))) (hxy : x ≤ y) :
        edist (γ (σ+x/c)) (γ (σ+y/c)) = edist x y := by
      rw [hγ (hmaps hx).1.le (hmono hxy) (hmaps hy).2.le,
        edist_comm x y, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
      congr 1
      field_simp <;> ring
    rcases le_total r s with hrs | hsr
    · exact H r s hr hs hrs
    · rw [edist_comm r s, edist_comm (γ (σ+r/c)) (γ (σ+s/c))]
      exact H s r hs hr hsr
  refine ⟨ha', hb', ⟨hsm, fun r hr => ⟨_, isOpen_Ioo, hr, Subset.rfl, fun s hs t ht => hdis s t hs ht⟩⟩, ?_⟩
  change pathELength 𝓘(ℝ, E) (γ ∘ fun r => σ+r/c) 0 t = _
  rw [pathELength_comp_of_monotoneOn ht (hmono.monotoneOn _)
    (hF.differentiable (by simp)).differentiableOn]
  · simpa only [zero_div, add_zero] using hlen.trans (hγ hσ.le (by linarith [div_nonneg ht hc.le]) htb.le).symm
  · rw [zero_div, add_zero]
    exact (hSm.mdifferentiableOn (by simp)).mono fun _ h => ⟨hσ.trans_le h.1,h.2.trans_lt htb⟩

theorem concat_normal_arcs {n : ℕ} (q : Fin (n+1) → M) (A : Fin n → M) {c : ℝ}
    (hc : 0 < c)
    (he : edist (q 0) (q (Fin.last n)) = ENNReal.ofReal (c*n))
    (h : ∀ i : Fin n, q i.castSucc ∈ (normalPatch (E := E) (A i)).U ∧
      q i.succ ∈ (normalPatch (E := E) (A i)).U ∧ edist (q i.castSucc) (q i.succ) = ENNReal.ofReal c) :
    let Z (i : Fin n) := (extChartAt 𝓘(ℝ, E) (A i) (q i.castSucc),extChartAt 𝓘(ℝ, E) (A i) (q i.succ))
    ∃ γ : ℝ → M, ScaledArc γ c 0 n ∧
      (∀ i : Fin n, ∀ r ∈ Icc (0 : ℝ) 1, γ (i.val+r) = (normalPatch (E := E) (A i)).arc (Z i) r) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ n →
        pathELength 𝓘(ℝ, E) γ s t = ENNReal.ofReal (c*(t-s)) := by
  intro Z
  let P i := normalPatch (E := E) (A i)
  let k i := (P i).arc (Z i)
  have hz (i : Fin n) : Z i ∈ (P i).D ×ˢ (P i).D := ⟨(h i).1.2,(h i).2.1.2⟩
  have h₀ (i : Fin n) : k i 0 = q i.castSucc := by
    change (extChartAt 𝓘(ℝ, E) (A i)).symm ((P i).Z (0,Z i)).1 = _
    rw [((P i).endpoints _ (hz i)).2.1]
    exact (extChartAt 𝓘(ℝ, E) (A i)).left_inv (h i).1.1
  have h₁ (i : Fin n) : k i 1 = q i.succ := by
    change (extChartAt 𝓘(ℝ, E) (A i)).symm ((P i).Z (1,Z i)).1 = _
    rw [((P i).endpoints _ (hz i)).2.2]
    exact (extChartAt 𝓘(ℝ, E) (A i)).left_inv (h i).2.1.1
  have hv (i : Fin n) : Real.sqrt ((P i).f (Z i)) = c := by
    have H := ((P i).arc_dist (hz i)).1 (s := 0) (t := 1) le_rfl zero_le_one le_rfl
    change edist (k i 0) (k i 1) = _ at H
    rw [h₀,h₁,(h i).2.2,sub_zero,mul_one] at H
    exact (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) hc.le).mp H.symm
  have hk (i : Fin n) : ScaledArc (k i) c 0 1 := hv i ▸ ((P i).arc_dist (hz i)).1
  obtain ⟨γ,hγ,hγk⟩ := concat_scaledArcs q k hc.le h₀ h₁ hk he
  refine ⟨γ,hγ,hγk,?_⟩
  intro s t hs hst ht
  have hAE : ∀ᵐ r : ℝ ∂volume, ∀ i : Fin (n+1), r ≠ (i.val : ℝ) :=
    Filter.eventually_all.mpr fun i => Measure.ae_ne volume (i.val : ℝ)
  have hAE' := hAE.filter_mono (ae_mono (Measure.restrict_le_self (s := Icc s t)))
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  trans ∫⁻ _ in Icc s t, ENNReal.ofReal c
  · apply lintegral_congr_ae
    filter_upwards [hAE',ae_restrict_mem measurableSet_Icc] with r hr hrt
    have hr₀ : 0 ≤ r := hs.trans hrt.1
    have hrn : r < n := (hrt.2.trans ht).lt_of_ne (by simpa using hr (Fin.last n))
    let i : Fin n := ⟨⌊r⌋₊, (Nat.floor_lt hr₀).2 hrn⟩
    have hil : (i.val : ℝ) < r := (Nat.floor_le hr₀).lt_of_ne (hr i.castSucc).symm
    have hir : r < (i.val : ℝ) + 1 := Nat.lt_floor_add_one r
    have hK : γ =ᶠ[𝓝 r] (k i ∘ fun z => z-i.val) := by
      filter_upwards [Ioo_mem_nhds hil hir] with z hz
      have hh : z - (i.val : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      simpa only [add_sub_cancel,Function.comp_apply, show (i.val : ℝ) + (z-i.val) = z by ring]
        using hγk i (z-i.val) hh
    trans ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (k i ∘ fun z => z-i.val) r) 1‖ₑ
    · let N (m : M) (v : E) := @enorm (TangentSpace 𝓘(ℝ, E) m) inferInstance v
      have hFD : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ r : ℝ →L[ℝ] E) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (k i ∘ fun z => z-i.val) r := hK.mfderiv_eq
      exact congrArg₂ N hK.self_of_nhds (congrArg (fun (D : ℝ →L[ℝ] E) => D 1) hFD)
    have hS : HasDerivAt (fun z : ℝ => z-i.val) 1 r := (hasDerivAt_id r).sub_const _
    have hD : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (k i) (r-i.val) :=
      ((P i).arc_contMDiffOn (hz i) _ ⟨by linarith [(P i).ha],by linarith [(P i).hb]⟩).contMDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith [(P i).ha],by linarith [(P i).hb]⟩)
    have hS' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => z-i.val) r : ℝ →L[ℝ] ℝ) 1 = 1 := by
      rw [mfderiv_eq_fderiv]
      exact hS.deriv
    rw [mfderiv_comp r (hD.mdifferentiableAt (by simp)) hS.differentiableAt.mdifferentiableAt]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hS', ← ofReal_norm]
    change ENNReal.ofReal ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((P i).arc (Z i)) (r-i.val)) 1‖ = _
    rw [((P i).arc_dist (hz i)).2 _ ⟨by linarith [(P i).ha],by linarith [(P i).hb]⟩,hv]
  · rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,
      ← ENNReal.ofReal_mul hc.le]

end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap OMA.S_mo_498715
open scoped ContDiff ENNReal Manifold Topology
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]



noncomputable def tangentState (p : M) (c : ℝ) (w : TangentBundle 𝓘(ℝ, E) M) : E × E :=
  ((extendedChart (E := E)) p w.1,c • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p) w.1) w.2)

theorem tangentState_continuousAt (p : M) (c : ℝ) {w : TangentBundle 𝓘(ℝ, E) M}
    (hw : w.1 ∈ ((extendedChart (E := E)) p).source) : ContinuousAt (tangentState p c) w := by
  let V := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hw' : w.1 ∈ V.baseSet := by
    simpa only [V, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hw
  have hV := V.toOpenPartialHomeomorph.continuousAt (V.mem_source.mpr hw')
  have hf : ContinuousAt (fun z => ((extendedChart (E := E)) p (V z).1,c • (V z).2)) w :=
    ((continuousAt_extChartAt' (I := 𝓘(ℝ, E)) hw).comp hV.fst).prodMk
      (continuousAt_const.smul hV.snd)
  apply hf.congr_of_eventuallyEq
  filter_upwards [(show ∀ᶠ z in 𝓝 w, z ∈ V.source from V.open_source.mem_nhds (V.mem_source.mpr hw'))] with z hz
  have hz' : z.1 ∈ V.baseSet := V.mem_source.mp hz
  symm
  change ((extendedChart (E := E)) p (V z).1,c • (V z).2) = tangentState p c z
  rw [V.coe_fst hz]
  refine Prod.ext rfl (congrArg (c • ·) ?_)
  rw [← V.continuousLinearMapAt_apply_of_mem ℝ hz',
    TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E))
      (x₀ := p) (by simpa only [V,TangentBundle.trivializationAt_baseSet] using hz')]
  rfl

namespace NormalPatch
variable {p : M} (P : NormalPatch (E := E) p)

theorem reference_initial_state {γ : ℝ → M} {c : ℝ} {z : E × E}
    (hz : z ∈ P.D ×ˢ P.D) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0)
    (he : EqOn (P.arc z) (fun r => γ (c*r)) (Icc (0 : ℝ) 1)) :
    P.Z (0,z) =
      tangentState p c (⟨γ 0,mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1⟩ : TangentBundle 𝓘(ℝ, E) M) := by
  have htime (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : r ∈ Ioo P.a P.b :=
    ⟨P.ha.trans_le hr.1,hr.2.trans_lt P.hb⟩
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have heq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : (P.Z (r,z)).1 = (extendedChart (E := E)) p (γ (c*r)) := by
    have H := he hr
    change P.arc z r = γ (c*r) at H
    rw [← H]
    exact (((extendedChart (E := E)) p).right_inv (P.ode (r,z) ⟨htime r hr,hz⟩).1).symm
  have hs : γ 0 ∈ ((extendedChart (E := E)) p).source := by
    have h := ((extendedChart (E := E)) p).map_target (P.ode (0,z) ⟨htime 0 h₀,hz⟩).1
    simpa only [← show P.arc z 0 = ((extendedChart (E := E)) p).symm (P.Z (0,z)).1 from rfl,he h₀,mul_zero] using h
  have hφ := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (x := p)
    (by simpa only [extChartAt_source] using hs)).mdifferentiableAt (by simp)
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p) (γ 0)
  have hG : HasDerivAt ((extendedChart (E := E)) p ∘ γ) (L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1)) 0 := by
    have H := ((hφ.comp 0 hγ).differentiableAt).hasDerivAt
    have he : deriv ((extendedChart (E := E)) p ∘ γ) 0 = L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1) := by
      have h₁ : (fderiv ℝ ((extendedChart (E := E)) p ∘ γ) 0 : ℝ →L[ℝ] E) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extendedChart (E := E)) p ∘ γ) 0 := mfderiv_eq_fderiv.symm
      have h₂ : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extendedChart (E := E)) p ∘ γ) 0 : ℝ →L[ℝ] E) =
          L ∘L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 : ℝ →L[ℝ] E) := mfderiv_comp 0 hφ hγ
      exact congrArg (fun (T : ℝ →L[ℝ] E) => T 1) (h₁.trans h₂)
    rwa [he] at H
  have hA : HasDerivAt (fun r : ℝ => c*r) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hC := hG.scomp_of_eq 0 hA (mul_zero c).symm
  have hZ : HasDerivAt (fun r => (P.Z (r,z)).1) (P.Z (0,z)).2 0 :=
    (P.ode (0,z) ⟨htime 0 h₀,hz⟩).2.fst
  apply Prod.ext (by simpa only [tangentState,mul_zero] using heq 0 h₀)
  change (P.Z (0,z)).2 = c • L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1)
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) 0 h₀
  exact (hZ.hasDerivWithinAt.derivWithin hu).symm.trans
    ((hC.hasDerivWithinAt.congr_of_mem heq h₀).derivWithin hu)

theorem arc_at_tangentState {c σ : ℝ} (hc : 0 < c) {z : E × E} (hz : z ∈ P.D ×ˢ P.D)
    (hσ : σ ∈ Ioo P.a P.b) {w : UnitTangentBundle (E := E) (M := M)}
    (hw : w.1.1 ∈ ((extendedChart (E := E)) p).source) (hZ : P.Z (σ,z) = tangentState p c w.1) :
    Real.sqrt (P.f z) = c ∧
    let η : ℝ → M := fun r => P.arc z (σ+r/c)
    (⟨η 0,mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η 0 1⟩ : TangentBundle 𝓘(ℝ, E) M) = w.1 := by
  obtain ⟨⟨m,v⟩,hv⟩ := w
  have he : P.arc z σ = m := by
    change ((extendedChart (E := E)) p).symm (P.Z (σ,z)).1 = _
    rw [hZ]
    exact ((extendedChart (E := E)) p).left_inv hw
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p) m
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p).symm (P.Z (σ,z)).1
  let V : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z) σ
  let vModel : E := v
  have hF : HasDerivAt (fun r => (P.Z (r,z)).1) (P.Z (σ,z)).2 σ :=
    (P.ode (σ,z) ⟨hσ,hz⟩).2.fst
  have hy : (P.Z (σ,z)).1 ∈ ((extendedChart (E := E)) p).target := (P.ode (σ,z) ⟨hσ,hz⟩).1
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p).symm (P.Z (σ,z)).1 := by
    simpa only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hy)
  have hFL : S ∘L L = ContinuousLinearMap.id ℝ E := by
    have HH : (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p).symm (range 𝓘(ℝ, E)) ((extendedChart (E := E)) p m) : E →L[ℝ] E) ∘L L =
        ContinuousLinearMap.id ℝ E := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hw
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at HH
    have hZ₁ : (P.Z (σ,z)).1 = (extendedChart (E := E)) p m := congrArg Prod.fst hZ
    have hS : S = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p).symm ((extendedChart (E := E)) p m) : E →L[ℝ] E) := by
      let D (x : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extendedChart (E := E)) p).symm x
      exact congrArg D hZ₁
    rw [hS]
    exact HH
  have hCL : S (L vModel) = vModel := congrArg (fun (D : E →L[ℝ] E) => D vModel) hFL
  have hv' : V 1 = c • vModel := by
    have hchain : V = S ∘L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => (P.Z (r,z)).1) σ : ℝ →L[ℝ] E) :=
      mfderiv_comp σ hφ hF.differentiableAt.mdifferentiableAt
    have hF' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => (P.Z (r,z)).1) σ : ℝ →L[ℝ] E) 1 = (P.Z (σ,z)).2 := by
      rw [mfderiv_eq_fderiv]
      exact hF.deriv
    rw [hchain]
    change S ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => (P.Z (r,z)).1) σ : ℝ →L[ℝ] E) 1) = _
    rw [hF']
    rw [show (P.Z (σ,z)).2 = c • L vModel from congrArg Prod.snd hZ, map_smul, hCL]
  have hnorm := ((P.arc_dist hz).2 σ hσ).symm
  have hMD := ((P.arc_contMDiffOn hz σ hσ).contMDiffAt (isOpen_Ioo.mem_nhds hσ)).mdifferentiableAt (by simp)
  have ha : HasDerivAt (fun r : ℝ => σ+r/c) c⁻¹ 0 := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).mul_const c⁻¹).const_add σ
  have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => P.arc z (σ+r/c)) 0 : ℝ →L[ℝ] E) 1 = vModel := by
    have hc' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => P.arc z (σ+r/c)) 0 : ℝ →L[ℝ] E) =
        V ∘L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => σ+r/c) 0 : ℝ →L[ℝ] ℝ) := by
      have H : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z ∘ fun r => σ+r/c) 0 : ℝ →L[ℝ] E) =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z) (σ+0/c) : ℝ →L[ℝ] E) ∘L
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => σ+r/c) 0 : ℝ →L[ℝ] ℝ) :=
        mfderiv_comp 0 (by simpa only [zero_div,add_zero] using hMD) ha.differentiableAt.mdifferentiableAt
      have hE : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z) (σ+0/c) : ℝ →L[ℝ] E) = V := by
        have hr : σ+0/c = σ := by simp
        let D (r : ℝ) : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.arc z) r
        exact congrArg D hr
      exact H.trans (congrArg (fun (L : ℝ →L[ℝ] E) => L ∘L
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => σ+r/c) 0 : ℝ →L[ℝ] ℝ)) hE)
    have ha' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => σ+r/c) 0 : ℝ →L[ℝ] ℝ) 1 = c⁻¹ := by
      rw [mfderiv_eq_fderiv]
      exact ha.deriv
    rw [hc']
    change V ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => σ+r/c) 0 : ℝ →L[ℝ] ℝ) 1) = _
    rw [ha']
    calc
      V c⁻¹ = c⁻¹ • V 1 := by rw [← map_smul]; simp [smul_eq_mul]
      _ = vModel := by rw [hv', smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨?_, TotalSpace.ext ?_ (heq_of_eq hd)⟩
  · let hN (m : M) (x : E) := @norm (TangentSpace 𝓘(ℝ, E) m) inferInstance x
    calc
      Real.sqrt (P.f z) = hN (P.arc z σ) (V 1) := hnorm
      _ = hN m (c • vModel) := congrArg₂ hN he hv'
      _ = c := by change ‖c • v‖ = c; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,hv,mul_one]
  · simpa only [zero_div,add_zero] using he

end NormalPatch
end OMA.S_mo_498715Proof.MetricVariation


namespace OMA.S_mo_498715Proof.MetricVariation
open Filter Set Bundle Manifold ContinuousLinearMap OMA.S_mo_498715 OMA.S_mo_498715Proof
open scoped ContDiff ENNReal Manifold Topology
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace E M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

set_option maxHeartbeats 950000 in
theorem near_minimizing_initial_vectors
    {γ : ℝ → M} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hc : ContinuousOn γ (Icc 0 T))
    (hd : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u → u ≤ T →
      edist (γ s) (γ u) = ENNReal.ofReal (u - s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0)
    (v : UnitTangentBundle (E := E) (M := M))
    (hv : (⟨γ 0,mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1⟩ : TangentBundle 𝓘(ℝ, E) M) = v.1) :
    ∀ᶠ w in 𝓝 v, ∃ (a b : ℝ) (η : ℝ → M),
      a < 0 ∧ t < b ∧ IsUnitSpeedGeodesicOn (E := E) η (Ioo a b) ∧
      (⟨η 0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η 0 1⟩ : TangentBundle 𝓘(ℝ, E) M) = w.1 ∧
      pathELength 𝓘(ℝ, E) η 0 t = edist (η 0) (η t) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨n,c,A,hc₀,hct,hcT,hA₀,hA⟩ := subdivide_in_normal_patches (E := E) ht hc hd
  let L := c*(n+1)
  let p : Fin (n+2) → M := fun i => γ (c*i.val)
  let B := A (Fin.last (n+1))
  let y := γ (c*(n+2))
  let A' : Fin (n+1) → M := fun i => A i.castSucc
  let C : Fin (n+2) → M := Fin.cases (A 0) (Fin.cases (A 0) (fun i => p i.succ.succ))
  let P := normalPatch (E := E) (A 0)
  let φ := extChartAt 𝓘(ℝ, E) (A 0)
  let z₀ := (φ (γ 0),φ (γ c))
  have hp₀ : p 0 = γ 0 := by simp [p]
  have hp₁ : p (0 : Fin (n+1)).succ = γ c := by simp [p]
  have hpL : p (Fin.last (n+1)) = γ L := by simp [p,L,Nat.cast_add]
  have hL : L ∈ Ico 0 T := ⟨by dsimp [L]; positivity, by dsimp [L]; nlinarith⟩
  have hct' : c ∈ Ico 0 T := ⟨hc₀.le,by nlinarith⟩
  have hAc (i : Fin (n+1)) : p i.castSucc ∈ (normalPatch (E := E) (A' i)).U ∧
      p i.succ ∈ (normalPatch (E := E) (A' i)).U := hA i.castSucc
  have hB : p (Fin.last (n+1)) ∈ (normalPatch (E := E) B).U ∧
      y ∈ (normalPatch (E := E) B).U := by
    simpa only [B,y,p,Fin.val_last,Nat.cast_add,Nat.cast_one,show (1 : ℝ)+1 = 2 by norm_num,add_assoc] using hA (Fin.last (n+1))
  have hz₀ : z₀ ∈ P.D ×ˢ P.D := by
    have H := hAc 0
    rw [Fin.castSucc_zero,hp₀,hp₁] at H
    exact ⟨H.1.2,H.2.2⟩
  have hC (i : Fin (n+2)) : p i ∈ (extChartAt 𝓘(ℝ, E) (C i)).source := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => mem_extChartAt_source (p j.succ.succ))) i
    · exact (hAc 0).1.1
    · exact (hAc 0).2.1
  have hdi (i : Fin (n+1)) : edist (p i.castSucc) (p i.succ) = ENNReal.ofReal c := by
    have h₁ : (i.val : ℝ) ≤ i.succ.val := by simp
    have h₂ : ((i.succ.val : ℕ) : ℝ) ≤ n+2 := by
      exact_mod_cast i.succ.isLt.le
    simp only [p,Fin.val_castSucc]
    rw [hd (by positivity) (mul_le_mul_of_nonneg_left h₁ hc₀.le)
      ((mul_le_mul_of_nonneg_left h₂ hc₀.le).trans hcT.le)]
    congr 1
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring
  have hdp : edist (p 0) (p (Fin.last (n+1))) = ENNReal.ofReal (c*(n+1)) := by
    rw [hp₀,hpL,hd le_rfl hL.1 hL.2.le,sub_zero]
  have hdl : edist (p (Fin.last (n+1))) y = ENNReal.ofReal c := by
    rw [hpL,hd hL.1 (by dsimp [L]; nlinarith) hcT.le]
    congr 1
    dsimp [L]
    ring
  have hdf : edist (p 0) y = ENNReal.ofReal (c*(n+2)) := by
    rw [hp₀,hd le_rfl (by positivity) hcT.le,sub_zero]
  have hUnique {s u : ℝ} (hu : u ∈ Ico 0 T) (hs : s ∈ Icc 0 u) {m : M}
      (h₀ : edist (γ 0) m = ENNReal.ofReal s)
      (h₁ : edist (γ 0) m + edist m (γ u) = edist (γ 0) (γ u)) : m = γ s := by
    obtain ⟨s',hs',rfl⟩ := mem_segment_of_triangle_eq (E := E) hu hc hd
      (locally_unique_corner (E := E) hu hd) h₁
    have hs'e := hd le_rfl hs'.1 (hs'.2.trans hu.2.le)
    rw [sub_zero,h₀] at hs'e
    rw [(ENNReal.ofReal_eq_ofReal_iff hs.1 hs'.1).mp hs'e]
  obtain ⟨K,hK,_,R,_,hKnear⟩ := near_minimizing_curves_in_compact (E := E) hL hc hd
    (locally_unique_corner (E := E) hL hd)
  rw [← hp₀,← hpL] at hKnear
  have hUniqPolygon (i : Fin (n+2)) (m : M) (_ : m ∈ K)
      (h₀ : edist (p 0) m = ENNReal.ofReal (c*i.val))
      (h₁ : edist (p 0) m + edist m (p (Fin.last (n+1))) = edist (p 0) (p (Fin.last (n+1)))) : m = p i := by
    rw [hp₀] at h₀
    rw [hp₀,hpL] at h₁
    have hii : (i.val : ℝ) ≤ n+1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact hUnique hL ⟨by positivity,mul_le_mul_of_nonneg_left hii hc₀.le⟩ h₀ h₁
  have hN := near_minimizing_polygon (E := E) hc₀ hK hdp
    (hKnear.mono fun xy h => ⟨h.1,h.2.1,h.2.2.1⟩) hUniqPolygon
  have hPoly := stable_exact_polygon (E := E) p C A' B y hc₀ hC hAc hB hdi hdp hdl hdf hN
  change ∀ᶠ z : E × E in 𝓝 (φ (p 0),φ (p (0 : Fin (n+1)).succ)), _ at hPoly
  rw [hp₀,hp₁] at hPoly
  have hRef : EqOn (P.arc z₀) (fun s => γ (c*s)) (Icc 0 1) := by
    have e₀ : P.arc z₀ 0 = γ 0 := by
      change φ.symm (P.Z (0,z₀)).1 = _
      rw [(P.endpoints _ hz₀).2.1]
      exact φ.left_inv (by simpa only [A',φ,Fin.castSucc_zero,hp₀] using (hAc 0).1.1)
    have e₁ : P.arc z₀ 1 = γ c := by
      change φ.symm (P.Z (1,z₀)).1 = _
      rw [(P.endpoints _ hz₀).2.2]
      exact φ.left_inv (by simpa only [A',φ,Fin.castSucc_zero,hp₁] using (hAc 0).2.1)
    have hsqrt : Real.sqrt (P.f z₀) = c := by
      have H := (P.arc_dist hz₀).1 (s := 0) (t := 1) le_rfl zero_le_one le_rfl
      rw [e₀,e₁,hd le_rfl hc₀.le hct'.2.le,sub_zero,sub_zero,mul_one] at H
      exact (ENNReal.ofReal_eq_ofReal_iff hc₀.le (Real.sqrt_nonneg _)).mp H |>.symm
    have hArc : ScaledArc (P.arc z₀) c 0 1 := hsqrt ▸ (P.arc_dist hz₀).1
    intro s hs
    apply hUnique hct' ⟨mul_nonneg hc₀.le hs.1,by nlinarith [hs.2]⟩
    · simpa only [e₀,sub_zero] using hArc (s := 0) (t := s) le_rfl hs.1 hs.2
    · rw [← e₀, ← e₁,hArc le_rfl hs.1 hs.2,hArc hs.1 hs.2 le_rfl,
        hArc le_rfl zero_le_one le_rfl,sub_zero,
        ← ENNReal.ofReal_add (mul_nonneg hc₀.le hs.1) (mul_nonneg hc₀.le (sub_nonneg.mpr hs.2))]
      congr 1
      ring
  have hZ₀ := P.reference_initial_state hz₀ hγ hRef
  rw [hv] at hZ₀
  let U : Set (E × E) := {z | ∃ q : Fin (n+2) → M, ∃ d > 0,
    q 0 = φ.symm z.1 ∧ q (0 : Fin (n+1)).succ = φ.symm z.2 ∧
    edist (q 0) (q (Fin.last (n+1))) = ENNReal.ofReal (d*(n+1)) ∧
    ∀ i : Fin (n+1), q i.castSucc ∈ (normalPatch (E := E) (A' i)).U ∧
      q i.succ ∈ (normalPatch (E := E) (A' i)).U ∧ edist (q i.castSucc) (q i.succ) = ENNReal.ofReal d}
  have hU : U ∈ 𝓝 z₀ := hPoly
  have hτ : t/c < n+1 := (div_lt_iff₀ hc₀).mpr (by simpa only [mul_comm] using hct)
  have hσ : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ∈ Ioo (0 : ℝ) 1 ∧ σ+t/c < n+1 ∧
      ∀ᶠ state in 𝓝 (P.Z (0,z₀)), ∃ z ∈ U ∩ (P.D ×ˢ P.D), P.Z (σ,z) = state := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hτ)),
      (P.exists_pair_at_small_time hz₀ hU).filter_mono nhdsWithin_le_nhds] with σ h₁ h₂ h₃ h₄
    exact ⟨⟨h₁,h₂⟩,by linarith [show σ < n+1-t/c from h₃],h₄⟩
  obtain ⟨σ,hσ,hσt,hσnear⟩ := hσ.exists
  have hx : v.1.1 ∈ φ.source := by
    rw [← hv]
    exact (hA₀.symm ▸ mem_extChartAt_source (I := 𝓘(ℝ, E)) (γ 0))
  have hState := (tangentState_continuousAt (A 0) c hx).comp
    (continuous_subtype_val.continuousAt (x := v))
  have hBase : ∀ᶠ w in 𝓝 v, w.1.1 ∈ φ.source :=
    ((FiberBundle.continuous_proj (F := E) (E := TangentSpace 𝓘(ℝ, E))).comp continuous_subtype_val).continuousAt.eventually
      ((isOpen_extChartAt_source _).mem_nhds hx)
  rw [hZ₀] at hσnear
  filter_upwards [hBase,hState.eventually hσnear] with w hw hw'
  obtain ⟨z,⟨hzU,hzD⟩,hz⟩ := hw'
  obtain ⟨q,d,hd₀,hq₀,hq₁,hqD,hq⟩ := hzU
  obtain ⟨hdc,hTan⟩ := P.arc_at_tangentState hc₀ hzD
    ⟨P.ha.trans hσ.1,hσ.2.trans P.hb⟩ hw hz
  have hdist : edist (q 0) (q (0 : Fin (n+1)).succ) = ENNReal.ofReal c := by
    rw [hq₀,hq₁,(P.dist_f _ hzD).1,hdc]
  have he0 := (hq 0).2.2
  rw [Fin.castSucc_zero] at he0
  rw [he0] at hdist
  have hdc' : d = c := (ENNReal.ofReal_eq_ofReal_iff hd₀.le hc₀.le).mp hdist
  subst d
  obtain ⟨η,hη,hηk,hηl⟩ := concat_normal_arcs q A' hc₀ (by simpa using hqD) hq
  have hInit : η =ᶠ[𝓝 σ] P.arc z := by
    filter_upwards [isOpen_Ioo.mem_nhds hσ] with r hr
    have H := hηk 0 r (Ioo_subset_Icc_self hr)
    simp only [Fin.val_zero,Nat.cast_zero,zero_add,Fin.castSucc_zero] at H
    change η r = P.arc (φ (q 0), φ (q (0 : Fin (n+1)).succ)) r at H
    simpa only [zero_add,hq₀,hq₁,φ.right_inv (P.sub_target hzD.1),φ.right_inv (P.sub_target hzD.2),Prod.mk.eta] using H
  have hlen := hηl σ (σ+t/c) hσ.1.le (by linarith [div_nonneg ht.1 hc₀.le])
    (by push_cast; exact hσt.le)
  obtain ⟨ha,hb,hgeo,hmin⟩ := scaledArc_rescale hc₀ hσ.1 ht.1
    (by push_cast; exact hσt) hη hlen
  refine ⟨_,_,_,ha,hb,hgeo,?_ ,hmin⟩
  have hI : (fun r : ℝ => η (σ+r/c)) =ᶠ[𝓝 0] (fun r => P.arc z (σ+r/c)) := by
    have hA : ContinuousAt (fun r : ℝ => σ+r/c) 0 := by fun_prop
    have hJ := hA.eventually (p := fun y => η y = P.arc z y)
      (by simpa only [zero_div,add_zero] using (show ∀ᶠ y in 𝓝 σ, η y = P.arc z y from hInit))
    exact hJ
  refine (TotalSpace.ext hI.self_of_nhds ?_).trans hTan
  have H : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => η (σ+r/c)) 0 : ℝ →L[ℝ] E) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => P.arc z (σ+r/c)) 0 := hI.mfderiv_eq
  exact heq_of_eq (congrArg (fun (D : ℝ →L[ℝ] E) => D 1) H)

end OMA.S_mo_498715Proof.MetricVariation

open Bundle Manifold Set Filter OMA.S_mo_498715
open scoped Bundle ContDiff ENNReal Manifold Topology

theorem OMA.solution : type_of% @OMA.S_mo_498715.main := by
  intro E M _ _ _ _ _ _ _ _ _ _
  rw [lowerSemicontinuous_iff]
  intro v
  rw [lowerSemicontinuousAt_iff]
  intro r hr
  unfold cutTime at hr
  obtain ⟨_, ⟨T, hT, rfl, a, b, γ, ha, hb, hgeo, hv, hmin⟩, hrT⟩ := lt_sSup_iff.mp hr
  obtain ⟨d, hrd, hdT⟩ := exists_between hrT
  let t := d.toReal
  have htd : ENNReal.ofReal t = d := ENNReal.ofReal_toReal
    (hdT.trans ENNReal.ofReal_lt_top).ne
  have hrt : r < ENNReal.ofReal t := htd.symm ▸ hrd
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have htT : t < T := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp (htd.symm ▸ hdT)
  have hi : Icc 0 T ⊆ Ioo a b := fun _ hx =>
    ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hc : ContinuousOn γ (Icc 0 T) := hgeo.1.continuousOn.mono hi
  have hd {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T) :
      edist (γ s) (γ u) = ENNReal.ofReal (u - s) :=
    OMA.S_mo_498715Proof.edist_eq_of_minimizing_local_isometry hT hi hgeo hmin hs hsu hu
  have hnear : ∀ᶠ w in 𝓝 v, ∃ (a' b' : ℝ) (η : ℝ → M),
      a' < 0 ∧ t < b' ∧ IsUnitSpeedGeodesicOn (E := E) η (Ioo a' b') ∧
        (⟨η 0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η 0 1⟩ : TangentBundle 𝓘(ℝ, E) M) = w.1 ∧
        pathELength 𝓘(ℝ, E) η 0 t = edist (η 0) (η t) := by
    have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, ht.trans_lt (htT.trans hb)⟩
    have hγ := (hgeo.1 0 h0).contMDiffAt (isOpen_Ioo.mem_nhds h0)
    exact OMA.S_mo_498715Proof.MetricVariation.near_minimizing_initial_vectors
      ⟨ht,htT⟩ hc (by
        intro s u hs hsu hu
        exact hd hs hsu hu) (hγ.mdifferentiableAt (by simp)) v hv
  filter_upwards [hnear] with w hw
  exact hrt.trans_le (le_sSup ⟨t, ht, rfl, hw⟩)
