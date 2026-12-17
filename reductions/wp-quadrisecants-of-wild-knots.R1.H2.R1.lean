import OMAReductions.R_wp_quadrisecants_of_wild_knots_R1

/-!
# Parallel and central projections near a nonplanar point

If a compact patch projects injectively, its height extends continuously
off the projected patch. Subtracting that extension straightens the patch
by an ambient homeomorphism. We also allow a transverse dilation depending
on height. Clipping its scale away from zero gives a global homeomorphism
even for perspective projection from a finite viewpoint.

With finitely many quadrisecants, a sufficiently small patch has line
order at most three. At a point without a planar chart, every parallel
direction and every finite viewpoint must then give collisions arbitrarily
near the point, even with the point itself removed. The two remaining
inputs concern local planarization under these incidence conditions and
the passage from local planarization to a polygonal knot.
-/

namespace OMA.R_wp_quadrisecants_of_wild_knots_R1_H2_R1

open Set Metric Topology OMA.S_wp_quadrisecants_of_wild_knots

noncomputable section

/-- Local planar patches suffice for global tameness. -/
def H1 : Prop :=
  ∀ k : Circle → Space, IsEmbedding k →
    (∀ p ∈ range k, ∃ (h : Space ≃ₜ Space) (i : Fin 3) (r : ℝ), 0 < r ∧
      ∀ x ∈ range k ∩ closedBall p r, h x i = 0) → IsTame (range k)

/-- Local incidence case. Both kinds of chords must persist at every
scale in the punctured patch. No length or global tameness condition
is imposed here. -/
def H2 : Prop :=
  ∀ k : Circle → Space, IsEmbedding k → ∀ p ∈ range k, ∀ r : ℝ, 0 < r →
    (quadrisecants (range k ∩ closedBall p r)) = ∅ →
    (∀ ε : ℝ, 0 < ε → ε < r →
      let A := (range k ∩ closedBall p ε) \ {p}
      (∀ d : Space, d ≠ 0 → ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ t : ℝ, x - y = t • d) ∧
      (∀ v : Space, v ≠ p → ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ y ≠ v ∧
        ∃ t : ℝ, 0 < t ∧ x - v = t • (y - v))) →
    ∃ (h : Space ≃ₜ Space) (i : Fin 3) (s : ℝ), 0 < s ∧
      ∀ x ∈ range k ∩ closedBall p s, h x i = 0

private def PlanarAt (K : Set Space) (p : Space) : Prop :=
  ∃ (h : Space ≃ₜ Space) (i : Fin 3) (r : ℝ), 0 < r ∧
    ∀ x ∈ K ∩ closedBall p r, h x i = 0

variable (i : Fin 3) (d : Space) (f : C(ℝ, ℝ))

private def proj (x : Space) : Space := (f (x i))⁻¹ • (x - x i • d)

private lemma proj_zero (hd : d i = 1) (x : Space) : proj i d f x i = 0 := by
  simp [proj, hd]

private lemma proj_cont (hf : ∀ t, 0 < f t) : Continuous (proj i d f) := by
  unfold proj
  exact ((f.continuous.comp (by fun_prop : Continuous fun x : Space => x i)).inv₀
    (fun x => (hf (x i)).ne')).smul (by fun_prop)

private def chart (hd : d i = 1) (hf : ∀ t, 0 < f t) (g : C(Space, ℝ)) :
    Space ≃ₜ Space where
  toFun x := proj i d f x + (x i - g (proj i d f x)) • d
  invFun y :=
    let z := y - y i • d
    let t := y i + g z
    f t • z + t • d
  left_inv x := by
    have ht : (proj i d f x + (x i - g (proj i d f x)) • d) i =
        x i - g (proj i d f x) := by simp [proj_zero i d f hd, hd]
    dsimp only
    rw [ht, add_sub_cancel_right, sub_add_cancel]
    unfold proj
    rw [smul_inv_smul₀ (hf _).ne', sub_add_cancel]
  right_inv y := by
    let z := y - y i • d
    let t := y i + g z
    have hz : z i = 0 := by simp [z, hd]
    have ht : (f t • z + t • d) i = t := by simp [hz, hd]
    have hp : proj i d f (f t • z + t • d) = z := by
      unfold proj
      rw [ht, add_sub_cancel_right, inv_smul_smul₀ (hf _).ne']
    change proj i d f (f t • z + t • d) +
      ((f t • z + t • d) i - g (proj i d f (f t • z + t • d))) • d = y
    rw [hp, ht, show t - g z = y i from add_sub_cancel_right _ _, sub_add_cancel]
  continuous_toFun := by
    have hc := proj_cont i d f hf
    fun_prop
  continuous_invFun := by fun_prop

private lemma planar_of_inj (c : Space) (hd : d i = 1) (hf : ∀ t, 0 < f t)
    {K : Set Space} (hK : IsCompact K) {p : Space} {r : ℝ} (hr : 0 < r)
    (hi : InjOn (fun x => proj i d f (x - c)) (K ∩ closedBall p r)) : PlanarAt K p := by
  let A := K ∩ closedBall p r
  let : CompactSpace A := isCompact_iff_compactSpace.mp (hK.inter_right isClosed_closedBall)
  let e := fun x : A => proj i d f (x.val - c)
  have he : IsClosedEmbedding e :=
    ((proj_cont i d f hf).comp (continuous_subtype_val.sub continuous_const)).isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h))
  let height : C(A, ℝ) := ⟨fun x => (x.val - c) i, by fun_prop⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he height
  refine ⟨(Homeomorph.subRight c).trans (chart i d f hd hf g), i, r, hr, fun x hx => ?_⟩
  have h : g (proj i d f (x - c)) = (x - c) i := ContinuousMap.congr_fun hg ⟨x, hx⟩
  change (proj i d f (x - c) + ((x - c) i - g (proj i d f (x - c))) • d) i = 0
  rw [h, sub_self, zero_smul, add_zero, proj_zero i d f hd]

private lemma collision (c : Space) (hd : d i = 1) (hf : ∀ t, 0 < f t)
    {K : Set Space} (hK : IsCompact K)
    (hline : ∀ S : Set Space, S ⊆ K → Collinear ℝ S → S.Finite)
    {p : Space} (hn : ¬ PlanarAt K p) {ε : ℝ} (he : 0 < ε)
    {U : Set Space} (hu : U ∈ 𝓝 p)
    (haxis : ∀ x ∈ U, proj i d f (x - c) = proj i d f (p - c) →
      ∃ t : ℝ, x - p = t • d) :
    ∃ x ∈ (K ∩ closedBall p ε) \ {p}, ∃ y ∈ (K ∩ closedBall p ε) \ {p},
      x ≠ y ∧ x ∈ U ∧ y ∈ U ∧ proj i d f (x - c) = proj i d f (y - c) := by
  let L := {x ∈ K | ∃ t : ℝ, x - p = t • d}
  have hL : L.Finite := by
    apply hline L (fun _ h => h.1)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, d, ?_⟩
    rintro x ⟨_, t, ht⟩
    exact ⟨t, sub_eq_iff_eq_add.mp ht⟩
  have ha : (L \ {p})ᶜ ∈ 𝓝 p :=
    hL.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (closedBall_mem_nhds p he) (Filter.inter_mem hu ha))
  have hi : ¬ InjOn (fun x => proj i d f (x - c)) (K ∩ closedBall p r) :=
    fun h => hn (planar_of_inj i d f c hd hf hK hr h)
  unfold InjOn at hi
  push Not at hi
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hi
  have huniq : ∀ z ∈ K ∩ closedBall p r,
      proj i d f (z - c) = proj i d f (p - c) → z = p := by
    intro z hz hz'
    by_contra hnz
    exact (hs hz.2).2.2 ⟨⟨hz.1, haxis z (hs hz.2).2.1 hz'⟩, hnz⟩
  refine ⟨x, ⟨⟨hx.1, (hs hx.2).1⟩, ?_⟩, y, ⟨⟨hy.1, (hs hy.2).1⟩, ?_⟩,
    hne, (hs hx.2).2.1, (hs hy.2).2.1, hxy⟩
  · rintro (rfl : x = p)
    exact hne (huniq y hy hxy.symm).symm
  · rintro (rfl : y = p)
    exact hne (huniq x hx hxy)

private lemma coord {u : Space} (hu : u ≠ 0) : ∃ j, u j ≠ 0 := by
  by_contra! h
  exact hu (by ext j; exact h j)

private lemma parallel {K : Set Space} (hK : IsCompact K)
    (hline : ∀ S : Set Space, S ⊆ K → Collinear ℝ S → S.Finite)
    {p : Space} (hn : ¬ PlanarAt K p) {ε : ℝ} (he : 0 < ε)
    (u : Space) (hu : u ≠ 0) :
    ∃ x ∈ (K ∩ closedBall p ε) \ {p}, ∃ y ∈ (K ∩ closedBall p ε) \ {p},
      x ≠ y ∧ ∃ t : ℝ, x - y = t • u := by
  obtain ⟨j, hj⟩ := coord hu
  let w := (u j)⁻¹ • u
  have hw : w j = 1 := by simp [w, hj]
  let F : C(ℝ, ℝ) := 1
  have eq : ∀ x y : Space, proj j w F (x - 0) = proj j w F (y - 0) →
      x - y = (x j - y j) • w := by
    intro x y h
    simp [proj, F] at h
    rw [sub_smul]
    calc
      x - y = (x - x j • w) - (y - y j • w) + (x j • w - y j • w) := by abel
      _ = _ := by rw [h, sub_self, zero_add]
  obtain ⟨x, hx, y, hy, hne, _, _, hxy⟩ :=
    collision j w F 0 hw (fun _ => zero_lt_one) hK hline hn he Filter.univ_mem
      (fun x _ h => ⟨_, eq x p h⟩)
  exact ⟨x, hx, y, hy, hne, (x j - y j) * (u j)⁻¹, by rw [mul_smul]; exact eq x y hxy⟩

private lemma perspective {K : Set Space} (hK : IsCompact K)
    (hline : ∀ S : Set Space, S ⊆ K → Collinear ℝ S → S.Finite)
    {p : Space} (hn : ¬ PlanarAt K p) {ε : ℝ} (he : 0 < ε)
    (v : Space) (hv : v ≠ p) :
    ∃ x ∈ (K ∩ closedBall p ε) \ {p}, ∃ y ∈ (K ∩ closedBall p ε) \ {p},
      x ≠ y ∧ y ≠ v ∧ ∃ t : ℝ, 0 < t ∧ x - v = t • (y - v) := by
  obtain ⟨j, hj⟩ := coord (sub_ne_zero.mpr hv.symm)
  let a := (p - v) j
  let w := a⁻¹ • (p - v)
  have hw : w j = 1 := inv_mul_cancel₀ hj
  have haw : a • w = p - v := smul_inv_smul₀ hj _
  let F : C(ℝ, ℝ) := ⟨fun t => max (1/2) (t/a), by fun_prop⟩
  have hf : ∀ t, 0 < F t := fun _ =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (le_max_left _ _)
  let U := {x : Space | 1/2 < (x - v) j / a}
  have hu : U ∈ 𝓝 p := by
    have ho : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    apply ho.mem_nhds
    change 1/2 < a / a
    rw [div_self hj]
    norm_num
  have recov (z : Space) (hz : z ∈ U) :
      z - v = F ((z - v) j) • (proj j w F (z - v) + (p - v)) := by
    have ht : F ((z - v) j) * a = (z - v) j := by
      change max (1/2) ((z - v) j / a) * a = _
      rw [max_eq_right (le_of_lt hz), div_mul_cancel₀ _ hj]
    have ht' : F ((z - v) j) • (p - v) = (z - v) j • w := by
      conv_rhs => rw [← ht, mul_smul, haw]
    unfold proj
    rw [smul_add, smul_inv_smul₀ (hf _).ne', ht', sub_add_cancel]
  have haxis : ∀ z ∈ U, proj j w F (z - v) = proj j w F (p - v) →
      ∃ t : ℝ, z - p = t • w := by
    intro z hz h
    have hz' := recov z hz
    have hp : proj j w F (p - v) = 0 := by
      unfold proj
      rw [haw, sub_self, smul_zero]
    rw [h, hp, zero_add] at hz'
    refine ⟨F ((z - v) j) * a - a, ?_⟩
    rw [sub_smul, mul_smul, haw, ← hz']
    abel
  obtain ⟨x, hx, y, hy, hne, xu, yu, hxy⟩ :=
    collision j w F v hw hf hK hline hn he hu haxis
  have hyv : y ≠ v := by
    intro h
    change 1/2 < (y - v) j / a at yu
    rw [h, sub_self, PiLp.zero_apply, zero_div] at yu
    norm_num at yu
  refine ⟨x, hx, y, hy, hne, hyv, F ((x - v) j) / F ((y - v) j),
    div_pos (hf _) (hf _), ?_⟩
  calc
    x - v = F ((x - v) j) • (proj j w F (y - v) + (p - v)) := by
      rw [← hxy]
      exact recov x xu
    _ = _ := by
      conv_rhs => arg 2; rw [recov y yu]
      rw [← mul_smul, div_mul_cancel₀ _ (hf _).ne']

private lemma small_patch {K : Set Space} (p : Space)
    (h : (quadrisecants K).Finite) :
    ∃ r : ℝ, 0 < r ∧ quadrisecants (K ∩ closedBall p r) = ∅ := by
  let V := ⋃ Q ∈ quadrisecants K, (Q : Set Space)
  have hf : V.Finite := h.biUnion (fun Q _ => Q.finite_toSet)
  have ha : (V \ {p})ᶜ ∈ 𝓝 p := hf.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp ha
  refine ⟨r, hr, eq_empty_of_forall_notMem ?_⟩
  intro Q hQ
  have hm : Q ∈ quadrisecants K := ⟨hQ.1, hQ.2.1.trans inter_subset_left, hQ.2.2⟩
  have hc : Q.card ≤ 1 := by
    apply Finset.card_le_one_iff_subset_singleton.mpr
    refine ⟨p, ?_⟩
    intro x hx
    apply Finset.mem_singleton.mpr
    by_contra hxp
    exact hs (hQ.2.1 hx).2 ⟨mem_iUnion₂.mpr ⟨Q, hm, hx⟩, hxp⟩
  rw [hQ.1] at hc
  omega

theorem main : H1 → H2 → OMA.R_wp_quadrisecants_of_wild_knots_R1.H2 := by
  intro h1 h2 k hk hwild hc hline _ _ hfin
  apply hwild
  apply h1 k hk
  intro p hp
  by_contra hn
  obtain ⟨r, hr, hq⟩ := small_patch p hfin
  exact hn (h2 k hk p hp r hr hq (fun _ he _ =>
    ⟨parallel hc hline hn he, perspective hc hline hn he⟩))

end

end OMA.R_wp_quadrisecants_of_wild_knots_R1_H2_R1
