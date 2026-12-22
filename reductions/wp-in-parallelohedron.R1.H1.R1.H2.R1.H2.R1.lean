import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R1

/-!
The volume bound for the difference body of a lattice tile and the
opposite-face contact conditions for lattice tilings. The proof reconstructs
a zonotope from the widths of its exposed faces away from exceptional normals.

zonotope_support adapts the lemma of that name in
wp-in-parallelohedron.R1.H1.R1.H2.R1.lean, boundary_has_neighbor the one in
wp-in-parallelohedron.R1.H1.R1.H2.R1.H1.R1.lean, and the separation and
supporting-face arguments follow wp-in-parallelohedron.R1.H1.R1.H2.R1.H1.R1.H1.lean.
-/

open Set Module MeasureTheory Filter OMA.S_wp_in_parallelohedron
open scoped BigOperators Pointwise Topology ENNReal RealInnerProductSpace

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Central reflection about some point maps the set to itself. -/
private def CentrallySymmetric (P : Set Space) : Prop :=
  ∃ c : Space, ∀ x ∈ P, c + c - x ∈ P

private def Tiles (P : Set Space) (b : Basis (Fin 3) ℝ Space) : Prop :=
  (∀ x, ∃ v ∈ lattice b, x - v ∈ P) ∧
  ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
    Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)

private lemma fundamental_tile {P : Set Space} (hc : IsClosed P) (hp : Convex ℝ P)
    {b : Basis (Fin 3) ℝ Space} (ht : Tiles P b) :
    IsAddFundamentalDomain (Submodule.span ℤ (range b)).toAddSubgroup P volume := by
  refine ⟨hc.measurableSet.nullMeasurableSet, Eventually.of_forall ?_, ?_⟩
  · intro x
    obtain ⟨v, hv, hx⟩ := ht.1 x
    refine ⟨⟨-v, Submodule.neg_mem _ hv⟩, ?_⟩
    change -v + x ∈ P
    simpa [sub_eq_neg_add] using hx
  · intro v w hvw
    have h := (ht.2 v v.property w w.property (fun e => hvw (Subtype.ext e))).aedisjoint
      (μ := (volume : Measure Space))
    have hi := interior_ae_eq_of_null_frontier (hp.addHaar_frontier volume)
    change AEDisjoint volume ((v : Space) +ᵥ P) ((w : Space) +ᵥ P)
    exact AEDisjoint.congr h
      ((quasiMeasurePreserving_add_left volume (-(v : Space))).vadd_ae_eq_of_ae_eq _ hi.symm)
      ((quasiMeasurePreserving_add_left volume (-(w : Space))).vadd_ae_eq_of_ae_eq _ hi.symm)

private lemma difference_volume_le {P : Set Space} (hc : IsCompact P) (hp : Convex ℝ P)
    (hi : (interior P).Nonempty) {b : Basis (Fin 3) ℝ Space} (ht : Tiles P b) :
    volume ((1 / 2 : ℝ) • (P - P)) ≤ volume P := by
  let U := interior P
  let D := (1 / 2 : ℝ) • (U - U)
  have hcU : closure U = P :=
    (hp.closure_interior_eq_closure_of_nonempty_interior hi).trans hc.isClosed.closure_eq
  have hcsub : closure (U - U) = P - P := by
    refine le_antisymm (closure_minimal (sub_subset_sub interior_subset interior_subset)
      (by rw [sub_eq_add_neg]; exact (hc.add hc.neg).isClosed)) ?_
    have h := image_closure_subset_closure_image
      (f := fun z : Space × Space => z.1 - z.2)
      (s := U ×ˢ U) (continuous_fst.sub continuous_snd)
    rw [closure_prod_eq, hcU] at h
    rintro _ ⟨x, hx, y, hy, rfl⟩
    apply closure_mono _ (h ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    rintro _ ⟨⟨a, d⟩, ⟨ha, hd⟩, rfl⟩
    exact sub_mem_sub ha hd
  have hcD : closure D = (1 / 2 : ℝ) • (P - P) := by
    change closure ((1 / 2 : ℝ) • (U - U)) = _
    rw [closure_smul₀ (1 / 2 : ℝ) (U - U), hcsub]
  have hDopen : IsOpen D := by
    change IsOpen ((1 / 2 : ℝ) • (U - U))
    apply IsOpen.smul₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [sub_eq_add_neg]
    exact isOpen_interior.add_right
  have hDconv : Convex ℝ D := (hp.interior.sub hp.interior).smul _
  have hDvol : volume D = volume ((1 / 2 : ℝ) • (P - P)) := by
    have hm := measure_congr (interior_ae_eq_of_null_frontier
      ((hDconv.closure).addHaar_frontier volume))
    have hn : (interior D).Nonempty := by
      obtain ⟨x, hx⟩ := hi
      rw [hDopen.interior_eq]
      exact ⟨_, smul_mem_smul_set (sub_mem_sub hx hx)⟩
    rw [hDconv.interior_closure_eq_interior_of_nonempty_interior hn, hDopen.interior_eq, hcD] at hm
    exact hm
  rw [← hDvol]
  let : Countable (Submodule.span ℤ (range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (range b))
    infer_instance
  apply (fundamental_tile hc.isClosed hp ht).measure_le_of_pairwise_disjoint
    hDopen.measurableSet.nullMeasurableSet
  intro v w hvw
  apply Disjoint.aedisjoint
  refine disjoint_left.2 ?_
  intro x hx hy
  obtain ⟨a, ha, hva⟩ := hx.1
  obtain ⟨d, hd, hwd⟩ := hy.1
  obtain ⟨a', ha', haa⟩ := Set.mem_smul_set.mp ha
  obtain ⟨d', hd', hdd⟩ := Set.mem_smul_set.mp hd
  obtain ⟨p, hp', q, hq', hpq⟩ := Set.mem_sub.mp ha'
  obtain ⟨r, hr', s, hs', hrs⟩ := Set.mem_sub.mp hd'
  change (v : Space) + a = x at hva
  change (w : Space) + d = x at hwd
  have h := hwd.trans hva.symm
  rw [← haa, ← hdd, ← hpq, ← hrs] at h
  have hps : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • s ∈ U :=
    hp.interior hp' hs' (by norm_num) (by norm_num) (by norm_num)
  have hrq : (1 / 2 : ℝ) • r + (1 / 2 : ℝ) • q ∈ U :=
    hp.interior hr' hq' (by norm_num) (by norm_num) (by norm_num)
  have he : (w : Space) + ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • q) =
      (v : Space) + ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • s) := by
    simp only [smul_sub] at h
    linear_combination (norm := module) h
  exact disjoint_left.mp (ht.2 v v.property w w.property (fun e => hvw (Subtype.ext e)))
    ⟨_, hps, rfl⟩ ⟨_, hrq, he⟩


/-- The points of the set maximizing the inner product with the given normal. -/
private def exposedFace (P : Set Space) (f : Space) : Set Space :=
  {x ∈ P | ∀ y ∈ P, ⟪f, y⟫ ≤ ⟪f, x⟫}

/-- If the nonzero translates miss a point, local finiteness makes their union
miss a neighborhood. Coverage then puts that point in the interior of the tile. -/
private lemma boundary_has_neighbor {P : Set Space} (hc : IsCompact P)
    (b : Basis (Fin 3) ℝ Space) (hcover : ∀ x, ∃ v ∈ lattice b, x - v ∈ P)
    (x : Space) (hx : x ∉ interior P) : ∃ v ∈ lattice b, v ≠ 0 ∧ x - v ∈ P := by
  let K : Set Space := (fun z : Space × Space => z.1 - z.2) '' (Metric.closedBall x 1 ×ˢ P)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod hc).image
    (continuous_fst.sub continuous_snd)
  let F : Set Space := (K ∩ lattice b) \ {0}
  have hF : F.Finite := (ZSpan.setFinite_inter b hK.isBounded).subset sdiff_subset
  let T : Set Space := ⋃ v ∈ F, (fun y : Space => y - v) ⁻¹' P
  have hT : IsClosed T := hF.isClosed_biUnion fun _ _ =>
    hc.isClosed.preimage (continuous_id.sub continuous_const)
  by_contra hn
  have hxT : x ∈ Tᶜ := by
    intro ht
    obtain ⟨v, hv, hp⟩ := mem_iUnion₂.mp ht
    exact hn ⟨v, hv.1.2, hv.2, hp⟩
  apply hx
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Filter.inter_mem (Metric.ball_mem_nhds x zero_lt_one) (hT.isOpen_compl.mem_nhds hxT)) ?_)
  intro y hy
  obtain ⟨v, hv, hp⟩ := hcover y
  by_cases hv₀ : v = 0
  · simpa [hv₀] using hp
  · have hvK : v ∈ K := ⟨(y, y - v), ⟨Metric.ball_subset_closedBall hy.1, hp⟩, by simp⟩
    exact (hy.2 (mem_iUnion₂.mpr ⟨v, ⟨⟨hvK, hv⟩, hv₀⟩, hp⟩)).elim

/-- The nonzero supporting normals at this point are positive multiples of the facet normal. -/
private def UniqueNormal (P : Set Space) (f x : Space) : Prop :=
  ∀ g : Space, g ≠ 0 → x ∈ exposedFace P g → ∃ t : ℝ, 0 < t ∧ g = t • f

private lemma face_not_interior {P : Set Space} {f x : Space} (hf : f ≠ 0)
    (hx : x ∈ exposedFace P f) : x ∉ interior P := by
  let l := (innerSL ℝ f).toLinearMap
  have hsurj : Function.Surjective l := by
    intro r
    have hpos : 0 < ⟪f, f⟫ := real_inner_self_pos.mpr hf
    refine ⟨(r / ⟪f, f⟫) • f, ?_⟩
    change ⟪f, (r / ⟪f, f⟫) • f⟫ = r
    rw [real_inner_smul_right, div_mul_cancel₀ _ hpos.ne']
  intro hi
  have hb : P ⊆ l ⁻¹' Iic (l x) := hx.2
  have hm := (l.isOpenMap_of_finiteDimensional hsurj).interior_preimage_subset_preimage_interior
    (interior_mono hb hi)
  simp at hm

private lemma contact_normals {P : Set Space} (hp : Convex ℝ P) (hi : (interior P).Nonempty)
    {v x : Space} (hx : x ∈ P) (hxv : x - v ∈ P)
    (hd : Disjoint (interior P) ((fun y : Space => v + y) '' interior P)) :
    ∃ g : Space, g ≠ 0 ∧ x ∈ exposedFace P g ∧ x - v ∈ exposedFace P (-g) := by
  let T : Set Space := v +ᵥ P
  have hT : Convex ℝ T :=
    hp.affine_image (AffineEquiv.constVAdd ℝ Space v).toAffineMap
  have hiT : (interior T).Nonempty := by
    change (interior (v +ᵥ P)).Nonempty
    rw [interior_vadd]
    exact hi.image _
  have hdT : Disjoint (interior P) (interior T) := by
    change Disjoint (interior P) (interior (v +ᵥ P))
    rw [interior_vadd]
    exact hd
  obtain ⟨l, r, hleft, hright⟩ :=
    geometric_hahn_banach_open_open hp.interior isOpen_interior hT.interior isOpen_interior hdT
  let g := (InnerProductSpace.toDual ℝ Space).symm l
  have hg (y : Space) : ⟪g, y⟫ = l y := InnerProductSpace.toDual_symm_apply
  have hne : g ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := hi
    obtain ⟨d, hdi⟩ := hiT
    have h₁ := hleft a ha
    have h₂ := hright d hdi
    rw [← hg a, hz, inner_zero_left] at h₁
    rw [← hg d, hz, inner_zero_left] at h₂
    exact h₁.not_gt h₂
  have hP : P ⊆ l ⁻¹' Iic r := by
    have hm := closure_minimal (s := interior P) (t := l ⁻¹' Iic r)
      (fun a ha => (hleft a ha).le) (isClosed_Iic.preimage l.continuous)
    rw [hp.closure_interior_eq_closure_of_nonempty_interior hi] at hm
    exact subset_closure.trans hm
  have hQ : T ⊆ l ⁻¹' Ici r := by
    have hm := closure_minimal (s := interior T) (t := l ⁻¹' Ici r)
      (fun a ha => (hright a ha).le) (isClosed_Ici.preimage l.continuous)
    rw [hT.closure_interior_eq_closure_of_nonempty_interior hiT] at hm
    exact subset_closure.trans hm
  have hxt : x ∈ T := ⟨x - v, hxv, by change v + (x - v) = x; abel⟩
  have hxr : l x = r := le_antisymm (hP hx) (hQ hxt)
  refine ⟨g, hne, ⟨hx, fun y hy => ?_⟩, ⟨hxv, fun y hy => ?_⟩⟩
  · rw [hg y, hg x, hxr]
    exact hP hy
  · have h := hQ (show v + y ∈ T from ⟨y, hy, rfl⟩)
    change r ≤ l (v + y) at h
    rw [map_add] at h
    simp only [inner_neg_left, inner_sub_right, hg]
    linarith

/-- At a point with a unique supporting normal, a different incident tile meets
the point on its opposite exposed face. The same contact rule prevents
overlaps with parallel translates of the original face at that point. -/
private lemma lattice_face_contacts {P : Set Space} (hc : IsCompact P) (hp : Convex ℝ P)
    (hi : (interior P).Nonempty) {b : Basis (Fin 3) ℝ Space} (ht : Tiles P b)
    {f x : Space} (hf : f ≠ 0) (hx : x ∈ exposedFace P f) (hn : UniqueNormal P f x) :
    (∃ v ∈ lattice b, x - v ∈ exposedFace P (-f)) ∧
    ∀ v ∈ lattice b, v ≠ 0 → x - v ∉ exposedFace P f := by
  have hopposite (v : Space) (hv : v ∈ lattice b) (hv₀ : v ≠ 0) (hxv : x - v ∈ P) :
      x - v ∈ exposedFace P (-f) := by
    have hd := ht.2 0 (Submodule.zero_mem _) v hv (Ne.symm hv₀)
    simp only [zero_add, image_id'] at hd
    obtain ⟨g, hg, hxg, hxvg⟩ := contact_normals hp hi hx.1 hxv hd
    obtain ⟨t, ht, rfl⟩ := hn g hg hxg
    refine ⟨hxv, fun y hy => ?_⟩
    have h := hxvg.2 y hy
    simp only [inner_neg_left, real_inner_smul_left] at h ⊢
    exact neg_le_neg (le_of_mul_le_mul_left (neg_le_neg_iff.mp h) ht)
  obtain ⟨v, hv, hv₀, hxv⟩ :=
    boundary_has_neighbor hc b ht.1 x (face_not_interior hf hx)
  refine ⟨⟨v, hv, hopposite v hv hv₀ hxv⟩, fun w hw hw₀ hxf => ?_⟩
  have hxn := hopposite w hw hw₀ hxf.1
  obtain ⟨y, hy⟩ := hi
  refine face_not_interior hf ⟨interior_subset hy, fun z hz => ?_⟩ hy
  have h₁ := hxf.2 z hz
  have h₂ := hxn.2 y (interior_subset hy)
  simp only [inner_neg_left] at h₂
  linarith


private noncomputable def support (S : Finset Space) (hS : S.Nonempty) (f : Space) : ℝ :=
  S.sup' hS fun x => ⟪f, x⟫

private lemma le_support {S : Finset Space} (hS : S.Nonempty)
    {f x : Space} (hx : x ∈ S) : ⟪f, x⟫ ≤ support S hS f :=
  Finset.le_sup' (fun y => ⟪f, y⟫) hx

private lemma support_le {S : Finset Space} (hS : S.Nonempty)
    {f : Space} {a : ℝ} (ha : ∀ x ∈ S, ⟪f, x⟫ ≤ a) : support S hS f ≤ a :=
  Finset.sup'_le hS _ ha

private lemma hull_inner_le {S : Set Space} {f : Space} {a : ℝ}
    (h : ∀ x ∈ S, ⟪f, x⟫ ≤ a) : ∀ x ∈ convexHull ℝ S, ⟪f, x⟫ ≤ a :=
  convexHull_min h ((convex_Iic a).is_linear_preimage
    (innerSL ℝ f).toLinearMap.isLinear)

private lemma support_face {S : Finset Space} (hS : S.Nonempty) (f : Space) :
    ∃ p ∈ S, p ∈ exposedFace (convexHull ℝ (S : Set Space)) f := by
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun x => ⟪f, x⟫) hS
  exact ⟨p, hp, subset_convexHull ℝ _ hp, hull_inner_le hmax⟩

private lemma face_midpoint {P : Set Space} {f g c a b : Space}
    (h : ∀ x ∈ exposedFace P f, c + c - x ∈ exposedFace P f)
    (ha : a ∈ exposedFace P f) (hb : b ∈ exposedFace P f)
    (hba : ∀ x ∈ exposedFace P f, ⟪g, b⟫ ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ ⟪g, a⟫) :
    2 * ⟪g, c⟫ = ⟪g, a⟫ + ⟪g, b⟫ := by
  have h₁ := (hba _ (h _ ha)).1
  have h₂ := (hba _ (h _ hb)).2
  simp only [inner_sub_right, inner_add_right] at h₁ h₂
  linarith

private lemma eventually_support_active {S : Finset Space} (hS : S.Nonempty)
    (f : Space) :
    ∀ᶠ g in 𝓝 f, ∀ a ∈ S, a ∈ exposedFace (convexHull ℝ (S : Set Space)) f →
      (∀ x ∈ exposedFace (convexHull ℝ (S : Set Space)) f, ⟪g, x⟫ ≤ ⟪g, a⟫) →
      support S hS g = ⟪g, a⟫ := by
  let P := convexHull ℝ (S : Set Space)
  let F := exposedFace P f
  obtain ⟨p, hp, hpf⟩ := support_face hS f
  have he (x : Space) (hx : x ∈ S) :
      ∀ᶠ g in 𝓝 f, x ∈ F ∨ ⟪g, x⟫ < ⟪g, p⟫ := by
    by_cases hxf : x ∈ F
    · exact Eventually.of_forall fun _ => Or.inl hxf
    have hxp : x ∈ P := subset_convexHull ℝ _ hx
    have hle := hpf.2 x hxp
    have hlt : ⟪f, x⟫ < ⟪f, p⟫ := lt_of_le_of_ne hle fun hh =>
      hxf ⟨hxp, fun y hy => hh ▸ hpf.2 y hy⟩
    exact ((continuous_id.inner continuous_const).continuousAt.eventually_lt
      (continuous_id.inner continuous_const).continuousAt hlt).mono fun _ hg => Or.inr hg
  filter_upwards [(eventually_all_finset S).2 he] with g hg a ha _ ham
  refine le_antisymm (support_le hS fun x hx => ?_) (le_support hS ha)
  exact (hg x hx).elim (ham x) (fun h => h.le.trans (ham p hpf))

private lemma eventually_abs_split {m : ℕ} (u : Fin m → Space) (f : Space) :
    ∀ᶠ g in 𝓝 f, ∀ i,
      |⟪g, u i⟫| =
        ⟪g, (if ⟪f, u i⟫ = 0 then 0 else if 0 < ⟪f, u i⟫ then u i else -u i)⟫ +
        (if ⟪f, u i⟫ = 0 then |⟪g, u i⟫| else 0) := by
  classical
  rw [eventually_all]
  intro i
  rcases lt_trichotomy ⟪f, u i⟫ 0 with hf | hf | hf
  · have he := (continuous_id.inner (continuous_const (y := u i))).continuousAt.eventually_lt
        (continuous_const (y := (0 : ℝ))).continuousAt hf
    exact he.mono fun g hg => by
      change ⟪g, u i⟫ < 0 at hg
      simp [hf.ne, hf.not_gt, abs_of_neg hg]
  · exact Eventually.of_forall fun g => by simp [hf]
  · have he := (continuous_const (y := (0 : ℝ))).continuousAt.eventually_lt
        (continuous_id.inner (continuous_const (y := u i))).continuousAt hf
    exact he.mono fun g hg => by
      change 0 < ⟪g, u i⟫ at hg
      simp [hf.ne', hf, abs_of_pos hg]

/-- The widths of one exposed face, measured in every direction, come from the
segments parallel to the exposing hyperplane. -/
private def FaceWidths (S : Finset Space) {m : ℕ} (u : Fin m → Space) (f : Space) : Prop :=
  ∀ g : Space,
    let F := exposedFace (convexHull ℝ (S : Set Space)) f
    ∃ a b : Space, a ∈ S ∧ a ∈ F ∧ b ∈ F ∧
      (∀ x ∈ F, ⟪g, b⟫ ≤ ⟪g, x⟫ ∧ ⟪g, x⟫ ≤ ⟪g, a⟫) ∧
      ⟪g, a⟫ - ⟪g, b⟫ = 2 * ∑ i, if ⟪f, u i⟫ = 0 then |⟪g, u i⟫| else 0

private lemma locally_linear_residual {S : Finset Space} (hS : S.Nonempty)
    {m : ℕ} {u : Fin m → Space} {f : Space} (hw : FaceWidths S u f)
    (hs : CentrallySymmetric (exposedFace (convexHull ℝ (S : Set Space)) f)) :
    ∃ c : Space, (fun g : Space => support S hS g - ∑ i, |⟪g, u i⟫|) =ᶠ[𝓝 f]
      fun g => ⟪g, c⟫ := by
  classical
  obtain ⟨c, hc⟩ := hs
  let v (i : Fin m) :=
    if ⟪f, u i⟫ = 0 then 0 else if 0 < ⟪f, u i⟫ then u i else -u i
  refine ⟨c - ∑ i, v i, ?_⟩
  filter_upwards [eventually_support_active hS f, eventually_abs_split u f] with g hact habs
  obtain ⟨a, b, ha, haf, hbf, hbounds, he⟩ := hw g
  have hmid := face_midpoint hc haf hbf hbounds
  have hmax := hact a ha haf fun x hx => (hbounds x hx).2
  change support S hS g - ∑ i, |⟪g, u i⟫| = ⟪g, c - ∑ i, v i⟫
  rw [hmax, inner_sub_right, inner_sum]
  have hs : ∑ i, |⟪g, u i⟫| = (∑ i, ⟪g, v i⟫) +
      (∑ i, if ⟪f, u i⟫ = 0 then |⟪g, u i⟫| else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => habs i
  rw [hs]
  linarith

private def genericNormals (B : Finset (Submodule ℝ Space)) : Set Space :=
  ⋂ L : B, ((L.val : Submodule ℝ Space) : Set Space)ᶜ

private lemma mem_genericNormals {B : Finset (Submodule ℝ Space)} {x : Space} :
    x ∈ genericNormals B ↔ ∀ L ∈ B, x ∉ L := by
  simp [genericNormals]

private lemma generic_open (B : Finset (Submodule ℝ Space)) : IsOpen (genericNormals B) :=
  isOpen_iInter_of_finite fun L => L.val.closed_of_finiteDimensional.isOpen_compl

private lemma generic_dense {B : Finset (Submodule ℝ Space)}
    (hB : ∀ L ∈ B, finrank ℝ L ≤ 1) : Dense (genericNormals B) := by
  apply dense_iInter_of_isOpen
  · intro L
    exact L.val.closed_of_finiteDimensional.isOpen_compl
  · intro L
    rw [← interior_eq_empty_iff_dense_compl]
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    have hdim := hB L L.property
    rw [L.val.eq_top_of_nonempty_interior' ⟨x, hx⟩, finrank_top, finrank_euclideanSpace] at hdim
    norm_num at hdim

private lemma span_single_le (x : Space) :
    finrank ℝ (Submodule.span ℝ ({x} : Set Space)) ≤ 1 := by
  simpa using finrank_span_le_card ({x} : Set Space)

private lemma span_extension_proper {L : Submodule ℝ Space} (hL : finrank ℝ L ≤ 1)
    (x : Space) : L ⊔ Submodule.span ℝ ({x} : Set Space) ≠ ⊤ := by
  have h := L.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ ({x} : Set Space))
  intro he
  rw [he, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h
  have hx := span_single_le x
  omega

private lemma segment_avoids {L : Submodule ℝ Space} {x w : Space}
    (hx : x ∉ L) (hw : w ∉ L ⊔ Submodule.span ℝ ({x} : Set Space)) :
    segment ℝ x w ⊆ (L : Set Space)ᶜ := by
  rintro _ ⟨a, b, _, _, hab, rfl⟩ h
  by_cases hb : b = 0
  · have ha : a = 1 := by linarith
    exact hx (by simpa [ha, hb] using h)
  · apply hw
    apply (Submodule.smul_mem_iff _ hb).mp
    have h₁ := (show L ≤ L ⊔ Submodule.span ℝ ({x} : Set Space) from le_sup_left) h
    have h₂ : x ∈ L ⊔ Submodule.span ℝ ({x} : Set Space) :=
      (show Submodule.span ℝ ({x} : Set Space) ≤ L ⊔ Submodule.span ℝ ({x} : Set Space)
        from le_sup_right) (Submodule.subset_span (mem_singleton x))
    exact (L ⊔ Submodule.span ℝ ({x} : Set Space)).add_mem_iff_right
      ((L ⊔ Submodule.span ℝ ({x} : Set Space)).smul_mem a h₂) |>.mp h₁

private lemma generic_preconnected {B : Finset (Submodule ℝ Space)}
    (hB : ∀ L ∈ B, finrank ℝ L ≤ 1) : IsPreconnected (genericNormals B) := by
  refine isPreconnected_of_forall_pair (fun x hx y hy => ?_)
  let C (i : B × Bool) :=
    i.1.val ⊔ Submodule.span ℝ ({if i.2 then x else y} : Set Space)
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top C
    (fun i => span_extension_proper (hB i.1.val i.1.property) _)
  have hleft : segment ℝ x w ⊆ genericNormals B := by
    intro z hz
    refine mem_genericNormals.mpr fun L hL => ?_
    have hw' : w ∉ L ⊔ Submodule.span ℝ ({x} : Set Space) := by
      simpa [C] using hw (⟨L, hL⟩, true)
    exact segment_avoids (mem_genericNormals.mp hx L hL) hw' hz
  have hright : segment ℝ y w ⊆ genericNormals B := by
    intro z hz
    refine mem_genericNormals.mpr fun L hL => ?_
    have hw' : w ∉ L ⊔ Submodule.span ℝ ({y} : Set Space) := by
      simpa [C] using hw (⟨L, hL⟩, false)
    exact segment_avoids (mem_genericNormals.mp hy L hL) hw' hz
  refine ⟨segment ℝ x w ∪ segment ℝ y w, union_subset hleft hright,
    Or.inl (left_mem_segment ℝ x w), Or.inr (left_mem_segment ℝ y w), ?_⟩
  exact IsPreconnected.union'
    ⟨w, right_mem_segment ℝ x w, right_mem_segment ℝ y w⟩
    (convex_segment x w).isPreconnected (convex_segment y w).isPreconnected

private lemma global_linear_residual {S : Finset Space} (hS : S.Nonempty)
    {m : ℕ} {u : Fin m → Space} {B : Finset (Submodule ℝ Space)}
    (hB : ∀ L ∈ B, finrank ℝ L ≤ 1) (hBot : ⊥ ∈ B)
    (hw : ∀ f ∈ genericNormals B, FaceWidths S u f)
    (hs : ∀ f : Space, f ≠ 0 →
      CentrallySymmetric (exposedFace (convexHull ℝ (S : Set Space)) f)) :
    ∃ c : Space, ∀ g : Space, support S hS g = ⟪g, c⟫ + ∑ i, |⟪g, u i⟫| := by
  let F := fun g : Space => support S hS g - ∑ i, |⟪g, u i⟫|
  let V := genericNormals B
  have hV : IsOpen V := generic_open B
  have hconn : IsPreconnected V := generic_preconnected hB
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hconn
  have hlocal (f : V) :
      ∃ c : Space, F =ᶠ[𝓝 (f : Space)] (innerSL ℝ c) := by
    have hf : (f : Space) ≠ 0 := by
      intro he
      exact mem_genericNormals.mp f.property ⊥ hBot (by simp [he])
    obtain ⟨c, hc⟩ := locally_linear_residual hS (hw f f.property) (hs f hf)
    exact ⟨c, hc.trans (Eventually.of_forall fun g => real_inner_comm c g)⟩
  have hd : IsLocallyConstant (fun f : V => fderiv ℝ F (f : Space)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro f
    obtain ⟨c, hc⟩ := hlocal f
    have he := hc.eventuallyEq_nhds
    have hc' : fderiv ℝ F (f : Space) = innerSL ℝ c := hc.fderiv_eq.trans
      (innerSL ℝ c).fderiv
    have hsub := he.filter_mono
      ((continuous_subtype_val : Continuous ((↑) : V → Space)).continuousAt.tendsto)
    exact hsub.mono fun g hg => hg.fderiv_eq.trans ((innerSL ℝ c).fderiv.trans hc'.symm)
  have hdense : Dense V := generic_dense hB
  obtain ⟨f₀, hf₀⟩ := hdense.nonempty
  obtain ⟨c, hc⟩ := hlocal ⟨f₀, hf₀⟩
  have he := hV.eqOn_of_fderiv_eq hconn
    (fun f hf => by
      obtain ⟨d, hd⟩ := hlocal ⟨f, hf⟩
      exact ((innerSL ℝ d).differentiableAt.congr_of_eventuallyEq hd).differentiableWithinAt)
    (innerSL ℝ c).differentiable.differentiableOn (fun f hf => by
      calc
        fderiv ℝ F f = fderiv ℝ F f₀ := congrFun (hd.eq_const ⟨f₀, hf₀⟩) ⟨f, hf⟩
        _ = innerSL ℝ c := hc.fderiv_eq.trans (innerSL ℝ c).fderiv
        _ = fderiv ℝ (innerSL ℝ c) f := (innerSL ℝ c).fderiv.symm) hf₀ hc.eq_of_nhds
  have hEval (x : Space) : Continuous (fun v : Space => ⟪v, x⟫) :=
    Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
  have hF : Continuous F := by
    apply Continuous.sub
    · exact Continuous.finset_sup'_apply hS fun x _ => hEval x
    · exact continuous_finsetSum _ fun i _ => (hEval (u i)).abs
  have hall := (isClosed_eq hF (innerSL ℝ c).continuous).closure_subset_iff.mpr he
  rw [hdense.closure_eq] at hall
  refine ⟨c, fun g => ?_⟩
  have h := hall (mem_univ g)
  change support S hS g - ∑ i, |⟪g, u i⟫| = ⟪c, g⟫ at h
  rw [real_inner_comm g c] at h
  linarith

private lemma mem_hull_iff {S : Finset Space} (hS : S.Nonempty) (x : Space) :
    x ∈ convexHull ℝ (S : Set Space) ↔ ∀ f : Space, ⟪f, x⟫ ≤ support S hS f := by
  constructor
  · intro hx f
    exact hull_inner_le (fun _ hy => le_support hS hy) x hx
  · intro hx
    by_contra hn
    obtain ⟨g, r, hleft, hright⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (S : Set Space)) (S.finite_toSet.isCompact_convexHull ℝ).isClosed hn
    let f := (InnerProductSpace.toDual ℝ Space).symm g
    have hf (w : Space) : ⟪f, w⟫ = g w := InnerProductSpace.toDual_symm_apply
    have hle : support S hS f ≤ r :=
      support_le hS fun y hy => hf y ▸ (hleft y (subset_convexHull ℝ _ hy)).le
    linarith [hx f, hf x]

private lemma zonotope_support {m : ℕ} (u : Fin m → Space) (x : Space) :
    (∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ ∑ i, t i • u i = x) ↔
      ∀ v : Space, ⟪v, x⟫ ≤ ∑ i, |⟪v, u i⟫| := by
  classical
  constructor
  · rintro ⟨t, ht, rfl⟩ v
    rw [inner_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right]
    calc
      _ ≤ |t i * ⟪v, u i⟫| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (ht i) (abs_nonneg ⟪v, u i⟫)
  · intro hx
    let B : Set (Fin m → ℝ) := Icc (-1) 1
    let f : (Fin m → ℝ) →ₗ[ℝ] Space :=
      ∑ i, (LinearMap.proj i).smulRight (u i)
    have hf (t : Fin m → ℝ) : f t = ∑ i, t i • u i := by simp [f]
    suffices h : x ∈ f '' B by
      obtain ⟨t, ht, he⟩ := h
      exact ⟨t, fun i => abs_le.mpr ⟨ht.1 i, ht.2 i⟩, (hf t).symm.trans he⟩
    by_contra hn
    obtain ⟨g, c, hg, gc⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (-1) 1).linear_image f)
      ((isCompact_Icc.image f.continuous_of_finiteDimensional).isClosed) hn
    let v := (InnerProductSpace.toDual ℝ Space).symm g
    have hvg (w : Space) : ⟪v, w⟫ = g w := InnerProductSpace.toDual_symm_apply
    let t (i : Fin m) : ℝ := if 0 ≤ ⟪v, u i⟫ then 1 else -1
    have ht : t ∈ B := by
      constructor <;> intro i <;> dsimp [t] <;> split_ifs <;> norm_num
    have hform : g (f t) = ∑ i, |⟪v, u i⟫| := by
      rw [← hvg (f t), hf, inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right]
      by_cases hi : 0 ≤ ⟪v, u i⟫
      · simp [t, hi, abs_of_nonneg hi]
      · simp [t, hi, abs_of_neg (lt_of_not_ge hi)]
    have hc := hg (f t) ⟨t, ht, rfl⟩
    rw [hform] at hc
    have hh := hx v
    rw [hvg x] at hh
    linarith

private lemma zonotope_of_face_widths {S : Finset Space} {m : ℕ} {u : Fin m → Space}
    (hi : (interior (convexHull ℝ (S : Set Space))).Nonempty)
    (hs : ∀ f : Space, f ≠ 0 →
      CentrallySymmetric (exposedFace (convexHull ℝ (S : Set Space)) f))
    {B : Finset (Submodule ℝ Space)} (hB : ∀ L ∈ B, finrank ℝ L ≤ 1) (hBot : ⊥ ∈ B)
    (hw : ∀ f ∈ genericNormals B, FaceWidths S u f) :
    ∃ c : Space, Submodule.span ℝ (range u) = ⊤ ∧
      convexHull ℝ (S : Set Space) =
        {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x} := by
  have hS : S.Nonempty := Finset.coe_nonempty.mp
    (convexHull_nonempty_iff.mp (hi.mono interior_subset))
  obtain ⟨c, hc⟩ := global_linear_residual hS hB hBot hw hs
  let Z : Set Space := {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ ∑ i, t i • u i = x}
  have he : convexHull ℝ (S : Set Space) = c +ᵥ Z := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change x ∈ convexHull ℝ (S : Set Space) ↔ -c + x ∈ Z
    rw [mem_hull_iff hS]
    change _ ↔ ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ ∑ i, t i • u i = -c + x
    rw [zonotope_support]
    simp only [hc, inner_add_right, inner_neg_right]
    exact ⟨fun h f => by linarith [h f], fun h f => by linarith [h f]⟩
  let L := Submodule.span ℝ (range u)
  have hZL : Z ⊆ (L : Set Space) := by
    rintro x ⟨t, _, rfl⟩
    exact L.sum_mem fun i _ => L.smul_mem _ (Submodule.subset_span (mem_range_self i))
  refine ⟨c, L.eq_top_of_nonempty_interior' ?_, ?_⟩
  · rw [he, interior_vadd] at hi
    obtain ⟨x, y, hy, _⟩ := hi
    exact ⟨y, interior_mono hZL hy⟩
  · rw [he]
    ext x
    constructor
    · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- The contact and packing conditions on an exposed facet at points with a
unique supporting normal. -/
private def FaceContacts (P : Set Space) (b : Basis (Fin 3) ℝ Space) : Prop :=
  ∀ (f x : Space), f ≠ 0 → x ∈ exposedFace P f → UniqueNormal P f x →
    (∃ v ∈ lattice b, x - v ∈ exposedFace P (-f)) ∧
    ∀ v ∈ lattice b, v ≠ 0 → x - v ∉ exposedFace P f

/-- The equality case of Brunn–Minkowski for a polytope and its reflection.
If its half-difference body has no greater volume, the polytope is centrally symmetric. -/
def H1 : Prop :=
  ∀ S : Finset Space, let P := convexHull ℝ (S : Set Space)
    (interior P).Nonempty → volume ((1 / 2 : ℝ) • (P - P)) ≤ volume P →
    CentrallySymmetric P

/-- Venkov's facet-symmetry step. Opposite contacts and the packing of
parallel translates force centrally symmetric facets of a centrally
symmetric polytope. -/
def H2 : Prop :=
  ∀ (S : Finset Space) (b : Basis (Fin 3) ℝ Space),
    let P := convexHull ℝ (S : Set Space)
    (interior P).Nonempty → CentrallySymmetric P → FaceContacts P b →
    ∀ f : Space, f ≠ 0 → CentrallySymmetric (exposedFace P f)

/-- The zone step for a polytope with centrally symmetric proper exposed
faces. Outside finitely many lines containing the facet normals, a common
list of segments accounts for the widths of the exposed vertices and edges. -/
def H3 : Prop :=
  ∀ S : Finset Space,
    (interior (convexHull ℝ (S : Set Space))).Nonempty →
    (∀ f : Space, f ≠ 0 → CentrallySymmetric (exposedFace (convexHull ℝ (S : Set Space)) f)) →
    ∃ (m : ℕ) (u : Fin m → Space) (B : Finset (Submodule ℝ Space)),
      ⊥ ∈ B ∧ (∀ L ∈ B, finrank ℝ L ≤ 1) ∧
      ∀ f : Space, (∀ L ∈ B, f ∉ L) → FaceWidths S u f

theorem main : H1 → H2 → H3 → OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H2 := by
  intro hvolume hfacets hzones P hP
  obtain ⟨⟨S, hS⟩, hi, b, ht⟩ := hP
  subst P
  have hc := S.finite_toSet.isCompact_convexHull ℝ
  have hp := convex_convexHull ℝ (S : Set Space)
  have hcP := hvolume S hi (difference_volume_le hc hp hi ht)
  have hfaces := hfacets S b hi hcP (fun _ _ hf hx hn =>
    lattice_face_contacts hc hp hi ht hf hx hn)
  obtain ⟨m, u, B, hBot, hB, hu⟩ := hzones S hi hfaces
  have hw : ∀ f ∈ genericNormals B, FaceWidths S u f :=
    fun f hf => hu f (mem_genericNormals.mp hf)
  obtain ⟨c, hspan, he⟩ := zonotope_of_face_widths hi hfaces hB hBot hw
  exact ⟨m, c, u, hspan, he⟩

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1_H2_R1
