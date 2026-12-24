import OMAStatements.S_mo_230655

-- Problem: mo-230655
-- Credit: @apullin
-- The varying torus construction is the flat case of the construction in
-- Teng Fei, Generalized Calabi-Gray Geometry and Heterotic Superstrings,
-- arXiv:1807.08737v2, Section 3. All charts and transitions are checked below.

namespace MO230655

open Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

section Glue

variable {A : Type*} [TopologicalSpace A] (g : OpenPartialHomeomorph A A)

private def glueRel (a b : Σ _ : Bool, A) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨
  (a.1 ≠ b.1 ∧ a.2 ∈ g.source ∧ g a.2 = b.2)

variable (hg : g.symm = g)

private def glueSetoid : Setoid (Σ _ : Bool, A) where
  r := glueRel g
  iseqv := by
    have hst : g.source = g.target := by
      simpa only [OpenPartialHomeomorph.symm_source] using
        (congrArg (fun e : OpenPartialHomeomorph A A ↦ e.source) hg).symm
    have hgg {x : A} (hx : x ∈ g.source) : g (g x) = x := by
      simpa only [hg] using g.left_inv hx
    refine ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ (⟨hij,rfl⟩ | ⟨hij,hx,rfl⟩)
      · exact Or.inl ⟨hij.symm, rfl⟩
      · exact Or.inr ⟨Ne.symm hij, hst.symm ▸ g.map_source hx, hgg hx⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ (⟨rfl,rfl⟩ | ⟨hij,hx,rfl⟩) (⟨rfl,rfl⟩ | ⟨hjk,hy,rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hjk, hy, rfl⟩
      · exact Or.inr ⟨hij, hx, rfl⟩
      · exact Or.inl ⟨by cases i <;> cases j <;> cases k <;> simp_all, (hgg hx).symm⟩

private abbrev Glue := Quotient (glueSetoid g hg)

private def incl (i : Bool) (x : A) : Glue g hg := Quotient.mk _ ⟨i,x⟩

private theorem incl_eq_iff (i j : Bool) (x y : A) :
    incl g hg i x = incl g hg j y ↔
      (i = j ∧ x = y) ∨ (i ≠ j ∧ x ∈ g.source ∧ g x = y) :=
  ⟨Quotient.exact, fun h ↦ @Quotient.sound _ (glueSetoid g hg) ⟨i,x⟩ ⟨j,y⟩ h⟩

private theorem incl_injective (i : Bool) : Function.Injective (incl g hg i) := by
  intro x y h
  simpa using (incl_eq_iff g hg i i x y).mp h

private theorem incl_cover (p : Glue g hg) : ∃ (i : Bool) (x : A), incl g hg i x = p := by
  obtain ⟨⟨i,x⟩,rfl⟩ := Quotient.mk_surjective p
  exact ⟨i,x,rfl⟩

private theorem incl_continuous (i : Bool) : Continuous (incl g hg i) :=
  continuous_quotient_mk'.comp (continuous_sigmaMk (i := i))

private theorem glue_isOpen (s : Set (Glue g hg)) :
    IsOpen s ↔ ∀ i, IsOpen (incl g hg i ⁻¹' s) := by
  rw [← isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage, isOpen_sigma_iff]
  rfl

private theorem incl_open (i : Bool) : IsOpenMap (incl g hg i) := by
  intro u hu
  rw [glue_isOpen]
  intro j
  by_cases h : j = i
  · subst j
    simpa only [preimage_image_eq _ (incl_injective g hg i)] using hu
  · have heq : incl g hg j ⁻¹' (incl g hg i '' u) = g.source ∩ g ⁻¹' u := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨_, hx, rfl⟩ := ((incl_eq_iff g hg j i x y).mp he.symm).resolve_left
          (fun H ↦ h H.1)
        exact ⟨hx,hy⟩
      · rintro ⟨hx,hy⟩
        exact ⟨g x, hy, ((incl_eq_iff g hg j i x (g x)).mpr (Or.inr ⟨h,hx,rfl⟩)).symm⟩
    rw [heq]
    exact g.continuousOn.isOpen_inter_preimage g.open_source hu

private theorem incl_embedding (i : Bool) : IsOpenEmbedding (incl g hg i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (incl_continuous g hg i)
    (incl_injective g hg i) (incl_open g hg i)

private theorem glue_quotient_open : IsOpenMap (Quotient.mk (glueSetoid g hg)) := by
    intro u hu
    have h : u = ⋃ i : Bool, Sigma.mk (β := fun _ : Bool ↦ A) i '' (Sigma.mk (β := fun _ : Bool ↦ A) i ⁻¹' u) := by
      ext ⟨i,x⟩
      simp only [mem_iUnion, mem_image, mem_preimage]
      constructor
      · intro hx
        exact ⟨i,x,hx,rfl⟩
      · rintro ⟨j,y,hy,e⟩
        simpa only [e] using hy
    rw [congrArg (fun s ↦ Quotient.mk (glueSetoid g hg) '' s) h, image_iUnion]
    refine isOpen_iUnion fun i ↦ ?_
    rw [image_image]
    exact incl_open g hg i _ (isOpen_sigma_iff.mp hu i)

private theorem glue_secondCountable [SecondCountableTopology A] :
    SecondCountableTopology (Glue g hg) :=
  isQuotientMap_quotient_mk'.secondCountableTopology (glue_quotient_open g hg)

private theorem glue_t2 [T2Space A]
    (hc : IsClosed {p : A × A | p.1 ∈ g.source ∧ g p.1 = p.2}) : T2Space (Glue g hg) := by
  have hq : IsOpenQuotientMap (Quotient.mk (glueSetoid g hg)) :=
    ⟨Quotient.mk_surjective, continuous_quotient_mk', glue_quotient_open g hg⟩
  apply (t2Space_iff_of_isOpenQuotientMap hq).2
  let e (q : (Σ _ : Bool, A) × (Σ _ : Bool, A)) :=
    ((q.1.1,q.2.1),(q.1.2,q.2.2))
  have c1 : Continuous (fun q : Σ _ : Bool, A ↦ q.1) := continuous_sigma (fun _ ↦ continuous_const)
  have c2 : Continuous (fun q : Σ _ : Bool, A ↦ q.2) := continuous_sigma (fun _ ↦ continuous_id)
  have ce : Continuous e := ((c1.comp continuous_fst).prodMk (c1.comp continuous_snd)).prodMk
    ((c2.comp continuous_fst).prodMk (c2.comp continuous_snd))
  have he : {q : (Σ _ : Bool, A) × (Σ _ : Bool, A) |
      Quotient.mk (glueSetoid g hg) q.1 = Quotient.mk (glueSetoid g hg) q.2} =
      e ⁻¹' ({q : Bool × Bool | q.1 = q.2} ×ˢ diagonal A ∪
        {q : Bool × Bool | q.1 ≠ q.2} ×ˢ {p : A × A | p.1 ∈ g.source ∧ g p.1 = p.2}) := by
    ext ⟨⟨i,x⟩,⟨j,y⟩⟩
    exact incl_eq_iff g hg i j x y
  rw [he]
  exact (((isClosed_discrete _).prod isClosed_diagonal).union
    ((isClosed_discrete _).prod hc)).preimage ce

end Glue

section Base

-- Two copies of the affine curve, glued by (z,y) ↦ (1/z,y/z⁴).
private abbrev Curve := {p : ℂ × ℂ // p.2 ^ 2 = 1 + p.1 ^ 8}

private def zc (p : Curve) : ℂ := p.val.1
private def yc (p : Curve) : ℂ := p.val.2

private theorem eq_curve (p : Curve) : yc p ^ 2 = 1 + zc p ^ 8 := p.property

private theorem continuous_zc : Continuous zc := continuous_fst.comp continuous_subtype_val
private theorem continuous_yc : Continuous yc := continuous_snd.comp continuous_subtype_val

private def origin : Curve := ⟨(0,1), by norm_num⟩

private theorem zc_origin : zc origin = 0 := rfl

private instance : Nonempty Curve := ⟨origin⟩

private theorem curve_closed : IsClosed {p : ℂ × ℂ | p.2 ^ 2 = 1 + p.1 ^ 8} :=
  isClosed_eq (by fun_prop) (by fun_prop)

private theorem yc_le {p : Curve} {r : ℝ} (hr : 0 ≤ r) (hp : ‖zc p‖ ≤ r) :
    ‖yc p‖ ≤ 1 + r ^ 8 := by
  have h : ‖yc p‖ ^ 2 ≤ 1 + r ^ 8 := calc
    ‖yc p‖ ^ 2 = ‖yc p ^ 2‖ := (norm_pow _ _).symm
    _ = ‖(1 : ℂ) + zc p ^ 8‖ := by rw [eq_curve]
    _ ≤ 1 + r ^ 8 := by
      simpa using (norm_add_le (1 : ℂ) (zc p ^ 8)).trans
        (by simpa [norm_pow] using add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hp 8) 1)
  have hp8 : 0 ≤ r ^ 8 := by positivity
  by_contra! hn
  have h1 : 1 < ‖yc p‖ := by linarith
  nlinarith [mul_pos (sub_pos.mpr h1) (lt_of_lt_of_le zero_lt_one h1.le)]

private theorem zc_proper : IsProperMap zc := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_zc, ?_⟩
  intro s hs
  obtain ⟨r,hr⟩ := hs.isBounded.subset_closedBall (0 : ℂ)
  let K := s ×ˢ Metric.closedBall (0 : ℂ) (1 + max r 0 ^ 8)
  have hK : IsCompact K := hs.prod (isCompact_closedBall _ _)
  let S := {p : ℂ × ℂ | p.2 ^ 2 = 1 + p.1 ^ 8} ∩ Prod.fst ⁻¹' s
  have hS : IsCompact S := hK.of_isClosed_subset
    (curve_closed.inter (hs.isClosed.preimage continuous_fst)) (by
      rintro ⟨a,b⟩ ⟨h, ha⟩
      have hnorm : ‖a‖ ≤ max r 0 := (by simpa [Metric.mem_closedBall, dist_zero_right] using hr ha : ‖a‖ ≤ r).trans
        (le_max_left _ _)
      exact ⟨ha, by simpa [Metric.mem_closedBall, dist_zero_right, yc] using
        (yc_le (p := ⟨(a,b),h⟩) (le_max_right r 0) hnorm)⟩)
  exact Subtype.isCompact_iff.mpr (by
    have he : Subtype.val '' (zc ⁻¹' s) = S := by
      ext ⟨a,b⟩
      constructor
      · rintro ⟨p,h,hp⟩
        rw [← hp]
        exact ⟨p.property,h⟩
      · rintro ⟨h1,h2⟩
        exact ⟨⟨(a,b),h1⟩,h2,rfl⟩
    rwa [he])

private theorem zc_open : IsOpenMap zc := by
  intro s hs
  obtain ⟨u, hu, h⟩ := isOpen_induced_iff.mp hs
  subst s
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨⟨⟨z,y⟩, hp⟩, hz, rfl⟩
  obtain ⟨U, hUz, V, hVy, hUV⟩ := mem_nhds_prod_iff.mp (hu.mem_nhds hz)
  obtain ⟨U', hUU, hU', hzU'⟩ := mem_nhds_iff.mp hUz
  obtain ⟨V', hVV, hV', hyV'⟩ := mem_nhds_iff.mp hVy
  let W : Set ℂ := U' ∩ (fun t : ℂ ↦ 1 + t ^ 8) ⁻¹' ((· ^ 2 : ℂ → ℂ) '' V')
  have hW : IsOpen W := hU'.inter
    (((Complex.isOpenQuotientMap_pow 2).isOpenMap _ hV').preimage (by fun_prop))
  have hzW : z ∈ W := ⟨hzU', y, hyV', hp⟩
  apply mem_of_superset (hW.mem_nhds hzW)
  rintro w ⟨hw, v, hv,hv'⟩
  exact ⟨⟨(w,v),hv'⟩, hUV ⟨hUU hw,hVV hv⟩, rfl⟩

private instance : ConnectedSpace Curve := by
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun s hs ↦ ?_⟩
  by_contra! h
  have univ_image (u : Set Curve) (hu : IsClopen u) (hne : u.Nonempty) : zc '' u = univ :=
    ((isClopen_iff.mp ⟨zc_proper.isClosedMap _ hu.1, zc_open _ hu.2⟩).resolve_left
      (hne.image zc).ne_empty)
  have h1 := univ_image s hs h.1
  have h2 := univ_image sᶜ hs.compl (nonempty_compl.mpr h.2)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 8) (by decide)
  obtain ⟨p, hp, he⟩ : a ∈ zc '' s := h1 ▸ mem_univ a
  obtain ⟨q, hq, he'⟩ : a ∈ zc '' sᶜ := h2 ▸ mem_univ a
  have hzero (x : Curve) (hx : zc x = a) : yc x = 0 := by
    have H := eq_curve x
    rw [hx, ha, add_neg_cancel] at H
    exact eq_zero_of_pow_eq_zero H
  have pq : p = q := by
    apply Subtype.ext
    exact Prod.ext (he.trans he'.symm) ((hzero p he).trans (hzero q he').symm)
  exact hq (pq ▸ hp)

private def flip (p : Curve) : Curve := by
  by_cases h : zc p = 0
  · exact p
  · refine ⟨((zc p)⁻¹, yc p / zc p ^ 4), ?_⟩
    change (yc p / zc p ^ 4) ^ 2 = 1 + (zc p)⁻¹ ^ 8
    rw [div_pow, eq_curve]
    field_simp
    ring

private theorem flip_data {p : Curve} (hp : zc p ≠ 0) :
    zc (flip p) = (zc p)⁻¹ ∧ yc (flip p) = yc p / zc p ^ 4 := by
  rw [flip, dif_neg hp]
  exact ⟨rfl,rfl⟩

private theorem flip_cont : ContinuousOn flip {p | zc p ≠ 0} := by
  have h1 : ContinuousOn (fun p ↦ (zc p)⁻¹) {p | zc p ≠ 0} :=
    continuous_zc.continuousOn.inv₀ fun _ h ↦ h
  have h2 : ContinuousOn (fun p ↦ yc p / zc p ^ 4) {p | zc p ≠ 0} :=
    continuous_yc.continuousOn.div (continuous_zc.continuousOn.pow 4) fun _ h ↦ pow_ne_zero _ h
  rw [continuousOn_iff_continuous_domRestrict]
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous ({p | zc p ≠ 0}.domRestrict (fun p ↦ (flip p).val))
  apply continuousOn_iff_continuous_domRestrict.mp
  refine (h1.prodMk h2).congr ?_
  exact fun p hp ↦ Prod.ext (flip_data hp).1 (flip_data hp).2

private theorem flip_mem {p : Curve} (hp : zc p ≠ 0) : zc (flip p) ≠ 0 :=
  (flip_data hp).1 ▸ inv_ne_zero hp

private theorem flip_flip {p : Curve} (hp : zc p ≠ 0) : flip (flip p) = p := by
  obtain ⟨h1,h2⟩ := flip_data hp
  obtain ⟨h3,h4⟩ := flip_data (flip_mem hp)
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change zc (flip (flip p)) = zc p
    rw [h3,h1,inv_inv]
  · change yc (flip (flip p)) = yc p
    rw [h4,h2,h1]
    field_simp

private def flipHome : OpenPartialHomeomorph Curve Curve :=
  { toFun := flip
    invFun := flip
    source := {p | zc p ≠ 0}
    target := {p | zc p ≠ 0}
    map_source' := fun _ ↦ flip_mem
    map_target' := fun _ ↦ flip_mem
    left_inv' := fun _ ↦ flip_flip
    right_inv' := fun _ ↦ flip_flip
    open_source := isOpen_ne_fun continuous_zc continuous_const
    open_target := isOpen_ne_fun continuous_zc continuous_const
    continuousOn_toFun := flip_cont
    continuousOn_invFun := flip_cont }

private theorem flipHome_symm : flipHome.symm = flipHome := rfl

private theorem flip_graph_closed :
    IsClosed {p : Curve × Curve | p.1 ∈ flipHome.source ∧ flipHome p.1 = p.2} := by
  have he : {p : Curve × Curve | p.1 ∈ flipHome.source ∧ flipHome p.1 = p.2} =
      {p : Curve × Curve | zc p.1 * zc p.2 = 1} ∩
      {p : Curve × Curve | yc p.2 * zc p.1 ^ 4 = yc p.1} := by
    ext ⟨p,q⟩
    constructor
    · rintro ⟨hp,hq⟩
      change flip p = q at hq
      subst q
      change zc p ≠ 0 at hp
      change zc p * zc (flip p) = 1 ∧ yc (flip p) * zc p ^ 4 = yc p
      rw [(flip_data hp).1, (flip_data hp).2]
      exact ⟨mul_inv_cancel₀ hp, div_mul_cancel₀ _ (pow_ne_zero _ hp)⟩
    · rintro ⟨h1,h2⟩
      change zc p * zc q = 1 at h1
      change yc q * zc p ^ 4 = yc p at h2
      have hp : zc p ≠ 0 := by intro h; simp [h] at h1
      refine ⟨hp, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change zc (flip p) = zc q
        rw [(flip_data hp).1]
        exact (eq_inv_of_mul_eq_one_right h1).symm
      · change yc (flip p) = yc q
        rw [(flip_data hp).2, div_eq_iff (pow_ne_zero _ hp)]
        exact h2.symm
  rw [he]
  exact (isClosed_eq ((continuous_zc.comp continuous_fst).mul
    (continuous_zc.comp continuous_snd)) continuous_const).inter
    (isClosed_eq ((continuous_yc.comp continuous_snd).mul
      ((continuous_zc.comp continuous_fst).pow 4)) (continuous_yc.comp continuous_fst))

private abbrev Base := Glue flipHome flipHome_symm
private def j (i : Bool) : Curve → Base := incl flipHome flipHome_symm i

private theorem j_eq_iff (i k : Bool) (p q : Curve) : j i p = j k q ↔
    (i = k ∧ p = q) ∨ (i ≠ k ∧ zc p ≠ 0 ∧ flip p = q) :=
  incl_eq_iff flipHome flipHome_symm i k p q

private theorem j_cover : ∀ b : Base, ∃ i p, j i p = b :=
  incl_cover flipHome flipHome_symm

private theorem j_openEmbedding (i : Bool) : IsOpenEmbedding (j i) :=
  incl_embedding flipHome flipHome_symm i

private instance : T2Space Base := glue_t2 flipHome flipHome_symm flip_graph_closed
private instance : SecondCountableTopology Base := glue_secondCountable flipHome flipHome_symm

private instance : CompactSpace Base := by
  let K : Set Curve := zc ⁻¹' Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := zc_proper.isCompact_preimage (isCompact_closedBall _ _)
  refine ⟨?_⟩
  have hcov : (j false '' K ∪ j true '' K) = univ := by
    apply eq_univ_of_forall
    intro b
    obtain ⟨i,p,rfl⟩ := j_cover b
    by_cases h : ‖zc p‖ ≤ 1
    · have hp : p ∈ K := by simpa [K,Metric.mem_closedBall,dist_zero_right] using h
      cases i
      · exact Or.inl ⟨p,hp,rfl⟩
      · exact Or.inr ⟨p,hp,rfl⟩
    · have hz : zc p ≠ 0 := by intro e; simp [e] at h
      have hflip : flip p ∈ K := by
        change dist (zc (flip p)) 0 ≤ 1
        rw [dist_zero_right,(flip_data hz).1,norm_inv]
        exact inv_le_one_of_one_le₀ ((not_le.mp h).le)
      have hj : j (!i) (flip p) = j i p :=
        ((j_eq_iff i (!i) p (flip p)).2 (Or.inr ⟨by cases i <;> decide,hz,rfl⟩)).symm
      cases i
      · exact Or.inr ⟨flip p,hflip,hj⟩
      · exact Or.inl ⟨flip p,hflip,hj⟩
  rw [← hcov]
  exact (hK.image (j_openEmbedding false).continuous).union (hK.image (j_openEmbedding true).continuous)

private instance : ConnectedSpace Base := by
  rw [connectedSpace_iff_univ]
  have hcov : range (j false) ∪ range (j true) = univ := by
    apply eq_univ_of_forall
    intro b
    obtain ⟨i,p,rfl⟩ := j_cover b
    cases i
    · exact Or.inl ⟨p,rfl⟩
    · exact Or.inr ⟨p,rfl⟩
  rw [← hcov]
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (1 : ℂ) ^ 8) (n := 2) (by decide)
  let p : Curve := ⟨(1,y),hy⟩
  have hp : zc p ≠ 0 := one_ne_zero
  have he := (j_eq_iff false true p (flip p)).2 (Or.inr ⟨by decide,hp,rfl⟩)
  exact (isConnected_range (j_openEmbedding false).continuous).union
    ⟨j false p, ⟨p,rfl⟩, ⟨flip p,he.symm⟩⟩
    (isConnected_range (j_openEmbedding true).continuous)

end Base
section CurveCharts

private theorem power_chart {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, x ∈ e.source ∧
      (e : ℂ → ℂ) = (· ^ n) ∧ AnalyticOnNhd ℂ e.symm e.target := by
  let f : ℂ → ℂ := (· ^ n)
  have ha : AnalyticAt ℂ f x := analyticAt_id.pow n
  have hd : deriv f x ≠ 0 := by
    have h := (hasDerivAt_id x).pow n
    change HasDerivAt f ((n : ℂ) * x ^ (n - 1) * 1) x at h
    rw [h.deriv]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hn)) (pow_ne_zero _ hx)) one_ne_zero
  let d := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := d.toOpenPartialHomeomorph f
  have he0 : x ∈ e.source := d.mem_toOpenPartialHomeomorph_source
  let U : Set ℂ := {y | AnalyticAt ℂ e.symm y}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h ↦ h.eventually_analyticAt
  have he1 : f x ∈ U := ha.analyticAt_localInverse hd
  let e' := e.restrOpen (f ⁻¹' U) (hU.preimage (continuous_id.pow n))
  refine ⟨e',⟨he0,he1⟩,rfl,?_⟩
  intro y hy
  obtain ⟨hy,hy'⟩ : y ∈ e.target ∧ f (e.symm y) ∈ U := hy
  have hy'' : f (e.symm y) = y := e.right_inv hy
  exact hy'' ▸ hy'

private abbrev EqCurve (f g : ℂ → ℂ) := {p : ℂ × ℂ // g p.2 = f p.1}

private def graphInv (f g : ℂ → ℂ) (p₀ : EqCurve f g) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = g) (t : ℂ) : EqCurve f g :=
  if ht : f t ∈ e.target then
    ⟨(t,e.symm (f t)), by rw [← he]; exact e.right_inv ht⟩
  else p₀

private def graphChart (f g : ℂ → ℂ) (hf : Continuous f)
    (p₀ : EqCurve f g) (e : OpenPartialHomeomorph ℂ ℂ) (he : (e : ℂ → ℂ) = g) :
    OpenPartialHomeomorph (EqCurve f g) ℂ where
  toFun p := p.val.1
  invFun := graphInv f g p₀ e he
  source := {p | p.val.2 ∈ e.source}
  target := f ⁻¹' e.target
  map_source' := by
    intro p hp
    change f p.val.1 ∈ e.target
    have eq := congrFun he p.val.2
    rw [← p.property, ← eq]
    exact e.map_source hp
  map_target' := by
    intro t ht
    change f t ∈ e.target at ht
    change (graphInv f g p₀ e he t).val.2 ∈ e.source
    rw [graphInv, dif_pos ht]
    exact e.map_target ht
  left_inv' := by
    intro p hp
    have hp' := e.map_source hp
    have eq := congrFun he p.val.2
    rw [eq, p.property] at hp'
    change graphInv f g p₀ e he p.val.1 = p
    rw [graphInv, dif_pos hp']
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change e.symm (f p.val.1) = p.val.2
    have eq := congrFun he p.val.2
    rw [← p.property, ← eq]
    exact e.left_inv hp
  right_inv' := by
    intro t ht
    change f t ∈ e.target at ht
    change (graphInv f g p₀ e he t).val.1 = t
    rw [graphInv, dif_pos ht]
  open_source := e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := e.open_target.preimage hf
  continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous ((f ⁻¹' e.target).domRestrict (fun t ↦ (graphInv f g p₀ e he t).val))
    apply continuousOn_iff_continuous_domRestrict.mp
    apply (continuousOn_id.prodMk (e.continuousOn_symm.comp hf.continuousOn (mapsTo_preimage _ _))).congr
    intro t ht
    have : f t ∈ e.target := ht
    simp [graphInv, this]

private theorem graphChart_analytic (f g : ℂ → ℂ) (hf : Continuous f)
    (hfa : ∀ t, AnalyticAt ℂ f t) (p₀ : EqCurve f g) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = g) (ha : AnalyticOnNhd ℂ e.symm e.target) :
    AnalyticOnNhd ℂ (fun t ↦ (graphChart f g hf p₀ e he).symm t |>.val) (f ⁻¹' e.target) := by
  intro t ht
  have h : AnalyticAt ℂ (fun t ↦ (t,e.symm (f t))) t :=
    analyticAt_id.prod ((ha _ ht).comp (hfa t))
  apply h.congr
  filter_upwards [(e.open_target.preimage hf).mem_nhds ht] with z hz
  change f z ∈ e.target at hz
  change (z, e.symm (f z)) = (graphInv f g p₀ e he z).val
  rw [graphInv, dif_pos hz]

private def swapCurve : Curve ≃ₜ EqCurve (fun t ↦ t ^ 2 - 1) (· ^ 8) where
  toFun p := ⟨(yc p, zc p), by linear_combination -(eq_curve p)⟩
  invFun p := ⟨(p.val.2, p.val.1), by
    have hp := p.property
    change p.val.2 ^ 8 = p.val.1 ^ 2 - 1 at hp
    change p.val.1 ^ 2 = 1 + p.val.2 ^ 8
    linear_combination -hp⟩
  left_inv p := by rfl
  right_inv p := by rfl
  continuous_toFun := IsInducing.subtypeVal.continuous_iff.mpr
    (continuous_yc.prodMk continuous_zc)
  continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val))

private structure CurveLocal where
  e : OpenPartialHomeomorph Curve ℂ
  mode : Bool
  coord (p : Curve) : e p = if mode then yc p else zc p
  analytic_inv : AnalyticOnNhd ℂ (fun t ↦ (e.symm t).val) e.target
  regular (p : Curve) : p ∈ e.source → if mode then zc p ≠ 0 else yc p ≠ 0

private theorem exists_curveLocal (p : Curve) : ∃ c : CurveLocal, p ∈ c.e.source := by
  by_cases hy : yc p = 0
  · have hz : zc p ≠ 0 := by
      intro hz
      have h := eq_curve p
      simp [hy,hz] at h
    obtain ⟨e, hp, he, ha⟩ := power_chart (n := 8) (by decide) hz
    let e' := e.restrOpen {z | z ≠ 0} isOpen_compl_singleton
    have ha' : AnalyticOnNhd ℂ e'.symm e'.target := fun t ht ↦ ha t ht.1
    have hp' : zc p ∈ e'.source := ⟨hp,hz⟩
    let f : ℂ → ℂ := fun t ↦ t ^ 2 - 1
    have hf : Continuous f := by fun_prop
    have hfa (t : ℂ) : AnalyticAt ℂ f t := (analyticAt_id.pow 2).sub analyticAt_const
    let d := graphChart f (· ^ 8) hf (swapCurve p) e' he
    let c := swapCurve.toOpenPartialHomeomorph.trans d
    refine ⟨⟨c,true,?_ ,?_,?_⟩,?_⟩
    · intro q
      change yc q = (if true then yc q else zc q)
      simp
    · intro t ht
      have hd : t ∈ d.target := ht.1
      have h := graphChart_analytic f (· ^ 8) hf hfa (swapCurve p) e' he ha' t hd
      exact (analyticAt_snd.comp h).prod (analyticAt_fst.comp h)
    · intro q hq
      exact hq.2.2
    · exact ⟨mem_univ _,hp'⟩
  · obtain ⟨e, hp, he, ha⟩ := power_chart (n := 2) (by decide) hy
    let e' := e.restrOpen {y | y ≠ 0} isOpen_compl_singleton
    have ha' : AnalyticOnNhd ℂ e'.symm e'.target := fun t ht ↦ ha t ht.1
    let f : ℂ → ℂ := fun t ↦ 1 + t ^ 8
    have hf : Continuous f := by fun_prop
    have hfa (t : ℂ) : AnalyticAt ℂ f t := analyticAt_const.add (analyticAt_id.pow 8)
    let d := graphChart f (· ^ 2) hf p e' he
    exact ⟨⟨d,false,fun _ ↦ by simp [d, graphChart, zc],graphChart_analytic f (· ^ 2) hf hfa p e' he ha',
      fun _ h ↦ h.2⟩,⟨hp,hy⟩⟩

private def clocal (p : Curve) : CurveLocal := (exists_curveLocal p).choose

private theorem mem_clocal (p : Curve) : p ∈ (clocal p).e.source :=
  (exists_curveLocal p).choose_spec

private def CurveLocal.Z (c : CurveLocal) (t : ℂ) : ℂ := zc (c.e.symm t)
private def CurveLocal.Y (c : CurveLocal) (t : ℂ) : ℂ := yc (c.e.symm t)

private theorem CurveLocal.analytic_Z (c : CurveLocal) : AnalyticOnNhd ℂ c.Z c.e.target :=
  fun t ht ↦ analyticAt_fst.comp (c.analytic_inv t ht)
private theorem CurveLocal.analytic_Y (c : CurveLocal) : AnalyticOnNhd ℂ c.Y c.e.target :=
  fun t ht ↦ analyticAt_snd.comp (c.analytic_inv t ht)

private theorem CurveLocal.eq_pt (c : CurveLocal) (t : ℂ) : c.Y t ^ 2 = 1 + c.Z t ^ 8 :=
  eq_curve _

private theorem CurveLocal.diff_eq (c : CurveLocal) {t : ℂ} (ht : t ∈ c.e.target) :
    c.Y t * deriv c.Y t = 4 * c.Z t ^ 7 * deriv c.Z t := by
  have hlo := ((c.analytic_Y t ht).differentiableAt.hasDerivAt).pow 2
  have hhi := (hasDerivAt_const t (1 : ℂ)).add (((c.analytic_Z t ht).differentiableAt.hasDerivAt).pow 8)
  have he : (fun t ↦ c.Y t ^ 2) = (fun t ↦ 1 + c.Z t ^ 8) := funext c.eq_pt
  change HasDerivAt (fun t ↦ c.Y t ^ 2) _ _ at hlo
  rw [he] at hlo
  have H := hlo.unique hhi
  norm_num at H
  linear_combination H / 2

-- On a regular parameter this is dz/y. The polynomial expression also
-- applies at the branch points, where y is zero.
private def CurveLocal.form (c : CurveLocal) (t : ℂ) : ℂ :=
  c.Y t * deriv c.Z t - c.Z t * deriv c.Y t / 4

private theorem CurveLocal.analytic_form (c : CurveLocal) : AnalyticOnNhd ℂ c.form c.e.target :=
  (c.analytic_Y.mul c.analytic_Z.deriv).sub
    ((c.analytic_Z.mul c.analytic_Y.deriv).div analyticOnNhd_const fun _ _ ↦ by norm_num)

private theorem CurveLocal.form_ne_zero (c : CurveLocal) {t : ℂ} (ht : t ∈ c.e.target) :
    c.form t ≠ 0 := by
  have hco := c.coord (c.e.symm t)
  have reg := c.regular _ (c.e.map_target ht)
  have HE := c.diff_eq ht
  have HP := c.eq_pt t
  have hid : ∀ t ∈ c.e.target, (if c.mode then c.Y t else c.Z t) = t := by
    intro s hs
    exact (c.coord _).symm.trans (c.e.right_inv hs)
  unfold CurveLocal.form
  cases hm : c.mode
  · have hy0 : c.Y t ≠ 0 := by simpa [hm, CurveLocal.Z, CurveLocal.Y] using reg
    have hz' : deriv c.Z t = 1 := by
      have h : c.Z =ᶠ[𝓝 t] id := by
        filter_upwards [c.e.open_target.mem_nhds ht] with s hs
        simpa [hm] using hid s hs
      rw [h.deriv_eq, deriv_id]
    rw [hz', mul_one] at HE ⊢
    intro h
    have hh : c.Y t * (c.Y t - c.Z t * deriv c.Y t / 4) = 1 := by
      linear_combination HP - c.Z t / 4 * HE
    rw [h, mul_zero] at hh
    exact zero_ne_one hh
  · have hz0 : c.Z t ≠ 0 := by simpa [hm, CurveLocal.Z, CurveLocal.Y] using reg
    have hy' : deriv c.Y t = 1 := by
      have h : c.Y =ᶠ[𝓝 t] id := by
        filter_upwards [c.e.open_target.mem_nhds ht] with s hs
        simpa [hm] using hid s hs
      rw [h.deriv_eq, deriv_id]
    rw [hy',mul_one] at HE ⊢
    intro h
    have hh : (4 * c.Z t ^ 7) * (c.Y t * deriv c.Z t - c.Z t / 4) = 1 := by
      linear_combination HP - c.Y t * HE
    rw [h, mul_zero] at hh
    exact zero_ne_one hh

end CurveCharts
section Torus

private theorem lh_prod {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {f : A → B} {g : C → D}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  intro ⟨a,c⟩
  obtain ⟨e,he,ee⟩ := hf a
  obtain ⟨d,hd,ed⟩ := hg c
  exact ⟨e.prod d, ⟨he,hd⟩, by rw [ee,ed]; rfl⟩

private abbrev C1 := AddCircle (1 : ℝ)
private abbrev T4 := (C1 × C1) × (C1 × C1)
private abbrev V := ℂ × ℂ

private def cq : ℝ →+ C1 := QuotientAddGroup.mk' _

private def cq2 : ℂ →+ C1 × C1 :=
  (cq.comp Complex.reAddGroupHom).prod (cq.comp Complex.imAddGroupHom)

private def torq : V →+ T4 := (cq2.comp (AddMonoidHom.fst _ _)).prod (cq2.comp (AddMonoidHom.snd _ _))

private theorem cq_lh : IsLocalHomeomorph cq := AddCircle.isLocalHomeomorph_coe 1

private theorem cq2_lh : IsLocalHomeomorph cq2 :=
  (lh_prod cq_lh cq_lh).comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

private theorem torq_lh : IsLocalHomeomorph torq := lh_prod cq2_lh cq2_lh

private theorem torq_surj : Function.Surjective torq := by
  have hq : Function.Surjective cq := QuotientAddGroup.mk'_surjective _
  have hq2 : Function.Surjective cq2 :=
    (hq.prodMap hq).comp Complex.equivRealProdCLM.surjective
  exact hq2.prodMap hq2

-- A real trivialization of the varying lattice. For any fixed lattice
-- point, these coordinates are holomorphic in the complex base parameter.
private def lin0 (z : ℂ) (p : V) : V :=
  (p.1 + z * conj p.2, p.2 - z * conj p.1)

private def skew (p : V) : V := (conj p.2, -conj p.1)
private def skewInv (p : V) : V := (-conj p.2, conj p.1)

private def lat (i : Bool) (z : ℂ) (p : V) : V :=
  if i then lin0 (-z) (skew p) else lin0 z p

private theorem lat_true (z : ℂ) (p : V) :
    lat true z p = (conj p.2 + z * p.1, -conj p.1 + z * p.2) := by
  apply Prod.ext <;> simp [lat, lin0, skew, Complex.conj_conj, sub_eq_add_neg]

private theorem lat_false (z : ℂ) (p : V) : lat false z p = lin0 z p := rfl

private def den (z : ℂ) : ℂ := 1 + z * conj z

private theorem den_ne_zero (z : ℂ) : den z ≠ 0 := by
  have he : den z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by simp [den, Complex.mul_conj']
  rw [he]
  exact_mod_cast (ne_of_gt (by positivity : 0 < (1 + ‖z‖ ^ 2 : ℝ)))

private theorem conj_den (z : ℂ) : conj (den z) = den z := by
  simp [den, mul_comm]

private def linInv0 (z : ℂ) (p : V) : V :=
  ((p.1 - z * conj p.2) / den z, (p.2 + z * conj p.1) / den z)

private theorem linInv0_lin0 (z : ℂ) (p : V) : linInv0 z (lin0 z p) = p := by
  apply Prod.ext
  · change (p.1 + z * conj p.2 - z * conj (p.2 - z * conj p.1)) / den z = p.1
    rw [div_eq_iff (den_ne_zero z)]
    simp only [map_sub, map_mul, Complex.conj_conj, den]
    ring
  · change (p.2 - z * conj p.1 + z * conj (p.1 + z * conj p.2)) / den z = p.2
    rw [div_eq_iff (den_ne_zero z)]
    simp only [map_add, map_mul, Complex.conj_conj, den]
    ring

private theorem lin0_linInv0 (z : ℂ) (p : V) : lin0 z (linInv0 z p) = p := by
  apply Prod.ext
  · change (p.1 - z * conj p.2) / den z + z * conj ((p.2 + z * conj p.1) / den z) = p.1
    simp only [map_div₀, map_add, map_mul, Complex.conj_conj, conj_den]
    rw [mul_div_assoc', ← add_div, div_eq_iff (den_ne_zero z)]
    unfold den
    ring
  · change (p.2 + z * conj p.1) / den z - z * conj ((p.1 - z * conj p.2) / den z) = p.2
    simp only [map_div₀, map_sub, map_mul, Complex.conj_conj, conj_den]
    rw [mul_div_assoc', ← sub_div, div_eq_iff (den_ne_zero z)]
    unfold den
    ring

private def latInv (i : Bool) (z : ℂ) (p : V) : V :=
  if i then skewInv (linInv0 (-z) p) else linInv0 z p

private theorem latInv_lat (i : Bool) (z : ℂ) (p : V) : latInv i z (lat i z p) = p := by
  cases i
  · exact linInv0_lin0 z p
  · change skewInv (linInv0 (-z) (lin0 (-z) (skew p))) = p
    rw [linInv0_lin0]
    exact Prod.ext (by simp [skew,skewInv]) (by simp [skew,skewInv])

private theorem lat_latInv (i : Bool) (z : ℂ) (p : V) : lat i z (latInv i z p) = p := by
  cases i
  · exact lin0_linInv0 z p
  · change lin0 (-z) (skew (skewInv (linInv0 (-z) p))) = p
    have h (q : V) : skew (skewInv q) = q :=
      Prod.ext (by simp [skew,skewInv]) (by simp [skew,skewInv])
    rw [h,lin0_linInv0]

private theorem lat_add (i : Bool) (z : ℂ) (p q : V) :
    lat i z (p + q) = lat i z p + lat i z q := by
  cases i
  · rw [lat_false,lat_false,lat_false]
    apply Prod.ext <;> simp only [lin0,Prod.fst_add,Prod.snd_add,map_add,mul_add] <;> ring
  · rw [lat_true,lat_true,lat_true]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add] <;> ring

private theorem lat_flip {i k : Bool} (h : i ≠ k) {z : ℂ} (nz : z ≠ 0) (p : V) :
    lat k z⁻¹ p = z⁻¹ • lat i z p := by
  cases i <;> cases k <;> try simp at h
  · rw [lat_true,lat_false]
    apply Prod.ext <;> simp only [lin0, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring
  · rw [lat_false,lat_true]
    apply Prod.ext <;> simp only [lin0, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring

private theorem lat_analytic (i : Bool) (a : V) (z : ℂ) :
    AnalyticAt ℂ (fun z ↦ lat i z a) z := by
  cases i
  · simp only [lat_false, lin0]
    exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))
  · simp only [lat_true]
    exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))

private theorem latInv_cont (i : Bool) : Continuous (fun p : ℂ × V ↦ latInv i p.1 p.2) := by
  have hd : Continuous den := by unfold den; fun_prop
  have hf : Continuous (fun p : ℂ × V ↦ linInv0 p.1 p.2) := by
    unfold linInv0
    exact ((by fun_prop : Continuous fun p : ℂ × V ↦ p.2.1 - p.1 * conj p.2.2).div
      (hd.comp continuous_fst) (fun p ↦ den_ne_zero p.1)).prodMk
      ((by fun_prop : Continuous fun p : ℂ × V ↦ p.2.2 + p.1 * conj p.2.1).div
        (hd.comp continuous_fst) (fun p ↦ den_ne_zero p.1))
  cases i
  · exact hf
  · exact (by unfold skewInv; fun_prop : Continuous skewInv).comp <|
      hf.comp (continuous_fst.neg.prodMk continuous_snd)

private theorem lat_cont (i : Bool) : Continuous (fun p : ℂ × V ↦ lat i p.1 p.2) := by
  cases i
  · simp only [lat_false,lin0]
    fun_prop
  · simp only [lat_true]
    fun_prop

private def untwist (i : Bool) : Curve × V ≃ₜ Curve × V where
  toFun p := (p.1, latInv i (zc p.1) p.2)
  invFun p := (p.1, lat i (zc p.1) p.2)
  left_inv p := Prod.ext rfl (lat_latInv _ _ _)
  right_inv p := Prod.ext rfl (latInv_lat _ _ _)
  continuous_toFun :=
    continuous_fst.prodMk ((latInv_cont i).comp
      ((continuous_zc.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk ((lat_cont i).comp
      ((continuous_zc.comp continuous_fst).prodMk continuous_snd))

private abbrev M := Base × T4

private def liftChart (i : Bool) : Curve × V → M := Prod.map (j i) torq ∘ untwist i

private theorem liftChart_lh (i : Bool) : IsLocalHomeomorph (liftChart i) :=
  (lh_prod (j_openEmbedding i).isLocalHomeomorph torq_lh).comp (untwist i).isLocalHomeomorph

private theorem liftChart_cover (p : M) : ∃ i a, liftChart i a = p := by
  obtain ⟨i,c,hc⟩ := j_cover p.1
  obtain ⟨a,ha⟩ := torq_surj p.2
  refine ⟨i, (c,lat i (zc c) a), Prod.ext hc ?_⟩
  change torq (latInv i (zc c) (lat i (zc c) a)) = p.2
  rw [latInv_lat,ha]

private theorem fiber_eventually_const {X : Type*} [TopologicalSpace X]
    {a : X → V} {x : X} (ha : ContinuousAt a x) (h0 : ∀ᶠ y in 𝓝 x, torq (a y) = 0) :
    a =ᶠ[𝓝 x] fun _ ↦ a x := by
  obtain ⟨U,hU,hx,hi⟩ := torq_lh.isLocallyInjective (a x)
  filter_upwards [ha.eventually_mem (hU.mem_nhds hx),h0] with y hy hy'
  exact hi hy hx (hy'.trans h0.self_of_nhds.symm)

end Torus
section BaseChanges

private def changePt (i k : Bool) (c : CurveLocal) : ℂ → Curve :=
  if i = k then c.e.symm else fun t ↦ flip (c.e.symm t)

private def changeBase (i k : Bool) (c d : CurveLocal) (t : ℂ) : ℂ :=
  d.e (changePt i k c t)

private def changeZ (i k : Bool) (c : CurveLocal) : ℂ → ℂ :=
  if i = k then c.Z else fun t ↦ (c.Z t)⁻¹

private def changeY (i k : Bool) (c : CurveLocal) : ℂ → ℂ :=
  if i = k then c.Y else fun t ↦ c.Y t / c.Z t ^ 4

private def factor (i k : Bool) (c : CurveLocal) : ℂ → ℂ :=
  if i = k then fun _ ↦ 1 else fun t ↦ (c.Z t)⁻¹

private def sign (i : Bool) : ℂ := if i then -1 else 1
private def fieldCoef (i : Bool) (z : ℂ) : ℂ := if i then z else 1

private def BaseOverlap (i k : Bool) (c d : CurveLocal) (t : ℂ) : Prop :=
  t ∈ c.e.target ∧ (i ≠ k → c.Z t ≠ 0) ∧ changePt i k c t ∈ d.e.source

private theorem overlap_of_eq {i k : Bool} {c d : CurveLocal} {p q : Curve}
    (hp : p ∈ c.e.source) (hq : q ∈ d.e.source) (h : j i p = j k q) :
    BaseOverlap i k c d (c.e p) ∧ changePt i k c (c.e p) = q := by
  have hep := c.e.left_inv hp
  rcases (j_eq_iff i k p q).mp h with ⟨rfl,rfl⟩ | ⟨hne,hz,rfl⟩
  · refine ⟨⟨c.e.map_source hp, fun h ↦ (h rfl).elim, ?_⟩,?_⟩ <;>
      simp [changePt, hep, hq]
  · refine ⟨⟨c.e.map_source hp, fun _ ↦ ?_, ?_⟩,?_⟩
    · simpa only [CurveLocal.Z, hep] using hz
    · simpa only [changePt, if_neg hne, hep] using hq
    · simp only [changePt, if_neg hne, hep]

private theorem base_overlap_eventually {i k : Bool} {c d : CurveLocal} {t : ℂ}
    (h : BaseOverlap i k c d t) : ∀ᶠ s in 𝓝 t, BaseOverlap i k c d s := by
  have hct : ContinuousAt c.e.symm t := c.e.continuousOn_symm.continuousAt
    (c.e.open_target.mem_nhds h.1)
  have hcp : ContinuousAt (changePt i k c) t := by
    by_cases he : i = k
    · simpa only [changePt, if_pos he] using hct
    · have hc : ContinuousAt flip (c.e.symm t) := flip_cont.continuousAt
        (flipHome.open_source.mem_nhds (h.2.1 he))
      simpa only [changePt, if_neg he, Function.comp_def] using hc.comp hct
  have hnon : ∀ᶠ s in 𝓝 t, i ≠ k → c.Z s ≠ 0 := by
    by_cases he : i = k
    · exact Eventually.of_forall fun _ h ↦ (h he).elim
    · have ho := isOpen_compl_singleton (x := (0 : ℂ))
      have hZ := (c.analytic_Z t h.1).continuousAt
      exact (hZ.eventually_mem (ho.mem_nhds (h.2.1 he))).mono fun _ hs _ ↦ hs
  filter_upwards [c.e.open_target.mem_nhds h.1, hnon,
    hcp.eventually_mem (d.e.open_source.mem_nhds h.2.2)] with s h1 h2 h3
  exact ⟨h1,h2,h3⟩

private theorem base_change_vals {i k : Bool} {c d : CurveLocal} {t : ℂ}
    (h : BaseOverlap i k c d t) :
    d.Z (changeBase i k c d t) = changeZ i k c t ∧
    d.Y (changeBase i k c d t) = changeY i k c t := by
  have he := d.e.left_inv h.2.2
  change zc (d.e.symm (d.e (changePt i k c t))) = _ ∧
    yc (d.e.symm (d.e (changePt i k c t))) = _
  rw [he]
  by_cases hh : i = k
  · simp only [changePt,changeZ,changeY,if_pos hh,CurveLocal.Z,CurveLocal.Y,and_self]
  · simpa only [changePt,changeZ,changeY,if_neg hh,CurveLocal.Z,CurveLocal.Y] using
      (flip_data (p := c.e.symm t) (h.2.1 hh))

private theorem base_change_analytic {i k : Bool} {c d : CurveLocal} {t : ℂ}
    (h : BaseOverlap i k c d t) :
    AnalyticAt ℂ (changeBase i k c d) t ∧ AnalyticAt ℂ (changeZ i k c) t ∧
      AnalyticAt ℂ (factor i k c) t := by
  have hZ := c.analytic_Z t h.1
  have hY := c.analytic_Y t h.1
  have gZ : AnalyticAt ℂ (changeZ i k c) t := by
    by_cases he : i = k
    · simpa only [changeZ,if_pos he] using hZ
    · rw [changeZ,if_neg he]
      exact hZ.inv (h.2.1 he)
  have gY : AnalyticAt ℂ (changeY i k c) t := by
    by_cases he : i = k
    · simpa only [changeY,if_pos he] using hY
    · rw [changeY,if_neg he]
      exact hY.div (hZ.pow 4) (pow_ne_zero _ (h.2.1 he))
  refine ⟨?_,gZ,?_⟩
  · have heq : changeBase i k c d =ᶠ[𝓝 t]
        (if d.mode then changeY i k c else changeZ i k c) := by
      filter_upwards [base_overlap_eventually h] with s hs
      have hv := base_change_vals hs
      have hc := d.coord (changePt i k c s)
      have hq := d.e.left_inv hs.2.2
      have e1 : changeZ i k c s = zc (changePt i k c s) := by
        rw [← hv.1, CurveLocal.Z, changeBase, hq]
      have e2 : changeY i k c s = yc (changePt i k c s) := by
        rw [← hv.2, CurveLocal.Y, changeBase, hq]
      cases hm : d.mode <;> simpa [changeBase, hm, e1, e2] using hc
    apply AnalyticAt.congr _ heq.symm
    cases hh : d.mode
    · simpa [hh] using gZ
    · simpa [hh] using gY
  · by_cases he : i = k
    · simpa only [factor,if_pos he] using (analyticAt_const (v := (1 : ℂ)) (x := t))
    · rw [factor,if_neg he]
      exact hZ.inv (h.2.1 he)

private theorem flip_form (z y u v : ℂ) (hz : z ≠ 0)
    (h1 : y ^ 2 = 1 + z ^ 8) (h2 : y * v = 4 * z ^ 7 * u) :
    y / z ^ 4 * (-u / z ^ 2) - z⁻¹ * ((v * z ^ 4 - y * (4 * z ^ 3 * u)) / (z ^ 4) ^ 2) / 4
      = -(z ^ 2) * (y * u - z * v / 4) := by
  calc
    _ = -v / (4 * z ^ 5) := by field_simp; ring
    _ = -(4 * z ^ 7 * y * u - z ^ 8 * v) / (4 * z ^ 5) := by
      have hk : v = 4 * z ^ 7 * y * u - z ^ 8 * v := by
        linear_combination y * h2 - v * h1
      rw [← hk]
    _ = _ := by field_simp <;> ring

private theorem base_form_change {i k : Bool} {c d : CurveLocal} {t : ℂ}
    (h : BaseOverlap i k c d t) :
    (sign k * d.form (changeBase i k c d t)) *
      (deriv (changeBase i k c d) t * factor i k c t ^ 2) = sign i * c.form t := by
  let g := changeBase i k c d
  have ha := (base_change_analytic h).1.differentiableAt.hasDerivAt
  have ht : g t ∈ d.e.target := d.e.map_source h.2.2
  have hz := ((d.analytic_Z _ ht).differentiableAt.hasDerivAt.comp t ha).deriv
  have hy := ((d.analytic_Y _ ht).differentiableAt.hasDerivAt.comp t ha).deriv
  have eZ : d.Z ∘ g =ᶠ[𝓝 t] changeZ i k c := (base_overlap_eventually h).mono fun _ hs ↦
    (base_change_vals hs).1
  have eY : d.Y ∘ g =ᶠ[𝓝 t] changeY i k c := (base_overlap_eventually h).mono fun _ hs ↦
    (base_change_vals hs).2
  rw [eZ.deriv_eq] at hz
  rw [eY.deriv_eq] at hy
  have hv := base_change_vals h
  have hform : d.form (g t) * deriv g t =
      changeY i k c t * deriv (changeZ i k c) t -
        changeZ i k c t * deriv (changeY i k c) t / 4 := by
    rw [hz,hy,← hv.1,← hv.2]
    unfold CurveLocal.form
    ring
  change sign k * d.form (g t) * (deriv g t * factor i k c t ^ 2) = sign i * c.form t
  calc
    _ = sign k * (d.form (g t) * deriv g t) * factor i k c t ^ 2 := by ring
    _ = _ := by
      rw [hform]
      by_cases he : i = k
      · simp [he,changeY,changeZ,factor,CurveLocal.form]
      · have hn := h.2.1 he
        have hcZ := (c.analytic_Z t h.1).differentiableAt.hasDerivAt
        have hcY := (c.analytic_Y t h.1).differentiableAt.hasDerivAt
        have hz' := (hcZ.inv hn).deriv
        have hy' := (hcY.div (hcZ.pow 4) (pow_ne_zero _ hn)).deriv
        simp only [changeY,changeZ,factor,if_neg he]
        change sign k * (c.Y t / c.Z t ^ 4 * deriv (fun s ↦ (c.Z s)⁻¹) t -
          (c.Z t)⁻¹ * deriv (fun s ↦ c.Y s / c.Z s ^ 4) t / 4) * ((c.Z t)⁻¹) ^ 2 = _
        change deriv (fun s ↦ (c.Z s)⁻¹) t = _ at hz'
        change deriv (fun s ↦ c.Y s / c.Z s ^ 4) t = _ at hy'
        rw [hz',hy']
        norm_num
        rw [flip_form _ _ _ _ hn (c.eq_pt t) (c.diff_eq h.1)]
        have hs : sign k = -sign i := by cases i <;> cases k <;> simp_all [sign]
        rw [hs]
        unfold CurveLocal.form
        field_simp <;> ring

private theorem field_change {i k : Bool} {c d : CurveLocal} {t : ℂ}
    (h : BaseOverlap i k c d t) :
    factor i k c t * fieldCoef i (c.Z t) =
      fieldCoef k (d.Z (changeBase i k c d t)) := by
  rw [(base_change_vals h).1]
  by_cases he : i = k
  · simp [he,factor,changeZ]
  · have hz := h.2.1 he
    cases i <;> cases k <;> simp_all [factor,changeZ,fieldCoef]

end BaseChanges
section CoordinateModel

private abbrev E := Fin 3 → ℂ

private def pack : (ℂ × V) ≃ₜ E where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun x := (x 0,(x 1,x 2))
  left_inv p := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))

private def model (g s : ℂ → ℂ) (d : ℂ → V) (x : E) : E :=
  ![g (x 0), s (x 0) * x 1 + (d (x 0)).1, s (x 0) * x 2 + (d (x 0)).2]

private theorem coord_analytic (x : E) (i : Fin 3) :
    AnalyticAt ℂ (fun x : E ↦ x i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) i).analyticAt x

private theorem model_analytic {g s : ℂ → ℂ} {d : ℂ → V} {x : E}
    (hg : AnalyticAt ℂ g (x 0)) (hs : AnalyticAt ℂ s (x 0))
    (hd : AnalyticAt ℂ d (x 0)) : AnalyticAt ℂ (model g s d) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h0 := coord_analytic x 0
  fin_cases i
  · exact hg.comp (f := fun p : E ↦ p 0) h0
  · exact ((hs.comp (f := fun p : E ↦ p 0) h0).mul (coord_analytic x 1)).add ((analyticAt_fst.comp hd).comp (f := fun p : E ↦ p 0) h0)
  · exact ((hs.comp (f := fun p : E ↦ p 0) h0).mul (coord_analytic x 2)).add ((analyticAt_snd.comp hd).comp (f := fun p : E ↦ p 0) h0)

private theorem model_deriv {g s : ℂ → ℂ} {d : ℂ → V} {x : E}
    (hg : AnalyticAt ℂ g (x 0)) (hs : AnalyticAt ℂ s (x 0))
    (hd : AnalyticAt ℂ d (x 0)) :
    (∀ w : E, fderiv ℂ (model g s d) x w 0 = deriv g (x 0) * w 0) ∧
    ∀ w : E, w 0 = 0 →
      fderiv ℂ (model g s d) x w 1 = s (x 0) * w 1 ∧
      fderiv ℂ (model g s d) x w 2 = s (x 0) * w 2 := by
  have h := (model_analytic hg hs hd).differentiableAt
  have feval (i : Fin 3) (w : E) :
      fderiv ℂ (model g s d) x w i = fderiv ℂ (fun p ↦ model g s d p i) x w := by
    rw [fderiv_apply h]
    rfl
  have hcomp (f : ℂ → ℂ) (hf : AnalyticAt ℂ f (x 0)) :=
    hf.differentiableAt.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℂ) 0 x)
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
  · rw [feval]
    change fderiv ℂ (f := g ∘ (fun p : E ↦ p 0)) x w = _
    rw [(hcomp g hg).fderiv]
    rfl
  · have hcoord (j : Fin 3) (D : ℂ → ℂ) (hD : AnalyticAt ℂ D (x 0))
        (e : (fun p ↦ model g s d p j) = fun p : E ↦ s (p 0) * p j + D (p 0)) :
        fderiv ℂ (model g s d) x w j = s (x 0) * w j := by
      have hj := (((hcomp s hs).mul (hasFDerivAt_apply (𝕜 := ℂ) j x)).add
        (hcomp D hD)).fderiv
      rw [feval,e]
      change fderiv ℂ (((s ∘ fun p : E ↦ p 0) * fun p ↦ p j) +
        D ∘ fun p : E ↦ p 0) x w = _
      rw [hj]
      simp [hw,Function.comp_def]
    exact ⟨hcoord 1 (fun a ↦ (d a).1) (analyticAt_fst.comp hd) rfl,
      hcoord 2 (fun a ↦ (d a).2) (analyticAt_snd.comp hd) rfl⟩

private theorem model_det {g s : ℂ → ℂ} {d : ℂ → V} {x : E}
    (hg : AnalyticAt ℂ g (x 0)) (hs : AnalyticAt ℂ s (x 0))
    (hd : AnalyticAt ℂ d (x 0)) :
    LinearMap.det (fderiv ℂ (model g s d) x).toLinearMap = deriv g (x 0) * (s (x 0)) ^ 2 := by
  let b := Pi.basisFun ℂ (Fin 3)
  let L := (fderiv ℂ (model g s d) x).toLinearMap
  let Q := LinearMap.toMatrix b b L
  obtain ⟨h0,hV⟩ := model_deriv hg hs hd
  have hQ (i j : Fin 3) : Q i j = fderiv ℂ (model g s d) x (Pi.single j 1) i := by
    simp [Q,L,b,LinearMap.toMatrix_apply,Pi.basisFun_apply]
  have h00 : Q 0 0 = deriv g (x 0) := by rw [hQ,h0]; simp
  have h01 : Q 0 1 = 0 := by rw [hQ,h0]; simp
  have h02 : Q 0 2 = 0 := by rw [hQ,h0]; simp
  have h11 : Q 1 1 = s (x 0) := by rw [hQ,(hV _ (by simp)).1]; simp
  have h12 : Q 1 2 = 0 := by rw [hQ,(hV _ (by simp)).1]; simp
  have h22 : Q 2 2 = s (x 0) := by rw [hQ,(hV _ (by simp)).2]; simp
  rw [← LinearMap.det_toMatrix b L]
  change Q.det = _
  rw [Matrix.det_fin_three]
  simp [h00,h01,h02,h11,h12,h22,pow_two,mul_assoc]

private def vertical (a : ℂ) : E := ![0,a,0]

private theorem model_vertical {g s : ℂ → ℂ} {d : ℂ → V} {x : E}
    (hg : AnalyticAt ℂ g (x 0)) (hs : AnalyticAt ℂ s (x 0))
    (hd : AnalyticAt ℂ d (x 0)) (a : ℂ) :
    fderiv ℂ (model g s d) x (vertical a) = vertical (s (x 0) * a) := by
  obtain ⟨h0,hV⟩ := model_deriv hg hs hd
  obtain ⟨h1,h2⟩ := hV (vertical a) rfl
  funext i
  fin_cases i
  · simpa [vertical] using h0 (vertical a)
  · exact h1
  · simpa [vertical] using h2

end CoordinateModel
section Charts

private structure Seed where
  side : Bool
  p : Curve × V

private def Seed.c (a : Seed) : CurveLocal := clocal a.p.1

private def loc (a : Seed) : OpenPartialHomeomorph M (Curve × V) :=
  (liftChart_lh a.side).localInverseAt a.p

private def raw (a : Seed) (p : M) : Curve × V := loc a p

private def chart (a : Seed) : OpenPartialHomeomorph M E :=
  ((loc a).trans (a.c.e.prod (OpenPartialHomeomorph.refl V))).transHomeomorph pack

private theorem chart_pack (a : Seed) (p : M) :
    chart a p = pack (a.c.e (raw a p).1,(raw a p).2) := rfl

private theorem chart_loc {a : Seed} {p : M} (h : p ∈ (chart a).source) :
    p ∈ (loc a).source := h.1

private theorem chart_raw {a : Seed} {p : M} (h : p ∈ (chart a).source) :
    (raw a p).1 ∈ a.c.e.source := h.2.1

private theorem raw_lift {a : Seed} {p : M} (h : p ∈ (chart a).source) :
    liftChart a.side (raw a p) = p :=
  (liftChart_lh a.side).apply_localInverseAt_of_mem (chart_loc h)

private theorem chart_center (a : Seed) : liftChart a.side a.p ∈ (chart a).source := by
  refine ⟨(liftChart_lh a.side).apply_self_mem_localInverseAt_source, ?_⟩
  change (raw a (liftChart a.side a.p)).1 ∈ a.c.e.source ∧ True
  have h : raw a (liftChart a.side a.p) = a.p :=
    (liftChart_lh a.side).localInverseAt_apply_self
  rw [h]
  exact ⟨mem_clocal _, trivial⟩

private theorem target_recovers {a : Seed} {x : E} (hx : x ∈ (chart a).target) :
    x 0 ∈ a.c.e.target ∧ raw a ((chart a).symm x) = (a.c.e.symm (x 0),(x 1,x 2)) := by
  let p := (chart a).symm x
  have hp : p ∈ (chart a).source := (chart a).map_target hx
  have h := (chart a).right_inv hx
  change chart a p = x at h
  have h0 : a.c.e (raw a p).1 = x 0 := congrFun h 0
  have h1 : (raw a p).2.1 = x 1 := congrFun h 1
  have h2 : (raw a p).2.2 = x 2 := congrFun h 2
  refine ⟨h0 ▸ a.c.e.map_source (chart_raw hp), Prod.ext ?_ (Prod.ext h1 h2)⟩
  rw [← h0, a.c.e.left_inv (chart_raw hp)]

private def changeDomain (a b : Seed) : Set E := ((chart a).symm.trans (chart b)).source

private theorem overlap_raw (a b : Seed) {x : E} (hx : x ∈ changeDomain a b) :
    BaseOverlap a.side b.side a.c b.c (x 0) ∧
      changePt a.side b.side a.c (x 0) = (raw b ((chart a).symm x)).1 := by
  let p := (chart a).symm x
  have hpa : p ∈ (chart a).source := (chart a).map_target hx.1
  have hpb : p ∈ (chart b).source := hx.2
  have he := congrArg Prod.fst ((raw_lift hpa).trans (raw_lift hpb).symm)
  have hoj := overlap_of_eq (chart_raw hpa) (chart_raw hpb) he
  have h0 : a.c.e (raw a p).1 = x 0 := congrFun ((chart a).right_inv hx.1) 0
  rwa [h0] at hoj

private def liftA (a : Seed) (x : E) : V :=
  latInv a.side (a.c.Z (x 0)) (x 1,x 2)

private def liftB (a b : Seed) (x : E) : V :=
  let p := raw b ((chart a).symm x)
  latInv b.side (zc p.1) p.2

private theorem change_lift (a b : Seed) {x : E} (hx : x ∈ changeDomain a b) :
    torq (liftA a x) = torq (liftB a b x) := by
  let p := (chart a).symm x
  have hpa : p ∈ (chart a).source := (chart a).map_target hx.1
  have hpb : p ∈ (chart b).source := hx.2
  have he := congrArg Prod.snd ((raw_lift hpa).trans (raw_lift hpb).symm)
  have he' : torq (latInv a.side (zc (raw a p).1) (raw a p).2) = torq (liftB a b x) := he
  rw [(target_recovers hx.1).2] at he'
  exact he'

private theorem liftA_cont (a : Seed) {x : E} (hx : x ∈ (chart a).target) :
    ContinuousAt (liftA a) x := by
  have hZ : ContinuousAt a.c.Z (x 0) :=
    (a.c.analytic_Z (x 0) (target_recovers (a := a) (x := x) hx).1).continuousAt
  have h0 : ContinuousAt (fun y : E ↦ y 0) x := (continuous_apply 0).continuousAt
  have h1 : ContinuousAt (fun y : E ↦ y 1) x := (continuous_apply 1).continuousAt
  have h2 : ContinuousAt (fun y : E ↦ y 2) x := (continuous_apply 2).continuousAt
  have hh : ContinuousAt (fun y : E ↦ (a.c.Z (y 0), (y 1,y 2))) x :=
    (hZ.comp (f := fun y : E ↦ y 0) h0).prodMk (h1.prodMk h2)
  have hl : ContinuousAt (fun y : ℂ × V ↦ latInv a.side y.1 y.2)
      (a.c.Z (x 0),(x 1,x 2)) := (latInv_cont a.side).continuousAt
  exact hl.comp (f := fun y : E ↦ (a.c.Z (y 0),(y 1,y 2))) hh

private theorem liftB_cont (a b : Seed) {x : E} (hx : x ∈ changeDomain a b) :
    ContinuousAt (liftB a b) x := by
  have hx' : x ∈ (chart a).target := hx.1
  have hx'' : (chart a).symm x ∈ (loc b).source := chart_loc (a := b) hx.2
  have ha : ContinuousAt (chart a).symm x :=
    (chart a).continuousOn_symm.continuousAt ((chart a).open_target.mem_nhds hx')
  have hb : ContinuousAt (loc b) ((chart a).symm x) :=
    (loc b).continuousOn.continuousAt ((loc b).open_source.mem_nhds hx'')
  have hc : ContinuousAt (fun y ↦ raw b ((chart a).symm y)) x :=
    hb.comp (f := (chart a).symm) ha
  have hd : ContinuousAt (fun y ↦
      (zc (raw b ((chart a).symm y)).1, (raw b ((chart a).symm y)).2)) x :=
    ((continuous_zc.continuousAt (x := (raw b ((chart a).symm x)).1)).comp
      (f := fun y : E ↦ (raw b ((chart a).symm y)).1) hc.fst).prodMk hc.snd
  exact (latInv_cont b.side).continuousAt.comp
    (f := fun y : E ↦ (zc (raw b ((chart a).symm y)).1, (raw b ((chart a).symm y)).2)) hd

-- Two representatives of the same torus point differ by a lattice shift.
-- The shift is locally constant in the real trivialization.
private theorem overlap_model (a b : Seed) {x : E} (hx : x ∈ changeDomain a b) :
    ∃ d : ℂ → V, AnalyticAt ℂ d (x 0) ∧
      (fun y ↦ chart b ((chart a).symm y)) =ᶠ[𝓝 x]
        model (changeBase a.side b.side a.c b.c) (factor a.side b.side a.c) d := by
  let D (y : E) := liftB a b y - liftA a y
  have hD : ContinuousAt D x := (liftB_cont a b hx).sub (liftA_cont a hx.1)
  have hN : ∀ᶠ y in 𝓝 x, y ∈ changeDomain a b :=
    ((chart a).symm.trans (chart b)).open_source.mem_nhds hx
  have h0 : ∀ᶠ y in 𝓝 x, torq (D y) = 0 := hN.mono fun y hy ↦ by
    rw [show D y = liftB a b y - liftA a y from rfl, map_sub, change_lift a b hy, sub_self]
  have hδ := fiber_eventually_const hD h0
  let d (t : ℂ) := lat b.side (changeZ a.side b.side a.c t) (D x)
  refine ⟨d, (lat_analytic _ _ _).comp (base_change_analytic (overlap_raw a b hx).1).2.1, ?_⟩
  filter_upwards [hN,hδ] with y hy hDy
  have hL : liftB a b y = liftA a y + D x := by
    rw [← hDy]
    change liftB a b y = liftA a y + (liftB a b y - liftA a y)
    abel
  let p := raw b ((chart a).symm y)
  obtain ⟨hO,hP⟩ := overlap_raw a b hy
  change changePt a.side b.side a.c (y 0) = p.1 at hP
  have hz := (base_change_vals hO).1
  rw [CurveLocal.Z, changeBase, b.c.e.left_inv hO.2.2,hP] at hz
  have hs : lat b.side (zc p.1) (liftA a y) =
      factor a.side b.side a.c (y 0) • ((y 1,y 2) : V) := by
    rw [hz]
    by_cases he : a.side = b.side
    · simp only [changeZ,factor,if_pos he,one_smul]
      rw [← he]
      exact lat_latInv _ _ _
    · simp only [changeZ,factor,if_neg he]
      rw [lat_flip he (hO.2.1 he)]
      change _ • lat a.side (a.c.Z (y 0)) (latInv a.side (a.c.Z (y 0)) (y 1,y 2)) = _
      rw [lat_latInv]
  have heq : p.2 = factor a.side b.side a.c (y 0) • ((y 1,y 2) : V) + d (y 0) := by
    calc
      p.2 = lat b.side (zc p.1) (liftB a b y) := (lat_latInv _ _ _).symm
      _ = _ := by rw [hL, lat_add, hs]; change _ + lat _ _ _ = _ + lat _ _ _; rw [hz]
  rw [chart_pack]
  change pack (b.c.e p.1,p.2) =
    pack (changeBase a.side b.side a.c b.c (y 0),
      factor a.side b.side a.c (y 0) • ((y 1,y 2) : V) + d (y 0))
  rw [heq,changeBase,hP]

private theorem transition_analytic (a b : Seed) :
    AnalyticOnNhd ℂ (fun y ↦ chart b ((chart a).symm y)) (changeDomain a b) := by
  intro x hx
  obtain ⟨d, hd, heq⟩ := overlap_model a b hx
  obtain ⟨hb,_,hs⟩ := base_change_analytic (overlap_raw a b hx).1
  exact (model_analytic hb hs hd).congr heq.symm

private theorem exists_seed (p : M) : ∃ a : Seed, p ∈ (chart a).source := by
  obtain ⟨i,a,rfl⟩ := liftChart_cover p
  exact ⟨⟨i,a⟩,chart_center ⟨i,a⟩⟩

private def seed (p : M) : Seed := (exists_seed p).choose

private theorem mem_seed (p : M) : p ∈ (chart (seed p)).source :=
  (exists_seed p).choose_spec

private instance mainCharts : ChartedSpace E M where
  atlas := range chart
  chartAt p := chart (seed p)
  mem_chart_source := mem_seed
  chart_mem_atlas p := ⟨seed p,rfl⟩

private abbrev I := 𝓘(ℂ, E)

private instance mainManifold : IsManifold I ω M := by
  letI : HasGroupoid M (contDiffGroupoid ω I) :=
    ⟨by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      simp only [contDiffPregroupoid, mfld_simps]
      exact ⟨(transition_analytic a b).contDiffOn ((chart a).symm.trans (chart b)).open_source.uniqueDiffOn,
        (transition_analytic b a).contDiffOn ((chart b).symm.trans (chart a)).open_source.uniqueDiffOn⟩⟩
  exact IsManifold.mk' I ω M

end Charts
section FormAndField

open Bundle

-- The base form contributes the inverse of the fiber determinant, with
-- opposite signs on the two sides. The vector is vertical in every chart.
private def chartVolume (a : Seed) (x : E) : ℂ := sign a.side * a.c.form (x 0)
private def chartVector (a : Seed) (x : E) : E := vertical (fieldCoef a.side (a.c.Z (x 0)))

private theorem chartVolume_analytic (a : Seed) :
    AnalyticOnNhd ℂ (chartVolume a) (chart a).target := by
  intro x hx
  exact analyticAt_const.mul ((a.c.analytic_form _ (target_recovers hx).1).comp
    (f := fun y : E ↦ y 0) (coord_analytic x 0))

private theorem chartVolume_ne (a : Seed) {x : E} (hx : x ∈ (chart a).target) :
    chartVolume a x ≠ 0 :=
  mul_ne_zero (by cases h : a.side <;> simp [sign,h])
    (a.c.form_ne_zero (target_recovers hx).1)

private theorem chartVector_analytic (a : Seed) :
    AnalyticOnNhd ℂ (chartVector a) (chart a).target := by
  intro x hx
  have h : AnalyticAt ℂ (fun y : E ↦ fieldCoef a.side (a.c.Z (y 0))) x := by
    cases h : a.side
    · simpa [fieldCoef,h] using (analyticAt_const (v := (1 : ℂ)) (x := x))
    · simp only [fieldCoef,h]
      exact (a.c.analytic_Z _ (target_recovers hx).1).comp
        (f := fun y : E ↦ y 0) (coord_analytic x 0)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact h
  · exact analyticAt_const

private theorem chart_compatibility (a b : Seed) {p : M}
    (ha : p ∈ (chart a).source) (hb : p ∈ (chart b).source) :
    let x := chart a p
    let y := chart b p
    let F := fderiv ℂ (fun t ↦ chart b ((chart a).symm t)) x
    chartVolume a x = chartVolume b y * LinearMap.det F.toLinearMap ∧
      F (chartVector a x) = chartVector b y := by
  dsimp only
  let x := chart a p
  let y := chart b p
  have hx : x ∈ changeDomain a b := ⟨(chart a).map_source ha, by
    change (chart a).symm (chart a p) ∈ (chart b).source
    rwa [(chart a).left_inv ha]⟩
  let g := changeBase a.side b.side a.c b.c
  let s := factor a.side b.side a.c
  have hO := (overlap_raw a b hx).1
  obtain ⟨hg,_,hs⟩ := base_change_analytic hO
  obtain ⟨d,hd,he⟩ := overlap_model a b hx
  have hy : y 0 = g (x 0) := by
    have h := he.self_of_nhds
    change chart b ((chart a).symm (chart a p)) = model g s d x at h
    rw [(chart a).left_inv ha] at h
    exact congrFun h 0
  rw [he.fderiv_eq]
  change chartVolume a x = chartVolume b y * LinearMap.det (fderiv ℂ (model g s d) x).toLinearMap ∧
    fderiv ℂ (model g s d) x (chartVector a x) = chartVector b y
  constructor
  · rw [model_det hg hs hd]
    unfold chartVolume
    rw [hy]
    exact (base_form_change hO).symm
  · unfold chartVector
    rw [model_vertical hg hs hd,hy]
    exact congrArg vertical (field_change hO)

private def vField (p : M) : TangentSpace I p := chartVector (seed p) (chart (seed p) p)

private theorem vField_holomorphic :
    ContMDiff I (I.prod I) ω (fun p : M ↦ (⟨p, vField p⟩ : TangentBundle I M)) := by
  intro p
  apply (Bundle.contMDiffAt_section p).2
  have hp := mem_seed p
  have hc : ContMDiffAt I I ω (chart (seed p)) p :=
    (contMDiffOn_chart (I := I) (n := ω) (x := p)).contMDiffAt
      ((chart (seed p)).open_source.mem_nhds hp)
  have hv : ContMDiffAt I I ω (chartVector (seed p)) (chart (seed p) p) :=
    (chartVector_analytic _ _ ((chart (seed p)).map_source hp)).contDiffAt.contMDiffAt
  apply (hv.comp p hc).congr_of_eventuallyEq
  filter_upwards [(chart (seed p)).open_source.mem_nhds hp] with q hq
  have hqb : q ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hq
  have he := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_apply_of_mem
    (R := ℂ) hqb (vField q)
  rw [← he, TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
    tangentBundleCore_coordChange_achart]
  change fderivWithin ℂ (fun t ↦ chart (seed p) ((chart (seed q)).symm t))
    (range (id : E → E)) (chart (seed q) q) (vField q) = _
  rw [range_id, fderivWithin_univ]
  exact (chart_compatibility (seed q) (seed p) (mem_seed q) hq).2

private def testPoint (i : Bool) : M := (j i origin, 0)

private theorem seed_test (i : Bool) :
    (seed (testPoint i)).side = i ∧ (raw (seed (testPoint i)) (testPoint i)).1 = origin := by
  have he := congrArg Prod.fst (raw_lift (mem_seed (testPoint i)))
  have h := (j_eq_iff i (seed (testPoint i)).side origin (raw (seed (testPoint i)) (testPoint i)).1).mp
    he.symm
  rcases h with ⟨h1,h2⟩ | ⟨_,h2,_⟩
  · exact ⟨h1.symm,h2.symm⟩
  · exact (h2 zc_origin).elim

private theorem vField_test (i : Bool) :
    (vField (testPoint i) : E) = vertical (fieldCoef i 0) := by
  set p := testPoint i
  obtain ⟨hi,hc⟩ := seed_test i
  have hp := mem_seed p
  have hz : (seed p).c.Z (chart (seed p) p 0) = 0 := by
    change zc ((seed p).c.e.symm ((seed p).c.e (raw (seed p) p).1)) = 0
    rw [(seed p).c.e.left_inv (chart_raw hp)]
    exact hc ▸ zc_origin
  change vertical (fieldCoef (seed p).side ((seed p).c.Z (chart (seed p) p 0))) = _
  rw [hi,hz]

private theorem vField_nonzero : ∃ p : M, vField p ≠ 0 := by
  refine ⟨testPoint false, ?_⟩
  change (vField (testPoint false) : E) ≠ 0
  rw [vField_test]
  intro h
  have h1 := congrFun h (1 : Fin 3)
  exact one_ne_zero h1

private theorem vField_zero : ∃ p : M, vField p = 0 := by
  refine ⟨testPoint true, ?_⟩
  change (vField (testPoint true) : E) = 0
  rw [vField_test]
  funext i
  fin_cases i <;> rfl

end FormAndField

private theorem hasVolume : OMA.S_mo_230655.HasHolomorphicVolumeForm 3 M := by
  refine ⟨fun p ↦ chartVolume (seed p), fun p ↦ chartVolume_analytic (seed p), ?_, ?_⟩
  · intro p q hq
    exact chartVolume_ne _ ((chart (seed p)).map_source hq)
  · intro a b p hp
    exact (chart_compatibility (seed a) (seed b) hp.1 hp.2).1

end
end MO230655

open MO230655 in
theorem OMA.solution : type_of% @OMA.S_mo_230655.main := by
  exact ⟨M, 3, inferInstance, mainCharts, mainManifold,
    inferInstance, inferInstance, inferInstance, inferInstance, hasVolume,
    vField, vField_holomorphic, vField_nonzero, vField_zero⟩
