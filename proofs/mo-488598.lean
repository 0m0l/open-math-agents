import OMAStatements.S_mo_488598

open Set Metric Filter Topology
open OMA.S_mo_488598

namespace OMA.P_mo_488598

private def upper : Set ℂ := ball 0 1 ∩ {z | 0 < z.im}

private def lower : Set ℂ := ball 0 1 ∩ {z | z.im < 0}

private lemma mem_closure_sides {z : ℂ} (hz : z ∈ ball 0 1) (hreal : z.im = 0) :
    z ∈ closure upper ∧ z ∈ closure lower := by
  have near (V : Set ℂ) (hV : IsOpen V) (hzV : z ∈ V) :
      ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ Complex.im '' (V ∩ ball 0 1) := by
    apply Metric.isOpen_iff.mp (Complex.isOpenMap_im _ (hV.inter isOpen_ball))
    exact ⟨z, ⟨hzV, hz⟩, hreal⟩
  constructor
  · refine mem_closure_iff.mpr fun V hV hzV ↦ ?_
    obtain ⟨r, hr, hsub⟩ := near V hV hzV
    have ht : r / 2 ∈ ball (0 : ℝ) r := by
      change dist (r / 2) 0 < r
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨w, hw, heq⟩ := hsub ht
    refine ⟨w, hw.1, hw.2, ?_⟩
    change 0 < w.im
    rw [heq]
    exact half_pos hr
  · refine mem_closure_iff.mpr fun V hV hzV ↦ ?_
    obtain ⟨r, hr, hsub⟩ := near V hV hzV
    have ht : -(r / 2) ∈ ball (0 : ℝ) r := by
      change dist (-(r / 2)) 0 < r
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨w, hw, heq⟩ := hsub ht
    refine ⟨w, hw.1, hw.2, ?_⟩
    change w.im < 0
    rw [heq]
    exact neg_neg_of_pos (half_pos hr)

private lemma frontier_open_on_curve {K S : Set ℂ}
    (hreg : closure (interior K) = K) (hfront : frontier K ⊆ S)
    (hflat : LocallyFlat S) : IsOpen (Subtype.val ⁻¹' frontier K : Set S) := by
  have hk : IsClosed K := hreg ▸ isClosed_closure
  suffices neighborhood : ∀ z ∈ frontier K, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      U ∩ S ⊆ frontier K by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨U, hU, hzU, hsub⟩ := neighborhood z.val hz
    exact Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hzU)
      (fun w hw ↦ hsub ⟨hw, w.property⟩)
  intro z hz
  obtain ⟨e, hzE, htarget, hline⟩ := hflat z (hfront hz)
  let A := e.symm '' upper
  let B := e.symm '' lower
  have hU : upper ⊆ e.target := by rw [htarget]; exact inter_subset_left
  have hL : lower ⊆ e.target := by rw [htarget]; exact inter_subset_left
  have ha : IsPreconnected A :=
    ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_gt 0)).isPreconnected.image
      e.symm (e.continuousOn_symm.mono hU)
  have hb : IsPreconnected B :=
    ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_lt 0)).isPreconnected.image
      e.symm (e.continuousOn_symm.mono hL)
  have hoffs {T : Set ℂ} (hT : T ⊆ e.target) (hn : ∀ x ∈ T, x.im ≠ 0) :
      e.symm '' T ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hmem : e.symm x ∈ K
    · left
      by_contra hni
      have hfr : e.symm x ∈ frontier K := ⟨subset_closure hmem, hni⟩
      have hzero := (hline _ (e.map_target (hT hx))).mp (hfront hfr)
      rw [e.right_inv (hT hx)] at hzero
      exact hn x hx hzero
    · exact Or.inr hmem
  have hdis : Disjoint (interior K) Kᶜ :=
    Set.disjoint_left.mpr fun _ hi hc ↦ hc (interior_subset hi)
  -- Each half of the chart lies entirely inside or entirely outside the closed set.
  have hAa := ha.subset_or_subset isOpen_interior hk.isOpen_compl hdis
    (hoffs hU fun _ hx ↦ ne_of_gt hx.2)
  have hBb := hb.subset_or_subset isOpen_interior hk.isOpen_compl hdis
    (hoffs hL fun _ hx ↦ ne_of_lt hx.2)
  have hloc {w : ℂ} (hw : w ∈ e.source) (hwS : w ∈ S) :
      w ∈ closure A ∧ w ∈ closure B := by
    have hew := e.map_source hw
    have hewBall : e w ∈ ball 0 1 := htarget ▸ hew
    obtain ⟨hpos, hneg⟩ := mem_closure_sides hewBall ((hline w hw).mp hwS)
    have hcont := e.continuousOn_symm (e w) hew
    rw [← e.left_inv hw]
    exact ⟨(hcont.mono hU).mem_closure hpos (mapsTo_image e.symm upper),
      (hcont.mono hL).mem_closure hneg (mapsTo_image e.symm lower)⟩
  have hunion {w : ℂ} (hw : w ∈ e.source) : w ∈ A ∨ w ∈ B ∨ w ∈ S := by
    have hball : e w ∈ ball 0 1 := htarget ▸ e.map_source hw
    rcases lt_trichotomy 0 (e w).im with h | h | h
    · exact Or.inl ⟨e w, ⟨hball, h⟩, e.left_inv hw⟩
    · exact Or.inr (Or.inr ((hline w hw).mpr h.symm))
    · exact Or.inr (Or.inl ⟨e w, ⟨hball, h⟩, e.left_inv hw⟩)
  have fin {w : ℂ} {P Q : Set ℂ} (hP : P ⊆ interior K) (hQ : Q ⊆ Kᶜ)
      (hp : w ∈ closure P) (hq : w ∈ closure Q) : w ∈ frontier K := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨closure_mono (hP.trans interior_subset) hp, closure_mono hQ hq⟩
  refine ⟨e.source, e.open_source, hzE, ?_⟩
  intro w hw
  have hwC := hloc hw.1 hw.2
  rcases hAa with hAI | hAE <;> rcases hBb with hBI | hBE
  · exfalso
    have hEK : e.source ⊆ K := by
      intro x hx
      rcases hunion hx with ha' | hb' | hs'
      · exact interior_subset (hAI ha')
      · exact interior_subset (hBI hb')
      · exact closure_minimal (hAI.trans interior_subset) hk (hloc hx hs').1
    exact hz.2 (interior_maximal hEK e.open_source hzE)
  · exact fin hAI hBE hwC.1 hwC.2
  · exact fin hBI hAE hwC.2 hwC.1
  · exfalso
    have hEI : Disjoint e.source (interior K) := by
      apply Set.disjoint_left.mpr
      intro x hx hxi
      rcases hunion hx with ha' | hb' | hs'
      · exact hAE ha' (interior_subset hxi)
      · exact hBE hb' (interior_subset hxi)
      · have hc : x ∈ closure Kᶜ := closure_mono hAE (hloc hx hs').1
        rw [closure_compl, Set.mem_compl_iff] at hc
        exact hc hxi
    have hzK : z ∈ K := hk.closure_eq ▸ hz.1
    have hzI : z ∈ closure (interior K) := by rwa [hreg]
    obtain ⟨x, hx, hi⟩ := mem_closure_iff.mp hzI e.source e.open_source hzE
    exact Set.disjoint_left.mp hEI hx hi

private lemma no_compact_frontier_on_curve {Γ : AddSubgroup ℂ} {K : Set ℂ}
    (hk : IsCompact K) (hreg : closure (interior K) = K)
    (γ : C(ℝ, ℂ)) (hγ : ∀ t, γ (t + 1) = γ t + 1)
    (hflat : LocallyFlat
      ((QuotientAddGroup.mk (s := Γ)) ⁻¹' (QuotientAddGroup.mk '' range γ)))
    (hfront : frontier K ⊆
      ((QuotientAddGroup.mk (s := Γ)) ⁻¹' (QuotientAddGroup.mk '' range γ))) :
    frontier K = ∅ := by
  let q := QuotientAddGroup.mk (s := Γ)
  let S : Set ℂ := q ⁻¹' (q '' range γ)
  by_contra hn
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hn
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hfront hz
  have ht' : q z = q (γ t) := ht.symm
  have hshift : z - γ t ∈ Γ := QuotientAddGroup.eq_iff_sub_mem.mp ht'
  let δ : ℝ → ℂ := fun r ↦ γ (t + r) + (z - γ t)
  have hδ : Continuous δ := by unfold δ; fun_prop
  have hδS (r : ℝ) : δ r ∈ S := by
    have he : q (δ r) = q (γ (t + r)) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change γ (t + r) + (z - γ t) - γ (t + r) ∈ Γ
      simpa only [add_sub_cancel_left] using hshift
    exact ⟨γ (t + r), mem_range_self _, he.symm⟩
  let δS : ℝ → S := fun r ↦ ⟨δ r, hδS r⟩
  have hδSc : Continuous δS := hδ.subtype_mk _
  have hδ0 : δ 0 = z := by simp [δ]
  have hopen := (frontier_open_on_curve hreg hfront hflat).preimage hδSc
  have hclosed : IsClosed (δ ⁻¹' frontier K) := isClosed_frontier.preimage hδ
  have hclopen : IsClopen (δ ⁻¹' frontier K) := ⟨hclosed, hopen⟩
  -- The frontier is open and closed along the whole lifted curve.
  have hfull := hclopen.eq_univ ⟨0, by simpa only [mem_preimage, hδ0] using hz⟩
  have hall (r : ℝ) : δ r ∈ K := by
    have hr : r ∈ δ ⁻¹' frontier K := hfull.symm ▸ mem_univ r
    have hr' : δ r ∈ closure K := frontier_subset_closure hr
    rwa [hk.isClosed.closure_eq] at hr'
  have hδstep (r : ℝ) : δ (r + 1) = δ r + 1 := by
    dsimp [δ]
    rw [← add_assoc, hγ]
    ring
  have hδnat (n : ℕ) : (δ n).re = z.re + n := by
    induction n with
    | zero => simp [hδ0]
    | succ n ih =>
        simp only [Nat.cast_succ, hδstep, Complex.add_re, Complex.one_re, ih]
        ring
  obtain ⟨b, hb⟩ := hk.bddAbove_image Complex.continuous_re.continuousOn
  obtain ⟨n, hnb⟩ := exists_nat_gt (b - z.re)
  have := hb (mem_image_of_mem Complex.re (hall n))
  rw [hδnat] at this
  linarith

private lemma lift_disk {Γ : AddSubgroup ℂ} (hΓ : IsDiscrete (Γ : Set ℂ))
    {u : ℂ → ℂ ⧸ Γ} (hu : ContinuousOn u (closedBall 0 1))
    (hhol : HolomorphicOnQuotient u (ball 0 1)) :
    ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ AnalyticOnNhd ℂ f (ball 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, QuotientAddGroup.mk (s := Γ) (f z) = u z := by
  classical
  let D := closedBall (0 : ℂ) 1
  let q := QuotientAddGroup.mk (s := Γ)
  letI : ContractibleSpace D := contractibleSpace_closedBall (by norm_num)
  letI : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let uD : C(D, ℂ ⧸ Γ) := ⟨fun z ↦ u z, continuousOn_iff_continuous_domRestrict.mp hu⟩
  let z₀ : D := ⟨0, mem_closedBall_self (by norm_num)⟩
  obtain ⟨w₀, hw₀⟩ := QuotientAddGroup.mk_surjective (uD z₀)
  have hcov : IsCoveringMap q := (Γ.isAddQuotientCoveringMap_of_comm hΓ).isCoveringMap
  obtain ⟨F, ⟨_, hF⟩, _⟩ := hcov.existsUnique_continuousMap_lifts uD z₀ w₀ hw₀
  let f : ℂ → ℂ := fun z ↦ if hz : z ∈ D then F ⟨z, hz⟩ else 0
  have hf : ContinuousOn f D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert F.continuous using 1
    ext z
    exact dif_pos z.property
  have hproj (z : ℂ) (hz : z ∈ D) : q (f z) = u z := by
    have he := congrFun hF (⟨z, hz⟩ : D)
    change q (F ⟨z, hz⟩) = u z at he
    simpa only [f, dif_pos hz] using he
  refine ⟨f, hf, ?_, hproj⟩
  intro z hz
  obtain ⟨V, g, hV, hzV, hVD, hg, hpg⟩ := hhol z hz
  have hzD : z ∈ D := ball_subset_closedBall hz
  have hΓV (w : ℂ) (hw : w ∈ V) : f w - g w ∈ Γ :=
    QuotientAddGroup.eq_iff_sub_mem.mp ((hproj _ (ball_subset_closedBall (hVD hw))).trans
      (hpg _ hw).symm)
  obtain ⟨N, hN, hNΓ⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hΓ _
    (hΓV z hzV)
  have hzN : f z - g z ∈ N := by
    have : f z - g z ∈ N ∩ (Γ : Set ℂ) := hNΓ.symm ▸ mem_singleton _
    exact this.1
  have hDc : D ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hc : ContinuousAt (fun w ↦ f w - g w) z :=
    ((hf z hzD).continuousAt hDc).sub (hg z hzV).continuousAt
  -- Two local lifts differ by a locally constant period.
  have he : (fun w ↦ g w + (f z - g z)) =ᶠ[𝓝 z] f := by
    filter_upwards [hc (hN.mem_nhds hzN), hV.mem_nhds hzV] with w hwN hwV
    have hmem : f w - g w ∈ N ∩ (Γ : Set ℂ) := ⟨hwN, hΓV w hwV⟩
    rw [hNΓ, mem_singleton_iff] at hmem
    rw [← hmem]
    abel
  exact ((hg z hzV).add analyticAt_const).congr he

private lemma disk_image_frontier {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 1)) (hopen : IsOpen (f '' ball 0 1)) :
    IsCompact (f '' closedBall 0 1) ∧
      closure (interior (f '' closedBall 0 1)) = f '' closedBall 0 1 ∧
      frontier (f '' closedBall 0 1) ⊆ f '' sphere 0 1 := by
  let K := f '' closedBall (0 : ℂ) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hf
  have hsub : f '' ball 0 1 ⊆ interior K :=
    interior_maximal (image_mono ball_subset_closedBall) hopen
  have hclos : closure (ball (0 : ℂ) 1) = closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hcl : K ⊆ closure (f '' ball 0 1) := by
    simpa only [hclos] using (show ContinuousOn f (closure (ball (0 : ℂ) 1)) by
      rw [hclos]; exact hf).image_closure
  refine ⟨hk, hk.isClosed.closure_interior_subset.antisymm (hcl.trans (closure_mono hsub)), ?_⟩
  intro y hy
  have hyK : y ∈ K := hk.isClosed.closure_eq ▸ hy.1
  obtain ⟨z, hz, rfl⟩ := hyK
  have hzb : z ∉ ball (0 : ℂ) 1 :=
    fun hz' ↦ hy.2 (hsub (mem_image_of_mem f hz'))
  exact ⟨z, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (not_lt.mp hzb)), rfl⟩

end OMA.P_mo_488598

open OMA.P_mo_488598

theorem OMA.solution : type_of% @OMA.S_mo_488598.main := by
  intro Γ hΓ _ γ hγ hflat u hu hhol hboundary
  obtain ⟨f, hf, hfa, hproj⟩ := lift_disk hΓ hu hhol
  have hb : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hc : (0 : ℂ) ∈ closedBall 0 1 := ball_subset_closedBall hb
  suffices h : ∀ z ∈ closedBall (0 : ℂ) 1, f z = f 0 by
    intro z hz
    rw [← hproj z hz, ← hproj 0 hc, h z hz]
  rcases hfa.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
    ⟨c, hconst⟩ | hopen
  · have hm : MapsTo f (ball 0 1) {c} := fun z hz ↦ mem_singleton_iff.mpr (hconst z hz)
    have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
    have hext := hm.closure_of_continuousOn (hcl.symm ▸ hf)
    rw [hcl, isClosed_singleton.closure_eq] at hext
    intro z hz
    exact (mem_singleton_iff.mp (hext hz)).trans (hconst 0 hb).symm
  · exfalso
    obtain ⟨hk, hreg, hfr⟩ := disk_image_frontier hf (hopen _ subset_rfl isOpen_ball)
    have hfr' : frontier (f '' closedBall 0 1) ⊆
        ((QuotientAddGroup.mk (s := Γ)) ⁻¹' (QuotientAddGroup.mk '' range γ)) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hfr hw
      change QuotientAddGroup.mk (s := Γ) (f z) ∈ QuotientAddGroup.mk '' range γ
      rw [hproj z (sphere_subset_closedBall hz)]
      exact hboundary hz
    have hempty := no_compact_frontier_on_curve hk hreg γ hγ hflat hfr'
    rcases frontier_eq_empty_iff.mp hempty with h | h
    · have hzero := mem_image_of_mem f hc
      rw [h] at hzero
      exact hzero
    · obtain ⟨b, hb⟩ := hk.bddAbove_image Complex.continuous_re.continuousOn
      have hx : ((b + 1 : ℝ) : ℂ) ∈ f '' closedBall 0 1 := h.symm ▸ mem_univ _
      have := hb (mem_image_of_mem Complex.re hx)
      rw [Complex.ofReal_re] at this
      linarith
