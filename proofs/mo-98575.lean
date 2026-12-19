import OMAStatements.S_mo_98575

open Set MeasureTheory Function
open scoped ENNReal

noncomputable section

namespace OMA.P_mo_98575

open OMA.S_mo_98575

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem disk_open (r : ℝ) : IsOpen (disk r) :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private theorem disk_subset_ball {r : ℝ} (hr : 0 < r) : disk r ⊆ Metric.ball (0 : Plane) r := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 < r ^ 2 at hp
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.fst_zero, Prod.snd_zero,
    Real.dist_eq, sub_zero]
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.2]) hr.le,
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.1]) hr.le⟩

private theorem local_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F)
    (z : E) (hz : (fderiv ℝ F z).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = F ∧ z ∈ e.source := by
  let L := ((fderiv ℝ F z).toLinearMap.equivOfDetNeZero hz).toContinuousLinearEquiv
  have hd : HasFDerivAt F (L : E →L[ℝ] E) z :=
    (hF.differentiable (by norm_num) z).hasFDerivAt
  exact ⟨hF.contDiffAt.toOpenPartialHomeomorph F hd (by norm_num), rfl,
    hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by norm_num)⟩

private theorem integral_near_roots {F : Plane → Plane} {K : Set Plane}
    (hF : ContDiff ℝ 1 F) (hK : IsCompact K)
    (hint : ∀ z ∈ K, F z = 0 → z ∈ interior K)
    (hdet : ∀ z ∈ K, F z = 0 → (fderiv ℝ F z).det ≠ 0) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
      (∫⁻ z in K ∩ F ⁻¹' disk r, ENNReal.ofReal |(fderiv ℝ F z).det|) =
        ((K ∩ F ⁻¹' ({0} : Set Plane)).ncard : ℝ≥0∞) * volume (disk r) := by
  classical
  let Z := K ∩ F ⁻¹' ({0} : Set Plane)
  have hZc : IsCompact Z := hK.inter_right (isClosed_singleton.preimage hF.continuous)
  have chart : ∀ z : Z, ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = F ∧ (z : Plane) ∈ e.source := by
    intro z
    exact local_chart hF z (hdet z z.property.1 (mem_singleton_iff.mp z.property.2))
  choose e he hez using chart
  have hZdiscrete : IsDiscrete Z := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro z hz
    let i : Z := ⟨z, hz⟩
    refine ⟨(e i).source, (e i).open_source, ?_⟩
    ext w
    constructor
    · intro hw
      exact mem_singleton_iff.mpr ((e i).injOn hw.1 (hez i)
        (by
          rw [he i]
          exact (mem_singleton_iff.mp hw.2.2).trans (mem_singleton_iff.mp hz.2).symm))
    · rintro rfl
      exact ⟨hez i, hz⟩
  have hZf := hZc.finite hZdiscrete
  let : Fintype Z := hZf.fintype
  obtain ⟨W, hW, hWd⟩ := hZf.t2_separation
  let U (z : Z) := W z ∩ (interior K ∩ (e z).source)
  have hUo (z : Z) : IsOpen (U z) :=
    (hW z).2.inter (isOpen_interior.inter (e z).open_source)
  have hUz (z : Z) : (z : Plane) ∈ U z :=
    ⟨(hW z).1, hint z z.property.1 (mem_singleton_iff.mp z.property.2), hez z⟩
  have hUK (z : Z) : U z ⊆ K := fun _ hx => interior_subset hx.2.1
  have hUs (z : Z) : U z ⊆ (e z).source := fun _ hx => hx.2.2
  have hUi (z : Z) : IsOpen (F '' U z) := by
    rw [← he z]
    exact (e z).isOpen_image_of_subset_source (hUo z) (hUs z)
  let Bad := K \ ⋃ z : Z, U z
  have hB : IsCompact Bad := hK.diff (isOpen_iUnion hUo)
  let V := (⋂ z : Z, F '' U z) ∩ (F '' Bad)ᶜ
  have hV : IsOpen V :=
    (isOpen_iInter_of_finite hUi).inter (hB.image hF.continuous).isClosed.isOpen_compl
  have hzV : (0 : Plane) ∈ V := by
    constructor
    · refine mem_iInter.mpr fun z => ⟨z, hUz z, ?_⟩
      exact mem_singleton_iff.mp z.property.2
    · rintro ⟨x, ⟨hxK, hxU⟩, hx0⟩
      let z : Z := ⟨x, hxK, mem_singleton_iff.mpr hx0⟩
      exact hxU (mem_iUnion.mpr ⟨z, hUz z⟩)
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV 0 hzV
  refine ⟨R, hR, ?_⟩
  intro r hr hrR
  let B := disk r
  have hBV : B ⊆ V := (disk_subset_ball hr).trans ((Metric.ball_subset_ball hrR).trans hRV)
  let A (z : Z) := U z ∩ F ⁻¹' B
  have hAm (z : Z) : MeasurableSet (A z) :=
    ((hUo z).inter ((disk_open r).preimage hF.continuous)).measurableSet
  have hcover : K ∩ F ⁻¹' B = ⋃ z : Z, A z := by
    ext x
    constructor
    · rintro ⟨hxK, hxB⟩
      have hv := hBV hxB
      have hxU : x ∈ ⋃ z : Z, U z := by
        by_contra h
        exact hv.2 ⟨x, ⟨hxK, h⟩, rfl⟩
      obtain ⟨z, hz⟩ := mem_iUnion.mp hxU
      exact mem_iUnion.mpr ⟨z, hz, hxB⟩
    · intro hx
      obtain ⟨z, hz⟩ := mem_iUnion.mp hx
      exact ⟨hUK z hz.1, hz.2⟩
  have hAd : Pairwise (Disjoint on A) := by
    intro z w hzw
    refine (hWd z.property w.property (fun heq => hzw (Subtype.ext heq))).mono ?_ ?_
    · exact fun _ hx => hx.1.1
    · exact fun _ hx => hx.1.1
  have hAi (z : Z) : F '' A z = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_iInter.mp (hBV hy).1 z
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hintegral (z : Z) :
      (∫⁻ x in A z, ENNReal.ofReal |(fderiv ℝ F x).det|) = volume B := by
    have hinj : InjOn F (A z) := by
      rw [← he z]
      exact (e z).injOn.mono fun _ hx => hUs z hx.1
    have hd : ∀ x ∈ A z, HasFDerivWithinAt F (fderiv ℝ F x) (A z) x := fun x _ =>
      (hF.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
    symm
    simpa only [hAi z, Pi.one_apply, mul_one, lintegral_const, Measure.restrict_apply_univ,
      one_mul] using
      lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (f := F) (f' := fun x => fderiv ℝ F x) volume (hAm z) hd hinj (1 : Plane → ℝ≥0∞)
  rw [hcover, lintegral_iUnion hAm hAd]
  simp only [hintegral, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Set.ncard_eq_toFinset_card Z hZf, Set.Finite.card_toFinset]

private theorem chord_smooth {γ : ParameterCircle → Plane} (h : ContDiff ℝ 1 (lift γ)) :
    ContDiff ℝ 1 (chord γ) := (h.comp contDiff_fst).sub (h.comp contDiff_snd)

private theorem chord_derivative {γ : ParameterCircle → Plane} (h : ContDiff ℝ 1 (lift γ)) (p v : Plane) :
    fderiv ℝ (chord γ) p v = v.1 • deriv (lift γ) p.1 - v.2 • deriv (lift γ) p.2 := by
  have h₁ := (h.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) p.1).hasFDerivAt
  have h₂ := (h.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) p.2).hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : Plane → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : Plane → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h₃ := h₁.comp p hfst
  have h₄ := h₂.comp p hsnd
  have h₅ : HasFDerivAt (chord γ) _ p := h₃.sub h₄
  rw [h₅.fderiv]
  change fderiv ℝ (lift γ) p.1 v.1 - fderiv ℝ (lift γ) p.2 v.2 = _
  simp only [fderiv_eq_smul_deriv]

private theorem chord_det {γ : ParameterCircle → Plane} (h : ContDiff ℝ 1 (lift γ)) (p : Plane) :
    (fderiv ℝ (chord γ) p).det = -(cross (deriv (lift γ) p.1) (deriv (lift γ) p.2)) := by
  change (fderiv ℝ (chord γ) p).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  have h₀ : fderiv ℝ (chord γ) p (1, 0) = deriv (lift γ) p.1 := by
    rw [chord_derivative h]; simp
  have h₁ : fderiv ℝ (chord γ) p (0, 1) = -(deriv (lift γ) p.2) := by
    rw [chord_derivative h]; simp
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    ContinuousLinearMap.coe_coe, h₀, h₁, Module.Basis.coe_finTwoProd_repr]
  simp [cross]
  ring

private theorem chord_det_ne {γ : ParameterCircle → Plane} (h : ContDiff ℝ 1 (lift γ))
    {p : Plane} (hp : cross (deriv (lift γ) p.1) (deriv (lift γ) p.2) ≠ 0) :
    (fderiv ℝ (chord γ) p).det ≠ 0 := by
  rw [chord_det h]
  exact neg_ne_zero.mpr hp

private theorem local_scalar_inj {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ)
    (ht : deriv f t ≠ 0) : ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ InjOn f U := by
  have hd : (fderiv ℝ f t).det ≠ 0 := by
    change ((fderiv ℝ f t).toLinearMap).det ≠ 0
    rw [LinearMap.det_ring]
    exact ht
  obtain ⟨e, he, hte⟩ := local_chart hf t hd
  exact ⟨e.source, e.open_source, hte, he ▸ e.injOn⟩

private theorem local_lift_inj {γ : ParameterCircle → Plane} (hf : ContDiff ℝ 1 (lift γ))
    (t : ℝ) (ht : deriv (lift γ) t ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ InjOn (lift γ) U := by
  have hd := (hf.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) t).hasDerivAt
  have hfst : HasFDerivAt (Prod.fst : Plane → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (lift γ t) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : Plane → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (lift γ t) := hasFDerivAt_snd
  by_cases hfirst : (deriv (lift γ) t).1 = 0
  · have hsecond : (deriv (lift γ) t).2 ≠ 0 := fun h => ht (Prod.ext hfirst h)
    have hs : deriv (fun x => (lift γ x).2) t = (deriv (lift γ) t).2 :=
      (hsnd.comp_hasDerivAt t hd).deriv
    obtain ⟨U, ho, hm, hi⟩ := local_scalar_inj hf.snd t (hs ▸ hsecond)
    exact ⟨U, ho, hm, fun a ha b hb hab => hi ha hb (congrArg Prod.snd hab)⟩
  · have hs : deriv (fun x => (lift γ x).1) t = (deriv (lift γ) t).1 :=
      (hfst.comp_hasDerivAt t hd).deriv
    obtain ⟨U, ho, hm, hi⟩ := local_scalar_inj hf.fst t (hs ▸ hfirst)
    exact ⟨U, ho, hm, fun a ha b hb hab => hi ha hb (congrArg Prod.fst hab)⟩

private def coincidences (γ : ParameterCircle → Plane) : Set Plane :=
  {p | lift γ p.1 = lift γ p.2 ∧ (p.1 : ParameterCircle) ≠ (p.2 : ParameterCircle)}

private theorem coincidences_closed {γ : ParameterCircle → Plane} (hf : ContDiff ℝ 1 (lift γ))
    (himm : ∀ t, deriv (lift γ) t ≠ 0) : IsClosed (coincidences γ) := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases h : lift γ p.1 = lift γ p.2
  · have hq : (p.1 : ParameterCircle) = (p.2 : ParameterCircle) := by
      by_contra hn
      exact hp ⟨h, hn⟩
    obtain ⟨U, ho, hm, hi⟩ := local_lift_inj hf p.1 (himm p.1)
    let shift : Plane → ℝ := fun x => x.2 + (p.1 - p.2)
    have hshift : Continuous shift := continuous_snd.add continuous_const
    have hquot (x : Plane) : ((shift x : ℝ) : ParameterCircle) = (x.2 : ParameterCircle) := by
      change (↑(x.2 + (p.1 - p.2)) : ParameterCircle) = ↑x.2
      rw [AddCircle.coe_add, AddCircle.coe_sub, hq, sub_self, add_zero]
    have hso : IsOpen (Prod.fst ⁻¹' U ∩ shift ⁻¹' U) :=
      (ho.preimage continuous_fst).inter (ho.preimage hshift)
    have hsp : p ∈ Prod.fst ⁻¹' U ∩ shift ⁻¹' U := by
      refine ⟨hm, ?_⟩
      have : shift p = p.1 := by dsimp [shift]; ring
      change shift p ∈ U
      rwa [this]
    refine Filter.mem_of_superset (hso.mem_nhds hsp) ?_
    intro x hx hxC
    have hx' : lift γ x.1 = lift γ (shift x) := by
      simpa only [lift, hquot x] using hxC.1
    have hx'' : x.1 = shift x := hi hx.1 hx.2 hx'
    exact hxC.2 ((congrArg (fun t : ℝ => (t : ParameterCircle)) hx'').trans (hquot x))
  · have hc := isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)
    exact Filter.mem_of_superset (hc.isOpen_compl.mem_nhds h) (fun _ hx hy => hx hy.1)

private theorem coincidences_finite {γ : ParameterCircle → Plane} (hf : ContDiff ℝ 1 (lift γ))
    (himm : ∀ t, deriv (lift γ) t ≠ 0) (htr : Transverse γ)
    {K : Set Plane} (hK : IsCompact K) : (K ∩ coincidences γ).Finite := by
  refine (hK.inter_right (coincidences_closed hf himm)).finite ?_
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  obtain ⟨e, he, hep⟩ := local_chart (chord_smooth hf) p
    (chord_det_ne hf (htr p.1 p.2 hp.2.2 hp.2.1))
  refine ⟨e.source, e.open_source, ?_⟩
  ext x
  constructor
  · intro hx
    apply mem_singleton_iff.mpr
    apply e.injOn hx.1 hep
    rw [he]
    exact (sub_eq_zero.mpr hx.2.2.1 : chord γ x = 0).trans
      (sub_eq_zero.mpr hp.2.1 : chord γ p = 0).symm
  · rintro rfl
    exact ⟨hep, hp⟩

private def rep (a : ℝ) (s : ParameterCircle) : ℝ := (AddCircle.equivIco 1 a s).val

private theorem rep_mem (a : ℝ) (s : ParameterCircle) : rep a s ∈ Ico a (a + 1) :=
  (AddCircle.equivIco 1 a s).property

private theorem rep_coe (a : ℝ) (s : ParameterCircle) : (rep a s : ParameterCircle) = s :=
  AddCircle.coe_equivIco

private def square (a : ℝ) : Set Plane := Icc a (a + 1) ×ˢ Icc a (a + 1)

private theorem square_compact (a : ℝ) : IsCompact (square a) := isCompact_Icc.prod isCompact_Icc

private def Avoids (γ : ParameterCircle → Plane) (a : ℝ) : Prop :=
  ∀ s t : ParameterCircle, s ≠ t → γ s = γ t → s ≠ (a : ParameterCircle) ∧ t ≠ (a : ParameterCircle)

private theorem exists_cut {γ : ParameterCircle → Plane} (hf : ContDiff ℝ 1 (lift γ))
    (himm : ∀ t, deriv (lift γ) t ≠ 0) (htr : Transverse γ) : ∃ a, Avoids γ a := by
  let S := square 0 ∩ coincidences γ
  have hS : S.Finite := coincidences_finite hf himm htr (square_compact 0)
  obtain ⟨a, ha, havoids⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    (hS.image Prod.fst)
  refine ⟨a, ?_⟩
  have aux (s t : ParameterCircle) (hn : s ≠ t) (he : γ s = γ t) : s ≠ (a : ParameterCircle) := by
    intro heq
    have hs : rep 0 s = a := by
      have ha' : a ∈ Ico (0 : ℝ) (0 + 1) := ⟨ha.1.le, by simpa using ha.2⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (rep_mem 0 s) ha').mp
        ((rep_coe 0 s).trans heq)
    apply havoids
    refine ⟨(rep 0 s, rep 0 t), ⟨⟨Ico_subset_Icc_self (rep_mem 0 s),
      Ico_subset_Icc_self (rep_mem 0 t)⟩, ?_⟩, hs⟩
    simpa only [coincidences, mem_ofPred_eq, lift, rep_coe] using And.intro he hn
  exact fun s t hn he => ⟨aux s t hn he, aux t s hn.symm he.symm⟩

private def orderedRoots (γ : ParameterCircle → Plane) (a : ℝ) : Set Plane :=
  (square a ∩ coincidences γ) ∩ {p | p.1 < p.2}

private theorem ordered_bounds {γ : ParameterCircle → Plane} {a : ℝ} (ha : Avoids γ a)
    {p : Plane} (hp : p ∈ orderedRoots γ a) : a < p.1 ∧ p.2 < a + 1 := by
  have hq := ha (p.1 : ParameterCircle) (p.2 : ParameterCircle) hp.1.2.2 hp.1.2.1
  have hs : a ≤ p.1 := hp.1.1.1.1
  have ht : p.2 ≤ a + 1 := hp.1.1.2.2
  refine ⟨lt_of_le_of_ne hs (fun he => hq.1 (by rw [← he])),
    lt_of_le_of_ne ht (fun he => hq.2 ?_)⟩
  rw [he, AddCircle.coe_add_period]

private theorem root_reps {γ : ParameterCircle → Plane} {a : ℝ} (ha : Avoids γ a)
    {p : Plane} (hp : p ∈ orderedRoots γ a) :
    p.1 ∈ Ico a (a + 1) ∧ p.2 ∈ Ico a (a + 1) := by
  have hb := ordered_bounds ha hp
  exact ⟨⟨hb.1.le, lt_trans hp.2 hb.2⟩, ⟨le_trans hb.1.le hp.2.le, hb.2⟩⟩

private theorem window_reps {a ε : ℝ} (hε : 0 < ε) {p : Plane}
    (hp : p ∈ window a ε) : p.1 ∈ Ico a (a + 1) ∧ p.2 ∈ Ico a (a + 1) := by
  obtain ⟨hl, hr, hm⟩ := hp
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem window_compact (a ε : ℝ) (hε : 0 < ε) : IsCompact (window a ε) := by
  have hclosed : IsClosed (window a ε) := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le (continuous_fst.add continuous_const) continuous_snd))
  refine (square_compact a).of_isClosed_subset hclosed ?_
  intro p hp
  obtain ⟨hs, ht⟩ := window_reps hε hp
  exact ⟨Ico_subset_Icc_self hs, Ico_subset_Icc_self ht⟩

private theorem exists_window {γ : ParameterCircle → Plane} {a : ℝ} (ha : Avoids γ a)
    (hfin : (orderedRoots γ a).Finite) :
    ∃ ε > (0 : ℝ), ∀ p ∈ orderedRoots γ a,
      a + ε < p.1 ∧ p.2 < a + 1 - ε ∧ p.1 + ε < p.2 := by
  let : Fintype (orderedRoots γ a) := hfin.fintype
  let V (p : orderedRoots γ a) : Set ℝ :=
    {ε | a + ε < p.val.1 ∧ p.val.2 < a + 1 - ε ∧ p.val.1 + ε < p.val.2}
  have hVo (p : orderedRoots γ a) : IsOpen (V p) :=
    (isOpen_lt (continuous_const.add continuous_id) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
        (isOpen_lt (continuous_const.add continuous_id) continuous_const))
  have hv0 (p : orderedRoots γ a) : (0 : ℝ) ∈ V p := by
    have hb := ordered_bounds ha p.property
    simpa only [V, mem_ofPred_eq, add_zero, sub_zero] using And.intro hb.1 (And.intro hb.2 p.property.2)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp
    (isOpen_iInter_of_finite hVo) 0 (mem_iInter.mpr hv0)
  refine ⟨r / 2, by positivity, ?_⟩
  intro p hp
  have hr' : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  exact mem_iInter.mp (hrV hr') ⟨p, hp⟩

private theorem window_interior {a ε : ℝ} {p : Plane}
    (hp : a + ε < p.1 ∧ p.2 < a + 1 - ε ∧ p.1 + ε < p.2) :
    p ∈ interior (window a ε) := by
  let S : Set Plane := {q | a + ε < q.1 ∧ q.2 < a + 1 - ε ∧ q.1 + ε < q.2}
  have hs : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt (continuous_fst.add continuous_const) continuous_snd))
  have hsub : S ⊆ window a ε := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  exact interior_maximal hsub hs hp

private theorem window_roots {γ : ParameterCircle → Plane} {a ε : ℝ} (hε : 0 < ε)
    (htrim : ∀ p ∈ orderedRoots γ a,
      a + ε < p.1 ∧ p.2 < a + 1 - ε ∧ p.1 + ε < p.2) :
    window a ε ∩ chord γ ⁻¹' ({0} : Set Plane) = orderedRoots γ a := by
  ext p
  constructor
  · intro hp
    have hrep := window_reps hε hp.1
    have ho : p.1 < p.2 := lt_of_lt_of_le (lt_add_of_pos_right _ hε) hp.1.2.2
    have hn : (p.1 : ParameterCircle) ≠ (p.2 : ParameterCircle) := fun he =>
      ho.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico hrep.1 hrep.2).mp he)
    exact ⟨⟨⟨Ico_subset_Icc_self hrep.1, Ico_subset_Icc_self hrep.2⟩,
      ⟨sub_eq_zero.mp (mem_singleton_iff.mp hp.2), hn⟩⟩, ho⟩
  · intro hp
    obtain ⟨h₁, h₂, h₃⟩ := htrim p hp
    exact ⟨⟨h₁.le, h₂.le, h₃.le⟩, mem_singleton_iff.mpr (sub_eq_zero.mpr hp.1.2.1)⟩

private theorem image_orderedRoots {γ : ParameterCircle → Plane} {a : ℝ} :
    (fun p : Plane => lift γ p.1) '' orderedRoots γ a = doublePoints γ := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1 : ParameterCircle), (p.2 : ParameterCircle), hp.1.2.2, rfl, hp.1.2.1.symm⟩
  · rintro ⟨s, t, hst, hs, ht⟩
    have hn : rep a s ≠ rep a t := fun he => hst (by
      simpa only [rep_coe] using congrArg (fun r : ℝ => (r : ParameterCircle)) he)
    have pair (u v : ParameterCircle) (hun : u ≠ v) (huv : rep a u < rep a v)
        (hu : γ u = x) (hv : γ v = x) :
        x ∈ (fun p : Plane => lift γ p.1) '' orderedRoots γ a := by
      refine ⟨(rep a u, rep a v), ⟨⟨⟨Ico_subset_Icc_self (rep_mem a u),
        Ico_subset_Icc_self (rep_mem a v)⟩, ?_⟩, huv⟩, ?_⟩
      · simpa only [coincidences, mem_ofPred_eq, lift, rep_coe] using And.intro (hu.trans hv.symm) hun
      · simpa only [lift, rep_coe] using hu
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact pair s t hst hlt hs ht
    · exact pair t s hst.symm hgt ht hs

private theorem injective_orderedRoots {γ : ParameterCircle → Plane} {a : ℝ}
    (ha : Avoids γ a) (htri : NoTriple γ) :
    InjOn (fun p : Plane => lift γ p.1) (orderedRoots γ a) := by
  intro p hp q hq hpq
  have hp' := root_reps ha hp
  have hq' := root_reps ha hq
  have hp₁ : lift γ p.1 = lift γ p.2 := hp.1.2.1
  have hq₁ : lift γ q.1 = lift γ q.2 := hq.1.2.1
  have hpne : (p.1 : ParameterCircle) ≠ (p.2 : ParameterCircle) := hp.1.2.2
  have hfst := htri (p.1 : ParameterCircle) (p.2 : ParameterCircle) (q.1 : ParameterCircle) hpne hp₁ hpq
  have hsnd := htri (p.1 : ParameterCircle) (p.2 : ParameterCircle) (q.2 : ParameterCircle) hpne hp₁ (hpq.trans hq₁)
  have h₁ : q.1 = p.1 ∨ q.1 = p.2 := hfst.imp
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hq'.1 hp'.1).mp
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hq'.1 hp'.2).mp
  have h₂ : q.2 = p.1 ∨ q.2 = p.2 := hsnd.imp
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hq'.2 hp'.1).mp
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hq'.2 hp'.2).mp
  have hpord : p.1 < p.2 := hp.2
  have hqord : q.1 < q.2 := hq.2
  rcases h₁ with he₁ | he₁ <;> rcases h₂ with he₂ | he₂
  · exfalso; linarith
  · exact Prod.ext he₁.symm he₂.symm
  · exfalso; linarith
  · exfalso; linarith

private theorem unsigned_integral (γ : ParameterCircle → Plane) (hf : ContDiff ℝ 1 (lift γ))
    (himm : ∀ t, deriv (lift γ) t ≠ 0) (htr : Transverse γ) (htri : NoTriple γ) :
    (doublePoints γ).Finite ∧
    ∃ a ε R : ℝ, 0 < ε ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        (∫⁻ p in window a ε ∩ chord γ ⁻¹' disk r,
          ENNReal.ofReal |cross (deriv (lift γ) p.1) (deriv (lift γ) p.2)|) /
          volume (disk r) = ((doublePoints γ).ncard : ℝ≥0∞) := by
  obtain ⟨a, ha⟩ := exists_cut hf himm htr
  have hfin : (orderedRoots γ a).Finite :=
    (coincidences_finite hf himm htr (square_compact a)).subset inter_subset_left
  have himage := image_orderedRoots (γ := γ) (a := a)
  have hc : (doublePoints γ).ncard = (orderedRoots γ a).ncard := by
    rw [← himage, (injective_orderedRoots ha htri).ncard_image]
  have hdouble : (doublePoints γ).Finite := himage ▸ hfin.image _
  obtain ⟨ε, hε, htrim⟩ := exists_window ha hfin
  have hroot := window_roots hε htrim
  have hroot_mem (p : Plane) (hp : p ∈ window a ε) (hz : chord γ p = 0) :
      p ∈ orderedRoots γ a := by
    rw [← hroot]
    exact ⟨hp, mem_singleton_iff.mpr hz⟩
  obtain ⟨R, hR, hformula⟩ := integral_near_roots (chord_smooth hf) (window_compact a ε hε)
    (fun p hp hz => window_interior (htrim p (hroot_mem p hp hz))) (fun p hp hz => by
      have h := hroot_mem p hp hz
      exact chord_det_ne hf (htr p.1 p.2 h.1.2.2 h.1.2.1))
  refine ⟨hdouble, a, ε, R, hε, hR, ?_⟩
  intro r hr hrR
  have h := hformula r hr hrR
  simp_rw [chord_det hf, abs_neg, hroot, ← hc] at h
  have hz : (0 : Plane) ∈ disk r := by
    change (0 : ℝ) ^ 2 + 0 ^ 2 < r ^ 2
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using pow_pos hr 2
  have hpos : volume (disk r) ≠ 0 := ((disk_open r).measure_pos volume ⟨0, hz⟩).ne'
  have htop : volume (disk r) ≠ ⊤ :=
    ((measure_mono (disk_subset_ball hr)).trans_lt measure_ball_lt_top).ne
  rw [h, ENNReal.mul_div_cancel_right hpos htop]

end OMA.P_mo_98575

theorem OMA.solution : type_of% @OMA.S_mo_98575.main := by
  exact OMA.P_mo_98575.unsigned_integral
