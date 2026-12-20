import OMAStatements.S_mo_366891

open Topology Set Filter
open scoped ContDiff

namespace OMA.S_mo_366891_Sol

open OMA.S_mo_366891

universe u

section Bundles

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X]
variable {P Q : BundleData X}

private lemma cutoff {x : X} {G : Set X} (hG : G ∈ 𝓝 x) :
    ∃ φ : C(X, ℝ), (∀ᶠ y in 𝓝 x, φ y = 1) ∧ (∀ y ∉ G, φ y = 0) ∧
      ∀ y, φ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨U, hU, hUc, hUG⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hG)
  obtain ⟨φ, h0, h1, hb⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hUc (disjoint_left.mpr fun _ hy hu => hy (hUG hu))
  exact ⟨φ, mem_of_superset hU (fun _ hy => h1 hy),
    fun _ hy => h0 (fun h => hy (interior_subset h)), hb⟩

private lemma localLift (hP : IsBundle P) (p : P.space) :
    ∃ σ : P.space → Sec P, ContinuousAt σ p ∧
      ∀ᶠ q in 𝓝 p, (σ q).val (P.pr q) = q := by
  rcases hP with ⟨V, _, _, _, _, _, _, charts⟩
  obtain ⟨O, e, d, ho, hp, he, hd, hd0, hpr, hde, _⟩ := charts (P.pr p)
  obtain ⟨K, hK, hKc, hKO⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hp)
  obtain ⟨φ, h1, h0, _⟩ := cutoff hK
  let F : V × X → P.space := fun z => d (z.2, (φ z.2 : ℂ) • z.1)
  have hz (v : V) (y : X) (hy : y ∉ K) : F (v,y) = P.zero y := by
    dsimp [F]
    simp [h0 y hy, hd0]
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨v,y⟩
    by_cases hy : y ∈ K
    · have h : Continuous (fun z : V × X => (z.2, (φ z.2 : ℂ) • z.1)) :=
        continuous_snd.prodMk
          ((Complex.continuous_ofReal.comp (φ.continuous.comp continuous_snd)).smul continuous_fst)
      exact (hd.continuousAt ((ho.prod isOpen_univ).mem_nhds ⟨hKO hy, trivial⟩)).comp h.continuousAt
    · apply (P.zero.continuous.comp (continuous_snd (X := V) (Y := X))).continuousAt.congr
      filter_upwards [continuous_snd.continuousAt (hKc.isOpen_compl.mem_nhds hy)] with z hz'
      exact (hz z.1 z.2 hz').symm
  let f : V → C(X, P.space) := fun v =>
    ⟨fun y => F (v,y), hc.comp (continuous_const.prodMk continuous_id)⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f hc
  have hsec (v : V) (y : X) : P.pr (f v y) = y := by
    change P.pr (F (v,y)) = y
    by_cases hy : y ∈ K
    · exact (hpr y (hKO hy) _).1
    · rw [hz v y hy, P.pr_zero]
  let S : V → Sec P := fun v => ⟨f v, hsec v⟩
  have hS : Continuous S := hf.subtype_mk _
  have hmem : P.pr ⁻¹' O ∈ 𝓝 p := (ho.preimage P.pr.continuous).mem_nhds hp
  refine ⟨S ∘ e, hS.continuousAt.comp (he.continuousAt hmem), ?_⟩
  filter_upwards [hmem, (P.pr.continuous.tendsto p).eventually h1] with q hq hφ
  change d (P.pr q, (φ (P.pr q) : ℂ) • e q) = q
  rw [hφ, Complex.ofReal_one, one_smul, hde q hq]

private lemma through (hP : IsBundle P) (p : P.space) :
    ∃ s : Sec P, s.val (P.pr p) = p := by
  obtain ⟨σ, _, hσ⟩ := localLift hP p
  exact ⟨σ p, hσ.self_of_nhds⟩

private lemma sameValue (H : Sec P ≃ₜ Sec Q) (hH : SectionLinear (P := P) (Q := Q) H)
    (s t : Sec P) (x : X) (hst : s.val x = t.val x) :
    (H s).val x = (H t).val x := by
  let J := {G : Set X // G ∈ 𝓝 x}
  letI : Nonempty J := ⟨⟨univ, univ_mem⟩⟩
  letI : IsDirected J (· ≥ ·) :=
    ⟨fun A B => ⟨⟨A.val ∩ B.val, inter_mem A.property B.property⟩,
      inter_subset_left, inter_subset_right⟩⟩
  choose φ h1 h0 hb using fun G : J => cutoff G.property
  let a : J → C(X, ℂ) := fun G =>
    ⟨fun y => (φ G y : ℂ), Complex.continuous_ofReal.comp (φ G).continuous⟩
  let r : J → Sec P := fun G => blend P (a G) (1 - a G) s t
  have hr (G : J) : (H (r G)).val x = (H s).val x := by
    unfold r
    rw [hH]
    change Q.mix (φ G x : ℂ) (1 - (φ G x : ℂ)) ((H s).val x) ((H t).val x) = _
    rw [(h1 G).self_of_nhds, Complex.ofReal_one, sub_self]
    exact Q.mix_left _ _ (((H s).property x).trans ((H t).property x).symm)
  have outside (G : J) (y : X) (hy : y ∉ G.val) : (r G).val y = t.val y := by
    change P.mix (φ G y : ℂ) (1 - (φ G y : ℂ)) (s.val y) (t.val y) = _
    rw [h0 G y hy, Complex.ofReal_zero, sub_zero]
    exact P.mix_right _ _ ((s.property y).trans (t.property y).symm)
  have ht : Tendsto r atBot (𝓝 t) := by
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK W hW hKW
    by_cases hx : x ∈ K
    · let F : ℝ × X → P.space := fun z =>
        P.mix (z.1 : ℂ) (1 - (z.1 : ℂ)) (s.val z.2) (t.val z.2)
      have hc : Continuous F := by
        let c : C(ℝ × X, ℂ) := ⟨_, Complex.continuous_ofReal.comp continuous_fst⟩
        exact P.mix_cont (TopCat.of (ℝ × X)) c (1 - c)
          ⟨_, s.val.continuous.comp continuous_snd⟩ ⟨_, t.val.continuous.comp continuous_snd⟩
          (fun z => (s.property z.2).trans (t.property z.2).symm)
      have hsub : Icc (0 : ℝ) 1 ×ˢ ({x} : Set X) ⊆ F ⁻¹' W := by
        rintro ⟨c,y⟩ ⟨_, hy⟩
        have : y = x := hy
        subst y
        change P.mix (c : ℂ) (1 - (c : ℂ)) (s.val x) (t.val x) ∈ W
        rw [hst, P.mix_same]
        exact hKW hx
      obtain ⟨A, B, _, hB, hA, hxB, hAB⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton (hW.preimage hc) hsub
      filter_upwards [eventually_le_atBot (⟨B, hB.mem_nhds (hxB rfl)⟩ : J)] with G hG
      intro y hy
      change (r G).val y ∈ W
      by_cases h : y ∈ G.val
      · exact hAB (a := (φ G y, y)) ⟨hA (hb G y), hG h⟩
      · rw [outside G y h]
        exact hKW hy
    · filter_upwards [eventually_le_atBot (⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hx⟩ : J)] with G hG
      intro y hy
      change (r G).val y ∈ W
      rw [outside G y (fun h => hG h hy)]
      exact hKW hy
  have hev : Continuous (fun s : Sec P => (H s).val x) :=
    (continuous_eval_const x).comp (continuous_subtype_val.comp H.continuous)
  haveI : T2Space Q.space := Q.haus
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun G => (hr G).symm))
    ((hev.tendsto t).comp ht)

private noncomputable def liftMap (hP : IsBundle P) (H : Sec P ≃ₜ Sec Q) (p : P.space) :
    Q.space := (H (through hP p).choose).val (P.pr p)

private lemma lift_apply (hP : IsBundle P) (H : Sec P ≃ₜ Sec Q)
    (hH : SectionLinear (P := P) (Q := Q) H) (s : Sec P) (x : X) :
    liftMap hP H (s.val x) = (H s).val x := by
  unfold liftMap
  let t := (through hP (s.val x)).choose
  have ht : t.val (P.pr (s.val x)) = s.val x := (through hP (s.val x)).choose_spec
  change (H t).val (P.pr (s.val x)) = _
  rw [s.property x] at ht ⊢
  exact sameValue H hH t s x ht

private lemma lift_cont (hP : IsBundle P) (H : Sec P ≃ₜ Sec Q)
    (hH : SectionLinear (P := P) (Q := Q) H) :
    Continuous (liftMap hP H) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨σ, hc, hσ⟩ := localLift hP p
  have he : ContinuousAt (fun q => (H (σ q)).val (P.pr q)) p :=
    (continuous_subtype_val.continuousAt.comp (H.continuous.continuousAt.comp hc)).eval
      P.pr.continuous.continuousAt
  apply he.congr
  filter_upwards [hσ] with q hq
  exact (lift_apply hP H hH (σ q) (P.pr q)).symm.trans (congrArg (liftMap hP H) hq)

private lemma bundleIso_iff_sectionIso (P Q : BundleData X) (hP : IsBundle P) (hQ : IsBundle Q) :
    BundleIso P Q ↔ SectionIso P Q := by
  constructor
  · rintro ⟨h, hpr, hmix⟩
    have hpr' (q : Q.space) : P.pr (h.symm q) = Q.pr q := by
      rw [← hpr, h.apply_symm_apply]
    let hfwd : C(P.space, Q.space) := ⟨h, h.continuous⟩
    let hbwd : C(Q.space, P.space) := ⟨h.symm, h.symm.continuous⟩
    let F : Sec P → Sec Q := fun s =>
      ⟨hfwd.comp s.val, fun x => (hpr (s.val x)).trans (s.property x)⟩
    let G : Sec Q → Sec P := fun t =>
      ⟨hbwd.comp t.val, fun x => (hpr' (t.val x)).trans (t.property x)⟩
    have hf : Continuous F :=
      ((ContinuousMap.continuous_postcomp hfwd).comp continuous_subtype_val).subtype_mk _
    have hg : Continuous G :=
      ((ContinuousMap.continuous_postcomp hbwd).comp continuous_subtype_val).subtype_mk _
    let H : Sec P ≃ₜ Sec Q :=
      { toFun := F
        invFun := G
        left_inv := fun s => Subtype.ext (ContinuousMap.ext fun x => h.symm_apply_apply (s.val x))
        right_inv := fun s => Subtype.ext (ContinuousMap.ext fun x => h.apply_symm_apply (s.val x))
        continuous_toFun := hf
        continuous_invFun := hg }
    refine ⟨H, fun a b s t => Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
    exact hmix (s.val x) (t.val x) ((s.property x).trans (t.property x).symm) (a x) (b x)
  · rintro ⟨H, hH⟩
    have hH' : SectionLinear (P := Q) (Q := P) H.symm := by
      intro a b s t
      apply H.injective
      rw [H.apply_symm_apply, hH, H.apply_symm_apply, H.apply_symm_apply]
    have hl : Function.LeftInverse (liftMap hQ H.symm) (liftMap hP H) := by
      intro p
      obtain ⟨s, hs⟩ := through hP p
      rw [← hs, lift_apply hP H hH, lift_apply hQ H.symm hH', H.symm_apply_apply]
    have hr : Function.RightInverse (liftMap hQ H.symm) (liftMap hP H) := by
      intro q
      obtain ⟨s, hs⟩ := through hQ q
      rw [← hs, lift_apply hQ H.symm hH', lift_apply hP H hH, H.apply_symm_apply]
    let h : P.space ≃ₜ Q.space :=
      { toFun := liftMap hP H
        invFun := liftMap hQ H.symm
        left_inv := hl
        right_inv := hr
        continuous_toFun := lift_cont hP H hH
        continuous_invFun := lift_cont hQ H.symm hH' }
    refine ⟨h, fun p => (H (through hP p).choose).property _, fun p q hpq a b => ?_⟩
    obtain ⟨s, hs⟩ := through hP p
    obtain ⟨t, ht⟩ := through hP q
    have ht' : t.val (P.pr p) = q := hpq.symm ▸ ht
    let ca := ContinuousMap.const X a
    let cb := ContinuousMap.const X b
    have hval := lift_apply hP H hH (blend P ca cb s t) (P.pr p)
    rw [hH] at hval
    change liftMap hP H (P.mix a b (s.val (P.pr p)) (t.val (P.pr p))) =
      Q.mix a b ((H s).val (P.pr p)) ((H t).val (P.pr p)) at hval
    rw [← lift_apply hP H hH s, ← lift_apply hP H hH t, hs, ht'] at hval
    exact hval

end Bundles

private lemma infiniteFiber_proof : InfiniteFiber := by
  intro n
  let p : Fin n → ℝ := fun j => (j.val : ℝ) / (2 * n + 2)
  let c : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x)
  have hc : ContDiff ℝ ∞ c := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hper (x : ℝ) : c (x + 1) = c x := by
    unfold c
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hmem (i : Fin n) : 2 * Real.pi * p i ∈ Icc (0 : ℝ) Real.pi := by
    constructor
    · unfold p
      positivity
    · have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      have h : p i ≤ 1 / 2 := by
        unfold p
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      nlinarith [Real.pi_pos]
  have hinj (i j : Fin n) (h : c (p i) = c (p j)) : i = j := by
    have hij := Real.injOn_cos (hmem i) (hmem j) h
    have hp : p i = p j := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hij
    have hv : (i.val : ℝ) = j.val :=
      (div_left_inj' (by positivity : (2 * (n : ℝ) + 2) ≠ 0)).mp hp
    exact Fin.ext (by exact_mod_cast hv)
  let f : Fin n → ℝ → ℂ := fun i x =>
    ∏ k ∈ Finset.univ.erase i, ((c x - c (p k) : ℝ) : ℂ)
  refine ⟨p, f, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · exact contDiff_prod fun k _ => Complex.ofRealCLM.contDiff.comp (hc.sub contDiff_const)
  · intro x
    simp only [f, hper]
  · simp only [f, Finset.prod_eq_zero_iff, Finset.mem_erase, Finset.mem_univ, and_true,
      Complex.ofReal_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨k, hk, h⟩
      exact fun he => hk ((hinj j k h).symm.trans he.symm)
    · exact fun h => ⟨j, h.symm, rfl⟩

private lemma sameSmoothModule_proof : SameSmoothModule := by
  let e : ℝ → ℂ := fun t => Complex.exp (Complex.I * Real.pi * t)
  let ei : ℝ → ℂ := fun t => (e t)⁻¹
  have hn (t : ℝ) : e t ≠ 0 := Complex.exp_ne_zero _
  have he_step (t : ℝ) : e (t + 1) = -e t := by
    dsimp [e]
    have h : Complex.I * Real.pi * ↑(t + 1) = Complex.I * Real.pi * t + Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hei_step (t : ℝ) : ei (t + 1) = -ei t := by
    unfold ei
    rw [he_step, inv_neg]
  have he_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => e p.1) := by
    have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact (contDiff_const.mul hc).cexp
  have hei_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ei p.1) :=
    he_smooth.inv fun p => hn p.1
  let F : Raw → Raw := fun s i p =>
    if i then s false p - e p.1 * s true p else s false p + e p.1 * s true p
  let G : Raw → Raw := fun w i p =>
    if i then (2 : ℂ)⁻¹ * ei p.1 * (w false p - w true p)
    else (2 : ℂ)⁻¹ * (w false p + w true p)
  let L : Raw ≃ Raw :=
    { toFun := F
      invFun := G
      left_inv := fun s => by
        funext i p
        cases i <;> dsimp [F, G, ei] <;> field_simp [hn] <;> ring
      right_inv := fun w => by
        funext i p
        cases i <;> dsimp [F, G, ei] <;> field_simp [hn] <;> ring }
  refine ⟨L, fun s => ⟨?_, ?_⟩, fun a s t => ?_⟩
  · rintro ⟨hs, hx, ht⟩
    refine ⟨fun i => ?_, fun i t x => ?_, fun i t x => ?_⟩
    · cases i
      · exact (hs false).add (he_smooth.mul (hs true))
      · exact (hs false).sub (he_smooth.mul (hs true))
    · cases i <;> dsimp [L, F] <;> rw [hx false, hx true]
    · cases i <;> dsimp [L, F] <;> rw [ht false, ht true, he_step] <;> simp <;> ring
  · rintro ⟨hw, hx, ht⟩
    have hinv : s = G (L s) := (L.left_inv s).symm
    rw [hinv]
    refine ⟨fun i => ?_, fun i t x => ?_, fun i t x => ?_⟩
    · cases i <;> dsimp [G]
      · exact contDiff_const.mul ((hw false).add (hw true))
      · exact (contDiff_const.mul hei_smooth).mul ((hw false).sub (hw true))
    · cases i <;> dsimp [G] <;> rw [hx false, hx true]
    · cases i <;> dsimp [G]
      · rw [ht false, ht true]
        simp
        ring
      · rw [ht false, ht true, hei_step]
        simp
        ring
  · funext i p
    cases i <;> dsimp [L, F] <;> ring

private lemma not_familyMap_proof : ¬ FamilyMap := by
  rintro ⟨f, hf⟩
  let g : ℝ → Bool := fun t => (f (t, (false, 1))).1
  have hg : Continuous g := continuous_fst.comp
    (f.continuous.comp (continuous_id.prodMk continuous_const))
  have hc : g 1 = g 0 :=
    isPreconnected_univ.constant hg.continuousOn (mem_univ 1) (mem_univ 0)
  have hstep : g 1 = !g 0 := by
    simpa [g] using congrArg Prod.fst (hf 0 (false, 1))
  rw [hc] at hstep
  cases h : g 0 <;> simp [h] at hstep

end OMA.S_mo_366891_Sol

theorem OMA.solution : type_of% @OMA.S_mo_366891.main :=
  ⟨fun _ _ _ P Q hP hQ => OMA.S_mo_366891_Sol.bundleIso_iff_sectionIso P Q hP hQ,
    OMA.S_mo_366891_Sol.infiniteFiber_proof,
    OMA.S_mo_366891_Sol.sameSmoothModule_proof,
    OMA.S_mo_366891_Sol.not_familyMap_proof⟩
