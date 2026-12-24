import OMAReductions.R_mo_497162_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_497162
open scoped ContDiff Topology
open Set Filter

namespace CurveArea

private abbrev E := Coordinate 1
private noncomputable def coord : E ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)

@[local simp] private theorem coord_apply (v : E) : coord v = v 0 := rfl

private noncomputable def area : RealTwoForm 1 :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((Complex.reCLM.comp (coord.toContinuousLinearMap.restrictScalars ℝ)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (Complex.imCLM.comp (coord.toContinuousLinearMap.restrictScalars ℝ))))

private theorem area_apply (v : Fin 2 → E) :
    area v = ((v 0) 0).re * ((v 1) 0).im - ((v 1) 0).re * ((v 0) 0).im := by
  simp [area, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth, Fin.succAbove, sub_eq_add_neg]

private theorem area_smul_complex (c : ℂ) (v : Fin 2 → E) :
    area (fun i => c • v i) = Complex.normSq c * area v := by
  simp only [area_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

private theorem area_pos {v : E} (hv : v ≠ 0) : 0 < area ![v, Complex.I • v] := by
  have hv' : v 0 ≠ 0 := by
    intro hz
    apply hv
    funext i
    fin_cases i
    exact hz
  simpa [area_apply, Complex.normSq_apply, sq, sub_eq_add_neg] using
    (Complex.normSq_pos.mpr hv')

private theorem closed (F : E → RealTwoForm 1) (u : E) : extDeriv F u = 0 := by
  ext v
  change (extDeriv F u).toAlternatingMap v = 0
  apply AlternatingMap.map_linearDependent
  intro h
  have hle := h.fintype_card_le_finrank
  rw [Module.finrank_pi_fintype] at hle
  norm_num [Complex.finrank_real_complex] at hle

variable {M : Type} [TopologicalSpace M]

private noncomputable def trans (B : Atlas 1 M) (a b : M) (u : E) : E := B b ((B a).symm u)
private def overlap (B : Atlas 1 M) (a b : M) : Set E :=
  (B a).target ∩ (B a).symm ⁻¹' (B b).source

private theorem open_overlap (B : Atlas 1 M) (a b : M) : IsOpen (overlap B a b) :=
  (B a).isOpen_inter_preimage_symm (B b).open_source

private theorem mem_overlap {B : Atlas 1 M} {a b x : M}
    (ha : x ∈ (B a).source) (hb : x ∈ (B b).source) : B a x ∈ overlap B a b :=
  ⟨(B a).map_source ha, by simpa only [mem_preimage, (B a).left_inv ha] using hb⟩

private theorem trans_apply {B : Atlas 1 M} {a b x : M} (ha : x ∈ (B a).source) :
    trans B a b (B a x) = B b x := by
  simp only [trans, (B a).left_inv ha]

private theorem trans_smooth {B : Atlas 1 M} (hB : ComplexAtlas B) (a b : M) :
    ContDiffOn ℂ ∞ (trans B a b) (overlap B a b) := by
  let L := coord.symm.toContinuousLinearMap
  let S := L ⁻¹' overlap B a b
  have hs : IsOpen S := (open_overlap B a b).preimage L.continuous
  have hd : DifferentiableOn ℂ (fun z => trans B a b (L z)) S := by
    intro z hz
    have ht : L z ∈ overlap B a b := hz
    have h := hB.2 a b ((B a).symm (L z)) ((B a).map_target ht.1) ht.2
    rw [(B a).right_inv ht.1] at h
    exact (h.comp z L.differentiableAt).differentiableWithinAt
  have hc : ContDiffOn ℂ ∞ (fun z => trans B a b (L z)) S := hd.contDiffOn hs
  have h := hc.comp coord.toContinuousLinearMap.contDiff.contDiffOn
    (show MapsTo coord (overlap B a b) S from fun u hu => by
      change coord.symm (coord u) ∈ overlap B a b
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hu)
  exact h.congr (fun u _ => by
    change trans B a b u = trans B a b (coord.symm (coord u))
    rw [ContinuousLinearEquiv.symm_apply_apply])

private noncomputable def d (B : Atlas 1 M) (a b : M) (u : E) : ℂ :=
  (fderiv ℂ (trans B a b) u (fun _ => 1)) 0

private theorem clm_smul (L : E →L[ℂ] E) (v : E) :
    L v = (L (fun _ => 1) 0) • v := by
  have hv : v = v 0 • (fun _ : Fin 1 => (1 : ℂ)) := by
    funext i
    fin_cases i
    simp
  conv_lhs => rw [hv, map_smul]
  funext i
  fin_cases i
  simp [mul_comm]

private theorem d_chain {B : Atlas 1 M} (hB : ComplexAtlas B) {a b c x : M}
    (ha : x ∈ (B a).source) (hb : x ∈ (B b).source) (hc : x ∈ (B c).source) :
    d B a c (B a x) = d B b c (B b x) * d B a b (B a x) := by
  have he : (fun u => trans B b c (trans B a b u)) =ᶠ[𝓝 (B a x)] trans B a c := by
    filter_upwards [(open_overlap B a b).mem_nhds (mem_overlap ha hb)] with u hu
    exact congrArg (B c) ((B b).left_inv hu.2)
  have h₁ := hB.2 a b x ha hb
  have h₂ : DifferentiableAt ℂ (trans B b c) (trans B a b (B a x)) := by
    rw [trans_apply ha]
    exact hB.2 b c x hb hc
  have h := (h₂.hasFDerivAt.comp (B a x) h₁.hasFDerivAt).congr_of_eventuallyEq he.symm
  have h' := h.fderiv
  change fderiv ℂ (trans B a c) (B a x) = _ at h'
  unfold d
  rw [h', ContinuousLinearMap.comp_apply, trans_apply ha,
    clm_smul (fderiv ℂ (trans B b c) (B b x))]
  rfl

private theorem d_self {B : Atlas 1 M} {a x : M} (ha : x ∈ (B a).source) :
    d B a a (B a x) = 1 := by
  have he : trans B a a =ᶠ[𝓝 (B a x)] (fun u => u) := by
    filter_upwards [(B a).open_target.mem_nhds ((B a).map_source ha)] with u hu
    exact (B a).right_inv hu
  unfold d
  rw [he.fderiv_eq]
  change fderiv ℂ id (B a x) (fun _ => 1) 0 = 1
  rw [fderiv_id, ContinuousLinearMap.id_apply]

private theorem d_ne_zero {B : Atlas 1 M} (hB : ComplexAtlas B) {a b x : M}
    (ha : x ∈ (B a).source) (hb : x ∈ (B b).source) : d B a b (B a x) ≠ 0 := by
  intro hz
  have hh := d_chain hB ha hb ha
  rw [d_self ha, hz, mul_zero] at hh
  exact one_ne_zero hh

private theorem trans_weight {B : Atlas 1 M} (hB : ComplexAtlas B) (a b : M) :
    ContDiffOn ℝ ∞ (fun u => Complex.normSq (d B a b u)) (overlap B a b) := by
  have h := (contDiffOn_infty_iff_fderiv_of_isOpen (open_overlap B a b)).mp
    (trans_smooth hB a b)
  have h' : ContDiffOn ℂ ∞ (d B a b) (overlap B a b) := by
    exact (contDiffOn_apply ℂ ℂ 0 _).comp
      (h.2.clm_apply (contDiffOn_const (c := (fun _ : Fin 1 => (1 : ℂ))))) (mapsTo_univ _ _)
  have hr : ContDiffOn ℝ ∞ (d B a b) (overlap B a b) :=
    ContDiffOn.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ) h'
  have hRe := Complex.reCLM.contDiff.contDiffOn.comp hr (mapsTo_univ _ _)
  have hIm := Complex.imCLM.contDiff.contDiffOn.comp hr (mapsTo_univ _ _)
  simpa only [Complex.normSq_apply, Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]
    using (hRe.mul hRe).add (hIm.mul hIm)

private theorem find_bumps (B : Atlas 1 M) (hB : ComplexAtlas B) :
    ∀ i : M, ∃ f : ContDiffBump (B i i),
      Metric.closedBall (B i i) f.rOut ⊆ (B i).target := by
  intro i
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (B i).open_target (B i i) ((B i).map_source (hB.1 i))
  refine ⟨⟨r / 4, r / 2, by linarith, by linarith⟩, ?_⟩
  exact (Metric.closedBall_subset_ball (by dsimp; linarith)).trans hs

-- Each coefficient is a bump-weighted copy of the Euclidean area in chart i,
-- expressed in chart a and extended by zero off the overlap.
private noncomputable def piece (B : Atlas 1 M) (i : M) (f : ContDiffBump (B i i))
    (a : M) (u : E) : ℝ := by
  classical
  exact if u ∈ overlap B a i then f (trans B a i u) * Complex.normSq (d B a i u) else 0

private theorem piece_smooth [T2Space M] {B : Atlas 1 M} (hB : ComplexAtlas B) {i : M}
    (f : ContDiffBump (B i i)) (hf : Metric.closedBall (B i i) f.rOut ⊆ (B i).target)
    (a : M) : ContDiffOn ℝ ∞ (piece B i f a) (B a).target := by
  classical
  intro u hu
  by_cases h : u ∈ overlap B a i
  · have hs : ContDiffOn ℝ ∞ (trans B a i) (overlap B a i) :=
      ContDiffOn.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ) (trans_smooth hB a i)
    have hf' : ContDiff ℝ ∞ (f : E → ℝ) := f.contDiff
    have hp := (hf'.contDiffOn.comp hs (mapsTo_univ _ _)).mul (trans_weight hB a i)
    have hp' : ContDiffOn ℝ ∞ (piece B i f a) (overlap B a i) :=
      hp.congr (fun z hz => by simp [piece, hz])
    exact (hp'.contDiffAt ((open_overlap B a i).mem_nhds h)).contDiffWithinAt
  · let K := (B i).symm '' Metric.closedBall (B i i) f.rOut
    have hc : IsClosed K :=
      ((isCompact_closedBall _ _).image_of_continuousOn ((B i).continuousOn_symm.mono hf)).isClosed
    have hk : K ⊆ (B i).source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (B i).map_target (hf hz)
    have hn : (B a).target ∩ (B a).symm ⁻¹' Kᶜ ∈ 𝓝 u :=
      ((B a).isOpen_inter_preimage_symm hc.isOpen_compl).mem_nhds
        ⟨hu, fun hz => h ⟨hu, hk hz⟩⟩
    have he : piece B i f a =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      filter_upwards [hn] with z hz
      by_cases hz' : z ∈ overlap B a i
      · have hzero : f (trans B a i z) = 0 := by
          by_contra hne
          have hm : trans B a i z ∈ Metric.ball (B i i) f.rOut := by
            rw [← f.support_eq]
            exact hne
          apply hz.2
          exact ⟨_, Metric.ball_subset_closedBall hm, (B i).left_inv hz'.2⟩
        simp [piece, hz', hzero]
      · simp [piece, hz']
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

private theorem piece_chain {B : Atlas 1 M} (hB : ComplexAtlas B) {i : M}
    (f : ContDiffBump (B i i)) {a b x : M} (ha : x ∈ (B a).source) (hb : x ∈ (B b).source) :
    piece B i f a (B a x) = piece B i f b (B b x) * Complex.normSq (d B a b (B a x)) := by
  classical
  by_cases hi : x ∈ (B i).source
  · rw [piece, if_pos (mem_overlap ha hi), piece, if_pos (mem_overlap hb hi),
      trans_apply ha, trans_apply hb, d_chain hB ha hb hi, map_mul, mul_assoc]
  · have hn (j : M) (hj : x ∈ (B j).source) : B j x ∉ overlap B j i := by
      intro h
      exact hi (by simpa only [mem_preimage, (B j).left_inv hj] using h.2)
    rw [piece, if_neg (hn a ha), piece, if_neg (hn b hb), zero_mul]

private theorem piece_nonneg {B : Atlas 1 M} {i : M} (f : ContDiffBump (B i i))
    (a : M) (u : E) : 0 ≤ piece B i f a u := by
  unfold piece
  split
  · exact mul_nonneg f.nonneg (Complex.normSq_nonneg _)
  · exact le_rfl

end CurveArea

open CurveArea

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_497162_R1.H1 := by
  intro M _ _ _ _ B hB
  classical
  choose f hf using find_bumps B hB
  let U (i : M) := (B i).source ∩ (B i) ⁻¹' Metric.ball (B i i) (f i).rOut
  have ho (i : M) : IsOpen (U i) := (B i).isOpen_inter_preimage Metric.isOpen_ball
  have hcover : (univ : Set M) ⊆ ⋃ i, U i := fun x _ =>
    mem_iUnion.mpr ⟨x, hB.1 x, Metric.mem_ball_self ((f x).rIn_pos.trans (f x).rIn_lt_rOut)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  let g (a : M) (u : E) := ∑ i ∈ s, piece B i (f i) a u
  have hg (a : M) : ContDiffOn ℝ ∞ (g a) (B a).target :=
    ContDiffOn.sum (fun i _ => piece_smooth hB (f i) (hf i) a)
  have hgpos (a : M) (u : E) (hu : u ∈ (B a).target) : 0 < g a u := by
    let x := (B a).symm u
    have ha : x ∈ (B a).source := (B a).map_target hu
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    have hz : 0 < piece B i (f i) a (B a x) := by
      rw [piece, if_pos (mem_overlap ha hxi.1), trans_apply ha]
      exact mul_pos ((f i).pos_of_mem_ball hxi.2) (Complex.normSq_pos.mpr (d_ne_zero hB ha hxi.1))
    rw [← (B a).right_inv hu]
    apply Finset.sum_pos' (fun j _ => piece_nonneg (f j) a (B a x))
    exact ⟨i, hi, hz⟩
  refine ⟨fun a u => g a u • area, fun a => (hg a).smul contDiffOn_const, ?_, ?_⟩
  · intro a b x ha hb
    change g a (B a x) • area = (g b (B b x) • area).compContinuousLinearMap
      (fderiv ℝ (trans B a b) (B a x))
    have h : g a (B a x) = g b (B b x) * Complex.normSq (d B a b (B a x)) := by
      simp only [g, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => piece_chain hB (f i) ha hb
    have hd : DifferentiableAt ℂ (trans B a b) (B a x) := hB.2 a b x ha hb
    ext v
    rw [h, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      hd.fderiv_restrictScalars (𝕜 := ℝ)]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change _ = _ * area (fun i => (fderiv ℂ (trans B a b) (B a x)) (v i))
    have hv : (fun i => (fderiv ℂ (trans B a b) (B a x)) (v i)) =
        (fun i => d B a b (B a x) • v i) :=
      funext (fun i => clm_smul _ (v i))
    rw [hv, area_smul_complex, mul_assoc]
  · intro a u hu
    refine ⟨closed _ _, ?_, ?_⟩
    · intro v w
      have h : (fun i : Fin 2 => Complex.I • (![v,w] : Fin 2 → E) i) = ![Complex.I • v, Complex.I • w] := by
        funext i
        fin_cases i <;> rfl
      rw [← h, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
        area_smul_complex, Complex.normSq_I, one_mul]
    · intro v hv
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact mul_pos (hgpos a u hu) (area_pos hv)
