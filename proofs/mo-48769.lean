import OMAStatements.S_mo_48769
import Mathlib

namespace OMA.W3017e
open OMA.S_mo_48769 Set Filter Topology Module
open scoped ContDiff RealInnerProductSpace

/-- Local name for the ambient space. -/
abbrev Ambient (N : ℕ) := OMA.S_mo_48769.Rn N

/-- Local name for a smooth three-dimensional submanifold. -/
abbrev EmbeddedThree {N : ℕ} (S : Set (Ambient N)) : Prop := OMA.S_mo_48769.IsSmoothSubmfd 3 S

variable {N : ℕ}

def TS (S : Set (Ambient N)) (x : Ambient N) : Set (Ambient N) :=
  {v | ∃ γ : ℝ → Ambient N, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S}

lemma deriv_mem (V : Submodule ℝ (Ambient N)) (g : ℝ → Ambient N) (w : Ambient N)
    (hg : HasDerivAt g w 0) (hev : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ V) : w ∈ V := by
  have hV : IsClosed (V : Set (Ambient N)) := V.closed_of_finiteDimensional
  have h1 := hasDerivAt_iff_tendsto_slope.1 hg
  apply hV.mem_of_tendsto h1
  have h0 : g 0 ∈ V := hev.self_of_nhds
  filter_upwards [nhdsWithin_le_nhds hev] with t ht
  rw [slope_def_module]
  exact V.smul_mem _ (V.sub_mem ht h0)

section chart
variable (e : OpenPartialHomeomorph (Ambient N) (Ambient N))
  (he : ContDiffOn ℝ ∞ e e.source) (hs : ContDiffOn ℝ ∞ e.symm e.target)
include he hs

omit hs in
lemma dA {x : Ambient N} (hx : x ∈ e.source) : DifferentiableAt ℝ e x :=
  (he.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hx)

omit he in
lemma dB {x : Ambient N} (hx : x ∈ e.source) : DifferentiableAt ℝ e.symm (e x) :=
  (hs.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds (e.map_source hx))

lemma comp1 {x : Ambient N} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ _ := by
  have h1 : HasFDerivAt (e.symm ∘ e) ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) x :=
    (dB e hs hx).hasFDerivAt.comp x (dA e he hx).hasFDerivAt
  have h2 : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inverse hx)
  exact h1.unique h2

lemma chartTS (S : Set (Ambient N)) (V : Submodule ℝ (Ambient N))
    (hV : e.source ∩ S = e.source ∩ (e ⁻¹' (V : Set (Ambient N))))
    {x : Ambient N} (hx : x ∈ e.source) (hxS : x ∈ S) :
    TS S x = ((V.map (fderiv ℝ e.symm (e x)).toLinearMap : Submodule ℝ (Ambient N)) :
      Set (Ambient N)) := by
  have hxV : e x ∈ V := by
    have : x ∈ e.source ∩ S := ⟨hx, hxS⟩
    rw [hV] at this
    exact this.2
  ext v
  constructor
  · rintro ⟨γ, hγ0, hγd, hγS⟩
    have hγc : ContinuousAt γ 0 := hγd.continuousAt
    have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source := by
      apply hγc.preimage_mem_nhds
      rw [hγ0]
      exact e.open_source.mem_nhds hx
    have hd : HasDerivAt (e ∘ γ) (fderiv ℝ e x v) 0 := by
      have : HasFDerivAt e (fderiv ℝ e x) (γ 0) := by rw [hγ0]; exact (dA e he hx).hasFDerivAt
      exact this.comp_hasDerivAt 0 hγd
    have hmem : fderiv ℝ e x v ∈ V := by
      apply deriv_mem V _ _ hd
      filter_upwards [hsrc, hγS] with t h1 h2
      have : γ t ∈ e.source ∩ S := ⟨h1, h2⟩
      rw [hV] at this
      exact this.2
    refine ⟨fderiv ℝ e x v, hmem, ?_⟩
    have := congrArg (fun L => L v) (comp1 e he hs hx)
    simpa using this
  · rintro ⟨w, hwV, rfl⟩
    refine ⟨fun t => e.symm (e x + t • w), by simp [e.left_inv hx], ?_, ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => e x + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (e x)
      have h3 : e x + (0 : ℝ) • w = e x := by simp
      have h2 : HasFDerivAt e.symm (fderiv ℝ e.symm (e x)) (e x + (0 : ℝ) • w) := by
        rw [h3]; exact (dB e hs hx).hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    · have hc : ContinuousAt (fun t : ℝ => e x + t • w) 0 := by fun_prop
      have htg : ∀ᶠ t in 𝓝 (0 : ℝ), e x + t • w ∈ e.target := by
        apply hc.preimage_mem_nhds
        simp only [zero_smul, add_zero]
        exact e.open_target.mem_nhds (e.map_source hx)
      filter_upwards [htg] with t ht
      have h1 : e.symm (e x + t • w) ∈ e.source := e.map_target ht
      have h2 : e.symm (e x + t • w) ∈ e.source ∩ (e ⁻¹' (V : Set (Ambient N))) := by
        refine ⟨h1, ?_⟩
        show e (e.symm (e x + t • w)) ∈ V
        rw [e.right_inv ht]
        exact V.add_mem hxV (V.smul_mem t hwV)
      rw [← hV] at h2
      exact h2.2

lemma dinv_inj {x : Ambient N} (hx : x ∈ e.source) :
    Function.Injective (fderiv ℝ e.symm (e x)).toLinearMap := by
  rw [LinearMap.injective_iff_surjective]
  intro y
  refine ⟨fderiv ℝ e x y, ?_⟩
  have := congrArg (fun L => L y) (comp1 e he hs hx)
  simpa using this

end chart


section geom
variable (hN : 4 ≤ N)

def j0 : Fin N := ⟨0, by omega⟩
def j1 : Fin N := ⟨1, by omega⟩
def j2 : Fin N := ⟨2, by omega⟩
def j3 : Fin N := ⟨3, by omega⟩

noncomputable def bv (i : Fin N) : Ambient N := EuclideanSpace.single i (1 : ℝ)

noncomputable def dk (p q : ℝ) : Ambient N := p • bv (j0 hN) + q • bv (j1 hN)

noncomputable def cc (θ : ℝ) : Ambient N := dk hN (Real.cos θ / 2) (Real.sin θ / 2)

noncomputable def nn (θ : ℝ) : Ambient N :=
  Real.cos (θ / 2) • bv (j2 hN) + Real.sin (θ / 2) • bv (j3 hN)

def Disk : Set (Ambient N) := (fun q : ℝ × ℝ => dk hN q.1 q.2) '' {q | q.1 ^ 2 + q.2 ^ 2 ≤ 1}

def Band : Set (Ambient N) :=
  (fun q : ℝ × ℝ => cc hN q.1 + q.2 • nn hN q.1) '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-1/4) (1/4))

def KK : Set (Ambient N) := Disk hN ∪ Band hN

def Dp : Set (Ambient N) := (fun q : ℝ × ℝ => dk hN q.1 q.2) '' {q | q.1 ^ 2 + q.2 ^ 2 ≤ 1/4}

noncomputable def PP : Submodule ℝ (Ambient N) := Submodule.span ℝ {bv (j0 hN), bv (j1 hN)}

lemma bv_apply (i j : Fin N) : bv i j = if j = i then 1 else 0 := by
  simp [bv]

lemma inner_bv (i : Fin N) (v : Ambient N) : ⟪bv i, v⟫ = v i := by
  simp [bv, EuclideanSpace.inner_single_left]

lemma dk_apply (p q : ℝ) (j : Fin N) :
    dk hN p q j = (if j = j0 hN then p else 0) + (if j = j1 hN then q else 0) := by
  simp [dk, bv_apply]

lemma nn_apply (θ : ℝ) (j : Fin N) :
    nn hN θ j = (if j = j2 hN then Real.cos (θ / 2) else 0) +
      (if j = j3 hN then Real.sin (θ / 2) else 0) := by
  simp [nn, bv_apply]

lemma jne : j0 hN ≠ j1 hN ∧ j0 hN ≠ j2 hN ∧ j0 hN ≠ j3 hN ∧ j1 hN ≠ j2 hN ∧ j1 hN ≠ j3 hN ∧
    j2 hN ≠ j3 hN := by
  simp [j0, j1, j2, j3, Fin.ext_iff]

lemma finrank_PP : finrank ℝ (PP hN) = 2 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  have hli : LinearIndependent ℝ ![bv (j0 hN), bv (j1 hN)] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have e0 := congrArg (fun v : Ambient N => v (j0 hN)) h
    have e1 := congrArg (fun v : Ambient N => v (j1 hN)) h
    simp [bv_apply, h01, Ne.symm h01] at e0 e1
    exact ⟨e0, e1⟩
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty] at this
  unfold PP
  simpa using this

lemma nn_perp (θ : ℝ) : nn hN θ ∈ (PP hN)ᗮ := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hu
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_bv, inner_bv, nn_apply,
    nn_apply]
  simp [h02, h03, h12, h13]

lemma nn_ne (θ : ℝ) : nn hN θ ≠ 0 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  intro h
  have e2 := congrArg (fun v : Ambient N => v (j2 hN)) h
  have e3 := congrArg (fun v : Ambient N => v (j3 hN)) h
  simp [nn_apply, h23, Ne.symm h23] at e2 e3
  have := Real.sin_sq_add_cos_sq (θ / 2)
  rw [e2, e3] at this
  norm_num at this

lemma cc_2pi : cc hN (2 * Real.pi) = cc hN 0 := by simp [cc]

lemma nn_2pi : nn hN (2 * Real.pi) = -nn hN 0 := by
  simp [nn, mul_div_cancel_left₀]

lemma Dp_sub : Dp hN ⊆ KK hN := by
  rintro _ ⟨q, hq, rfl⟩
  left
  refine ⟨q, ?_, rfl⟩
  simp only [mem_ofPred_eq] at hq ⊢
  linarith

lemma cc_mem (θ : ℝ) : cc hN θ ∈ Dp hN := by
  refine ⟨(Real.cos θ / 2, Real.sin θ / 2), ?_, rfl⟩
  simp only [mem_ofPred_eq]
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma zero_mem_Dp : (0 : Ambient N) ∈ Dp hN := ⟨(0, 0), by norm_num, by simp [dk]⟩

lemma smul_mem_Dp {x : Ambient N} (hx : x ∈ Dp hN) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s • x ∈ Dp hN := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨(s * q.1, s * q.2), ?_, ?_⟩
  · simp only [mem_ofPred_eq] at hq ⊢
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  · simp [dk, smul_add, smul_smul]

lemma norm_Dp {x : Ambient N} (hx : x ∈ Dp hN) : ‖x‖ ≤ 1 / 2 := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  simp only [mem_ofPred_eq] at hq
  have h1 : ‖dk hN q.1 q.2‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [dk, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_bv, bv_apply]
    simp [h01, Ne.symm h01]
    ring
  nlinarith [norm_nonneg (dk hN q.1 q.2)]

lemma Dp_compact : IsCompact (Dp hN) := by
  apply IsCompact.image _ (by unfold dk; fun_prop)
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun q hq => ?_⟩
    simp only [mem_ofPred_eq] at hq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]

end geom


lemma proj_formula (K : Submodule ℝ (Ambient N)) (hK1 : finrank ℝ K = 1) (w : Ambient N)
    (hw : w ≠ 0) (hwK : w ∈ K) (u : Ambient N) :
    K.starProjection u = (⟪w, u⟫ / ‖w‖ ^ 2) • w := by
  have hK : K = ℝ ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).2 hwK) (by rw [finrank_span_singleton hw, hK1])).symm
  subst hK
  rw [Submodule.starProjection_singleton]
  simp

noncomputable def chainSeq (F : Ambient N × Ambient N → Ambient N) (u0 : Ambient N) (n : ℕ) :
    ℕ → Ambient N → Ambient N
  | 0 => fun _ => u0
  | k + 1 => fun x => ‖F ((((k + 1 : ℕ) : ℝ) / n) • x, chainSeq F u0 n k x)‖⁻¹ •
      F ((((k + 1 : ℕ) : ℝ) / n) • x, chainSeq F u0 n k x)

section core
variable (hN : 4 ≤ N) (S : Set (Ambient N))

noncomputable def Tm (x : Ambient N) : Submodule ℝ (Ambient N) := Submodule.span ℝ (TS S x)

noncomputable def Lm (x : Ambient N) : Submodule ℝ (Ambient N) := Tm S x ⊓ (PP hN)ᗮ

lemma Tm_chart (e : OpenPartialHomeomorph (Ambient N) (Ambient N))
    (he : ContDiffOn ℝ ∞ e e.source) (hs : ContDiffOn ℝ ∞ e.symm e.target)
    (V : Submodule ℝ (Ambient N))
    (hV : e.source ∩ S = e.source ∩ (e ⁻¹' (V : Set (Ambient N))))
    {x : Ambient N} (hx : x ∈ e.source) (hxS : x ∈ S) :
    Tm S x = V.map (fderiv ℝ e.symm (e x)).toLinearMap := by
  rw [Tm, chartTS e he hs S V hV hx hxS, Submodule.span_eq]

lemma finrank_Tm (hS : EmbeddedThree S) {x : Ambient N} (hx : x ∈ S) :
    finrank ℝ (Tm S x) = 3 := by
  obtain ⟨e, hxe, he, hs, V, hV3, hV⟩ := hS x hx
  rw [Tm_chart S e he hs V hV hxe hx, ← hV3]
  exact (Submodule.equivMapOfInjective _ (dinv_inj e he hs hxe) V).finrank_eq.symm

variable {hN S}

lemma bv_TS (hK : KK hN ⊆ S) {x : Ambient N} (hx : x ∈ Dp hN) :
    bv (j0 hN) ∈ TS S x ∧ bv (j1 hN) ∈ TS S x := by
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [mem_ofPred_eq] at hq
  have hball : Metric.ball (0 : ℝ) (1/4) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  constructor
  · refine ⟨fun t => dk hN (q.1 + t) q.2, by simp, ?_, ?_⟩
    · have := (((hasDerivAt_id' (0 : ℝ)).const_add q.1).smul_const (bv (j0 hN))).add_const
        (q.2 • bv (j1 hN))
      simpa [dk] using this
    · filter_upwards [hball] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      apply hK
      left
      refine ⟨(q.1 + t, q.2), ?_, rfl⟩
      simp only [mem_ofPred_eq]
      have : t ^ 2 < 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (q.1 - t), sq_nonneg q.2]
  · refine ⟨fun t => dk hN q.1 (q.2 + t), by simp, ?_, ?_⟩
    · have := (((hasDerivAt_id' (0 : ℝ)).const_add q.2).smul_const (bv (j1 hN))).const_add
        (q.1 • bv (j0 hN))
      simpa [dk] using this
    · filter_upwards [hball] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      apply hK
      left
      refine ⟨(q.1, q.2 + t), ?_, rfl⟩
      simp only [mem_ofPred_eq]
      have : t ^ 2 < 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (q.2 - t), sq_nonneg q.1]

lemma nn_TS (hK : KK hN ⊆ S) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    nn hN θ ∈ TS S (cc hN θ) := by
  have hball : Metric.ball (0 : ℝ) (1/4) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  refine ⟨fun t => cc hN θ + t • nn hN θ, by simp, ?_, ?_⟩
  · have := ((hasDerivAt_id' (0 : ℝ)).smul_const (nn hN θ)).const_add (cc hN θ)
    simpa using this
  · filter_upwards [hball] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    apply hK
    right
    exact ⟨(θ, t), ⟨hθ, ⟨by linarith, by linarith⟩⟩, rfl⟩

lemma PP_le (hK : KK hN ⊆ S) {x : Ambient N} (hx : x ∈ Dp hN) : PP hN ≤ Tm S x := by
  rw [PP, Submodule.span_le]
  intro v hv
  rcases hv with rfl | hv
  · exact Submodule.subset_span (bv_TS hK hx).1
  · rw [mem_singleton_iff] at hv; subst hv; exact Submodule.subset_span (bv_TS hK hx).2

lemma finrank_Lm (hS : EmbeddedThree S) (hK : KK hN ⊆ S) {x : Ambient N} (hx : x ∈ Dp hN) :
    finrank ℝ (Lm hN S x) = 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Tm S x) (PP hN)ᗮ
  have hsup : Tm S x ⊔ (PP hN)ᗮ = ⊤ := by
    apply eq_top_iff.2
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := PP hN)]
    exact sup_le_sup_right (PP_le hK hx) _
  rw [hsup, finrank_top, finrank_euclideanSpace_fin, finrank_Tm S hS (hK (Dp_sub hN hx))] at h1
  have h2 := Submodule.finrank_add_finrank_orthogonal (PP hN)
  rw [finrank_euclideanSpace_fin, finrank_PP] at h2
  unfold Lm
  omega


lemma F_cont (hS : EmbeddedThree S) (hK : KK hN ⊆ S) :
    ContinuousOn (fun z : Ambient N × Ambient N => (Lm hN S z.1).starProjection z.2)
      (Dp hN ×ˢ univ) := by
  rintro ⟨x0, u0⟩ ⟨hx0, -⟩
  have hx0S : x0 ∈ S := hK (Dp_sub hN hx0)
  obtain ⟨e, hxe, he, hs, V, hV3, hV⟩ := hS x0 hx0S
  have hL0 := finrank_Lm hS hK hx0
  obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Lm hN S x0) (by
    intro h; rw [h, finrank_bot] at hL0; exact zero_ne_one hL0)
  have hyT : y ∈ Tm S x0 := hyL.1
  rw [Tm_chart S e he hs V hV hxe hx0S] at hyT
  obtain ⟨v, hvV, hvy⟩ := hyT
  set w : Ambient N → Ambient N :=
    fun x => (PP hN)ᗮ.starProjection (fderiv ℝ e.symm (e x) v) with hw
  have hwx0 : w x0 = y := by
    simp only [hw]
    have : fderiv ℝ e.symm (e x0) v = y := hvy
    rw [this]
    exact (Submodule.starProjection_eq_self_iff).2 hyL.2
  have hwc : ContinuousOn w e.source := by
    have h1 : ContinuousOn (fun x => fderiv ℝ e.symm (e x)) e.source :=
      (hs.continuousOn_fderiv_of_isOpen e.open_target (by simp)).comp e.continuousOn
        (fun x hx => e.map_source hx)
    exact (PP hN)ᗮ.starProjection.continuous.comp_continuousOn (h1.clm_apply continuousOn_const)
  have hwca : ContinuousAt w x0 := hwc.continuousAt (e.open_source.mem_nhds hxe)
  have hwmem : ∀ x ∈ Dp hN, x ∈ e.source → w x ∈ Lm hN S x := by
    intro x hx hxs
    have hxS := hK (Dp_sub hN hx)
    refine ⟨?_, Submodule.starProjection_apply_mem _ _⟩
    have hT : fderiv ℝ e.symm (e x) v ∈ Tm S x := by
      rw [Tm_chart S e he hs V hV hxs hxS]; exact ⟨v, hvV, rfl⟩
    simp only [hw]
    rw [Submodule.starProjection_orthogonal_val]
    exact (Tm S x).sub_mem hT (PP_le hK hx (Submodule.starProjection_apply_mem _ _))
  set G : Ambient N × Ambient N → Ambient N :=
    fun z => (⟪w z.1, z.2⟫ / ‖w z.1‖ ^ 2) • w z.1 with hG
  have hy2 : ‖w x0‖ ^ 2 ≠ 0 := by rw [hwx0]; positivity
  have h1 : ContinuousAt (fun z : Ambient N × Ambient N => w z.1) (x0, u0) :=
    ContinuousAt.comp (f := Prod.fst) (x := (x0, u0)) hwca continuousAt_fst
  have hGc : ContinuousAt G (x0, u0) := by
    have h2 : ContinuousAt (fun z : Ambient N × Ambient N => z.2) (x0, u0) := continuousAt_snd
    exact ((h1.inner h2).div (h1.norm.pow 2) hy2).smul h1
  have hev : (fun z : Ambient N × Ambient N => (Lm hN S z.1).starProjection z.2)
      =ᶠ[𝓝[Dp hN ×ˢ univ] (x0, u0)] G := by
    have a1 : ∀ᶠ z in 𝓝 (x0, u0), z.1 ∈ e.source :=
      continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds hxe)
    have a2 : ∀ᶠ z in 𝓝 (x0, u0), w z.1 ≠ 0 := h1.eventually_ne (by rw [hwx0]; exact hy0)
    filter_upwards [nhdsWithin_le_nhds (a1.and a2), self_mem_nhdsWithin] with z hz hzD
    exact proj_formula _ (finrank_Lm hS hK hzD.1) _ hz.2 (hwmem z.1 hzD.1 hz.1) z.2
  exact hGc.continuousWithinAt.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin ⟨hx0, mem_univ _⟩)

lemma no_global (hS : EmbeddedThree S) (hK : KK hN ⊆ S) : False := by
  set F : Ambient N × Ambient N → Ambient N :=
    fun z => (Lm hN S z.1).starProjection z.2 with hF
  have hFc : ContinuousOn F (Dp hN ×ˢ univ) := F_cont hS hK
  have hcomp : IsCompact (Dp hN ×ˢ Metric.closedBall (0 : Ambient N) 1) :=
    (Dp_compact hN).prod (isCompact_closedBall 0 1)
  have huc := hcomp.uniformContinuousOn_of_continuous
    (hFc.mono (prod_mono subset_rfl (subset_univ _)))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (1/2) (by norm_num)
  have step : ∀ x ∈ Dp hN, ∀ y ∈ Dp hN, dist x y < δ → ∀ u ∈ Lm hN S x, ‖u‖ = 1 →
      1/2 < ‖F (y, u)‖ := by
    intro x hx y hy hxy u hu hu1
    have hb : u ∈ Metric.closedBall (0 : Ambient N) 1 := by simp [hu1]
    have h := hδ' (x, u) ⟨hx, hb⟩ (y, u) ⟨hy, hb⟩
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxy)
    have hFx : F (x, u) = u := (Submodule.starProjection_eq_self_iff).2 hu
    rw [hFx, dist_eq_norm] at h
    have := norm_sub_norm_le u (F (y, u))
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnd : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hL0 := finrank_Lm hS hK (zero_mem_Dp hN)
  obtain ⟨y0, hy0L, hy00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Lm hN S 0) (by
    intro h; rw [h, finrank_bot] at hL0; exact zero_ne_one hL0)
  set u0 := ‖y0‖⁻¹ • y0 with hu0def
  have hu0L : u0 ∈ Lm hN S 0 := Submodule.smul_mem _ _ hy0L
  have hu0 : ‖u0‖ = 1 := norm_smul_inv_norm hy00
  set sq := chainSeq F u0 n with hsq
  have key : ∀ k, k ≤ n → (∀ x ∈ Dp hN, sq k x ∈ Lm hN S (((k : ℝ) / n) • x) ∧ ‖sq k x‖ = 1)
      ∧ ContinuousOn (sq k) (Dp hN) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun x _ => ?_, continuousOn_const⟩
      simp [hsq, chainSeq, hu0L, hu0]
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
      have hk1n : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      have hy : ∀ x ∈ Dp hN, ((k : ℝ) / n) • x ∈ Dp hN := fun x hx =>
        smul_mem_Dp hN hx (by positivity) (by rw [div_le_one hnpos]; exact hkn)
      have hy' : ∀ x ∈ Dp hN, (((k + 1 : ℕ) : ℝ) / n) • x ∈ Dp hN := fun x hx =>
        smul_mem_Dp hN hx (by positivity) (by rw [div_le_one hnpos]; exact hk1n)
      have hpos : ∀ x ∈ Dp hN, 1/2 < ‖F ((((k + 1 : ℕ) : ℝ) / n) • x, sq k x)‖ := by
        intro x hx
        apply step _ (hy x hx) _ (hy' x hx) _ _ (ih1 x hx).1 (ih1 x hx).2
        rw [dist_eq_norm, ← sub_smul, norm_smul]
        have e1 : (k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n = -(1 / n) := by push_cast; ring
        rw [e1, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hx' := norm_Dp hN hx
        calc 1 / (n : ℝ) * ‖x‖ ≤ 1 / n * (1 / 2) :=
              mul_le_mul_of_nonneg_left hx' (by positivity)
          _ < δ := by nlinarith
      have hseq : ∀ x, sq (k + 1) x = ‖F ((((k + 1 : ℕ) : ℝ) / n) • x, sq k x)‖⁻¹ •
          F ((((k + 1 : ℕ) : ℝ) / n) • x, sq k x) := fun x => rfl
      have hne : ∀ x ∈ Dp hN, ‖F ((((k + 1 : ℕ) : ℝ) / n) • x, sq k x)‖ ≠ 0 :=
        fun x hx => ne_of_gt (lt_trans (by norm_num) (hpos x hx))
      refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
      · rw [hseq]
        exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
      · rw [hseq]
        exact norm_smul_inv_norm (fun h => hne x hx (by rw [h, norm_zero]))
      · have hc : ContinuousOn (fun x => F ((((k + 1 : ℕ) : ℝ) / n) • x, sq k x)) (Dp hN) :=
          hFc.comp (ContinuousOn.prodMk (continuous_const_smul _).continuousOn ih2)
            (fun x hx => ⟨hy' x hx, mem_univ _⟩)
        exact (hc.norm.inv₀ hne).smul hc
  obtain ⟨kn1, kn2⟩ := key n le_rfl
  have hnn : ((n : ℝ) / n) = 1 := div_self hnpos.ne'
  set lam : ℝ → ℝ := fun θ => ⟪nn hN θ, sq n (cc hN θ)⟫ with hlam
  have hcc : Continuous (cc hN) := by unfold cc dk; fun_prop
  have hnnc : Continuous (nn hN) := by unfold nn; fun_prop
  have hlc : ContinuousOn lam (Icc 0 (2 * Real.pi)) :=
    hnnc.continuousOn.inner (kn2.comp hcc.continuousOn (fun θ _ => cc_mem hN θ))
  have hlne : ∀ θ ∈ Icc 0 (2 * Real.pi), lam θ ≠ 0 := by
    intro θ hθ h0
    have hcm := cc_mem hN θ
    have hmem := (kn1 _ hcm).1
    rw [hnn, one_smul] at hmem
    have hnL : nn hN θ ∈ Lm hN S (cc hN θ) :=
      ⟨Submodule.subset_span (nn_TS hK hθ), nn_perp hN θ⟩
    have h3 := proj_formula _ (finrank_Lm hS hK hcm) _ (nn_ne hN θ) hnL (sq n (cc hN θ))
    rw [(Submodule.starProjection_eq_self_iff).2 hmem] at h3
    have h4 : sq n (cc hN θ) = 0 := by
      rw [h3]; simp only [hlam] at h0; rw [h0, zero_div, zero_smul]
    have h5 := (kn1 _ hcm).2
    rw [h4, norm_zero] at h5
    exact zero_ne_one h5
  have h2pi : lam (2 * Real.pi) = -lam 0 := by
    simp only [hlam]; rw [cc_2pi, nn_2pi, inner_neg_left]
  have hab : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h00 := hlne 0 ⟨le_rfl, hab⟩
  rcases lt_or_gt_of_ne h00 with hneg | hpos
  · have hsub := intermediate_value_Icc hab hlc
    obtain ⟨θ, hθ, hθ0⟩ := hsub ⟨hneg.le, by rw [h2pi]; linarith⟩
    exact hlne θ hθ hθ0
  · have hsub := intermediate_value_Icc' hab hlc
    obtain ⟨θ, hθ, hθ0⟩ := hsub ⟨by rw [h2pi]; linarith, hpos.le⟩
    exact hlne θ hθ hθ0

end core


section charts
variable (hN : 4 ≤ N)

def aff (c0 c1 c2 : ℝ) (x : Ambient N) : ℝ := c0 + c1 * x (j0 hN) + c2 * x (j1 hN)

noncomputable def phi (a b : Ambient N → ℝ) (x : Ambient N) : Ambient N :=
  WithLp.toLp 2 (fun j => if j = j2 hN then a x * x (j2 hN) + b x * x (j3 hN)
    else if j = j3 hN then -b x * x (j2 hN) + a x * x (j3 hN) else x j)

noncomputable def psi (a b : Ambient N → ℝ) (y : Ambient N) : Ambient N :=
  WithLp.toLp 2 (fun j => if j = j2 hN then (a y * y (j2 hN) - b y * y (j3 hN)) / (a y ^ 2 + b y ^ 2)
    else if j = j3 hN then (b y * y (j2 hN) + a y * y (j3 hN)) / (a y ^ 2 + b y ^ 2) else y j)

lemma coord_cd (j : Fin N) : ContDiff ℝ ∞ (fun x : Ambient N => x j) := contDiff_piLp_apply 2

lemma aff_cd (c0 c1 c2 : ℝ) : ContDiff ℝ ∞ (aff hN c0 c1 c2) := by
  unfold aff
  exact (contDiff_const.add (contDiff_const.mul (coord_cd _))).add (contDiff_const.mul (coord_cd _))

lemma phi_j0 (a b : Ambient N → ℝ) (x : Ambient N) : phi hN a b x (j0 hN) = x (j0 hN) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  simp [phi, PiLp.toLp_apply, h02, h03]

lemma phi_j1 (a b : Ambient N → ℝ) (x : Ambient N) : phi hN a b x (j1 hN) = x (j1 hN) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  simp [phi, PiLp.toLp_apply, h12, h13]

lemma psi_j0 (a b : Ambient N → ℝ) (x : Ambient N) : psi hN a b x (j0 hN) = x (j0 hN) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  simp [psi, PiLp.toLp_apply, h02, h03]

lemma psi_j1 (a b : Ambient N → ℝ) (x : Ambient N) : psi hN a b x (j1 hN) = x (j1 hN) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  simp [psi, PiLp.toLp_apply, h12, h13]

def Om (a b : Ambient N → ℝ) : Set (Ambient N) := {x | a x ^ 2 + b x ^ 2 ≠ 0}

variable (c0 c1 c2 d0 d1 d2 : ℝ)

lemma aff_phi (x : Ambient N) (e0 e1 e2 : ℝ) (a b : Ambient N → ℝ) :
    aff hN e0 e1 e2 (phi hN a b x) = aff hN e0 e1 e2 x := by
  simp only [aff, phi_j0, phi_j1]

lemma aff_psi (x : Ambient N) (e0 e1 e2 : ℝ) (a b : Ambient N → ℝ) :
    aff hN e0 e1 e2 (psi hN a b x) = aff hN e0 e1 e2 x := by
  simp only [aff, psi_j0, psi_j1]

lemma phi_cd : ContDiff ℝ ∞ (phi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2)) := by
  rw [contDiff_euclidean]
  intro j
  simp only [phi, PiLp.toLp_apply]
  have ha := aff_cd hN c0 c1 c2
  have hb := aff_cd hN d0 d1 d2
  split_ifs
  · exact (ha.mul (coord_cd _)).add (hb.mul (coord_cd _))
  · exact (hb.neg.mul (coord_cd _)).add (ha.mul (coord_cd _))
  · exact coord_cd _

lemma psi_cd : ContDiffOn ℝ ∞ (psi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2))
    (Om (aff hN c0 c1 c2) (aff hN d0 d1 d2)) := by
  rw [contDiffOn_euclidean]
  intro j
  simp only [psi, PiLp.toLp_apply]
  have ha := aff_cd hN c0 c1 c2
  have hb := aff_cd hN d0 d1 d2
  have hden : ContDiff ℝ ∞ (fun y => aff hN c0 c1 c2 y ^ 2 + aff hN d0 d1 d2 y ^ 2) :=
    (ha.pow 2).add (hb.pow 2)
  split_ifs
  · exact ((ha.mul (coord_cd _)).sub (hb.mul (coord_cd _))).contDiffOn.div hden.contDiffOn
      (fun y hy => hy)
  · exact ((hb.mul (coord_cd _)).add (ha.mul (coord_cd _))).contDiffOn.div hden.contDiffOn
      (fun y hy => hy)
  · exact (coord_cd _).contDiffOn


lemma psi_phi (x : Ambient N) (hx : x ∈ Om (aff hN c0 c1 c2) (aff hN d0 d1 d2)) :
    psi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2) (phi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2) x) = x := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  have hx' : aff hN c0 c1 c2 x ^ 2 + aff hN d0 d1 d2 x ^ 2 ≠ 0 := hx
  ext j
  simp only [psi, PiLp.toLp_apply, aff_phi]
  simp only [phi, PiLp.toLp_apply, if_pos, h23, Ne.symm h23, if_false]
  split_ifs with h1 h2
  · subst h1; field_simp; ring
  · subst h2; field_simp; ring
  · rfl

lemma phi_psi (x : Ambient N) (hx : x ∈ Om (aff hN c0 c1 c2) (aff hN d0 d1 d2)) :
    phi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2) (psi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2) x) = x := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  have hx' : aff hN c0 c1 c2 x ^ 2 + aff hN d0 d1 d2 x ^ 2 ≠ 0 := hx
  ext j
  simp only [phi, PiLp.toLp_apply, aff_psi]
  simp only [psi, PiLp.toLp_apply, if_pos, h23, Ne.symm h23, if_false]
  split_ifs with h1 h2
  · subst h1; field_simp; ring
  · subst h2; field_simp; ring
  · rfl

lemma Om_open : IsOpen (Om (aff hN c0 c1 c2) (aff hN d0 d1 d2)) :=
  isOpen_ne_fun (((aff_cd hN c0 c1 c2).pow 2).add ((aff_cd hN d0 d1 d2).pow 2)).continuous
    continuous_const

noncomputable def chart : OpenPartialHomeomorph (Ambient N) (Ambient N) where
  toFun := phi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2)
  invFun := psi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2)
  source := Om (aff hN c0 c1 c2) (aff hN d0 d1 d2)
  target := Om (aff hN c0 c1 c2) (aff hN d0 d1 d2)
  map_source' := fun x hx => by
    show _ ≠ 0
    rw [aff_phi, aff_phi]; exact hx
  map_target' := fun x hx => by
    show _ ≠ 0
    rw [aff_psi, aff_psi]; exact hx
  left_inv' := fun x hx => psi_phi hN c0 c1 c2 d0 d1 d2 x hx
  right_inv' := fun x hx => phi_psi hN c0 c1 c2 d0 d1 d2 x hx
  open_source := Om_open hN c0 c1 c2 d0 d1 d2
  open_target := Om_open hN c0 c1 c2 d0 d1 d2
  continuousOn_toFun := (phi_cd hN c0 c1 c2 d0 d1 d2).continuous.continuousOn
  continuousOn_invFun := (psi_cd hN c0 c1 c2 d0 d1 d2).continuousOn

end charts


section final
variable (hN : 4 ≤ N)

noncomputable def VV : Submodule ℝ (Ambient N) :=
  Submodule.span ℝ (Set.range ![bv (j0 hN), bv (j1 hN), bv (j2 hN)])

lemma finrank_VV : finrank ℝ (VV hN) = 3 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  have hinj : Function.Injective ![j0 hN, j1 hN, j2 hN] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm h01, Ne.symm h02, Ne.symm h12]
  have hli : LinearIndependent ℝ ![bv (j0 hN), bv (j1 hN), bv (j2 hN)] := by
    have := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.linearIndependent.comp _ hinj
    have heq : ![bv (j0 hN), bv (j1 hN), bv (j2 hN)] =
        (EuclideanSpace.basisFun (Fin N) ℝ).toBasis ∘ ![j0 hN, j1 hN, j2 hN] := by
      funext i
      fin_cases i <;> simp [bv, EuclideanSpace.basisFun_apply]
    rw [heq]; exact this
  have := finrank_span_eq_card hli
  unfold VV
  simpa using this

lemma mem_VV (y : Ambient N) (hy : ∀ j, j ≠ j0 hN → j ≠ j1 hN → j ≠ j2 hN → y j = 0) :
    y ∈ VV hN := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  have hy' : y = y (j0 hN) • bv (j0 hN) + y (j1 hN) • bv (j1 hN) + y (j2 hN) • bv (j2 hN) := by
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul]
    by_cases a0 : j = j0 hN
    · subst a0; simp [h01, h02]
    by_cases a1 : j = j1 hN
    · subst a1; simp [Ne.symm h01, h12]
    by_cases a2 : j = j2 hN
    · subst a2; simp [Ne.symm h02, Ne.symm h12]
    simp [a0, a1, a2, hy j a0 a1 a2]
  rw [hy']
  have m : ∀ i : Fin 3, ![bv (j0 hN), bv (j1 hN), bv (j2 hN)] i ∈ VV hN :=
    fun i => Submodule.subset_span (Set.mem_range_self i)
  exact (VV hN).add_mem ((VV hN).add_mem ((VV hN).smul_mem _ (m 0)) ((VV hN).smul_mem _ (m 1)))
    ((VV hN).smul_mem _ (m 2))

lemma KK_coord (x : Ambient N) (hx : x ∈ KK hN) :
    (∀ j, j ≠ j0 hN → j ≠ j1 hN → j ≠ j2 hN → j ≠ j3 hN → x j = 0) ∧
    ((x (j2 hN) = 0 ∧ x (j3 hN) = 0) ∨ ∃ θ s : ℝ, x (j0 hN) = Real.cos θ / 2 ∧
      x (j1 hN) = Real.sin θ / 2 ∧ x (j2 hN) = s * Real.cos (θ / 2) ∧
      x (j3 hN) = s * Real.sin (θ / 2)) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  rcases hx with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
  · refine ⟨fun j a0 a1 _ _ => by simp [dk_apply, a0, a1], Or.inl ⟨?_, ?_⟩⟩
    · simp [dk_apply, Ne.symm h02, Ne.symm h12]
    · simp [dk_apply, Ne.symm h03, Ne.symm h13]
  · refine ⟨fun j a0 a1 a2 a3 => by simp [cc, dk_apply, nn_apply, a0, a1, a2, a3],
      Or.inr ⟨q.1, q.2, ?_, ?_, ?_, ?_⟩⟩
    · simp [cc, dk_apply, nn_apply, h01, h02, h03]
    · simp [cc, dk_apply, nn_apply, Ne.symm h01, h12, h13]
    · simp [cc, dk_apply, nn_apply, Ne.symm h02, Ne.symm h12, h23]
    · simp [cc, dk_apply, nn_apply, Ne.symm h03, Ne.symm h13, Ne.symm h23]

lemma phi_mem (c0 c1 c2 d0 d1 d2 : ℝ) (x : Ambient N) (hx : x ∈ KK hN)
    (hband : ∀ θ s : ℝ, -(d0 + c1 * 0 + d1 * (Real.cos θ / 2) + d2 * (Real.sin θ / 2)) *
      (s * Real.cos (θ / 2)) + (c0 + c1 * (Real.cos θ / 2) + c2 * (Real.sin θ / 2)) *
      (s * Real.sin (θ / 2)) = 0) :
    phi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2) x ∈ VV hN := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := jne hN
  obtain ⟨hz, hc⟩ := KK_coord hN x hx
  apply mem_VV
  intro j a0 a1 a2
  simp only [phi, PiLp.toLp_apply, a2, if_false]
  by_cases a3 : j = j3 hN
  · rw [if_pos a3]
    rcases hc with ⟨e2, e3⟩ | ⟨θ, s, e0, e1, e2, e3⟩
    · rw [e2, e3]; ring
    · have := hband θ s
      simp only [aff, e0, e1, e2, e3]
      linarith
  · rw [if_neg a3]
    exact hz j a0 a1 a2 a3

lemma chart_ok (c0 c1 c2 d0 d1 d2 : ℝ)
    (hK : ∀ x ∈ KK hN, phi hN (aff hN c0 c1 c2) (aff hN d0 d1 d2) x ∈ VV hN) :
    EmbeddedThree ((chart hN c0 c1 c2 d0 d1 d2).source ∩
      (chart hN c0 c1 c2 d0 d1 d2) ⁻¹' (VV hN : Set (Ambient N))) ∧
    KK hN ∩ (chart hN c0 c1 c2 d0 d1 d2).source ⊆ (chart hN c0 c1 c2 d0 d1 d2).source ∩
      (chart hN c0 c1 c2 d0 d1 d2) ⁻¹' (VV hN : Set (Ambient N)) := by
  constructor
  · intro q hq
    refine ⟨chart hN c0 c1 c2 d0 d1 d2, hq.1, (phi_cd hN c0 c1 c2 d0 d1 d2).contDiffOn,
      psi_cd hN c0 c1 c2 d0 d1 d2, VV hN, finrank_VV hN, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
    tauto
  · rintro x ⟨hxK, hxs⟩
    exact ⟨hxs, hK x hxK⟩

lemma local_ok (p : Ambient N) : ∃ S : Set (Ambient N), EmbeddedThree S ∧
    ∃ U : Set (Ambient N), IsOpen U ∧ p ∈ U ∧ KK hN ∩ U ⊆ S := by
  by_cases h1 : p ∈ Om (aff hN (1/2) 1 0) (aff hN 0 0 1)
  · obtain ⟨hE, hsub⟩ := chart_ok hN (1/2) 1 0 0 0 1 (fun x hx => phi_mem hN _ _ _ _ _ _ x hx
      (fun θ s => by
        obtain ⟨h, rfl⟩ : ∃ h, θ = 2 * h := ⟨θ / 2, by ring⟩
        have e : 2 * h / 2 = h := by ring
        rw [e, Real.cos_two_mul, Real.sin_two_mul]
        ring))
    exact ⟨_, hE, _, (chart hN (1/2) 1 0 0 0 1).open_source, h1, hsub⟩
  · have h2 : p ∈ Om (aff hN 0 0 1) (aff hN (1/2) (-1) 0) := by
      intro h
      apply h1
      intro h'
      simp only [aff] at h h'
      nlinarith [sq_nonneg (1/2 + p (j0 hN)), sq_nonneg (p (j1 hN)),
        sq_nonneg (1/2 - p (j0 hN))]
    obtain ⟨hE, hsub⟩ := chart_ok hN 0 0 1 (1/2) (-1) 0 (fun x hx => phi_mem hN _ _ _ _ _ _ x hx
      (fun θ s => by
        obtain ⟨h, rfl⟩ : ∃ h, θ = 2 * h := ⟨θ / 2, by ring⟩
        have e : 2 * h / 2 = h := by ring
        rw [e, Real.cos_two_mul, Real.sin_two_mul]
        linear_combination (s * Real.cos h) * Real.sin_sq_add_cos_sq h))
    exact ⟨_, hE, _, (chart hN 0 0 1 (1/2) (-1) 0).open_source, h2, hsub⟩

lemma KK_compact : IsCompact (KK hN) := by
  apply IsCompact.union
  · apply IsCompact.image _ (by unfold dk; fun_prop)
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun q hq => ?_⟩
      simp only [mem_ofPred_eq] at hq
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  · exact (isCompact_Icc.prod isCompact_Icc).image (by unfold cc dk nn; fun_prop)

end final

end OMA.W3017e

open OMA.W3017e in
theorem OMA.solution : type_of% @OMA.S_mo_48769.main := by
  intro N hN
  refine ⟨KK hN, KK_compact hN, fun p _ => ?_, ?_⟩
  · obtain ⟨S, hS, U, hU, hpU, hKU⟩ := local_ok hN p
    exact ⟨U, hU, hpU, S, hS, hKU⟩
  · intro S hS hKS
    exact no_global hS hKS
