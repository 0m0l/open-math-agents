import OMAStatements.S_mo_228645
import Mathlib

namespace OMA.W3009

open MeasureTheory Set
open scoped unitInterval InnerProductSpace ContDiff
open OMA.S_mo_228645 (E Triple wave velocity harmonic domain freeLoops critical halfDiff angle)
open OMA.S_mo_228645 renaming midpoint → mid, circle → circ, Graph → Gr

noncomputable section

lemma hasDerivAt_wave {n : ℕ} (c a b : E n) (x : ℝ) :
    HasDerivAt (fun t => wave c a b t) (velocity a b x) x := by
  unfold wave velocity angle
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hc := (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x h1
  have hs := (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1
  refine (((hasDerivAt_const x c).add (hc.smul_const a)).add (hs.smul_const b)).congr_deriv ?_
  rw [zero_add]
  congr 2 <;> ring

lemma integral_vel {n : ℕ} (c a b : E n) (t : I) :
    ∫ u in {u : I | (u : ℝ) ∈ Ioc 0 (t : ℝ)},
      (ContinuousMap.toLp 2 (volume : Measure I) ℝ
        (⟨fun s => velocity a b s, by unfold velocity angle; fun_prop⟩ : C(I, E n))) u =
      wave c a b t - wave c a b 0 := by
  have hS : MeasurableSet {u : I | (u : ℝ) ∈ Ioc 0 (t : ℝ)} :=
    measurableSet_Ioc.preimage measurable_subtype_coe
  rw [setIntegral_congr_ae hS ((ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure I))
    (𝕜 := ℝ) _).mono fun u hu _ => hu)]
  rw [← integral_indicator hS]
  have hind : ({u : I | (u : ℝ) ∈ Ioc 0 (t : ℝ)}.indicator
      (fun u : I => (⟨fun s => velocity a b s, by unfold velocity angle; fun_prop⟩ : C(I, E n)) u))
      = fun u : I => (Ioc 0 (t : ℝ)).indicator (fun s => velocity a b s) (u : ℝ) := by
    funext u
    simp only [indicator, Set.mem_ofPred_eq, ContinuousMap.coe_mk]
  rw [hind, unitInterval.volume_def, integral_subtype_comap measurableSet_Icc
    (fun s => (Ioc 0 (t : ℝ)).indicator (fun s => velocity a b s) s)]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hsub : Icc (0 : ℝ) 1 ∩ Ioc 0 (t : ℝ) = Ioc 0 (t : ℝ) := by
    apply inter_eq_right.mpr
    intro s hs
    exact ⟨hs.1.le, hs.2.trans t.2.2⟩
  rw [hsub, ← intervalIntegral.integral_of_le t.2.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_wave c a b x)]
  · apply Continuous.intervalIntegrable
    unfold velocity angle
    fun_prop

lemma halfDiff_sq {n : ℕ} (x y : E n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖halfDiff x y‖ ^ 2 = (2 - 2 * ⟪x, y⟫_ℝ) / 4 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold halfDiff
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, hx, hy, real_inner_comm x y, RCLike.conj_to_real]
  ring

lemma norm_wave {n : ℕ} {p : Triple n} (hp : p ∈ domain n) (t : ℝ) :
    ‖wave (mid p.1 p.2.2) (halfDiff p.1 p.2.2) (‖halfDiff p.1 p.2.2‖ • p.2.1) t‖ = 1 := by
  obtain ⟨hx, hv, hy, hxv, hyv⟩ := hp
  set x := p.1
  set v := p.2.1
  set y := p.2.2
  have hr := halfDiff_sq x y hx hy
  set r := ‖halfDiff x y‖
  have hCS := Real.cos_sq_add_sin_sq (angle t)
  have h2 : ‖wave (mid x y) (halfDiff x y) (r • v) t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold wave mid halfDiff
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hx, hy, hv,
      real_inner_comm x y, real_inner_comm x v, real_inner_comm y v, hxv, hyv,
      RCLike.conj_to_real]
    linear_combination ((2 - 2 * ⟪x, y⟫_ℝ) / 4) * hCS + (Real.sin (angle t)) ^ 2 * hr
  have h0 := norm_nonneg (wave (mid x y) (halfDiff x y) (r • v) t)
  nlinarith


lemma wave_zero {n : ℕ} (c a b : E n) : wave c a b 0 = c + a := by
  simp [wave, angle]

lemma wave_one {n : ℕ} (c a b : E n) : wave c a b 1 = c + a := by
  simp [wave, angle]

lemma wave_half {n : ℕ} (c a b : E n) : wave c a b (1 / 2) = c - a := by
  simp only [wave, angle, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi,
    Real.sin_pi, neg_one_smul, zero_smul, add_zero]
  abel

lemma wave_quarter {n : ℕ} (c a b : E n) : wave c a b (1 / 4) = c + b := by
  simp only [wave, angle, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two, one_smul, zero_smul, add_zero]

def tq : I := ⟨1 / 4, by constructor <;> norm_num⟩
def th : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The continuous linear map `(c, a, b) ↦ wave c a b` into continuous paths. -/
def waveCLM (n : ℕ) : Triple n →L[ℝ] C(I, E n) :=
  LinearMap.mkContinuous
    { toFun := fun q => ⟨fun t => wave q.1 q.2.1 q.2.2 t, by unfold wave angle; fun_prop⟩
      map_add' := by
        intro q q'
        ext1 t
        simp only [wave, ContinuousMap.coe_mk, ContinuousMap.add_apply, Prod.fst_add,
          Prod.snd_add, smul_add]
        abel
      map_smul' := by
        intro r q
        ext1 t
        simp only [wave, ContinuousMap.coe_mk, ContinuousMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, RingHom.id_apply, smul_add, smul_comm r] }
    3 (by
      intro q
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, wave]
      have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
      have h2 : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
      have h3 : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
      have hc : ‖Real.cos (angle t) • q.2.1‖ ≤ ‖q.2.1‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      have hs : ‖Real.sin (angle t) • q.2.2‖ ≤ ‖q.2.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      calc ‖q.1 + Real.cos (angle t) • q.2.1 + Real.sin (angle t) • q.2.2‖
          ≤ ‖q.1‖ + ‖Real.cos (angle t) • q.2.1‖ + ‖Real.sin (angle t) • q.2.2‖ :=
            norm_add₃_le
        _ ≤ 3 * ‖q‖ := by linarith)

/-- The continuous linear map `(c, a, b) ↦ velocity a b` into continuous paths. -/
def velCLM (n : ℕ) : Triple n →L[ℝ] C(I, E n) :=
  LinearMap.mkContinuous
    { toFun := fun q => ⟨fun t => velocity q.2.1 q.2.2 t, by unfold velocity angle; fun_prop⟩
      map_add' := by
        intro q q'
        ext1 t
        simp only [velocity, ContinuousMap.coe_mk, ContinuousMap.add_apply,
          Prod.snd_add, Prod.fst_add, smul_add]
        abel
      map_smul' := by
        intro r q
        ext1 t
        simp only [velocity, ContinuousMap.coe_mk, ContinuousMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, RingHom.id_apply, smul_add, smul_comm r] }
    (4 * Real.pi) (by
      intro q
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, velocity]
      have h2 : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
      have h3 : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
      have hpi := Real.pi_pos
      have hc : ‖(-(2 * Real.pi) * Real.sin (angle t)) • q.2.1‖ ≤ 2 * Real.pi * ‖q.2.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity)]
        have h4 := Real.abs_sin_le_one (angle t)
        have hb : 0 ≤ 2 * Real.pi * ‖q.2.1‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h4 hb]
      have hs : ‖((2 * Real.pi) * Real.cos (angle t)) • q.2.2‖ ≤ 2 * Real.pi * ‖q.2.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        have h4 := Real.abs_cos_le_one (angle t)
        have hb : 0 ≤ 2 * Real.pi * ‖q.2.2‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h4 hb]
      calc ‖(-(2 * Real.pi) * Real.sin (angle t)) • q.2.1 +
            ((2 * Real.pi) * Real.cos (angle t)) • q.2.2‖
          ≤ ‖(-(2 * Real.pi) * Real.sin (angle t)) • q.2.1‖ +
            ‖((2 * Real.pi) * Real.cos (angle t)) • q.2.2‖ := norm_add_le _ _
        _ ≤ 4 * Real.pi * ‖q‖ := by nlinarith)

def HCLM (n : ℕ) : Triple n →L[ℝ] Gr n :=
  (waveCLM n).prod ((ContinuousMap.toLp 2 (volume : Measure I) ℝ).comp (velCLM n))

lemma harmonic_eq {n : ℕ} (c a b : E n) : harmonic c a b = HCLM n (c, a, b) := rfl

def Uset (n : ℕ) : Set (Triple n) := {p | p.1 ≠ p.2.2}

def bz {n : ℕ} (z : Gr n) : E n := z.1 tq - (1 / 2 : ℝ) • (z.1 0 + z.1 th)

def Vset (n : ℕ) : Set (Gr n) := {z | bz z ≠ 0}

def recover {n : ℕ} (z : Gr n) : Triple n := (z.1 0, ‖bz z‖⁻¹ • bz z, z.1 th)

def bzCLM (n : ℕ) : Gr n →L[ℝ] E n :=
  (ContinuousMap.evalCLM ℝ tq).comp (ContinuousLinearMap.fst ℝ _ _) -
    (1 / 2 : ℝ) • ((ContinuousMap.evalCLM ℝ 0).comp (ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousMap.evalCLM ℝ th).comp (ContinuousLinearMap.fst ℝ _ _))

lemma bz_eq {n : ℕ} : (bz : Gr n → E n) = bzCLM n := rfl

lemma mid_add_half {n : ℕ} (x y : E n) : mid x y + halfDiff x y = x := by
  unfold mid halfDiff
  module

lemma mid_sub_half {n : ℕ} (x y : E n) : mid x y - halfDiff x y = y := by
  unfold mid halfDiff
  module

lemma halfDiff_ne {n : ℕ} {x y : E n} (h : x ≠ y) : halfDiff x y ≠ 0 := by
  unfold halfDiff
  intro h'
  apply h
  have : x - y = 0 := by
    have := congrArg (fun w => (2 : ℝ) • w) h'
    simpa [smul_smul] using this
  exact sub_eq_zero.mp this

lemma circ_fst {n : ℕ} (p : Triple n) (t : I) :
    (circ p).1 t = wave (mid p.1 p.2.2) (halfDiff p.1 p.2.2) (‖halfDiff p.1 p.2.2‖ • p.2.1) t :=
  rfl

lemma circ_at0 {n : ℕ} (p : Triple n) : (circ p).1 0 = p.1 := by
  rw [circ_fst, Set.Icc.coe_zero, wave_zero, mid_add_half]

lemma circ_ath {n : ℕ} (p : Triple n) : (circ p).1 th = p.2.2 := by
  rw [circ_fst, show ((th : I) : ℝ) = 1 / 2 from rfl, wave_half, mid_sub_half]

lemma circ_bz {n : ℕ} (p : Triple n) : bz (circ p) = ‖halfDiff p.1 p.2.2‖ • p.2.1 := by
  unfold bz
  rw [circ_at0, circ_ath, circ_fst, show ((tq : I) : ℝ) = 1 / 4 from rfl, wave_quarter]
  unfold mid
  abel

lemma mapsTo_free (n : ℕ) : MapsTo circ (domain n) (freeLoops n) := by
  intro p hp
  refine ⟨?_, fun t => norm_wave hp t, fun t => ?_⟩
  · rw [circ_fst, circ_fst, Set.Icc.coe_zero, Set.Icc.coe_one, wave_zero, wave_one]
  · have := integral_vel (mid p.1 p.2.2) (halfDiff p.1 p.2.2) (‖halfDiff p.1 p.2.2‖ • p.2.1) t
    rw [circ_fst, circ_fst, Set.Icc.coe_zero]
    exact this.symm

lemma contDiff_circ (n : ℕ) : ContDiffOn ℝ ∞ circ (Uset n) := by
  have hc : (circ : Triple n → Gr n) = fun p =>
      HCLM n (mid p.1 p.2.2, halfDiff p.1 p.2.2, ‖halfDiff p.1 p.2.2‖ • p.2.1) :=
    funext fun p => harmonic_eq _ _ _
  rw [hc]
  refine (HCLM n).contDiff.comp_contDiffOn ?_
  have hm : ContDiff ℝ ∞ (fun p : Triple n => mid p.1 p.2.2) := by unfold mid; fun_prop
  have hh : ContDiff ℝ ∞ (fun p : Triple n => halfDiff p.1 p.2.2) := by unfold halfDiff; fun_prop
  have hn : ContDiffOn ℝ ∞ (fun p : Triple n => ‖halfDiff p.1 p.2.2‖) (Uset n) := fun p hp =>
    ((contDiffAt_norm ℝ (halfDiff_ne hp)).comp p hh.contDiffAt).contDiffWithinAt
  have hv : ContDiff ℝ ∞ (fun p : Triple n => p.2.1) := by fun_prop
  exact hm.contDiffOn.prodMk (hh.contDiffOn.prodMk (hn.smul hv.contDiffOn))

lemma contDiff_recover (n : ℕ) : ContDiffOn ℝ ∞ recover (Vset n) := by
  have hb : ContDiff ℝ ∞ (bz : Gr n → E n) := by rw [bz_eq]; exact (bzCLM n).contDiff
  have h0 : ContDiff ℝ ∞ (fun z : Gr n => z.1 0) :=
    ((ContinuousMap.evalCLM ℝ (0 : I)).comp (ContinuousLinearMap.fst ℝ _ _) :
      Gr n →L[ℝ] E n).contDiff
  have hh : ContDiff ℝ ∞ (fun z : Gr n => z.1 th) :=
    ((ContinuousMap.evalCLM ℝ th).comp (ContinuousLinearMap.fst ℝ _ _) :
      Gr n →L[ℝ] E n).contDiff
  have hn : ContDiffOn ℝ ∞ (fun z : Gr n => ‖bz z‖⁻¹ • bz z) (Vset n) := fun z hz =>
    ((((contDiffAt_norm ℝ hz).comp z hb.contDiffAt).inv (norm_ne_zero_iff.mpr hz)).smul
      hb.contDiffAt).contDiffWithinAt
  exact h0.contDiffOn.prodMk (hn.prodMk hh.contDiffOn)

lemma leftInv (n : ℕ) : LeftInvOn recover circ (domain n ∩ Uset n) := by
  rintro p ⟨hp, hU⟩
  obtain ⟨hx, hv, hy, hxv, hyv⟩ := hp
  have hr : ‖halfDiff p.1 p.2.2‖ ≠ 0 := norm_ne_zero_iff.mpr (halfDiff_ne hU)
  unfold recover
  rw [circ_at0, circ_ath, circ_bz, norm_smul, hv, mul_one, norm_norm, smul_smul,
    inv_mul_cancel₀ hr, one_smul]

lemma mapsTo_V (n : ℕ) : MapsTo circ (domain n ∩ Uset n) (Vset n) := by
  rintro p ⟨hp, hU⟩
  obtain ⟨hx, hv, hy, hxv, hyv⟩ := hp
  show bz (circ p) ≠ 0
  rw [circ_bz]
  refine smul_ne_zero (norm_ne_zero_iff.mpr (halfDiff_ne hU)) ?_
  intro h0
  rw [h0, norm_zero] at hv
  exact zero_ne_one hv

lemma sub_U (n : ℕ) : domain n ∩ circ ⁻¹' critical n ⊆ Uset n := by
  rintro p ⟨hp, hc⟩
  obtain ⟨x', v', hx', hv', hxv', hz⟩ := hc
  have h0 := congrArg (fun z : Gr n => z.1 0) hz
  have hh := congrArg (fun z : Gr n => z.1 th) hz
  rw [circ_at0] at h0
  rw [circ_ath] at hh
  have e0 : (harmonic 0 x' v').1 0 = x' := by
    show wave 0 x' v' ((0 : I) : ℝ) = x'
    rw [Set.Icc.coe_zero, wave_zero, zero_add]
  have eh : (harmonic 0 x' v').1 th = -x' := by
    show wave 0 x' v' ((th : I) : ℝ) = -x'
    rw [show ((th : I) : ℝ) = 1 / 2 from rfl, wave_half, zero_sub]
  rw [e0] at h0
  rw [eh] at hh
  intro hxy
  have hx := hp.1
  rw [h0] at hxy hx
  rw [hh] at hxy
  have : x' = 0 := by
    have h2 : (2 : ℝ) • x' = 0 := by
      rw [two_smul]
      nth_rw 2 [hxy]
      exact add_neg_cancel x'
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [this, norm_zero] at hx
  exact zero_ne_one hx

lemma emb (n : ℕ) :
    Topology.IsEmbedding (fun p : (domain n ∩ Uset n : Set (Triple n)) => circ p.val) := by
  let f' : (domain n ∩ Uset n : Set (Triple n)) → (Vset n) := fun p => ⟨circ p.val, mapsTo_V n p.2⟩
  have hf' : Continuous f' :=
    ((contDiff_circ n).continuousOn.comp_continuous continuous_subtype_val
      (fun p => p.2.2)).subtype_mk _
  have hg' : Continuous ((Vset n).domRestrict recover) := (contDiff_recover n).continuousOn.domRestrict
  have hgf : (Vset n).domRestrict recover ∘ f' = Subtype.val := funext fun p => leftInv n p.2
  have : Topology.IsEmbedding f' :=
    Topology.IsEmbedding.of_comp hf' hg' (hgf ▸ Topology.IsEmbedding.subtypeVal)
  exact Topology.IsEmbedding.subtypeVal.comp this

lemma bij (n : ℕ) : BijOn circ (domain n ∩ circ ⁻¹' critical n) (critical n) := by
  refine ⟨fun p hp => hp.2, ?_, ?_⟩
  · intro p hp q hq h
    rw [← leftInv n ⟨hp.1, sub_U n hp⟩, ← leftInv n ⟨hq.1, sub_U n hq⟩, h]
  · rintro z ⟨x, v, hx, hv, hxv, rfl⟩
    have hmid : mid x (-x) = 0 := by unfold mid; simp
    have hhalf : halfDiff x (-x) = x := by unfold halfDiff; module
    have hcirc : circ (x, v, -x) = harmonic 0 x v := by
      show harmonic (mid x (-x)) (halfDiff x (-x)) (‖halfDiff x (-x)‖ • v) = harmonic 0 x v
      rw [hmid, hhalf, hx, one_smul]
    refine ⟨(x, v, -x), ⟨⟨hx, hv, by rw [norm_neg]; exact hx, hxv, ?_⟩, ?_⟩, hcirc⟩
    · show ⟪-x, v⟫_ℝ = 0
      rw [inner_neg_left, hxv, neg_zero]
    · show circ (x, v, -x) ∈ critical n
      rw [hcirc]
      exact ⟨x, v, hx, hv, hxv, rfl⟩

theorem aux : type_of% @OMA.S_mo_228645.main := by
  intro n _
  refine ⟨mapsTo_free n, Uset n, Vset n, recover, ?_, ?_, sub_U n, mapsTo_V n, contDiff_circ n,
    contDiff_recover n, leftInv n, emb n, bij n⟩
  · exact isOpen_ne_fun continuous_fst (continuous_snd.comp continuous_snd)
  · exact isOpen_ne_fun (bzCLM n).continuous continuous_const

end

end OMA.W3009

theorem OMA.solution : type_of% @OMA.S_mo_228645.main := OMA.W3009.aux
