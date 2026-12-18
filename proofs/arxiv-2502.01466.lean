import OMAStatements.S_arxiv_2502_01466
import Mathlib

open MeasureTheory Set Function
open OMA.S_arxiv_2502_01466

def omaEll (a b : ℝ) : Set Plane := {p | (p.1 / a)^2 + (p.2 / b)^2 < 1}

lemma omaEll_region (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : AnalyticRegion (omaEll a b) := by
  have hcont : Continuous (fun p : Plane => (p.1 / a)^2 + (p.2 / b)^2) := by fun_prop
  have hopen : IsOpen (omaEll a b) := isOpen_lt hcont continuous_const
  refine ⟨hopen, ?_, ?_, ?_⟩
  · apply (Metric.isBounded_Icc ((-a, -b) : Plane) (a, b)).subset
    intro p hp
    have hp' : (p.1 / a)^2 + (p.2 / b)^2 < 1 := hp
    have h1 : (p.1 / a)^2 < 1 := by nlinarith [sq_nonneg (p.2 / b)]
    have h2 : (p.2 / b)^2 < 1 := by nlinarith [sq_nonneg (p.1 / a)]
    have h3 := abs_lt_of_sq_lt_sq' (show (p.1/a)^2 < 1^2 by simpa using h1) zero_le_one
    have h4 := abs_lt_of_sq_lt_sq' (show (p.2/b)^2 < 1^2 by simpa using h2) zero_le_one
    rw [lt_div_iff₀ ha, div_lt_iff₀ ha] at h3
    rw [lt_div_iff₀ hb, div_lt_iff₀ hb] at h4
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show -a ≤ p.1
      linarith [h3.1]
    · show -b ≤ p.2
      linarith [h4.1]
    · show p.1 ≤ a
      linarith [h3.2]
    · show p.2 ≤ b
      linarith [h4.2]
  · have hconv : Convex ℝ (omaEll a b) := by
      intro x hx y hy s t hs ht hst
      have hx' : (x.1 / a)^2 + (x.2 / b)^2 < 1 := hx
      have hy' : (y.1 / a)^2 + (y.2 / b)^2 < 1 := hy
      show ((s * x.1 + t * y.1) / a)^2 + ((s * x.2 + t * y.2) / b)^2 < 1
      have key : ∀ u v : ℝ, (s * u + t * v)^2 ≤ s * u^2 + t * v^2 := by
        intro u v
        have ht' : t = 1 - s := by linarith
        subst ht'
        nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u - v))]
      have e1 : (s * x.1 + t * y.1) / a = s * (x.1 / a) + t * (y.1 / a) := by ring
      have e2 : (s * x.2 + t * y.2) / b = s * (x.2 / b) + t * (y.2 / b) := by ring
      rw [e1, e2]
      have k1 := key (x.1 / a) (y.1 / a)
      have k2 := key (x.2 / b) (y.2 / b)
      have : s * ((x.1 / a)^2 + (x.2 / b)^2) + t * ((y.1 / a)^2 + (y.2 / b)^2) < 1 := by
        rcases eq_or_lt_of_le hs with h | h
        · have ht1 : t = 1 := by linarith
          rw [← h, ht1]
          linarith
        · have m1 := mul_lt_mul_of_pos_left hx' h
          have m2 := mul_le_mul_of_nonneg_left hy'.le ht
          linarith
      nlinarith
    refine hconv.isConnected ⟨0, ?_⟩
    show ((0:ℝ) / a)^2 + ((0:ℝ) / b)^2 < 1
    simp
  · intro p hp
    let g : Plane → ℝ := fun p => (p.1 * a⁻¹)^2 + (p.2 * b⁻¹)^2 - 1
    have hg : AnalyticOnNhd ℝ g univ := by
      intro q _
      exact (((analyticAt_fst.mul analyticAt_const).pow 2).add
        ((analyticAt_snd.mul analyticAt_const).pow 2)).sub analyticAt_const
    have hset : omaEll a b = {p | g p < 0} := by
      ext q
      simp only [omaEll, g, mem_setOf_eq, div_eq_mul_inv, sub_neg]
    have hp0 : (p.1 * a⁻¹)^2 + (p.2 * b⁻¹)^2 = 1 := by
      rw [hopen.frontier_eq] at hp
      have hle : closure (omaEll a b) ⊆ {p : Plane | (p.1 / a)^2 + (p.2 / b)^2 ≤ 1} :=
        closure_minimal (fun q (hq : (q.1 / a)^2 + (q.2 / b)^2 < 1) => le_of_lt hq)
          (isClosed_le hcont continuous_const)
      have h1 : (p.1 / a)^2 + (p.2 / b)^2 ≤ 1 := hle hp.1
      have h2 : ¬ ((p.1 / a)^2 + (p.2 / b)^2 < 1) := hp.2
      simp only [div_eq_mul_inv] at h1 h2
      exact le_antisymm h1 (not_lt.mp h2)
    refine ⟨univ, isOpen_univ, mem_univ _, g, hg, ?_, by rw [hset]⟩
    intro hzero
    have hd : DifferentiableAt ℝ g ((fun t : ℝ => t • p) 1) :=
      (hg _ (mem_univ _)).differentiableAt
    have hs : HasDerivAt (fun t : ℝ => t • p) p 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const p
    have h1 := hd.hasFDerivAt.comp_hasDerivAt (1:ℝ) hs
    simp only [one_smul] at h1
    rw [hzero] at h1
    have h2 : HasDerivAt (g ∘ fun t : ℝ => t • p) 2 1 := by
      have h3 := (hasDerivAt_pow 2 (1:ℝ)).sub_const 1
      have e : (g ∘ fun t : ℝ => t • p) = fun t : ℝ => t^2 - 1 := by
        funext t
        simp only [Function.comp, g, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination t^2 * hp0
      rw [e]
      simpa using h3
    have := h1.unique h2
    simp at this

lemma oma_sq_cs {X : Type*} [TopologicalSpace X] [T2Space X] (g : X → ℝ)
    (hc : HasCompactSupport g) : HasCompactSupport (fun y => g y ^ 2) := by
  refine HasCompactSupport.intro (K := tsupport g) hc (fun y hy => ?_)
  have h0 : g y = 0 := image_eq_zero_of_notMem_tsupport hy
  simp [h0]

lemma oma_sq_int {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (g : X → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) : Integrable (fun y => g y ^ 2) μ :=
  Continuous.integrable_of_hasCompactSupport (hg.pow 2) (oma_sq_cs g hc)

set_option maxHeartbeats 1000000 in
lemma oma_oneD (g g' : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hd : ∀ y, HasDerivAt g (g' y) y) (hc' : Continuous g') (hs' : HasCompactSupport g')
    (k b : ℝ) (hk : 0 < k) (hb : 0 < b) (hbk : 2 * b * k = 1) :
    2 * (∫ y in Ioo (-b) b, g y ^ 2) ≤ (∫ y, g y ^ 2) + (∫ y, g' y ^ 2) / k^2 := by
  have i1 : Integrable (fun y => g y ^ 2) := oma_sq_int volume g hg.continuous hc
  have i2 : Integrable (fun y => g' y ^ 2) := oma_sq_int volume g' hc' hs'
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → ℝ, w = fun y => k * g y ^ 2 + g' y ^ 2 / k := ⟨_, rfl⟩
  have iw : Integrable w := by
    rw [hwdef]
    exact (i1.const_mul k).add (i2.div_const k)
  have hpt : ∀ y, g y ^ 2 ≤ (∫ t, w t) / 2 := by
    intro y
    have hh : ContDiff ℝ 1 (fun s => g s ^ 2) := hg.pow 2
    have hhc : HasCompactSupport (fun s => g s ^ 2) := oma_sq_cs g hc
    have hder : ∀ t, deriv (fun s => g s ^ 2) t = 2 * g t * g' t := by
      intro t
      have h1 : HasDerivAt (fun s => g s ^ 2) (2 * g t * g' t) t := by
        refine HasDerivAt.congr_deriv ((hd t).pow 2) ?_
        simp
      exact h1.deriv
    have ider : Integrable (deriv (fun s => g s ^ 2)) :=
      (hh.continuous_deriv le_rfl).integrable_of_hasCompactSupport hhc.deriv
    have hbound : ∀ t, |deriv (fun s => g s ^ 2) t| ≤ w t := by
      intro t
      rw [hder t, abs_le]
      have e : w t = ((k * g t)^2 + g' t ^ 2) / k := by
        rw [hwdef]
        field_simp
      rw [e]
      constructor
      · rw [← neg_div, div_le_iff₀ hk]
        nlinarith [sq_nonneg (k * g t + g' t)]
      · rw [le_div_iff₀ hk]
        nlinarith [sq_nonneg (k * g t - g' t)]
    have a1 : ∫ t in Iic y, deriv (fun s => g s ^ 2) t = g y ^ 2 :=
      HasCompactSupport.integral_Iic_deriv_eq hh hhc y
    have a2 : ∫ t in Ioi y, deriv (fun s => g s ^ 2) t = - (g y ^ 2) :=
      HasCompactSupport.integral_Ioi_deriv_eq hh hhc y
    have b1 : ∫ t in Iic y, deriv (fun s => g s ^ 2) t ≤ ∫ t in Iic y, w t :=
      integral_mono ider.integrableOn iw.integrableOn
        (fun t => (le_abs_self _).trans (hbound t))
    have b2 : ∫ t in Ioi y, -deriv (fun s => g s ^ 2) t ≤ ∫ t in Ioi y, w t :=
      integral_mono ider.neg.integrableOn iw.integrableOn
        (fun t => (neg_le_abs _).trans (hbound t))
    rw [integral_neg] at b2
    have hsum := intervalIntegral.integral_Iic_add_Ioi
      (iw.integrableOn (s := Iic y)) (iw.integrableOn (s := Ioi y))
    linarith
  have hI : ∫ y in Ioo (-b) b, g y ^ 2 ≤ ∫ _ in Ioo (-b) b, (∫ t, w t) / 2 :=
    integral_mono i1.integrableOn (integrableOn_const (by simp)) hpt
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul] at hI
  have hw : ∫ t, w t = k * (∫ y, g y ^ 2) + (∫ y, g' y ^ 2) / k := by
    rw [hwdef]
    rw [integral_add (i1.const_mul k) (i2.div_const k), integral_const_mul, integral_div]
  have hb' : b = 1 / (2 * k) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have e : (b - -b) * ((∫ t, w t) / 2) = b * (∫ t, w t) := by ring
  have e2 : 2 * (b * (∫ t, w t)) = (∫ y, g y ^ 2) + (∫ y, g' y ^ 2) / k^2 := by
    have hk0 : k ≠ 0 := hk.ne'
    rw [hw, hb']
    field_simp
    <;> ring
  linarith

set_option maxHeartbeats 1000000 in
lemma oma_strip (D : Set Plane) (k b : ℝ) (hk : 0 < k) (hb : 0 < b) (hbk : 2 * b * k = 1)
    (hD : D ⊆ univ ×ˢ Ioo (-b) b) : IsSubcritical D k := by
  intro f hf hs
  have hcd : Continuous (fun p => fderiv ℝ f p (0, 1)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcd1 : Continuous (fun p => fderiv ℝ f p (1, 0)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsd : HasCompactSupport (fun p => fderiv ℝ f p (0, 1)) := hs.fderiv_apply ℝ (0, 1)
  have hsd1 : HasCompactSupport (fun p => fderiv ℝ f p (1, 0)) := hs.fderiv_apply ℝ (1, 0)
  have iF : Integrable (fun p => f p ^ 2) := oma_sq_int volume f hf.continuous hs
  obtain ⟨G, hG⟩ : ∃ G : Plane → ℝ, G = fun p => (fderiv ℝ f p (0, 1))^2 := ⟨_, rfl⟩
  have iG : Integrable G := by
    rw [hG]
    exact oma_sq_int volume _ hcd hsd
  have iG1 : Integrable (fun p => (fderiv ℝ f p (1, 0))^2) := oma_sq_int volume _ hcd1 hsd1
  have iE : Integrable (fun p => energyDensity f p) := by
    unfold energyDensity
    exact iG1.add (oma_sq_int volume _ hcd hsd)
  have hGE : ∫ p, G p ≤ ∫ p, energyDensity f p := by
    refine integral_mono iG iE (fun p => ?_)
    rw [hG]
    unfold energyDensity
    dsimp only
    nlinarith [sq_nonneg (fderiv ℝ f p (1, 0))]
  obtain ⟨S, hSdef⟩ : ∃ S : Set Plane, S = univ ×ˢ Ioo (-b) b := ⟨_, rfl⟩
  have hS : MeasurableSet S := by
    rw [hSdef]
    exact MeasurableSet.univ.prod measurableSet_Ioo
  have hDS : ∫ p in D, f p ^ 2 ≤ ∫ p in S, f p ^ 2 := by
    rw [hSdef]
    exact setIntegral_mono_set iF.integrableOn
      (Filter.Eventually.of_forall (fun p => sq_nonneg (f p))) (HasSubset.Subset.eventuallyLE hD)
  have iI : Integrable (S.indicator (fun p => f p ^ 2)) := iF.indicator hS
  have iIp : Integrable (S.indicator (fun p => f p ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := iI
  have iFp : Integrable (fun p => f p ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := iF
  have iGp : Integrable G ((volume : Measure ℝ).prod (volume : Measure ℝ)) := iG
  have inner : ∀ x : ℝ, ∫ y, S.indicator (fun p => f p ^ 2) (x, y)
      = ∫ y in Ioo (-b) b, f (x, y) ^ 2 := by
    intro x
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp [hSdef, Set.indicator_apply]
  have eS : ∫ p in S, f p ^ 2 = ∫ x, ∫ y in Ioo (-b) b, f (x, y) ^ 2 := by
    rw [← integral_indicator hS]
    refine (integral_prod _ iIp).trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall inner)
  have eF : ∫ p, f p ^ 2 = ∫ x, ∫ y, f (x, y) ^ 2 := integral_prod _ iFp
  have eG : ∫ p, G p = ∫ x, ∫ y, G (x, y) := integral_prod _ iGp
  have iS' : Integrable (fun x => ∫ y in Ioo (-b) b, f (x, y) ^ 2) :=
    iIp.integral_prod_left.congr (Filter.Eventually.of_forall inner)
  have iF' : Integrable (fun x => ∫ y, f (x, y) ^ 2) := iFp.integral_prod_left
  have iG' : Integrable (fun x => ∫ y, G (x, y)) := iGp.integral_prod_left
  have iR : Integrable (fun x => (∫ y, f (x, y) ^ 2) + (∫ y, G (x, y)) / k^2) :=
    iF'.add (iG'.div_const _)
  have main : ∫ x, 2 * (∫ y in Ioo (-b) b, f (x, y) ^ 2)
      ≤ ∫ x, ((∫ y, f (x, y) ^ 2) + (∫ y, G (x, y)) / k^2) := by
    refine integral_mono (iS'.const_mul 2) iR (fun x => ?_)
    have hK : IsCompact (Prod.snd '' tsupport f) := hs.isCompact.image continuous_snd
    have c1 : HasCompactSupport (fun y => f (x, y)) :=
      HasCompactSupport.intro hK (fun y hy =>
        image_eq_zero_of_notMem_tsupport (f := f) (fun h => hy ⟨(x, y), h, rfl⟩))
    have hK' : IsCompact (Prod.snd '' tsupport (fun p => fderiv ℝ f p (0, 1))) :=
      hsd.isCompact.image continuous_snd
    have c2 : HasCompactSupport (fun y => fderiv ℝ f (x, y) (0, 1)) :=
      HasCompactSupport.intro hK' (fun y hy =>
        image_eq_zero_of_notMem_tsupport (f := fun p => fderiv ℝ f p (0, 1))
          (fun h => hy ⟨(x, y), h, rfl⟩))
    have cd : ContDiff ℝ 1 (fun y => f (x, y)) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hder : ∀ y, HasDerivAt (fun y => f (x, y)) (fderiv ℝ f (x, y) (0, 1)) y := by
      intro y
      have h1 : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
        ((hf.differentiable (by norm_num)) (x, y)).hasFDerivAt
      exact h1.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have hline : Continuous (fun y : ℝ => ((x, y) : Plane)) := by fun_prop
    have c3 : Continuous (fun y => fderiv ℝ f (x, y) (0, 1)) := hcd.comp hline
    rw [hG]
    exact oma_oneD (fun y => f (x, y)) (fun y => fderiv ℝ f (x, y) (0, 1))
      cd c1 hder c3 c2 k b hk hb hbk
  rw [integral_const_mul, integral_add iF' (iG'.div_const _), integral_div, ← eS, ← eF, ← eG]
    at main
  unfold quadraticForm
  have hk2 : 0 < k^2 := by positivity
  have h1 : 2 * (∫ p in D, f p ^ 2) ≤ (∫ p, f p ^ 2) + (∫ p, G p) / k^2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hk2.le
  have h3 : k^2 * ((∫ p, f p ^ 2) + (∫ p, G p) / k^2) = k^2 * (∫ p, f p ^ 2) + ∫ p, G p := by
    rw [mul_add, mul_div_cancel₀ _ hk2.ne']
  nlinarith

set_option maxHeartbeats 1000000 in
lemma oma_disk : ∃ k : ℝ, 0 < k ∧ ¬ IsSubcritical (omaEll 1 1) k := by
  let φ : ContDiffBump (0 : Plane) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  obtain ⟨f, hfdef⟩ : ∃ f : Plane → ℝ, f = φ := ⟨_, rfl⟩
  have hf : ContDiff ℝ 1 f := by
    rw [hfdef]; exact φ.contDiff
  have hs : HasCompactSupport f := by
    rw [hfdef]; exact φ.hasCompactSupport
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∫ p, energyDensity f p := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∫ p, f p ^ 2 := ⟨_, rfl⟩
  have hE : 0 ≤ E := by
    rw [hEdef]
    exact integral_nonneg (fun p => by
      unfold energyDensity
      positivity)
  have h0 : f 0 = 1 := by
    rw [hfdef]
    exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have hM : 0 < M := by
    rw [hMdef]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Plane))
      (hf.continuous.pow 2) (oma_sq_cs f hs) (fun p => sq_nonneg (f p)) ?_
    simp [h0]
  have hDM : ∫ p in omaEll 1 1, f p ^ 2 = M := by
    rw [hMdef]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)
    have : f p = 0 := by
      rw [hfdef]
      apply φ.zero_of_le_dist
      by_contra hc
      have hc' : dist p 0 < 1/2 := not_le.mp hc
      rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_lt, abs_lt] at hc'
      apply hp
      show (p.1 / 1)^2 + (p.2 / 1)^2 < 1
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hc'
      rw [div_one, div_one]
      nlinarith
    simp [this]
  have hq : 0 ≤ E / M := div_nonneg hE hM.le
  refine ⟨E / M + 1, by linarith, fun h => ?_⟩
  have h1 := h f hf hs
  unfold quadraticForm at h1
  rw [hDM, ← hEdef, ← hMdef] at h1
  have h2 : (E / M + 1) * M = E + M := by
    rw [add_mul, div_mul_cancel₀ _ hM.ne', one_mul]
  have h3 : E + M ≤ (E / M + 1)^2 * M := by
    have : (E / M + 1)^2 * M = (E / M + 1) * (E + M) := by
      rw [← h2]; ring
    rw [this]
    nlinarith [mul_nonneg hq (add_nonneg hE hM.le)]
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_01466.main) := by
  intro H
  obtain ⟨k, hk, hns⟩ := oma_disk
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 1 / (2 * k) := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 20 * k := ⟨_, rfl⟩
  have hb : 0 < b := by
    rw [hbdef]; positivity
  have ha : 0 < a := by
    rw [hadef]; positivity
  have hk0 : k ≠ 0 := hk.ne'
  have hbk : 2 * b * k = 1 := by
    rw [hbdef]
    field_simp
  have hab : a * b = 10 := by
    have : a * b = 10 * (2 * b * k) := by
      rw [hadef]; ring
    rw [this, hbk, mul_one]
  have hsub : IsSubcritical (omaEll a b) k := by
    refine oma_strip _ k b hk hb hbk (fun p hp => ?_)
    have hp' : (p.1 / a)^2 + (p.2 / b)^2 < 1 := hp
    have h2 : (p.2 / b)^2 < 1 := by nlinarith [sq_nonneg (p.1 / a)]
    have h4 := abs_lt_of_sq_lt_sq' (show (p.2/b)^2 < 1^2 by simpa using h2) zero_le_one
    rw [lt_div_iff₀ hb, div_lt_iff₀ hb] at h4
    exact ⟨mem_univ _, ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩
  have hvol : volume (omaEll 1 1) < volume (omaEll a b) := by
    have h1 : omaEll 1 1 ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
      intro p hp
      have hp' : (p.1 / 1)^2 + (p.2 / 1)^2 < 1 := hp
      rw [div_one, div_one] at hp'
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : Ioo (-(a/2)) (a/2) ×ˢ Ioo (-(b/2)) (b/2) ⊆ omaEll a b := by
      rintro p ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩
      show (p.1 / a)^2 + (p.2 / b)^2 < 1
      have d1 : p.1 / a < 1/2 := by
        rw [div_lt_iff₀ ha]; linarith
      have d2 : -(1/2) < p.1 / a := by
        rw [lt_div_iff₀ ha]; linarith
      have d3 : p.2 / b < 1/2 := by
        rw [div_lt_iff₀ hb]; linarith
      have d4 : -(1/2) < p.2 / b := by
        rw [lt_div_iff₀ hb]; linarith
      nlinarith
    have v1 : volume (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) = ENNReal.ofReal 4 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have v2 : volume (Ioo (-(a/2)) (a/2) ×ˢ Ioo (-(b/2)) (b/2)) = ENNReal.ofReal 10 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      rw [← hab]; ring
    calc volume (omaEll 1 1) ≤ ENNReal.ofReal 4 := v1 ▸ measure_mono h1
      _ < ENNReal.ofReal 10 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      _ ≤ volume (omaEll a b) := v2 ▸ measure_mono h2
  exact hns (H (omaEll 1 1) (omaEll a b) (omaEll_region 1 1 one_pos one_pos)
    (omaEll_region a b ha hb) hvol k hk hsub)
