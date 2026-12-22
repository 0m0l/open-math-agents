import OMAStatements.S_mo_90509
import Mathlib

namespace OMA.P90509
open OMA.S_mo_90509
open scoped ContDiff

lemma oneDim (I : Set ℝ) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) (p q v : ℝ → ℝ)
    (hp : ContDiffOn ℝ ∞ p I) (hq : ContDiffOn ℝ ∞ q I)
    (hv : ∀ t ∈ I, HasDerivAt v (q t) t)
    (key : ∀ t ∈ I, t ^ 2 * p t + t * q t = 2 * v t) : p 0 = 0 ∧ q 0 = 0 := by
  have hpd : ∀ t ∈ I, HasDerivAt p (deriv p t) t := fun t ht =>
    ((hp.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hqd : ∀ t ∈ I, HasDerivAt q (deriv q t) t := fun t ht =>
    ((hq.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hp' : ContDiffOn ℝ ∞ (deriv p) I := hp.deriv_of_isOpen hI (by simp)
  have hq' : ContDiffOn ℝ ∞ (deriv q) I := hq.deriv_of_isOpen hI (by simp)
  have hpd' : HasDerivAt (deriv p) (deriv (deriv p) 0) 0 :=
    ((hp'.differentiableOn (by simp)).differentiableAt (hI.mem_nhds h0)).hasDerivAt
  have hqd' : HasDerivAt (deriv q) (deriv (deriv q) 0) 0 :=
    ((hq'.differentiableOn (by simp)).differentiableAt (hI.mem_nhds h0)).hasDerivAt
  have hg1 : ∀ t ∈ I,
      2 * t * p t + t ^ 2 * deriv p t + q t + t * deriv q t - 2 * q t = 0 := by
    intro t ht
    have hg : HasDerivAt (fun t => t ^ 2 * p t + t * q t - 2 * v t)
        (2 * t * p t + t ^ 2 * deriv p t + q t + t * deriv q t - 2 * q t) t := by
      have := (((hasDerivAt_pow 2 t).mul (hpd t ht)).add
        ((hasDerivAt_id' t).mul (hqd t ht))).sub ((hv t ht).const_mul 2)
      refine this.congr_deriv ?_
      simp
      ring
    have hz : (fun t => t ^ 2 * p t + t * q t - 2 * v t) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [key s hs]; ring
    exact (hg.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const t (0 : ℝ))
  have hq0 : q 0 = 0 := by
    have e := hg1 0 h0
    linear_combination (-1 : ℝ) * e
  have hp0 : p 0 = 0 := by
    have := ((((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul (hpd 0 h0)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul hpd')).add (hqd 0 h0)).add
      ((hasDerivAt_id' (0 : ℝ)).mul hqd')).sub ((hqd 0 h0).const_mul 2)
    have hz1 : (fun t => 2 * t * p t + t ^ 2 * deriv p t + q t + t * deriv q t - 2 * q t)
        =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [hI.mem_nhds h0] with s hs
      exact hg1 s hs
    have e := (this.congr_of_eventuallyEq hz1.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    norm_num at e
    linarith
  exact ⟨hp0, hq0⟩

noncomputable def phi : Plane → ℝ :=
  fun p => p.1 * p.1 + 1 / 2 * (p.2 * p.2) + p.1 * (p.2 * p.2)

lemma hasF_phi (p : Plane) : HasFDerivAt phi
    ((p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (1 / 2 : ℝ) • (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      + (p.1 • (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        + (p.2 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  exact ((hfst.mul hfst).add ((hsnd.mul hsnd).const_mul (1 / 2))).add
    (hfst.mul (hsnd.mul hsnd))

lemma grad_phi : grad phi = fun p => (2 * p.1 + p.2 * p.2, p.2 + 2 * p.1 * p.2) := by
  funext p
  unfold grad
  rw [(hasF_phi p).fderiv]
  ext <;> simp <;> ring

lemma hasF_X : HasFDerivAt (fun p : Plane => (2 * p.1 + p.2 * p.2, p.2 + 2 * p.1 * p.2))
    (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + ((0 : Plane).2 • ContinuousLinearMap.snd ℝ ℝ ℝ
          + (0 : Plane).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + ((2 * (0 : Plane).1) • ContinuousLinearMap.snd ℝ ℝ ℝ
        + (0 : Plane).2 • ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)))) (0 : Plane) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0 : Plane) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : Plane) :=
    hasFDerivAt_snd
  exact ((hfst.const_mul 2).add (hsnd.mul hsnd)).prodMk
    (hsnd.add ((hfst.const_mul 2).mul hsnd))

lemma fderiv_X (v : Plane) : fderiv ℝ (grad phi) 0 v = (2 * v.1, v.2) := by
  rw [grad_phi, hasF_X.fderiv]
  ext <;> simp

lemma not_lin : ¬ linearizable (grad phi) := by
  rintro ⟨U, h, hU, h0U, hh, hh0, hbij, heq⟩
  let ι : ℝ → Plane := fun t => ((0 : ℝ), t)
  have hι : ContDiff ℝ ∞ ι := contDiff_const.prodMk contDiff_id
  let I : Set ℝ := ι ⁻¹' U
  have hI : IsOpen I := hU.preimage hι.continuous
  have h0I : (0 : ℝ) ∈ I := h0U
  have hmaps : Set.MapsTo ι I U := fun t ht => ht
  have dh : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by simp)
  have dhι : ContDiffOn ℝ ∞ (fun t => fderiv ℝ h (ι t)) I := dh.comp hι.contDiffOn hmaps
  let p : ℝ → ℝ := fun t => (fderiv ℝ h (ι t) (1, 0)).1
  let q : ℝ → ℝ := fun t => (fderiv ℝ h (ι t) (0, 1)).1
  let v : ℝ → ℝ := fun t => (h (ι t)).1
  have hp : ContDiffOn ℝ ∞ p I := (dhι.clm_apply contDiffOn_const).fst
  have hq : ContDiffOn ℝ ∞ q I := (dhι.clm_apply contDiffOn_const).fst
  have hv : ∀ t ∈ I, HasDerivAt v (q t) t := by
    intro t ht
    have hF : HasFDerivAt h (fderiv ℝ h (ι t)) (ι t) :=
      ((hh.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
    have hd : HasDerivAt ι ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
    have hc : HasDerivAt (h ∘ ι) (fderiv ℝ h (ι t) ((0 : ℝ), (1 : ℝ))) t :=
      hF.comp_hasDerivAt t hd
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc
  have key : ∀ t ∈ I, t ^ 2 * p t + t * q t = 2 * v t := by
    intro t ht
    have e := heq (ι t) ht
    rw [fderiv_X, grad_phi] at e
    beta_reduce at e
    have e2 : ((2 * (ι t).1 + (ι t).2 * (ι t).2, (ι t).2 + 2 * (ι t).1 * (ι t).2) : Plane)
        = (t * t) • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [ι]
    rw [e2, map_add, map_smul, map_smul] at e
    have e3 := congrArg Prod.fst e
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at e3
    show t ^ 2 * (fderiv ℝ h (ι t) (1, 0)).1 + t * (fderiv ℝ h (ι t) (0, 1)).1
      = 2 * (h (ι t)).1
    rw [← e3]; ring
  obtain ⟨hp0, hq0⟩ := oneDim I hI h0I p q v hp hq hv key
  obtain ⟨w, hw⟩ := hbij.2 ((1 : ℝ), (0 : ℝ))
  have hw2 : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hw2, map_add, map_smul, map_smul] at hw
  have e4 := congrArg Prod.fst hw
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at e4
  have hι0 : ι 0 = (0 : Plane) := rfl
  have hp0' : (fderiv ℝ h 0 (1, 0)).1 = 0 := by rw [← hι0]; exact hp0
  have hq0' : (fderiv ℝ h 0 (0, 1)).1 = 0 := by rw [← hι0]; exact hq0
  rw [hp0', hq0'] at e4
  norm_num at e4

end OMA.P90509

theorem OMA.solution : type_of% @OMA.S_mo_90509.main := by
  refine ⟨OMA.P90509.phi, ?_, ?_, ?_, OMA.P90509.not_lin⟩
  · unfold OMA.P90509.phi
    fun_prop
  · have hopen : IsOpen {p : ℝ × ℝ | -(1 / 2 : ℝ) < p.1} :=
      isOpen_lt continuous_const continuous_fst
    have hmem : (0 : ℝ × ℝ) ∈ {p : ℝ × ℝ | -(1 / 2 : ℝ) < p.1} := by
      show -(1 / 2 : ℝ) < (0 : ℝ)
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hp' : -(1 / 2 : ℝ) < p.1 := hp
    simp only [OMA.P90509.phi]
    have h1 : 0 ≤ (p.2 * p.2) * (1 / 2 + p.1) :=
      mul_nonneg (mul_self_nonneg _) (by linarith)
    have h2 : 0 ≤ p.1 * p.1 := mul_self_nonneg _
    simp only [Prod.fst_zero, Prod.snd_zero]
    nlinarith
  · constructor
    · intro a c hac
      rw [OMA.P90509.fderiv_X, OMA.P90509.fderiv_X] at hac
      have h1 := congrArg Prod.fst hac
      have h2 := congrArg Prod.snd hac
      simp only at h1 h2
      ext
      · linarith
      · exact h2
    · intro c
      refine ⟨(c.1 / 2, c.2), ?_⟩
      rw [OMA.P90509.fderiv_X]
      ext <;> simp
      ring
