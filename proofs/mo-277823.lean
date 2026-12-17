import OMAStatements.S_mo_277823
import Mathlib

/-!
At a horizontal velocity the energy difference has a local minimum. Differentiate it in each direction and use Hessian symmetry to cancel the moving test vector term in the derivative of momentum.
-/

open OMA.S_mo_277823 in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_277823.main := by
  intro n k d l U hU F hF μ _ htang g hg hle hiso ε _ c hc hcu hh t ht
  let p := c t
  let v := deriv c t
  let b := fun r => (c r).1
  let D := fderiv ℝ F
  let A := fderiv ℝ D p
  let z := deriv (F ∘ c)
  have hp := hcu ht
  have hf : ContDiffAt ℝ 2 F p := hF.contDiffAt (hU.mem_nhds hp)
  have hd : DifferentiableAt ℝ D p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hc' : ContDiffAt ℝ 2 c t := hc.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hv : HasDerivAt c v t := (hc'.differentiableAt (by simp)).hasDerivAt
  have hz : DifferentiableAt ℝ z t := by
    have H : ContDiffAt ℝ 2 (F ∘ c) t := hf.comp t hc'
    exact (H.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.clm_apply
      (differentiableAt_const (1 : ℝ))
  have vel (r : ℝ) (hr : r ∈ Set.Ioo (-ε) ε) :
      z r = D (c r) (deriv c r) ∧ deriv b r = (deriv c r).1 := by
    have cr := ((hc.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have fr := ((hF.contDiffAt (hU.mem_nhds (hcu hr))).differentiableAt (by simp)).hasFDerivAt
    exact ⟨(fr.comp_hasDerivAt r cr).deriv,
      ((ContinuousLinearMap.fst ℝ (Space n) (Space k)).hasFDerivAt.comp_hasDerivAt r cr).deriv⟩
  have test (w : Space n × Space k) :
      HasFDerivAt (fun q => D q w) (A.flip w) p := by
    simpa [A] using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))
  let G := fun y => g y v.1 v.1
  have hG : DifferentiableAt ℝ G p.1 :=
    ((hg _ hp).differentiableAt_one.clm_apply (differentiableAt_const _)).clm_apply
      (differentiableAt_const _)
  have energy (w : Space n × Space k) :
      ⟪D p v, A v w⟫ = (1 / 2 : ℝ) * fderiv ℝ G p.1 w.1 := by
    have hmin : IsLocalMin (fun q => ⟪D q v, D q v⟫ - G q.1) p := by
      filter_upwards [hU.mem_nhds hp] with q hq
      change ⟪D p v, D p v⟫ - G p.1 ≤ ⟪D q v, D q v⟫ - G q.1
      have eq : ⟪D p v, D p v⟫ = G p.1 := hiso _ hp v (hh t ht) v
      rw [eq, sub_self]
      exact sub_nonneg.mpr (hle q hq v)
    have h0 := hmin.hasFDerivAt_eq_zero (((test v).inner ℝ (test v)).sub
      (hG.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Space n) (Space k)).hasFDerivAt))
    have hw := DFunLike.congr_fun h0 w
    change ⟪D p v, A w v⟫ + ⟪A w v, D p v⟫ - fderiv ℝ G p.1 w.1 = 0 at hw
    have hs : A w v = A v w := hf.isSymmSndFDerivAt (by simp) w v
    rw [hs, real_inner_comm (D p v)] at hw
    linarith
  have momentum (w : Space n × Space k) :
      deriv (fun r => g (b r) (deriv b r) w.1) t =
        (1 / 2 : ℝ) * fderiv ℝ G p.1 w.1 + ⟪deriv z t, D p w⟫ := by
    have eq : (fun r => g (b r) (deriv b r) w.1) =ᶠ[nhds t]
        (fun r => ⟪z r, D (c r) w⟫) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rw [(vel r hr).1, (vel r hr).2]
      exact (hiso _ (hcu hr) _ (hh r hr) w).symm
    rw [eq.deriv_eq]
    have htest : HasDerivAt (fun r => D (c r) w) (A v w) t :=
      (test w).comp_hasDerivAt t hv
    rw [(hz.hasDerivAt.inner ℝ htest).deriv, (vel t ht).1]
    exact congrArg (· + ⟪deriv z t, D p w⟫) (energy w)
  rw [← htang _ hp]
  change GeodesicAt g b t ↔ ∀ a ∈ (D p).range, ⟪deriv z t, a⟫ = 0
  unfold GeodesicAt
  rw [(vel t ht).2]
  constructor
  · rintro h _ ⟨w, rfl⟩
    exact add_left_cancel ((momentum w).symm.trans ((h w.1).trans (add_zero _).symm))
  · intro h w
    have he := momentum (w, 0)
    have hw : ⟪deriv z t, D p (w, 0)⟫ = 0 := h _ ⟨(w, 0), rfl⟩
    rw [hw, add_zero] at he
    exact he
