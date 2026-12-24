import OMAStatements.S_arxiv_2008_07289
import Mathlib
open OMA.S_arxiv_2008_07289 Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_07289.main := by
  intro E _ _ _ A hA lam u u' u'' v v' v'' hu hu' hv hv' huc hvc
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have green : ∀ (u u' u'' : ℝ → E), (∀ t, HasDerivAt u (u' t) t) → (∀ t, HasDerivAt u' (u'' t) t) → Continuous u'' → ∀ a b : ℝ,
      ∫ t in a..b, (inner ℂ (v t) (waveOp A lam u u'' t) - inner ℂ (waveOp A lam v v'' t) (u t)) =
        sympWronskian u u' v v' a - sympWronskian u u' v v' b := by
    intro u u' u'' hu hu' huc a b
    have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
    have hd : ∀ t, HasDerivAt (fun t => -sympWronskian u u' v v' t)
        (inner ℂ (v t) (waveOp A lam u u'' t) - inner ℂ (waveOp A lam v v'' t) (u t)) t := by
      intro t
      have h := (((hv t).inner ℂ (hu' t)).sub ((hv' t).inner ℂ (hu t))).neg
      refine h.congr_deriv ?_
      simp only [waveOp, inner_add_right, inner_add_left, inner_sub_right, inner_sub_left,
        inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, hA, Complex.conj_ofReal]
      ring
    have hc : Continuous (fun t => inner ℂ (v t) (waveOp A lam u u'' t) - inner ℂ (waveOp A lam v v'' t) (u t)) := by
      unfold waveOp
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    ring
  refine ⟨green u u' u'' hu hu' huc, fun su sv => ?_⟩
  have const : ∀ t₁ t₂ : ℝ, sympWronskian u u' v v' t₂ = sympWronskian u u' v v' t₁ := by
    intro a b
    have h := green u u' u'' hu hu' huc a b
    simp only [su, sv, inner_zero_right, inner_zero_left, sub_self, intervalIntegral.integral_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  refine ⟨const, fun T => ⟨?_, ?_⟩, ?_⟩
  · simp only [fun t => const 0 t]
    exact tendsto_const_nhds
  · simp only [fun t => const 0 t]
    exact tendsto_const_nhds
  intro ξ ξ' ξ'' h1 h2 h3 h4 h5 m hm w w''
  have c1 : Continuous ξ' := continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  have c0 : Continuous ξ := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  have cu' : Continuous u' := continuous_iff_continuousAt.2 fun t => (hu' t).continuousAt
  have hw : ∀ t, HasDerivAt w ((ξ t : ℂ) • u' t + (ξ' t : ℂ) • u t) t := fun t =>
    (h1 t).ofReal_comp.smul (hu t)
  have hw' : ∀ t, HasDerivAt (fun t => (ξ t : ℂ) • u' t + (ξ' t : ℂ) • u t) (w'' t) t := by
    intro t
    refine (((h1 t).ofReal_comp.smul (hu' t)).add ((h2 t).ofReal_comp.smul (hu t))).congr_deriv ?_
    simp only [w'', two_mul, add_smul]
    abel
  have hwc : Continuous w'' := by
    simp only [w'']
    fun_prop
  have h := green w _ w'' hw hw' hwc (-m) m
  simp only [sv, inner_zero_left, sub_zero] at h
  rw [h]
  have a := h4 (-m) (by linarith)
  have b := h5 m hm
  have e1 : sympWronskian w (fun t => (ξ t : ℂ) • u' t + (ξ' t : ℂ) • u t) v v' (-m) = 0 := by
    simp [sympWronskian, w, a.1, a.2]
  have e2 : sympWronskian w (fun t => (ξ t : ℂ) • u' t + (ξ' t : ℂ) • u t) v v' m = sympWronskian u u' v v' m := by
    simp [sympWronskian, w, b.1, b.2]
  rw [e1, e2, const 0 m, zero_sub]
