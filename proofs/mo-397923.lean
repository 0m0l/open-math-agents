import OMAStatements.S_mo_397923
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Filter
open scoped Topology

noncomputable section

namespace MO397923


theorem proj_tendsto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : ℕ → Submodule ℂ E) [∀ j, (U j).HasOrthogonalProjection] (hU : Monotone U)
    (hd : (⨆ j, U j).topologicalClosure = ⊤) (x : E) :
    Tendsto (fun j => (U j).starProjection x) atTop (𝓝 x) := by
  have h := Submodule.starProjection_tendsto_closure_iSup U hU x
  have hx : (⨆ j, U j).topologicalClosure.starProjection x = x := by
    rw [Submodule.starProjection_eq_self_iff, hd]; trivial
  rwa [hx] at h

theorem comp_tendsto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℕ → E →L[ℂ] E) (A' : E →L[ℂ] E) (hA : ∀ y, Tendsto (fun j => A j y) atTop (𝓝 (A' y)))
    (hb : ∀ j, ‖A j‖ ≤ 1) (u : ℕ → E) (b : E) (hu : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun j => A j (u j)) atTop (𝓝 (A' b)) := by
  have h1 : Tendsto (fun j => A j (u j - b)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => ‖u j - b‖)
    · intro j
      calc ‖A j (u j - b)‖ ≤ ‖A j‖ * ‖u j - b‖ := (A j).le_opNorm _
        _ ≤ 1 * ‖u j - b‖ := by gcongr; exact hb j
        _ = ‖u j - b‖ := one_mul _
    · have := (hu.sub_const b).norm
      simpa using this
  have h2 := h1.add (hA b)
  simp only [zero_add] at h2
  refine h2.congr (fun j => ?_)
  simp [map_sub]

theorem aeval_tendsto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℕ → E →L[ℂ] E) (A' : E →L[ℂ] E) (hA : ∀ y, Tendsto (fun j => A j y) atTop (𝓝 (A' y)))
    (hb : ∀ j, ‖A j‖ ≤ 1) (q : Polynomial ℝ) (x : E) :
    Tendsto (fun j => Polynomial.aeval (A j) q x) atTop (𝓝 (Polynomial.aeval A' q x)) := by
  induction q using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]
  | add p q hp hq => simpa [map_add] using hp.add hq
  | monomial n a ih =>
    have e : ∀ B : E →L[ℂ] E, Polynomial.aeval B (Polynomial.C a * Polynomial.X ^ (n + 1)) x
        = B (Polynomial.aeval B (Polynomial.C a * Polynomial.X ^ n) x) := by
      intro B
      rw [pow_succ', mul_left_comm, map_mul, Polynomial.aeval_X]
      rfl
    simp only [e]
    exact comp_tendsto A A' hA hb _ _ ih

theorem cfc_tendsto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (A' : E →L[ℂ] E) (hA : ∀ y, Tendsto (fun j => A j y) atTop (𝓝 (A' y)))
    (hb : ∀ j, ‖A j‖ ≤ 1) (hb' : ‖A'‖ ≤ 1) (hs : ∀ j, IsSelfAdjoint (A j)) (hs' : IsSelfAdjoint A')
    (f : ℝ → ℝ) (hf : Continuous f) (x : E) :
    Tendsto (fun j => cfc f (A j) x) atTop (𝓝 (cfc f A' x)) := by
  -- polynomial approximation
  have key : ∀ (B : E →L[ℂ] E), ‖B‖ ≤ 1 → IsSelfAdjoint B → ∀ (q : Polynomial ℝ) (ε : ℝ),
      0 ≤ ε → (∀ r ∈ Set.Icc (-1:ℝ) 1, |q.eval r - f r| < ε) →
      ‖cfc f B - Polynomial.aeval B q‖ ≤ ε := by
    intro B hB hsB q ε hε hq
    rcases subsingleton_or_nontrivial E with hE | hE
    · have : cfc f B - Polynomial.aeval B q = 0 := by
        ext y; exact Subsingleton.elim _ _
      rw [this, norm_zero]; exact hε
    rw [← cfc_polynomial q B, ← cfc_sub f (fun r => q.eval r) B]
    apply norm_cfc_le hε
    intro r hr
    have h1 : ‖r‖ ≤ ‖B‖ := spectrum.norm_le_norm_of_mem hr
    have h2 : r ∈ Set.Icc (-1:ℝ) 1 := by
      rw [Real.norm_eq_abs] at h1
      exact abs_le.mp (h1.trans hB)
    have := hq r h2
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact this.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (3 * (‖x‖ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn δ hδpos
  have hconv := aeval_tendsto A A' hA hb q x
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨N, hN⟩ := hconv (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have e1 := key (A j) (hb j) (hs j) q δ hδpos.le hq
  have e2 := key A' hb' hs' q δ hδpos.le hq
  have hxd : δ * ‖x‖ < ε / 3 := by
    rw [hδ]
    have hx1 : 0 < ‖x‖ + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg x]
  have b1 : ‖(cfc f (A j) - Polynomial.aeval (A j) q) x‖ ≤ δ * ‖x‖ :=
    ((cfc f (A j) - Polynomial.aeval (A j) q).le_opNorm x).trans (by gcongr)
  have b2 : ‖(cfc f A' - Polynomial.aeval A' q) x‖ ≤ δ * ‖x‖ :=
    ((cfc f A' - Polynomial.aeval A' q).le_opNorm x).trans (by gcongr)
  have b3 := hN j hj
  rw [dist_eq_norm] at b3 ⊢
  have : cfc f (A j) x - cfc f A' x = (cfc f (A j) - Polynomial.aeval (A j) q) x
      + (Polynomial.aeval (A j) q x - Polynomial.aeval A' q x)
      - (cfc f A' - Polynomial.aeval A' q) x := by
    simp only [sub_apply]; abel
  rw [this]
  calc _ ≤ ‖(cfc f (A j) - Polynomial.aeval (A j) q) x
      + (Polynomial.aeval (A j) q x - Polynomial.aeval A' q x)‖
      + ‖(cfc f A' - Polynomial.aeval A' q) x‖ := norm_sub_le _ _
    _ ≤ ‖(cfc f (A j) - Polynomial.aeval (A j) q) x‖
      + ‖(Polynomial.aeval (A j) q x - Polynomial.aeval A' q x)‖
      + ‖(cfc f A' - Polynomial.aeval A' q) x‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

theorem f_cont (t : ℝ) (ht : 0 < t) :
    Continuous (fun r : ℝ => if 0 < r then Real.exp (-t * (r⁻¹ - 1)) else 0) := by
  have e : (fun r : ℝ => if 0 < r then Real.exp (-t * (r⁻¹ - 1)) else 0)
      = fun r => Real.exp t * expNegInvGlue (r / t) := by
    funext r
    unfold expNegInvGlue
    by_cases hr : 0 < r
    · have : ¬ (r / t ≤ 0) := not_le.mpr (div_pos hr ht)
      rw [if_pos hr, if_neg this, ← Real.exp_add]
      congr 1
      field_simp
      ring
    · have : r / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hr) ht.le
      rw [if_neg hr, if_pos this, mul_zero]
  rw [e]
  exact continuous_const.mul
    ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const t))

end MO397923

theorem OMA.solution : type_of% @OMA.S_mo_397923.main := by
  show
    ∀ (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (J : V →L[ℂ] H) (D : ℕ → Submodule ℂ V) [∀ j, (D j).HasOrthogonalProjection],
        Function.Injective J → DenseRange J → ‖J‖ ≤ 1 →
        Monotone D → (⨆ j, D j).topologicalClosure = ⊤ →
        let R := J.comp J.adjoint
        let Rj := fun j => J.comp ((D j).starProjection.comp J.adjoint)
        let Hj := fun j => ((D j).map J.toLinearMap).topologicalClosure
        (∀ f : H, Tendsto (fun j => (Hj j).starProjection f) atTop (𝓝 f)) ∧
        (∀ (t : ℝ), 0 < t → ∀ f : H,
          Tendsto (fun j => OMA.S_mo_397923.heatFromResolvent t (Rj j) f) atTop
            (𝓝 (OMA.S_mo_397923.heatFromResolvent t R f))) 
  intro H V _ _ _ _ _ _ J D _ _ hdr hJ hD hd R Rj Hj
  have hJa : ‖J.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hJ
  refine ⟨?_, ?_⟩
  · intro f
    have hmono : Monotone Hj := by
      intro i j hij
      exact Submodule.topologicalClosure_mono (Submodule.map_mono (hD hij))
    apply MO397923.proj_tendsto Hj hmono
    have h1 : ((⨆ j, D j).map J.toLinearMap).topologicalClosure = ⊤ :=
      hdr.topologicalClosure_map_submodule (f := J) hd
    apply eq_top_iff.mpr
    rw [← h1]
    apply Submodule.topologicalClosure_mono
    rw [Submodule.map_iSup]
    exact iSup_mono (fun j => Submodule.le_topologicalClosure _)
  · intro t ht f
    unfold OMA.S_mo_397923.heatFromResolvent
    apply MO397923.cfc_tendsto
    · intro y
      have := MO397923.proj_tendsto D hD hd (J.adjoint y)
      exact (J.continuous.tendsto _).comp this
    · intro j
      calc ‖Rj j‖ ≤ ‖J‖ * ‖(D j).starProjection.comp J.adjoint‖ := J.opNorm_comp_le _
        _ ≤ 1 * (1 * 1) := by
          gcongr
          exact ((D j).starProjection.opNorm_comp_le _).trans
            (mul_le_mul (Submodule.starProjection_norm_le _) hJa (norm_nonneg _) zero_le_one)
        _ = 1 := by norm_num
    · calc ‖R‖ ≤ ‖J‖ * ‖J.adjoint‖ := J.opNorm_comp_le _
        _ ≤ 1 * 1 := mul_le_mul hJ hJa (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
    · intro j
      rw [ContinuousLinearMap.isSelfAdjoint_iff']
      simp only [Rj, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [(isSelfAdjoint_starProjection (D j)).adjoint_eq, ContinuousLinearMap.comp_assoc]
    · rw [ContinuousLinearMap.isSelfAdjoint_iff']
      simp only [R, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    · exact MO397923.f_cont t ht


end
