import OMAStatements.S_mo_376689
import Mathlib

-- ID: mo-376689
-- UTC: 2026-12-24T12:31:27Z
-- SHA: d6c416c39e3c1f7abb097b471023a8583ac43052
-- Model: GPT-6

open OMA.S_mo_376689 MeasureTheory Set

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_mo_376689.main := by
  let P (j : Fin 2) : (ℝ × ℝ) →L[ℝ] ℝ :=
    if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  have pc (j : Fin 2) (x : ℝ × ℝ) : P j x = coord j x := by
    by_cases h : j = 0 <;> simp [P, coord, h]
  let D (u : ℝ × ℝ → ℝ × ℝ) (i j : Fin 2) (x : ℝ × ℝ) :=
    P j (u (x + basisVec i) - u x)
  have disc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    isDiscrete_iff_discreteTopology.mpr
      Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.discreteTopology
  have lattice (u) (hu : IsTorusLift u) (i j : Fin 2) (x) :
      D u i j x ∈ range ((↑) : ℤ → ℝ) := by
    let k : ℤ × ℤ := if i = 0 then (1, 0) else (0, 1)
    have hk : ((k.1 : ℝ), (k.2 : ℝ)) = basisVec i := by
      by_cases h : i = 0 <;> simp [k, basisVec, h]
    obtain ⟨m, hm⟩ := hu.2 x k
    rw [hk] at hm
    unfold D
    rw [hm, add_sub_cancel_left, pc]
    by_cases h : j = 0
    · exact ⟨m.1, by simp [coord, h]⟩
    · exact ⟨m.2, by simp [coord, h]⟩
  let I := Icc (0 : ℝ) 1
  have value (u) (hu : ContDiff ℝ 1 u) (hl : IsTorusLift u) (i j : Fin 2) :
      strainIntegral u i j = D u i j 0 + D u j i 0 := by
    have ct (a b) : Continuous (partialDeriv u a b) := by
      change Continuous (fun x => coord b (fderiv ℝ u x (basisVec a)))
      simp only [← pc]
      exact (P b).continuous.comp ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have integ (a b) : IntegrableOn (partialDeriv u a b) (I ×ˢ I) :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (ct a b).continuousOn
    have term (a b) : (∫ x in I ×ˢ I, partialDeriv u a b x) = D u a b 0 := by
      have fixed (x) : D u a b x = D u a b 0 := by
        have hc : Continuous (D u a b) :=
          (P b).continuous.comp ((hl.1.comp (continuous_id.add continuous_const)).sub hl.1)
        exact isPreconnected_univ.constant_of_mapsTo disc hc.continuousOn
          (fun y _ => lattice u hl a b y) (mem_univ x) (mem_univ 0)
      have line (g : ℝ → ℝ × ℝ) (hg : ∀ t, HasDerivAt g (basisVec a) t)
          (he : g 1 = g 0 + basisVec a) :
          (∫ t in I, partialDeriv u a b (g t)) = D u a b 0 := by
        have hd (t : ℝ) : HasDerivAt (fun s => P b (u (g s)))
            (partialDeriv u a b (g t)) t := by
          unfold partialDeriv
          rw [← pc]
          exact (P b).hasFDerivAt.comp_hasDerivAt t
            (((hu.differentiable one_ne_zero) (g t)).hasFDerivAt.comp_hasDerivAt t (hg t))
        have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
        unfold I
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (((ct a b).comp cg).intervalIntegrable 0 1)]
        rw [he, ← map_sub]
        exact fixed (g 0)
      have avg : (∫ _ : ℝ in I, D u a b 0) = D u a b 0 := by
        simp [I, Real.volume_real_Icc]
      have hi := integ a b
      unfold IntegrableOn at hi
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
      by_cases h : a = 0
      · rw [integral_prod_symm _ hi]
        refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) avg
        apply line (fun t => (t, y))
        · intro t
          simpa [basisVec, h] using (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
        · simp [basisVec, h]
      · rw [integral_prod _ hi]
        refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) avg
        apply line (fun t => (x, t))
        · intro t
          simpa [basisVec, h] using (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
        · simp [basisVec, h]
    unfold strainIntegral strain
    rw [integral_add (integ i j) (integ j i), term i j, term j i]
  have z0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have z1 : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv H hc hl h0 h1 i j
    obtain ⟨c, hc1⟩ := h1
    have lu : IsTorusLift u := h0 ▸ hl 0 z0
    have lv : IsTorusLift v := by
      refine ⟨hv.continuous, fun x k => ?_⟩
      obtain ⟨m, hm⟩ := (hl 1 z1).2 x k
      rw [hc1, hc1, add_right_comm (v x)] at hm
      exact ⟨m, add_right_cancel hm⟩
    have path (x) : ContinuousOn (fun t => H t x) I :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht, mem_univ x⟩)
    have same (a b) : D u a b 0 = D v a b 0 := by
      have cont : ContinuousOn (fun t => D (H t) a b 0) I :=
        (P b).continuous.comp_continuousOn ((path (0 + basisVec a)).sub (path 0))
      have e := isPreconnected_Icc.constant_of_mapsTo disc cont
        (fun t ht => lattice _ (hl t ht) a b 0) z0 z1
      simpa only [h0, D, hc1, add_sub_add_right_eq_sub] using e
    rw [value u hu lu, value v hv lv, same i j, same j i]
  · intro u hu hl i j
    obtain ⟨m, hm⟩ := lattice u hl i j 0
    obtain ⟨n, hn⟩ := lattice u hl j i 0
    rw [value u hu hl]
    constructor
    · simp [D, pc]
    · exact ⟨m + n, by rw [Int.cast_add, hm, hn]⟩
  · intro m
    have hl : IsTorusLift (fun x => (m : ℝ) • x) := by
      refine ⟨by fun_prop, fun x k => ?_⟩
      refine ⟨(m * k.1, m * k.2), ?_⟩
      simp [smul_add, Prod.smul_mk]
    refine ⟨hl, ?_⟩
    rw [value (fun x => (m : ℝ) • x) (by fun_prop) hl]
    simp [D, pc, coord, basisVec, two_mul]
