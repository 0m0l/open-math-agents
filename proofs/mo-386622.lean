import OMAStatements.S_mo_386622

open Filter
open scoped ContDiff Topology

namespace OMA.S_mo_386622

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Submodule ℝ E} {U V : ℝ → E →L[ℝ] E} {A B : D →ₗ[ℝ] D}

private theorem orbit_derivative (hU : IsInvariantGenerator D U A) (x : D) (s : ℝ) :
    HasDerivAt (fun t => U t (x : E)) (U s (A x : E)) s := by
  have h := (U s).hasFDerivAt.comp_hasDerivAt 0 (hU.2.2.2 x)
  have h' : HasDerivAt (fun t => U s (U t (x : E))) (U s (A x : E)) (s - s) := by
    simpa only [sub_self, Function.comp_def] using h
  convert h'.comp_sub_const s s using 1
  funext t
  have ht : s + (t - s) = t := by ring
  simpa [ht] using congrArg (fun f : E →L[ℝ] E => f (x : E)) (hU.2.1 s (t - s))

private theorem orbit_second_limit (hU : IsInvariantGenerator D U A) (x : D) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (U t (x : E) - x - t • (A x : E)))
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • (A (A x) : E))) := by
  have hd (y : D) : deriv (fun t => U t (y : E)) = fun t => U t (A y : E) :=
    funext fun t => (orbit_derivative hU y t).deriv
  have hC1 : ContDiff ℝ 1 (fun t => U t (A x : E)) := by
    rw [contDiff_one_iff_deriv, hd (A x)]
    exact ⟨fun t => (orbit_derivative hU (A x) t).differentiableAt,
      continuous_iff_continuousAt.mpr fun t => (orbit_derivative hU (A (A x)) t).continuousAt⟩
  have hC2 : ContDiff ℝ 2 (fun t => U t (x : E)) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hd x]
    exact ⟨fun t => (orbit_derivative hU x t).differentiableAt, by simp, hC1⟩
  have hpoly (t : ℝ) :
      taylorWithinEval (fun s => U s (x : E)) 2 Set.univ 0 t =
        x + t • (A x : E) + (t ^ 2 / 2 : ℝ) • (A (A x) : E) := by
    simp [taylorWithinEval_succ, hd, hU.1, iteratedDeriv_succ]
    congr 1
    ring
  have hsmall := taylor_tendsto (n := 2) (x₀ := (0 : ℝ)) convex_univ (Set.mem_univ 0)
    hC2.contDiffOn
  simp only [nhdsWithin_univ, sub_zero, hpoly] at hsmall
  have h := (hsmall.mono_left nhdsWithin_le_nhds).add
    (tendsto_const_nhds (x := (1 / 2 : ℝ) • (A (A x) : E)) :
      Tendsto _ (𝓝[≠] (0 : ℝ)) _)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have he : (t ^ 2)⁻¹ * (t ^ 2 / 2) = (1 / 2 : ℝ) := by
    field_simp
  simp only [smul_sub, smul_add, smul_smul, he]
  abel

private noncomputable def difference (U : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  t⁻¹ • (U t - ContinuousLinearMap.id ℝ E)

private theorem difference_apply (U : ℝ → E →L[ℝ] E) (t : ℝ) (y : E) :
    difference U t y = t⁻¹ • (U t y - y) := by
  simp [difference]

private theorem nested_difference_limit (hU : IsInvariantGenerator D U A)
    (hV : IsInvariantGenerator D V B) (x : D) :
    Tendsto (fun t => difference U t (difference V t (x : E)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (A (B x) : E)) := by
  let w : ℝ → E := fun t => (t ^ 2)⁻¹ • (V t (x : E) - x - t • (B x : E))
  let q : E := (1 / 2 : ℝ) • (B (B x) : E)
  have hw : Tendsto w (𝓝[≠] (0 : ℝ)) (𝓝 q) := orbit_second_limit hV x
  have hUq : Tendsto (fun t => U t q) (𝓝[≠] (0 : ℝ)) (𝓝 q) := by
    have hc : Tendsto (fun t => U t (B (B x) : E)) (𝓝[≠] (0 : ℝ))
        (𝓝 (U 0 (B (B x) : E))) :=
      (hU.2.2.2 (B (B x))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [q, hU.1, map_smul, Function.comp_def] using
      (continuous_const_smul (1 / 2 : ℝ) : Continuous (fun y : E => (1 / 2 : ℝ) • y))
        |>.continuousAt.tendsto.comp hc
  have hsmall : Tendsto (fun t => U t (w t - q)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hwq := hw.sub (tendsto_const_nhds (x := q))
    rw [sub_self] at hwq
    exact squeeze_zero_norm (fun t => hU.2.2.1 t _) (by simpa using hwq.norm)
  have hUw : Tendsto (fun t => U t (w t)) (𝓝[≠] (0 : ℝ)) (𝓝 q) := by
    simpa only [zero_add, map_sub, sub_add_cancel] using hsmall.add hUq
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (hU.2.2.2 (B x)))
  have hfirst : Tendsto (fun t => difference U t (B x : E))
      (𝓝[≠] (0 : ℝ)) (𝓝 (A (B x) : E)) := by
    simpa [difference_apply, hU.1] using hd
  have h := hfirst.add (hUw.sub hw)
  rw [sub_self, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hn : difference V t (x : E) = (B x : E) + t • w t := by
    dsimp only [w]
    rw [difference_apply, smul_smul]
    have he : t * (t ^ 2)⁻¹ = t⁻¹ := by field_simp
    simp only [he, smul_sub, smul_smul, inv_mul_cancel₀ ht', one_smul]
    abel
  rw [hn, map_add]
  congr 1
  symm
  calc
    difference U t (t • w t) = t • difference U t (w t) := map_smul _ _ _
    _ = U t (w t) - w t := by
      rw [difference_apply, smul_smul, mul_inv_cancel₀ ht', one_smul]
end OMA.S_mo_386622

open OMA.S_mo_386622

theorem OMA.solution : type_of% @OMA.S_mo_386622.main := by
  intro E _ _ ι F _ _ D U V A B π hU hV hsep hlocal
  ext x
  change (A (B x) : E) = (B (A x) : E)
  apply sub_eq_zero.mp
  apply hsep
  intro i
  have hlimit := (nested_difference_limit hU hV x).sub
    (nested_difference_limit hV hU x)
  have hobs := (π i).continuous.continuousAt.tendsto.comp hlimit
  obtain ⟨ε, hε, hcomm⟩ := hlocal i
  have hevent : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      π i (difference U t (difference V t (x : E)) -
        difference V t (difference U t (x : E))) = 0 := by
    have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < ε := by
      have hi : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Ioo (-ε) ε :=
        Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
      exact (hi.filter_mono nhdsWithin_le_nhds).mono fun _ ht => abs_lt.mpr ht
    filter_upwards [hnear] with t ht
    have hid :
        difference U t (difference V t (x : E)) -
          difference V t (difference U t (x : E)) =
          (t⁻¹ * t⁻¹) • (U t (V t (x : E)) - V t (U t (x : E))) := by
      simp only [difference_apply, map_smul, map_sub, smul_sub, smul_smul]
      abel
    rw [hid, map_smul, map_sub, hcomm t t ht ht, sub_self, smul_zero]
  exact tendsto_nhds_unique hobs (tendsto_const_nhds.congr' (EventuallyEq.symm hevent))

