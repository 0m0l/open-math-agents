/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @brennanmceachran, statement commit 2536e725cc6ccb5a4a42290fe89b8dd1475fae66, based on the MathOverflow question (https://mathoverflow.net/questions/383659).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #183765.
Source: https://github.com/xor2k/open-math-agents/blob/23c914feca9f33a44313434a19eb8a65ac0a0fa4/proofs/mo-383659.lean
Source commit: 23c914feca9f33a44313434a19eb8a65ac0a0fa4
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_383659

/-!
For a smooth convex domain with positive maximum curvature `κ`, the support
inequality for interior balls of radius `1 / κ` follows from convexity of the
support function after subtracting `‖·‖ / κ`. A quadratic penalty makes the
support optimization attain its maximum even for unbounded domains.
-/

open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace OMA.Mo383659

private theorem eventually_lt_of_second_neg {g : ℝ → ℝ} {b : ℝ}
    (h₁ : HasDerivAt g 0 0) (h₂ : HasDerivAt (deriv g) b 0) (hb : b < 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t < g 0 := by
  let j : ℝ → ℝ := fun t => g t - (b / 4) * t ^ 2
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => (b / 4) * t ^ 2) ((b / 2) * t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul (b / 4) using 1
    all_goals first | rfl | (simp [id]; ring)
  have hj₁ : HasDerivAt j 0 0 := by simpa [j] using h₁.fun_sub (hp 0)
  have he : deriv j =ᶠ[𝓝 (0 : ℝ)] (fun t => deriv g t - (b / 2) * t) := by
    filter_upwards [hd] with t ht
    exact (ht.hasDerivAt.sub (hp t)).deriv
  have hj₂ : HasDerivAt (deriv j) (b - b / 2) 0 :=
    (h₂.sub (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (b / 2))).congr_of_eventuallyEq he
  have hm := isLocalMax_of_deriv_deriv_neg
    (by rw [hj₂.deriv]; linarith : deriv (deriv j) 0 < 0) hj₁.deriv hj₁.continuousAt
  have hh : ∀ᶠ t in 𝓝[≠] (0 : ℝ), j t ≤ j 0 := nhdsWithin_le_nhds hm
  filter_upwards [hh, self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with t ht hn
  have ht0 : t ≠ 0 := by simpa using hn
  have hneg : (b / 4) * t ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero ht0)
  dsimp [j] at ht
  linarith

private theorem second_nonpos_at_max {g : ℝ → ℝ} {b : ℝ} (hm : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t)
    (h₂ : HasDerivAt (deriv g) b 0) : b ≤ 0 := by
  have h₁ : HasDerivAt g 0 0 := by
    have := (hd.self_of_nhds).hasDerivAt
    rwa [hm.deriv_eq_zero] at this
  by_contra! h
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), -g t < -g 0 := by
    refine eventually_lt_of_second_neg (by simpa using h₁.fun_neg) ?_ (neg_neg_of_pos h) ?_
    · rw [show deriv (fun t => -g t) = (fun t => -deriv g t) from deriv.neg' ]
      exact h₂.fun_neg
    · exact hd.mono fun _ ht => ht.neg
  have hh : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t ≤ g 0 := nhdsWithin_le_nhds hm
  obtain ⟨t, hlt, hle⟩ := (hn.and hh).exists
  linarith

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def arc (p v k : E) (t : ℝ) : E := p + t • v + t ^ 2 • k

private theorem arc_deriv (p v k : E) (t : ℝ) :
    HasDerivAt (arc p v k) (v + (2 * t) • k) t := by
  convert (((hasDerivAt_id t).smul_const v).const_add p).fun_add
    (((hasDerivAt_id t).pow 2).smul_const k) using 1
  · rfl
  · simp [id]

private theorem arc_velocity_deriv (v k : E) :
    HasDerivAt (fun t : ℝ => v + (2 * t) • k) ((2 : ℝ) • k) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const k).const_add v

private theorem arc_zero (p v k : E) : arc p v k 0 = p := by simp [arc]

private theorem diff_arc {f : E → ℝ} {p v k : E} (h : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun t => f (arc p v k t)) (fderiv ℝ f p v) 0 ∧
    HasDerivAt (deriv (fun t => f (arc p v k t)))
      ((fderiv ℝ (fderiv ℝ f) p v) v + fderiv ℝ f p ((2 : ℝ) • k)) 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => f (arc p v k t)) t := by
  have h₀ : HasDerivAt (arc p v k) v 0 := by simpa using arc_deriv p v k 0
  have nh : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (arc p v k t) := by
    apply (h₀.continuousAt.tendsto).eventually
    rw [arc_zero]
    exact (h.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)).mono
      (fun _ hx => hx.differentiableAt (by norm_num))
  have hd : HasDerivAt (fun t => fderiv ℝ f (arc p v k t))
      (fderiv ℝ (fderiv ℝ f) p v) 0 := by
    have hd' := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hd'.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₀ (arc_zero p v k).symm
  have he : deriv (fun t => f (arc p v k t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => fderiv ℝ f (arc p v k t) (v + (2 * t) • k)) := by
    filter_upwards [nh] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (arc_deriv p v k t)).deriv
  refine ⟨(h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h₀
    (arc_zero p v k).symm, ?_, nh.mono fun t ht => ?_⟩
  · apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa [arc_zero] using hd.clm_apply (arc_velocity_deriv v k)
  · exact (ht.hasFDerivAt.comp_hasDerivAt t (arc_deriv p v k t)).differentiableAt

private noncomputable def unitNormal [CompleteSpace E] (L : E →L[ℝ] ℝ) : E :=
  ‖L‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm L

private theorem norm_unitNormal [CompleteSpace E] {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    ‖unitNormal L‖ = 1 := by
  simp [unitNormal, norm_smul, hL]

private theorem inner_unitNormal [CompleteSpace E] (L : E →L[ℝ] ℝ) (v : E) :
    ⟪unitNormal L, v⟫_ℝ = ‖L‖⁻¹ * L v := by
  simp [unitNormal, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]

private theorem apply_unitNormal [CompleteSpace E] {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    L (unitNormal L) = ‖L‖ := by
  have h := inner_unitNormal L (unitNormal L)
  rw [real_inner_self_eq_norm_sq, norm_unitNormal hL, one_pow] at h
  field_simp [norm_ne_zero_iff.mpr hL] at h
  exact h.symm

private theorem project_support [CompleteSpace E] {C : Set E} (hC : IsClosed C)
    (hc : Convex ℝ C) (hne : C.Nonempty) (z : E) :
    ∃ p ∈ C, ∀ y ∈ C, ⟪z - p, y - p⟫_ℝ ≤ 0 := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hC.isComplete hc z
  exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hmin⟩

private theorem support_not_interior {C : Set E} {p q : E} (hq : q ≠ 0)
    (h : ∀ y ∈ C, ⟪q, y - p⟫_ℝ ≤ 0) : p ∉ interior C := by
  intro hp
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • q ∈ C := by
    apply nhdsWithin_le_nhds
    have hn : C ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
    have hc : ContinuousAt (fun t : ℝ => p + t • q) 0 := by fun_prop
    exact hc.tendsto.eventually (by simpa using hn)
  obtain ⟨t, ht, ht0⟩ := (he.and self_mem_nhdsWithin).exists
  have hh := h _ ht
  simp only [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
  exact (not_lt_of_ge hh) (mul_pos ht0 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq)))

end Hilbert

open OMA.S_mo_383659

/-- A parabolic arc in a tangent direction enters the domain if its second
derivative under the defining function is negative. -/
private theorem enters {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ} {p v k : Space d}
    (hf : DefinesAt D p f) (ht : fderiv ℝ f p v = 0)
    (hk : (fderiv ℝ (fderiv ℝ f) p v) v + fderiv ℝ f p ((2 : ℝ) • k) < 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), arc p v k t ∈ D := by
  obtain ⟨h0, -, U, hU, hp, hs, hlocal⟩ := hf
  have hdiff := (hs p hp).contDiffAt (hU.mem_nhds hp)
  obtain ⟨h₁, h₂, hd⟩ := diff_arc (v := v) (k := k) (contDiffAt_infty.mp hdiff 2)
  have hv : ∀ᶠ t in 𝓝[≠] (0 : ℝ), arc p v k t ∈ U :=
    nhdsWithin_le_nhds ((arc_deriv p v k 0).continuousAt.tendsto.eventually
      (by simpa only [arc_zero] using (show ∀ᶠ y in 𝓝 p, y ∈ U from hU.mem_nhds hp)))
  filter_upwards [hv, eventually_lt_of_second_neg (ht ▸ h₁) h₂ hk hd] with t htU htD
  apply (hlocal _ htU).mpr
  simpa only [arc_zero, h0] using htD

private theorem nonpos_right_deriv {g : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt g a 0) (hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) : a ≤ 0 := by
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [hmax, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht ht0
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (le_of_lt ht0)

private theorem closure_value_nonpos {d : ℕ} {D U : Set (Space d)} {f : Space d → ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U)
    (hlocal : ∀ y ∈ U, y ∈ D ↔ f y < 0) {z : Space d}
    (hz : z ∈ closure D) (hzU : z ∈ U) : f z ≤ 0 := by
  have hne := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hh : ∀ᶠ y in 𝓝[D] z, y ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hzU)
  apply le_of_tendsto (((hf z hzU).continuousAt (hU.mem_nhds hzU)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := D)))
  filter_upwards [hh, self_mem_nhdsWithin (a := z) (s := D)] with y hy hyD
  exact ((hlocal y hy).mp hyD).le

private theorem normal_support {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ} {p : Space d}
    (hc : Convex ℝ D) (hp : p ∈ closure D) (hf : DefinesAt D p f) :
    ∀ y ∈ closure D, ⟪unitNormal (fderiv ℝ f p), y - p⟫_ℝ ≤ 0 := by
  obtain ⟨h0, -, U, hU, hpU, hs, hlocal⟩ := hf
  intro y hy
  rw [inner_unitNormal]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
  let v := y - p
  let g : ℝ → ℝ := fun t => f (p + t • v)
  have hpv : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hf' := ((hs p hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hg : HasDerivAt g (fderiv ℝ f p v) 0 :=
    hf'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpv (by simp)
  apply nonpos_right_deriv hg
  have hU' : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ U := nhdsWithin_le_nhds
    (hpv.continuousAt.tendsto.eventually
      (by simpa using (show ∀ᶠ z in 𝓝 p, z ∈ U from hU.mem_nhds hpU)))
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hU', ht1, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t htU ht1 ht0
  have hc' : p + t • v ∈ closure D := by
    have hh := hc.closure hp hy (a := 1 - t) (b := t) (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
    rw [show p + t • v = (1 - t) • p + t • y by
      dsimp [v]
      module]
    exact hh
  simpa [g, h0] using closure_value_nonpos hU hs.continuousOn hlocal hc' htU

private theorem support_normal_unique {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ}
    {p q : Space d} (hf : DefinesAt D p f)
    (hq : ∀ y ∈ closure D, ⟪q, y - p⟫_ℝ ≤ 0) :
    q = ‖q‖ • unitNormal (fderiv ℝ f p) := by
  let L := fderiv ℝ f p
  let n := unitNormal L
  have hL : L ≠ 0 := hf.2.1
  have hLn : L n = ‖L‖ := apply_unitNormal hL
  have hnorm : ‖n‖ = 1 := norm_unitNormal hL
  have htan (v : Space d) (hv : L v = 0) : ⟪q, v⟫_ℝ = 0 := by
    let H := (fderiv ℝ (fderiv ℝ f) p v) v
    let k := -((|H| + 1) / ‖L‖) • n
    have hk : H + L ((2 : ℝ) • k) < 0 := by
      simp only [k, map_smul, smul_eq_mul, hLn]
      have h := div_mul_cancel₀ (|H| + 1) (norm_ne_zero_iff.mpr hL)
      rw [neg_mul, h]
      have hnH : 0 ≤ |H| := abs_nonneg H
      linarith only [le_abs_self H, hnH]
    have he := enters hf hv hk
    have hm : IsLocalMax (fun t => ⟪q, arc p v k t - p⟫_ℝ) 0 := by
      apply eventually_nhdsWithin_iff.mp at he
      filter_upwards [he] with t ht
      by_cases ht0 : t = 0
      · simp [ht0]
      · exact (by simpa [arc_zero] using hq _ (subset_closure (ht (by simpa using ht0))))
    have hd : HasDerivAt (fun t => arc p v k t - p) v 0 := by
      simpa using (arc_deriv p v k 0).sub_const p
    have hh := (hasDerivAt_const (0 : ℝ) q).inner ℝ hd
    exact hm.hasDerivAt_eq_zero (by simpa using hh)
  have hsign : 0 ≤ ⟪q, n⟫_ℝ := by
    have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), arc p 0 (-n) t ∈ D := by
      apply enters hf
      · exact map_zero _
      · change (fderiv ℝ (fderiv ℝ f) p 0) 0 + L ((2 : ℝ) • (-n)) < 0
        simp [hLn, norm_pos_iff.mpr hL]
    obtain ⟨t, ht, ht0⟩ := (he.and (self_mem_nhdsWithin (a := (0 : ℝ))
      (s := ({0} : Set ℝ)ᶜ))).exists
    have hh := hq _ (subset_closure ht)
    simp only [arc, smul_zero, add_zero, add_sub_cancel_left, smul_neg,
      inner_neg_right, real_inner_smul_right] at hh
    exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hh)
      (sq_pos_of_ne_zero (show t ≠ 0 by simpa using ht0))
  let a := ⟪q, n⟫_ℝ
  have hproj : L (q - a • n) = 0 := by
    have h := inner_unitNormal L q
    change ⟪n, q⟫_ℝ = ‖L‖⁻¹ * L q at h
    rw [real_inner_comm q n] at h
    simp only [map_sub, map_smul, smul_eq_mul, hLn, a, h]
    field_simp [norm_ne_zero_iff.mpr hL]
    ring
  have hper : ⟪n, q - a • n⟫_ℝ = 0 := by
    change ⟪unitNormal L, q - a • n⟫_ℝ = 0
    rw [inner_unitNormal, hproj, mul_zero]
  have hzero : q - a • n = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, real_inner_smul_left, hper, htan _ hproj, mul_zero, sub_zero]
  have heq : q = a • n := sub_eq_zero.mp hzero
  have hqa : ‖q‖ = a := by rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsign, hnorm, mul_one]
  rw [hqa]
  exact heq

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def tangentPart (u w : E) : E :=
  w - (⟪u, w⟫_ℝ / ‖u‖ ^ 2) • u

private theorem inner_tangentPart {u w : E} (hu : u ≠ 0) :
    ⟪u, tangentPart u w⟫_ℝ = 0 := by
  simp only [tangentPart, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)), sub_self]

private theorem inner_tangentPart_eq {u w : E} (hu : u ≠ 0) :
    ⟪w, tangentPart u w⟫_ℝ = ‖tangentPart u w‖ ^ 2 := by
  nth_rw 1 [show w = tangentPart u w + (⟪u, w⟫_ℝ / ‖u‖ ^ 2) • u by
    simp [tangentPart]]
  simp [inner_add_left, real_inner_smul_left, inner_tangentPart hu]

private theorem norm_tangentPart_sq {u w : E} (hu : u ≠ 0) :
    ‖tangentPart u w‖ ^ 2 = ‖w‖ ^ 2 - ⟪u, w⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  rw [← inner_tangentPart_eq hu]
  simp only [tangentPart, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm w u]
  ring

private theorem continuousAt_tangentPart {u w : E} (hu : u ≠ 0) :
    ContinuousAt (fun q => tangentPart q w) u := by
  unfold tangentPart
  have hh : ContinuousAt (fun q : E => ⟪q, w⟫_ℝ / ‖q‖ ^ 2) u :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
  fun_prop

private theorem lin_deriv (u w : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => u + t • w) w t := by
  simpa using ((hasDerivAt_id t).smul_const w).const_add u

private theorem norm_line_deriv {u w : E} {t : ℝ} (ht : u + t • w ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖u + t • w‖) (⟪u + t • w, w⟫_ℝ / ‖u + t • w‖) t := by
  have h := (lin_deriv u w t).norm_sq
  have hh := h.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))
  convert hh using 1
  · ext x
    rw [Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_sq (norm_nonneg _)]
    field_simp [norm_ne_zero_iff.mpr ht]

private theorem norm_line_nhds {u w : E} (hu : u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u + t • w ≠ 0 := by
  have h : ContinuousAt (fun t : ℝ => u + t • w) 0 := by fun_prop
  exact h.eventually_ne (by simp [hu])

private theorem norm_line_second {u w : E} (hu : u ≠ 0) :
    HasDerivAt (deriv (fun t : ℝ => ‖u + t • w‖))
      (‖tangentPart u w‖ ^ 2 / ‖u‖) 0 := by
  have hh : deriv (fun t : ℝ => ‖u + t • w‖) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => ⟪u + t • w, w⟫_ℝ / ‖u + t • w‖) :=
    (norm_line_nhds (w := w) hu).mono fun _ ht => (norm_line_deriv ht).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ hh
  have hn := norm_line_deriv (u := u) (w := w) (t := 0) (by simpa using hu)
  have hi := (lin_deriv u w 0).inner ℝ (hasDerivAt_const (0 : ℝ) w)
  convert hi.div hn (by simpa using norm_ne_zero_iff.mpr hu) using 1
  all_goals first
    | rfl
    | (simp only [zero_smul, add_zero, inner_zero_right, real_inner_self_eq_norm_sq]
       rw [norm_tangentPart_sq hu]
       field_simp [norm_ne_zero_iff.mpr hu]
       ring)

private theorem inner_arc_second (u w p v k : E) :
    HasDerivAt (deriv (fun t : ℝ => ⟪u + t • w, arc p v k t⟫_ℝ))
      (2 * ⟪w, v⟫_ℝ + 2 * ⟪u, k⟫_ℝ) 0 := by
  have hd : deriv (fun t : ℝ => ⟪u + t • w, arc p v k t⟫_ℝ) =
      fun t => ⟪w, arc p v k t⟫_ℝ + ⟪u + t • w, v + (2 * t) • k⟫_ℝ := by
    funext t
    simpa only [add_comm] using ((lin_deriv u w t).inner ℝ (arc_deriv p v k t)).deriv
  rw [hd]
  have ha : HasDerivAt (arc p v k) v 0 := by simpa using arc_deriv p v k 0
  have h₁ := (hasDerivAt_const (0 : ℝ) w).inner ℝ ha
  have h₂ := (lin_deriv u w 0).inner ℝ (arc_velocity_deriv v k)
  convert h₁.fun_add h₂ using 1
  all_goals first | rfl | (simp [arc_zero, real_inner_smul_right]; ring)

private theorem norm_sq_arc_second (p v k : E) :
    HasDerivAt (deriv (fun t : ℝ => ‖arc p v k t‖ ^ 2))
      (2 * ‖v‖ ^ 2 + 4 * ⟪p, k⟫_ℝ) 0 := by
  have hd : deriv (fun t : ℝ => ‖arc p v k t‖ ^ 2) =
      fun t => 2 * ⟪arc p v k t, v + (2 * t) • k⟫_ℝ := by
    funext t
    exact (arc_deriv p v k t).norm_sq.deriv
  rw [hd]
  have ha : HasDerivAt (arc p v k) v 0 := by simpa using arc_deriv p v k 0
  convert (ha.inner ℝ (arc_velocity_deriv v k)).const_mul 2 using 1
  all_goals first | rfl | (simp [arc_zero, real_inner_smul_right]; ring)

private theorem score_second {u w p v k : E} (hu : u ≠ 0) (e r δ a₀ a₁ : ℝ)
    (hm : IsLocalMax (fun t : ℝ =>
      ⟪u + t • w, arc p v k t⟫_ℝ - (e / 2) * ‖arc p v k t‖ ^ 2 -
      r * ‖u + t • w‖ + δ * t ^ 2 - (a₀ + a₁ * t)) 0) :
    2 * ⟪w, v⟫_ℝ + 2 * ⟪u - e • p, k⟫_ℝ - e * ‖v‖ ^ 2 ≤
      r * (‖tangentPart u w‖ ^ 2 / ‖u‖) - 2 * δ := by
  let g : ℝ → ℝ := fun t => ⟪u + t • w, arc p v k t⟫_ℝ -
    (e / 2) * ‖arc p v k t‖ ^ 2 - r * ‖u + t • w‖ + δ * t ^ 2 - (a₀ + a₁ * t)
  have hquad (t : ℝ) : HasDerivAt (fun t : ℝ => δ * t ^ 2) (2 * δ * t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul δ using 1
    all_goals first | rfl | (simp [id]; ring)
  have haff (t : ℝ) : HasDerivAt (fun t : ℝ => a₀ + a₁ * t) a₁ t := by
    simpa using ((hasDerivAt_id t).const_mul a₁).const_add a₀
  have hd (t : ℝ) (ht : u + t • w ≠ 0) :
      HasDerivAt g
        (deriv (fun t : ℝ => ⟪u + t • w, arc p v k t⟫_ℝ) t -
        (e / 2) * deriv (fun t : ℝ => ‖arc p v k t‖ ^ 2) t -
        r * deriv (fun t : ℝ => ‖u + t • w‖) t + 2 * δ * t - a₁) t := by
    have hi := (lin_deriv u w t).inner ℝ (arc_deriv p v k t)
    have hq := (arc_deriv p v k t).norm_sq
    have hn := norm_line_deriv ht
    rw [hi.deriv, hq.deriv, hn.deriv]
    exact (((hi.fun_sub (hq.const_mul (e / 2))).fun_sub (hn.const_mul r)).fun_add
      (hquad t)).fun_sub (haff t)
  have h₁ := (inner_arc_second u w p v k).fun_sub ((norm_sq_arc_second p v k).const_mul (e / 2))
  have h₂ := h₁.fun_sub ((norm_line_second (w := w) hu).const_mul r)
  have h₃ := (h₂.fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * δ))).sub_const a₁
  have he := norm_line_nhds (w := w) hu
  have h := second_nonpos_at_max hm (he.mono fun t ht => (hd t ht).differentiableAt)
    (h₃.congr_of_eventuallyEq (he.mono fun t ht => (hd t ht).deriv))
  rw [inner_sub_left, real_inner_smul_left]
  simp only [mul_one] at h
  linarith

end Calculus

private theorem hessian_le {d : ℕ} {D : Set (Space d)} {κ : ℝ}
    (hκ : ∀ ⦃k⦄, k ∈ NormalCurvatures D → k ≤ κ)
    {p v : Space d} {f : Space d → ℝ} (hp : p ∈ frontier D) (hf : DefinesAt D p f)
    (hv : fderiv ℝ f p v = 0) :
    (fderiv ℝ (fderiv ℝ f) p v) v ≤ κ * ‖v‖ ^ 2 * ‖fderiv ℝ f p‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let v' := ‖v‖⁻¹ • v
  have hn : ‖v'‖ = 1 := by simp [v', norm_smul, hv0]
  have ht : fderiv ℝ f p v' = 0 := by simp [v', hv]
  have hk := hκ ⟨p, f, v', hp, hf, hn, ht, rfl⟩
  have hL : 0 < ‖fderiv ℝ f p‖ := norm_pos_iff.mpr hf.2.1
  have hh := (div_le_iff₀ hL).mp hk
  simp only [v', map_smul, smul_apply, smul_eq_mul] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖)
  have he : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ((fderiv ℝ (fderiv ℝ f) p v) v))) =
      ((fderiv ℝ (fderiv ℝ f) p v) v) := by
    field_simp [hvn.ne']
  rw [he] at hh'
  convert hh' using 1
  all_goals first | rfl | ring

/-- The second derivative test along a parabolic arc in the direction of the
tangential part of `w` bounds the curvature of an upper support test. -/
private theorem score_curvature {d : ℕ} {D : Set (Space d)} {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : ∀ ⦃k⦄, k ∈ NormalCurvatures D → k ≤ κ)
    {p u w q : Space d} (hp : p ∈ frontier D) {f : Space d → ℝ} (hf : DefinesAt D p f)
    (hu : u ≠ 0) (hq : q ≠ 0) (hs : ∀ y ∈ closure D, ⟪q, y - p⟫_ℝ ≤ 0)
    {e : ℝ} (he : 0 < e) (hqu : q = u - e • p) (r δ a₀ a₁ : ℝ)
    (hmax : ∀ v k : Space d, (∀ᶠ t in 𝓝 (0 : ℝ), arc p v k t ∈ closure D) →
      IsLocalMax (fun t : ℝ =>
        ⟪u + t • w, arc p v k t⟫_ℝ - (e / 2) * ‖arc p v k t‖ ^ 2 -
        r * ‖u + t • w‖ + δ * t ^ 2 - (a₀ + a₁ * t)) 0) :
    ‖tangentPart q w‖ ^ 2 / (κ * ‖q‖ + e) - e * ‖q‖ ≤
      r * (‖tangentPart u w‖ ^ 2 / ‖u‖) - 2 * δ := by
  let L := fderiv ℝ f p
  let n := unitNormal L
  let A := κ * ‖q‖ + e
  have hA : 0 < A := add_pos (mul_pos hκ0 (norm_pos_iff.mpr hq)) he
  let v := A⁻¹ • tangentPart q w
  let k := -((κ * ‖v‖ ^ 2 + e) / 2) • n
  have hL : L ≠ 0 := hf.2.1
  have hLn : L n = ‖L‖ := apply_unitNormal hL
  have hn : ‖n‖ = 1 := norm_unitNormal hL
  have hqn : q = ‖q‖ • n := support_normal_unique hf hs
  have htan : L v = 0 := by
    have hh : ⟪q, v⟫_ℝ = 0 := by simp [v, real_inner_smul_right, inner_tangentPart hq]
    rw [hqn, real_inner_smul_left] at hh
    have hh' := (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hq)
    change ⟪unitNormal L, v⟫_ℝ = 0 at hh'
    rw [inner_unitNormal] at hh'
    exact (mul_eq_zero.mp hh').resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hL))
  have hk : (fderiv ℝ (fderiv ℝ f) p v) v + L ((2 : ℝ) • k) < 0 := by
    have h := hessian_le hκ hp hf htan
    change (fderiv ℝ (fderiv ℝ f) p v) v ≤ κ * ‖v‖ ^ 2 * ‖L‖ at h
    simp only [k, map_smul, smul_eq_mul, hLn]
    nlinarith [mul_pos he (norm_pos_iff.mpr hL)]
  have hevent := eventually_nhdsWithin_iff.mp (enters hf htan hk)
  have hevent' : ∀ᶠ t in 𝓝 (0 : ℝ), arc p v k t ∈ closure D := by
    filter_upwards [hevent] with t ht
    by_cases h : t = 0
    · simpa [h, arc_zero] using frontier_subset_closure hp
    · exact subset_closure (ht (by simpa using h))
  have h := score_second hu e r δ a₀ a₁ (hmax v k hevent')
  rw [← hqu] at h
  have hqk : 2 * ⟪q, k⟫_ℝ = -(κ * ‖v‖ ^ 2 + e) * ‖q‖ := by
    conv_lhs => rw [hqn]
    simp [k, real_inner_smul_left, real_inner_smul_right, hn]
    ring
  have hval : 2 * ⟪w, v⟫_ℝ - A * ‖v‖ ^ 2 = ‖tangentPart q w‖ ^ 2 / A := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA),
      real_inner_smul_right, inner_tangentPart_eq hq]
    field_simp [hA.ne']
    ring
  rw [hqk] at h
  change ‖tangentPart q w‖ ^ 2 / A - e * ‖q‖ ≤ _
  rw [← hval]
  dsimp [A]
  linarith

private theorem exists_penalized_max {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {C : Set E} (hC : IsClosed C) {F : ℝ × E → ℝ} (hF : Continuous F)
    {e M : ℝ} (he : 0 < e) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ C, F (t,p) ≤ M - (e / 2) * ‖p‖ ^ 2)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {p₀ : E} (hp₀ : p₀ ∈ C)
    (hpos : 0 < F (t₀,p₀)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ p ∈ C, 0 < F (t,p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ C, F (s,z) ≤ F (t,p) := by
  let R := max ‖p₀‖ (Real.sqrt (2 * M / e))
  let K := Icc (0 : ℝ) 1 ×ˢ (C ∩ Metric.closedBall (0 : E) R)
  have hK : IsCompact K := isCompact_Icc.prod
    ((isCompact_closedBall _ _).of_isClosed_subset (hC.inter Metric.isClosed_closedBall)
      inter_subset_right)
  have hp₀R : (t₀,p₀) ∈ K := ⟨ht₀, hp₀, by simp [Metric.mem_closedBall, dist_zero_right, R]⟩
  obtain ⟨⟨t,p⟩, ⟨ht, hpC, hpR⟩, hmax⟩ := hK.exists_isMaxOn ⟨_, hp₀R⟩ hF.continuousOn
  have hh : 0 < F (t,p) := hpos.trans_le (hmax hp₀R)
  refine ⟨t, ht, p, hpC, hh, fun s hs z hz => ?_⟩
  by_cases hzR : ‖z‖ ≤ R
  · exact hmax (show (s,z) ∈ K from ⟨hs, hz, by simpa [Metric.mem_closedBall, dist_zero_right]⟩)
  · have hlt : Real.sqrt (2 * M / e) < ‖z‖ := (le_max_right _ _).trans_lt (lt_of_not_ge hzR)
    have hsq : 2 * M / e ≤ ‖z‖ ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ 2 * M / e by positivity)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le _
    have hb := (div_le_iff₀ he).mp hsq
    exact (hbound s hs z hz).trans (by linarith)

private theorem penalty_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {p u : E} (hp : p ∈ C) {e : ℝ}
    (hm : ∀ y ∈ C, ⟪u,y⟫_ℝ - (e / 2) * ‖y‖ ^ 2 ≤ ⟪u,p⟫_ℝ - (e / 2) * ‖p‖ ^ 2) :
    ∀ y ∈ C, ⟪u - e • p, y - p⟫_ℝ ≤ 0 := by
  intro y hy
  let v := y - p
  let g : ℝ → ℝ := fun t => ⟪u, p + t • v⟫_ℝ - (e / 2) * ‖p + t • v‖ ^ 2
  have hi := (hasDerivAt_const (0 : ℝ) u).inner ℝ (lin_deriv p v 0)
  have hn := (lin_deriv p v 0).norm_sq
  have hd : HasDerivAt g (⟪u - e • p, v⟫_ℝ) 0 := by
    convert hi.fun_sub (hn.const_mul (e / 2)) using 1
    all_goals first | rfl | (simp [inner_sub_left, real_inner_smul_left]; ring)
  apply nonpos_right_deriv hd
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [ht1, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht ht0
  have h := hC hp hy (a := 1 - t) (b := t) (sub_nonneg.mpr ht.le) ht0.le (sub_add_cancel 1 t)
  have hh : p + t • v ∈ C := by
    rw [show p + t • v = (1 - t) • p + t • y by
      dsimp [v]
      module]
    exact h
  simpa [g] using hm _ hh

/-- Subtracting the support function of the ball preserves the support inequality
along a segment of directions that avoids zero. -/
private theorem support_interpolate {d : ℕ} {D : Set (Space d)} (hc : Convex ℝ D)
    (hs : ∀ x ∈ frontier D, ∃ f, DefinesAt D x f) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ ⦃k⦄, k ∈ NormalCurvatures D → k ≤ κ)
    {a b : Space d} {A B : ℝ}
    (hA : ∀ z ∈ closure D, ⟪a,z⟫_ℝ ≤ A) (hB : ∀ z ∈ closure D, ⟪b,z⟫_ℝ ≤ B)
    (hnz : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ≠ 0)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (z₀ : Space d) (hz₀ : z₀ ∈ closure D) :
    ⟪a + t₀ • (b - a),z₀⟫_ℝ - (1 / κ) * ‖a + t₀ • (b - a)‖ ≤
      (1 - t₀) * (A - (1 / κ) * ‖a‖) + t₀ * (B - (1 / κ) * ‖b‖) := by
  let r := 1 / κ
  let w := b - a
  let u := fun t : ℝ => a + t • w
  let L := fun t : ℝ => (1 - t) * (A - r * ‖a‖) + t * (B - r * ‖b‖)
  change ⟪u t₀,z₀⟫_ℝ - r * ‖u t₀‖ ≤ L t₀
  by_contra! h
  let g := ⟪u t₀,z₀⟫_ℝ - r * ‖u t₀‖ - L t₀
  have hg : 0 < g := sub_pos.mpr h
  let δ := g / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let e₀ := g / (1 + ‖z₀‖ ^ 2)
  have he₀ : 0 < e₀ := by dsimp [e₀]; positivity
  let e := fun n : ℕ => e₀ * (1 / ((n : ℝ) + 1))
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he_le (n : ℕ) : e n ≤ e₀ := by
    refine mul_le_of_le_one_right he₀.le (div_le_one_of_le₀ ?_ (by positivity))
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let F := fun (ε : ℝ) (x : ℝ × Space d) =>
    ⟪u x.1,x.2⟫_ℝ - (ε / 2) * ‖x.2‖ ^ 2 -
      r * ‖u x.1‖ - L x.1 - δ * x.1 * (1 - x.1)
  have hF (ε : ℝ) : Continuous (F ε) := by
    dsimp [F, u, L]
    fun_prop
  have hr : 0 < r := one_div_pos.mpr hκ0
  let M := r * (‖a‖ + ‖b‖)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbnd (ε : ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Space d) (hz : z ∈ closure D) :
      F ε (t,z) ≤ M - (ε / 2) * ‖z‖ ^ 2 := by
    have hu : u t = (1 - t) • a + t • b := by
      dsimp [u, w]
      module
    have hlin : ⟪u t,z⟫_ℝ ≤ (1 - t) * A + t * B := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_le_add (mul_le_mul_of_nonneg_left (hA z hz) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hB z hz) ht.1)
    have hna := mul_le_of_le_one_left (norm_nonneg a) (sub_le_self 1 ht.1)
    have hnb := mul_le_of_le_one_left (norm_nonneg b) ht.2
    have hnr := mul_nonneg hr.le (norm_nonneg (u t))
    have hdt := mul_nonneg (mul_nonneg hδ.le ht.1) (sub_nonneg.mpr ht.2)
    dsimp [F, L, M]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hna hnb) hr.le]
  have hpos (n : ℕ) : 0 < F (e n) (t₀,z₀) := by
    have hprod : e₀ * (1 + ‖z₀‖ ^ 2) = g := by
      dsimp [e₀]
      field_simp
    have hp : e n * ‖z₀‖ ^ 2 ≤ g := by
      calc
        _ ≤ e₀ * ‖z₀‖ ^ 2 := mul_le_mul_of_nonneg_right (he_le n) (sq_nonneg _)
        _ ≤ _ := by linarith only [hprod, he₀]
    have ht : t₀ * (1 - t₀) ≤ 1 :=
      (mul_le_of_le_one_left (sub_nonneg.mpr ht₀.2) ht₀.2).trans (sub_le_self 1 ht₀.1)
    have hdt := mul_le_mul_of_nonneg_left ht hδ.le
    change 0 < ⟪u t₀,z₀⟫_ℝ - (e n / 2) * ‖z₀‖ ^ 2 - r * ‖u t₀‖ -
      L t₀ - δ * t₀ * (1 - t₀)
    calc
      0 < g / 4 := hδ
      _ ≤ _ := by
        have hδeq : δ = g / 4 := rfl
        have hgEq : g = ⟪u t₀,z₀⟫_ℝ - r * ‖u t₀‖ - L t₀ := rfl
        linarith only [hp, hdt, hδeq, hgEq]
  have hmaxExist (n : ℕ) :=
    exists_penalized_max isClosed_closure (hF (e n)) (he n) hM (hbnd (e n)) ht₀ hz₀ (hpos n)
  choose t ht p hp hpf hm using hmaxExist
  have htopen (n : ℕ) : t n ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne (ht n).1 ?_, lt_of_le_of_ne (ht n).2 ?_⟩
    · intro ht0
      have hh := hpf n
      rw [← ht0] at hh
      have hh' : 0 < ⟪a,p n⟫_ℝ - (e n / 2) * ‖p n‖ ^ 2 - A := by
        simpa [F, u, L] using hh
      linarith [hA _ (hp n), mul_nonneg (by positivity : 0 ≤ e n / 2) (sq_nonneg ‖p n‖)]
    · intro ht1
      have hh := hpf n
      rw [ht1] at hh
      have hh' : 0 < ⟪b,p n⟫_ℝ - (e n / 2) * ‖p n‖ ^ 2 - B := by
        simpa [F, u, w, L] using hh
      linarith [hB _ (hp n), mul_nonneg (by positivity : 0 ≤ e n / 2) (sq_nonneg ‖p n‖)]
  have heLim : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul e₀
  have hepLim : Tendsto (fun n => e n • p n) atTop (𝓝 (0 : Space d)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n => Real.sqrt (2 * M * e n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp (heLim.const_mul (2 * M)))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) hlim
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (he n)]
    have hh := (hpf n).trans_le (hbnd (e n) _ (ht n) _ (hp n))
    have hb : e n * ‖p n‖ ^ 2 ≤ 2 * M := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hb (he n).le]
  obtain ⟨s, hsI, ψ, hψ, hseq⟩ := isCompact_Icc.tendsto_subseq ht
  let U := fun n => u (t (ψ n))
  let Q := fun n => U n - e (ψ n) • p (ψ n)
  have hu₀ : u s ≠ 0 := hnz _ hsI
  have hU : Tendsto U atTop (𝓝 (u s)) := by
    have hu : Continuous u := by dsimp [u]; fun_prop
    exact hu.continuousAt.tendsto.comp hseq
  have hE := heLim.comp hψ.tendsto_atTop
  have hQ : Tendsto Q atTop (𝓝 (u s)) := by
    simpa [Q, Function.comp_def] using hU.sub (hepLim.comp hψ.tendsto_atTop)
  have hQne : ∀ᶠ n in atTop, Q n ≠ 0 := hQ.eventually_ne hu₀
  have hineq : ∀ᶠ n in atTop,
      ‖tangentPart (Q n) w‖ ^ 2 / (κ * ‖Q n‖ + e (ψ n)) - e (ψ n) * ‖Q n‖ ≤
        r * (‖tangentPart (U n) w‖ ^ 2 / ‖U n‖) - 2 * δ := by
    filter_upwards [hQne] with n hn
    let j := ψ n
    have hsupport : ∀ y ∈ closure D, ⟪Q n, y - p j⟫_ℝ ≤ 0 := by
      apply penalty_support hc.closure (hp j)
      intro y hy
      have hh := hm j (t j) (ht j) y hy
      dsimp [F] at hh
      linarith only [hh]
    have hpFront : p j ∈ frontier D :=
      ⟨hp j, fun hpD => support_not_interior hn hsupport
        (interior_mono subset_closure hpD)⟩
    obtain ⟨f, hf⟩ := hs _ hpFront
    let a₀ := L (t j) + δ * t j * (1 - t j)
    let a₁ := (B - r * ‖b‖) - (A - r * ‖a‖) + δ * (1 - 2 * t j)
    apply score_curvature hκ0 hκ hpFront hf (hnz _ (ht j)) hn hsupport (he j) rfl r δ a₀ a₁
    intro v k hvk
    have htj : ∀ᶠ x in 𝓝 (0 : ℝ), t j + x ∈ Icc (0 : ℝ) 1 := by
      have hct : ContinuousAt (fun x : ℝ => t j + x) 0 := by fun_prop
      have hI : ∀ᶠ x in 𝓝 (t j), x ∈ Icc (0 : ℝ) 1 :=
        Icc_mem_nhds (htopen j).1 (htopen j).2
      exact hct.tendsto.eventually (by simpa using hI)
    have heq (x : ℝ) : u (t j + x) = U n + x • w := by simp [U, u, j, add_smul, add_assoc]
    have hL (x : ℝ) :
        L (t j + x) + δ * (t j + x) * (1 - (t j + x)) = a₀ + a₁ * x - δ * x ^ 2 := by
      dsimp [L, a₀, a₁]
      ring
    filter_upwards [htj, hvk] with x hx hxk
    have hh := hm j (t j + x) hx (arc (p j) v k x) hxk
    change _ ≤ _
    dsimp [F] at hh
    rw [heq] at hh
    have h0 := hL 0
    simp only [add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at h0
    simp only [arc_zero, zero_smul, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    linarith only [hh, hL x, h0]
  have hQp := ((continuousAt_tangentPart (w := w) hu₀).tendsto.comp hQ).norm.pow 2
  have hUp := ((continuousAt_tangentPart (w := w) hu₀).tendsto.comp hU).norm.pow 2
  have hden : κ * ‖u s‖ + 0 ≠ 0 := by positivity
  have hLeft := (hQp.div ((hQ.norm.const_mul κ).add hE) hden).sub (hE.mul hQ.norm)
  have hRight := (hUp.div hU.norm (norm_ne_zero_iff.mpr hu₀)).const_mul r
  have hlim := le_of_tendsto_of_tendsto hLeft (hRight.sub tendsto_const_nhds) hineq
  have hsame : ‖tangentPart (u s) w‖ ^ 2 / (κ * ‖u s‖) =
      r * (‖tangentPart (u s) w‖ ^ 2 / ‖u s‖) := by
    dsimp [r]
    field_simp
  simp only [add_zero, zero_mul, sub_zero, hsame] at hlim
  linarith

/-- A point of positive normal curvature gives a support direction off any fixed line. -/
private theorem exists_oblique_support {d : ℕ} {D : Set (Space d)} (hc : Convex ℝ D)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ∈ NormalCurvatures D) (a : Space d) :
    ∃ b : Space d, ∃ B : ℝ, (∀ z ∈ closure D, ⟪b,z⟫_ℝ ≤ B) ∧
      ¬ ∃ s : ℝ, b = s • a := by
  classical
  by_contra! h
  obtain ⟨p, f, v, hp, hf, -, hv, hess⟩ := hκ
  have hpC := frontier_subset_closure hp
  let L := fderiv ℝ f p
  let n := unitNormal L
  have hL : 0 < ‖L‖ := norm_pos_iff.mpr hf.2.1
  have hnv : ⟪n,v⟫_ℝ = 0 := by simp [n, inner_unitNormal, L, hv]
  have hB : ∀ z ∈ closure D, ⟪n,z⟫_ℝ ≤ ⟪n,p⟫_ℝ := by
    intro z hz
    have hh := normal_support hc hpC hf z hz
    exact sub_nonpos.mp (by simpa only [inner_sub_right] using hh)
  obtain ⟨s, hsn⟩ := h n _ hB
  have hs : s ≠ 0 := by
    intro h0
    have hh := norm_unitNormal hf.2.1
    change ‖n‖ = 1 at hh
    simp [hsn, h0] at hh
  have hav : ⟪a,v⟫_ℝ = 0 := by
    rw [hsn, real_inner_smul_left] at hnv
    exact (mul_eq_zero.mp hnv).resolve_left hs
  have hline (t : ℝ) : arc p v 0 t ∈ closure D := by
    let z := arc p v 0 t
    change z ∈ closure D
    by_contra hz
    obtain ⟨y, hy, hq⟩ := project_support isClosed_closure hc.closure ⟨p, hpC⟩ z
    have hb : ∀ u ∈ closure D, ⟪z - y,u⟫_ℝ ≤ ⟪z - y,y⟫_ℝ := by
      intro u hu
      exact sub_nonpos.mp (by simpa only [inner_sub_right] using hq u hu)
    obtain ⟨l, hl⟩ := h (z - y) _ hb
    have hzv : z - p = t • v := by simp [z, arc]
    have hzero : ⟪z - y,z - p⟫_ℝ = 0 := by
      rw [hl, hzv, real_inner_smul_left, real_inner_smul_right, hav, mul_zero, mul_zero]
    have hqs : 0 < ‖z - y‖ ^ 2 := sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun he => hz (he.symm ▸ hy))))
    have he : z - p = (z - y) - (p - y) := by abel
    rw [he, inner_sub_right, real_inner_self_eq_norm_sq] at hzero
    linarith [hq p hpC]
  obtain ⟨h0, -, U, hU, hpU, hdiff, hlocal⟩ := hf
  have hnU : ∀ᶠ t in 𝓝 (0 : ℝ), arc p v 0 t ∈ U :=
    (arc_deriv p v 0 0).continuousAt.tendsto.eventually
      (by simpa only [arc_zero] using (show ∀ᶠ z in 𝓝 p, z ∈ U from hU.mem_nhds hpU))
  have hm : IsLocalMax (fun t => f (arc p v 0 t)) 0 := by
    filter_upwards [hnU] with t ht
    simpa only [arc_zero, h0] using
      closure_value_nonpos hU hdiff.continuousOn hlocal (hline t) ht
  obtain ⟨-, h₂, hd⟩ := diff_arc (v := v) (k := 0)
    (contDiffOn_infty.mp hdiff 2 p hpU |>.contDiffAt (hU.mem_nhds hpU))
  have hH := second_nonpos_at_max hm hd h₂
  rw [← show ‖L‖ = ‖fderiv ℝ f p‖ from rfl] at hess
  have hh := (eq_div_iff hL.ne').mp hess
  simp at hH
  linarith [mul_pos hκ0 hL]

private theorem support_gap_nonzero {d : ℕ} {D : Set (Space d)} (hc : Convex ℝ D)
    (hs : ∀ x ∈ frontier D, ∃ f, DefinesAt D x f) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ ⦃k⦄, k ∈ NormalCurvatures D → k ≤ κ)
    {a b x : Space d} {B : ℝ} (hx : x ∈ closure D) (ha : ‖a‖ = 1)
    (hA : ∀ z ∈ closure D, ⟪a,z⟫_ℝ ≤ ⟪a,x⟫_ℝ) (hB : ∀ z ∈ closure D, ⟪b,z⟫_ℝ ≤ B)
    (hnz : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ≠ 0) :
    ⟪b,x - (1 / κ) • a⟫_ℝ + (1 / κ) * ‖b‖ ≤ B := by
  let r := 1 / κ
  let w := b - a
  let A₁ := ⟪a,x⟫_ℝ - r * ‖a‖
  let B₁ := B - r * ‖b‖
  let g : ℝ → ℝ := fun t => ⟪a + t • w,x⟫_ℝ - r * ‖a + t • w‖ - (A₁ + (B₁ - A₁) * t)
  have hg0 : g 0 = 0 := by simp [g, A₁]
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0 := by
    have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [ht1, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht1 ht0
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have h := support_interpolate hc hs hκ0 hκ hA hB hnz t ht x hx
    change ⟪a + t • w,x⟫_ℝ - r * ‖a + t • w‖ ≤ (1 - t) * A₁ + t * B₁ at h
    rw [hg0]
    dsimp [g]
    linarith only [h]
  have hnorm := norm_line_deriv (u := a) (w := w) (t := 0) (hnz 0 (by simp))
  have hinner := (lin_deriv a w 0).inner ℝ (hasDerivAt_const (0 : ℝ) x)
  have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul (B₁ - A₁)).const_add A₁
  have hd : HasDerivAt g (⟪w,x⟫_ℝ - r * ⟪a,w⟫_ℝ - (B₁ - A₁)) 0 := by
    simpa [ha] using (hinner.fun_sub (hnorm.const_mul r)).fun_sub hlin
  have h := nonpos_right_deriv hd hright
  dsimp [A₁, B₁, w] at h
  rw [ha, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, ha] at h
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm a b]
  simpa only [r] using (show ⟪b,x⟫_ℝ - r * ⟪a,b⟫_ℝ + r * ‖b‖ ≤ B by linarith)

private theorem nonzero_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : a ≠ 0) (hb : ¬ ∃ l : ℝ, b = l • a) (t : ℝ) :
    a + t • (b - a) ≠ 0 := by
  intro h
  by_cases ht : t = 0
  · exact ha (by simpa [ht] using h)
  have he : t • b = (t - 1) • a := by
    calc
      _ = (a + t • (b - a)) + (t - 1) • a := by module
      _ = _ := by rw [h, zero_add]
  apply hb
  refine ⟨t⁻¹ * (t - 1), ?_⟩
  calc
    b = t⁻¹ • (t • b) := by simp [smul_smul, ht]
    _ = _ := by rw [he, smul_smul]

private theorem support_gap {d : ℕ} {D : Set (Space d)} (hc : Convex ℝ D)
    (hs : ∀ x ∈ frontier D, ∃ f, DefinesAt D x f) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : IsGreatest (NormalCurvatures D) κ)
    {a b x : Space d} {B : ℝ} (hx : x ∈ closure D) (ha : ‖a‖ = 1)
    (hA : ∀ z ∈ closure D, ⟪a,z⟫_ℝ ≤ ⟪a,x⟫_ℝ) (hB : ∀ z ∈ closure D, ⟪b,z⟫_ℝ ≤ B) :
    ⟪b,x - (1 / κ) • a⟫_ℝ + (1 / κ) * ‖b‖ ≤ B := by
  classical
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  by_cases hb : ∃ l : ℝ, b = l • a
  · obtain ⟨l, hl⟩ := hb
    obtain ⟨w, W, hW, hw⟩ := exists_oblique_support hc hκ0 hκ.1 a
    let c := x - (1 / κ) • a
    let g : ℝ → ℝ := fun e => ⟪b + e • w,c⟫_ℝ + (1 / κ) * ‖b + e • w‖
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hbnd : Continuous (fun e : ℝ => B + e * W) := by fun_prop
    have h := le_of_tendsto_of_tendsto
      (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (hbnd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (show ∀ᶠ e in 𝓝[>] (0 : ℝ), g e ≤ B + e * W from by
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e he
        have hsupport : ∀ z ∈ closure D, ⟪b + e • w,z⟫_ℝ ≤ B + e * W := by
          intro z hz
          rw [inner_add_left, real_inner_smul_left]
          exact add_le_add (hB z hz) (mul_le_mul_of_nonneg_left (hW z hz) he.le)
        have hobs : ¬ ∃ m : ℝ, b + e • w = m • a := by
          rintro ⟨m, hm⟩
          apply hw
          have hew : e • w = (m - l) • a := by
            calc
              _ = (b + e • w) - b := by abel
              _ = _ := by rw [hm, hl, sub_smul]
          refine ⟨e⁻¹ * (m - l), ?_⟩
          calc
            w = e⁻¹ • (e • w) := by simp [smul_smul, ne_of_gt (show 0 < e from he)]
            _ = _ := by rw [hew, smul_smul]
        exact support_gap_nonzero hc hs hκ0 hκ.2 hx ha hA hsupport
          (fun t _ => nonzero_line ha0 hobs t))
    simpa [g, c] using h
  · exact support_gap_nonzero hc hs hκ0 hκ.2 hx ha hA hB
      (fun t _ => nonzero_line ha0 hb t)

end OMA.Mo383659

open OMA.S_mo_383659 OMA.Mo383659 in
theorem OMA.solution : type_of% @OMA.S_mo_383659.main := by
  intro d _ D hD hc hs κ hκ0 hκ x hx
  obtain ⟨f, hf⟩ := hs x hx
  let a := unitNormal (fderiv ℝ f x)
  let r := 1 / κ
  let c := x - r • a
  have ha : ‖a‖ = 1 := norm_unitNormal hf.2.1
  have hr : 0 < r := one_div_pos.mpr hκ0
  have hxC := frontier_subset_closure hx
  have hA : ∀ z ∈ closure D, ⟪a,z⟫_ℝ ≤ ⟪a,x⟫_ℝ := by
    intro z hz
    exact sub_nonpos.mp (by simpa only [inner_sub_right] using normal_support hc hxC hf z hz)
  refine ⟨c, ?_, ?_⟩
  · change dist x c = r
    simp [c, norm_smul, ha, abs_of_pos hr]
  have hball : Metric.ball c r ⊆ closure D := by
    intro z hz
    by_contra hzC
    obtain ⟨y, hy, hq⟩ := project_support isClosed_closure hc.closure ⟨x, hxC⟩ z
    let b := z - y
    have hb : b ≠ 0 := sub_ne_zero.mpr (fun h => hzC (h.symm ▸ hy))
    have hB : ∀ u ∈ closure D, ⟪b,u⟫_ℝ ≤ ⟪b,y⟫_ℝ := by
      intro u hu
      exact sub_nonpos.mp (by simpa only [inner_sub_right] using hq u hu)
    have h := support_gap hc hs hκ0 hκ hxC ha hA hB
    change ⟪b,c⟫_ℝ + r * ‖b‖ ≤ ⟪b,y⟫_ℝ at h
    have hz' : ‖z - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hlt : ⟪b,z - c⟫_ℝ < r * ‖b‖ :=
      (real_inner_le_norm b (z - c)).trans_lt (by
        rw [mul_comm r]
        exact mul_lt_mul_of_pos_left hz' (norm_pos_iff.mpr hb))
    rw [inner_sub_right] at hlt
    have hpos : 0 < ⟪b,z - y⟫_ℝ := by
      change 0 < ⟪b,b⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb)
    rw [inner_sub_right] at hpos
    linarith
  have hne : D.Nonempty := closure_nonempty_iff.mp ⟨x, hxC⟩
  have hint := hc.interior_closure_eq_interior_of_nonempty_interior
    (by simpa only [hD.interior_eq] using hne)
  simpa only [Metric.isOpen_ball.interior_eq, hint, hD.interior_eq] using interior_mono hball
