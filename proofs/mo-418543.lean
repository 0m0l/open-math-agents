import OMAStatements.S_mo_418543
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Operator.Basic

open OMA.S_mo_418543

namespace OMA.P_mo_418543

noncomputable def form {N : ℕ} (ξ : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, ξ i • ContinuousLinearMap.proj i

@[simp] theorem form_apply {N : ℕ} (ξ v : Fin N → ℝ) : form ξ v = dot ξ v := by
  simp [form, dot, smul_eq_mul]

theorem form_neg {N : ℕ} (ξ v : Fin N → ℝ) : form (-ξ) v = -form ξ v := by
  simp [dot, Finset.sum_neg_distrib]

theorem halfInf {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (ξ : Fin N → ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    {c : ℝ} (hc : 0 < c) (hco : ∀ v, c * ‖v‖ ≤ φ v)
    (w : Fin N → ℝ) (hw : 0 < form ξ w) :
    0 < dualNorm φ ξ ∧
    ∀ (a : ℝ) (p : ℝ → Prop), (∀ t, p t → a ≤ t) → (∀ t, a < t → p t) →
      sInf {r : ℝ | ∃ v, p (form ξ v) ∧ r = φ v} = max a 0 / dualNorm φ ξ := by
  let L := form ξ
  let U : Set ℝ := {r | ∃ v, φ v = 1 ∧ r = L v}
  have hD : dualNorm φ ξ = sSup U := by simp only [dualNorm, U, L, form_apply]
  have hUb : BddAbove U := by
    refine ⟨‖L‖ * (1 / c), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hn : ‖v‖ ≤ 1 / c := by
      apply (le_div_iff₀ hc).2
      simpa [hv, mul_comm] using hco v
    exact (le_abs_self _).trans ((L.le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  have hnorm (v : Fin N → ℝ) (hv : 0 < φ v) : φ ((φ v)⁻¹ • v) = 1 := by
    rw [hom _ _ (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
  have hwφ : 0 < φ w := hpos w (by
    intro h
    rw [h, map_zero] at hw
    exact (lt_irrefl _ hw))
  have hwU : (φ w)⁻¹ * L w ∈ U := by
    refine ⟨(φ w)⁻¹ • w, hnorm w hwφ, ?_⟩
    simp
  have hDp : 0 < dualNorm φ ξ :=
    (mul_pos (inv_pos.mpr hwφ) hw).trans_le (hD ▸ le_csSup hUb hwU)
  have hnneg (v) : 0 ≤ φ v := (mul_nonneg hc.le (norm_nonneg _)).trans (hco v)
  have hbound (v) : L v ≤ dualNorm φ ξ * φ v := by
    by_cases hv : v = 0
    · rw [hv, map_zero]
      exact mul_nonneg hDp.le (hnneg _)
    have hvp := hpos v hv
    have hmem : (φ v)⁻¹ * L v ∈ U := by
      refine ⟨(φ v)⁻¹ • v, hnorm v hvp, ?_⟩
      simp
    have hle := le_csSup hUb hmem
    rw [← hD, ← div_eq_inv_mul] at hle
    exact (div_le_iff₀ hvp).mp hle
  refine ⟨hDp, fun a p hp hq => ?_⟩
  let S : Set ℝ := {r | ∃ v, p (L v) ∧ r = φ v}
  change sInf S = _
  have happ (b : ℝ) (hb : max a 0 / dualNorm φ ξ < b) : b ∈ S := by
    have hbpos : 0 < b := (div_nonneg (le_max_right _ _) hDp.le).trans_lt hb
    have hlt : max a 0 / b < sSup U := by
      rw [← hD, div_lt_iff₀ hbpos]
      simpa [mul_comm] using (div_lt_iff₀ hDp).mp hb
    obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hwU⟩ hlt
    refine ⟨b • v, hq _ ?_, by rw [hom _ _ hbpos.le, hv, mul_one]⟩
    rw [map_smul, smul_eq_mul]
    exact (le_max_left _ _).trans_lt (by
      simpa [mul_comm] using (div_lt_iff₀ hbpos).mp hlt)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => csInf_le ⟨0, ?_⟩ (happ _ (by linarith))
    rintro _ ⟨v, _, rfl⟩
    exact hnneg v
  · refine le_csInf ⟨_, happ _ (lt_add_one _)⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    apply (div_le_iff₀ hDp).2
    rw [mul_comm]
    exact max_le ((hp _ hv).trans (hbound v)) (mul_nonneg hDp.le (hnneg v))

end OMA.P_mo_418543

open OMA.P_mo_418543

theorem OMA.solution : type_of% @OMA.S_mo_418543.main := by
  intro N φ ν hν hpos hom
  rintro ⟨c, hc, hco⟩
  have hv : 0 < form ν ν := by
    rw [form_apply, dot]
    have hn : ∀ i : Fin N, ν i * ν i ≥ 0 := fun i => mul_self_nonneg _
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hn i) ?_
    intro hz
    apply hν
    funext i
    exact (Finset.sum_mul_self_eq_zero_iff Finset.univ ν).mp hz.symm i (Finset.mem_univ i)
  obtain ⟨hm, hmInf⟩ := halfInf (-ν) hpos hom hc hco (-ν) (by rw [form_neg, map_neg, neg_neg]; exact hv)
  obtain ⟨hp, hpInf⟩ := halfInf ν hpos hom hc hco ν hv
  have first (x : Fin N → ℝ) :
      sInf {r : ℝ | ∃ y, dot ν y ≤ 0 ∧ r = φ (y - x)} =
      max (dot ν x) 0 / dualNorm φ (-ν) := by
    rw [show {r : ℝ | ∃ y, dot ν y ≤ 0 ∧ r = φ (y - x)} =
        {r : ℝ | ∃ v, dot ν x ≤ form (-ν) v ∧ r = φ v} by
      ext r
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y - x, ?_, rfl⟩
        rw [form_neg, map_sub]
        simp only [form_apply]
        linarith
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v + x, ?_, by rw [add_sub_cancel_right]⟩
        rw [form_neg] at hv
        simp only [← form_apply ν, map_add] at *
        linarith]
    exact hmInf _ _ (fun _ h => h) (fun _ h => h.le)
  have second (x : Fin N → ℝ) :
      sInf {r : ℝ | ∃ y, ¬dot ν y ≤ 0 ∧ r = φ (x - y)} =
      max (-dot ν x) 0 / dualNorm φ (-ν) := by
    rw [show {r : ℝ | ∃ y, ¬dot ν y ≤ 0 ∧ r = φ (x - y)} =
        {r : ℝ | ∃ v, -dot ν x < form (-ν) v ∧ r = φ v} by
      ext r
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨x - y, ?_, rfl⟩
        rw [form_neg, map_sub]
        simp only [form_apply]
        linarith [lt_of_not_ge hy]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨x - v, ?_, by rw [sub_sub_cancel]⟩
        rw [form_neg] at hv
        simp only [← form_apply ν, map_sub, not_le] at *
        linarith]
    exact hmInf _ _ (fun _ h => h.le) (fun _ h => h)
  have third (x : Fin N → ℝ) :
      sInf {r : ℝ | ∃ y, ¬dot ν y ≤ 0 ∧ r = φ (y - x)} =
      max (-dot ν x) 0 / dualNorm φ ν := by
    rw [show {r : ℝ | ∃ y, ¬dot ν y ≤ 0 ∧ r = φ (y - x)} =
        {r : ℝ | ∃ v, -dot ν x < form ν v ∧ r = φ v} by
      ext r
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y - x, ?_, rfl⟩
        rw [map_sub]
        simp only [form_apply]
        linarith [lt_of_not_ge hy]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v + x, ?_, by rw [add_sub_cancel_right]⟩
        simp only [← form_apply ν, map_add, not_le] at *
        linarith]
    exact hpInf _ _ (fun _ h => h.le) (fun _ h => h)
  have hs (x : Fin N → ℝ) : signedDist φ ν x = dot ν x / dualNorm φ (-ν) := by
    rw [signedDist, first, second, ← sub_div]
    congr 1
    by_cases hx : 0 ≤ dot ν x
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx)),
        zero_sub, neg_neg]
  refine ⟨hm, hs, ?_, ?_⟩
  · have he : signedDist φ ν = ⇑((dualNorm φ (-ν))⁻¹ • form ν) := by
      funext x
      simp [hs, div_eq_inv_mul]
    rw [he]
    exact fun _ => ContinuousLinearMap.differentiableAt _
  · intro hne hd
    let w := (form ν ν)⁻¹ • ν
    have hw : form ν w = 1 := by
      simp [w, smul_eq_mul, ← form_apply, hv.ne']
    let g : ℝ → ℝ := fun t => unreversedSignedDist φ ν (t • w)
    have hg : DifferentiableAt ℝ g 0 := by
      let line := ContinuousLinearMap.toSpanSingleton ℝ w
      have hline : DifferentiableAt ℝ (unreversedSignedDist φ ν) (line 0) := by
        simpa only [map_zero] using hd
      exact hline.comp (0 : ℝ) line.differentiableAt
    have hformula (t : ℝ) :
        g t = max t 0 / dualNorm φ (-ν) - max (-t) 0 / dualNorm φ ν := by
      have ht : dot ν (t • w) = t := by
        rw [← form_apply, map_smul, smul_eq_mul, hw, mul_one]
      simp only [g, unreversedSignedDist, first, third, ht]
    have hr : HasDerivWithinAt g (dualNorm φ (-ν))⁻¹ (Set.Ici 0) 0 := by
      have hd' : HasDerivAt (fun t : ℝ => t * (dualNorm φ (-ν))⁻¹) (dualNorm φ (-ν))⁻¹ 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (dualNorm φ (-ν))⁻¹
      refine hd'.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) Set.self_mem_Ici
      rw [hformula, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), zero_div, sub_zero, div_eq_mul_inv]
    have hl : HasDerivWithinAt g (dualNorm φ ν)⁻¹ (Set.Iic 0) 0 := by
      have hd' : HasDerivAt (fun t : ℝ => t * (dualNorm φ ν)⁻¹) (dualNorm φ ν)⁻¹ 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (dualNorm φ ν)⁻¹
      refine hd'.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) Set.self_mem_Iic
      rw [hformula, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_div, zero_sub,
        neg_div, neg_neg, div_eq_mul_inv]
    have er := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hg.hasDerivAt.hasDerivWithinAt hr
    have el := (uniqueDiffWithinAt_Iic 0).eq_deriv _ hg.hasDerivAt.hasDerivWithinAt hl
    exact hne (inv_injective (er.symm.trans el))
