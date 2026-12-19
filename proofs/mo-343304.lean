import OMAStatements.S_mo_343304

open Set TopologicalSpace
open scoped Manifold ContDiff

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

namespace OMA.S_mo_343304

private def cubic (t : ℝ) : ℝ := 6 * t ^ 3 - 9 * t ^ 2 + 4 * t

private lemma cubic_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cubic x := by
  rw [show cubic x = x * (6 * (x - 3 / 4) ^ 2 + 5 / 8) by unfold cubic; ring]
  positivity

private lemma cubic_pos (x : ℝ) (hx : 0 < x) : 0 < cubic x := by
  rw [show cubic x = x * (6 * (x - 3 / 4) ^ 2 + 5 / 8) by unfold cubic; ring]
  positivity

private lemma cubic_symm (x : ℝ) : cubic (1 - x) = 1 - cubic x := by
  unfold cubic
  ring

private lemma cubic_mem (t : Interval) : cubic t.1 ∈ Icc (0 : ℝ) 1 := by
  exact ⟨cubic_nonneg _ t.2.1, by
    have h := cubic_nonneg (1 - t.1) (sub_nonneg.mpr t.2.2)
    rw [cubic_symm] at h
    exact sub_nonneg.mp h⟩

private def F : Interval → Interval := fun x => ⟨cubic x.1, cubic_mem x⟩

private lemma smooth_cubic : ContDiff ℝ ∞ cubic := by unfold cubic; fun_prop

private lemma smooth_F : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ F := by
  refine contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨?_, ?_⟩
  · exact (smooth_cubic.continuous.comp continuous_subtype_val).subtype_mk _
  · exact smooth_cubic.contMDiff.comp contMDiff_subtypeVal_Icc

private lemma cubic_eq_zero_iff (t : Interval) : cubic t.1 = 0 ↔ t.1 = 0 := by
  constructor
  · intro h
    by_contra hn
    have := cubic_pos t.1 (lt_of_le_of_ne t.2.1 (Ne.symm hn))
    linarith
  · intro h
    norm_num [cubic, h]

private lemma cubic_eq_one_iff (t : Interval) : cubic t.1 = 1 ↔ t.1 = 1 := by
  constructor
  · intro h
    by_contra hn
    have hp := cubic_pos (1 - t.1) (sub_pos.mpr (lt_of_le_of_ne t.2.2 hn))
    rw [cubic_symm, h, sub_self] at hp
    exact (lt_irrefl 0) hp
  · intro h
    norm_num [cubic, h]

private lemma deriv_cubic (x : ℝ) : deriv cubic x = 18 * (x - 1 / 3) * (x - 2 / 3) := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hd := (((hid.pow 3).const_mul 6).sub ((hid.pow 2).const_mul 9)).add (hid.const_mul 4)
  have hder : HasDerivAt cubic _ x := hd
  rw [hder.deriv]
  norm_num
  ring

private def fold : C^∞⟮𝓡∂ 1, Interval; 𝓡∂ 1, Interval⟯ := ⟨F, smooth_F⟩

private lemma endpoint_zero (x : Interval) : fold x = ⊥ ↔ x = ⊥ := by
  change F x = ⊥ ↔ x = ⊥
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact cubic_eq_zero_iff x

private lemma endpoint_one (x : Interval) : fold x = ⊤ ↔ x = ⊤ := by
  change F x = ⊤ ↔ x = ⊤
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact cubic_eq_one_iff x

private lemma height_derivative (x : Interval) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun t : Interval => (fold t : ℝ)) x 1 = deriv cubic x := by
  rw [← mfderivWithin_comp_projIcc_one]
  have heq : mfderiv[Icc (0 : ℝ) 1]
      ((fun t : Interval => (fold t : ℝ)) ∘ projIcc 0 1 zero_le_one) x =
      mfderiv[Icc (0 : ℝ) 1] cubic x := by
    apply mfderivWithin_congr_of_mem _ x.2
    intro t ht
    simp only [Function.comp_apply, projIcc_of_mem _ ht]
    rfl
  rw [heq]
  simp only [mfderivWithin_eq_fderivWithin]
  change fderivWithin ℝ cubic (Icc 0 1) (x : ℝ) 1 = deriv cubic x
  rw [(smooth_cubic.differentiable (by simp) x).fderivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _ x.2)]
  rfl

private lemma fold_bordism : IsBordismHeight fold := by
  refine ⟨smooth_F.continuous.isProperMap, ?_, ?_⟩
  · intro x
    rw [boundary_Icc, mem_insert_iff, mem_singleton_iff, endpoint_zero, endpoint_one]
  · intro x hx y
    have hderiv : deriv cubic x = 4 := by
      rcases hx with h | h
      · rw [(endpoint_zero x).mp h]
        norm_num [deriv_cubic]
      · rw [(endpoint_one x).mp h]
        norm_num [deriv_cubic]
    let r : ℝ := y
    refine ⟨(r / 4) • 1, ?_⟩
    rw [map_smul, height_derivative, hderiv]
    change r / 4 * 4 = r
    ring

private abbrev FullTarget : Opens Interval := ⊤

private noncomputable abbrev FullSource : Opens Interval :=
  Opens.comap ⟨fold, smooth_F.continuous⟩ FullTarget

private abbrev TargetRing := C^∞⟮𝓡∂ 1, FullTarget; ℝ⟯

private abbrev SourceRing := C^∞⟮𝓡∂ 1, FullSource; ℝ⟯

private noncomputable def pullback : TargetRing →+* SourceRing :=
  sectionPullback fold FullTarget

private noncomputable def targetPt : FullTarget :=
  ⟨⟨4 / 9, by constructor <;> norm_num⟩, trivial⟩

private noncomputable def sourcePt : FullSource :=
  ⟨⟨2 / 3, by constructor <;> norm_num⟩, trivial⟩

private lemma smooth_bump : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff

private noncomputable def g : TargetRing :=
  ⟨fun t => expNegInvGlue (4 / 9 - t.1.1), by
    apply smooth_bump.contMDiff.comp
    exact contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_subtype_val)⟩

private noncomputable def h : SourceRing :=
  ⟨fun t => expNegInvGlue (t.1.1 - 1 / 6), by
    apply smooth_bump.contMDiff.comp
    exact (contMDiff_subtypeVal_Icc.comp contMDiff_subtype_val).sub contMDiff_const⟩

private lemma pullback_mul_zero : pullback g * h = 0 := by
  ext t
  change expNegInvGlue (4 / 9 - cubic t.1.1) * expNegInvGlue (t.1.1 - 1 / 6) = 0
  by_cases ht : t.1.1 ≤ 1 / 6
  · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero]
  · have heq : cubic t.1.1 - 4 / 9 = (t.1.1 - 2 / 3) ^ 2 * (6 * t.1.1 - 1) := by
      unfold cubic
      ring
    have hp : 0 ≤ (t.1.1 - 2 / 3) ^ 2 * (6 * t.1.1 - 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]

private lemma annihilator_vanishes (a : TargetRing) (ha : g * a = 0) : a targetPt = 0 := by
  let p : ℝ → FullTarget := fun t => ⟨projIcc 0 1 zero_le_one t, trivial⟩
  have hp : Continuous p := (continuous_projIcc ..).subtype_mk _
  have hclosed : IsClosed {t : ℝ | a (p t) = 0} :=
    isClosed_eq ((map_continuous a).comp hp) continuous_const
  have hsub : Ioo (0 : ℝ) (4 / 9) ⊆ {t : ℝ | a (p t) = 0} := by
    intro t ht
    have hpt : (p t).1.1 = t := by
      change ((projIcc 0 1 zero_le_one t : Interval) : ℝ) = t
      rw [projIcc_of_mem _ ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩]
    have ev := congrArg (fun b : TargetRing => b (p t)) ha
    change expNegInvGlue (4 / 9 - (p t).1.1) * a (p t) = 0 at ev
    rw [hpt] at ev
    exact (mul_eq_zero.mp ev).resolve_left (ne_of_gt (expNegInvGlue.pos_of_pos (sub_pos.mpr ht.2)))
  have hclosure : (4 / 9 : ℝ) ∈ closure (Ioo 0 (4 / 9)) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 4 / 9)]
    exact ⟨by norm_num, le_rfl⟩
  have htarget : p (4 / 9) = targetPt := by
    apply Subtype.ext
    exact projIcc_of_mem zero_le_one targetPt.1.2
  have hz : a (p (4 / 9)) = 0 := hclosed.closure_subset_iff.mpr hsub hclosure
  rwa [htarget] at hz

private lemma pullback_eval (a : TargetRing) : pullback a sourcePt = a targetPt := by
  change a ⟨fold sourcePt.1, trivial⟩ = a targetPt
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  change cubic (2 / 3) = 4 / 9
  norm_num [cubic]

private lemma pullback_not_flat : ¬ pullback.Flat := by
  intro flat
  let : Module TargetRing SourceRing := pullback.toModule
  have : Module.Flat TargetRing SourceRing := flat
  obtain ⟨n, a, y, hy, ha⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (f := fun _ : Fin 1 => g) (x := fun _ : Fin 1 => h) (by
        rw [Fin.sum_univ_one]
        exact pullback_mul_zero)
  have hz : ∀ j, a 0 j targetPt = 0 := fun j =>
    annihilator_vanishes _ (by simpa only [Fin.sum_univ_one] using ha j)
  let eval : SourceRing →+* ℝ := ContMDiffMap.evalRingHom sourcePt
  have ev := congrArg eval (hy 0)
  rw [map_sum] at ev
  have hzero : h sourcePt = 0 := by
    change h sourcePt = _ at ev
    rw [ev]
    apply Finset.sum_eq_zero
    intro j _
    show pullback (a 0 j) sourcePt * y j sourcePt = 0
    rw [pullback_eval, hz, zero_mul]
  exact (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3 - 1 / 6)).ne' hzero

end OMA.S_mo_343304

open OMA.S_mo_343304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343304.main) := by
  intro allFlat
  exact pullback_not_flat (allFlat 1 Interval fold fold_bordism FullTarget)
