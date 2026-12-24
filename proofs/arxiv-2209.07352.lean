-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2209_07352

-- 当前环境未提供 Lean 执行工具，未在本环境运行核验。

open scoped ContDiff Topology

namespace OMA.Work

open Set Filter

theorem primitive_hasDerivWithinAt {I : Set ℝ}
    (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) {a x : ℝ}
    (ha : a ∈ I) (hx : x ∈ I) :
    HasDerivWithinAt (fun y => ∫ t in a..y, f t) (f x) I x := by
  letI : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
    tendstoIxxClass_principal.mpr fun u hu v hv t ht =>
      hI.out hu hv ⟨ht.1.le, ht.2⟩
  letI : intervalIntegral.FTCFilter x (𝓝[I] x) (𝓝[I] x) :=
    { toTendstoIxxClass := by
        change TendstoIxxClass Ioc (𝓝 x ⊓ 𝓟 I) (𝓝 x ⊓ 𝓟 I)
        exact tendstoIxxClass_inf
      pure_le := pure_le_nhdsWithin hx
      le_nhds := nhdsWithin_le_nhds
      meas_gen := hI.measurableSet.nhdsWithin_isMeasurablyGenerated x }
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := I) (t := I)
    (hf.mono (hI.uIcc_subset ha hx)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin hI.measurableSet x)
    (hf x hx)

theorem primitive_contDiffOn {I : Set ℝ}
    (hI : I.OrdConnected) (hN : I.Nontrivial)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I)
    {a : ℝ} (ha : a ∈ I) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in a..y, f t) I := by
  have hu : UniqueDiffOn ℝ I := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hN.exists_ne x
    exact ((uniqueDiffOn_uIcc hyx) x right_mem_uIcc).mono
      (hI.uIcc_subset hy hx)
  have hd (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (fun y => ∫ t in a..y, f t) (f x) I x :=
    primitive_hasDerivWithinAt hI hf.continuousOn ha hx
  refine (contDiffOn_infty_iff_derivWithin hu).2 ⟨?_, ?_⟩
  · intro x hx
    exact (hd x hx).differentiableWithinAt
  · apply hf.congr
    intro x hx
    exact (hd x hx).derivWithin (hu x hx)

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI hzero V hV
  rcases Set.subsingleton_or_nontrivial I with hsmall | hlarge
  · refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
    intro z hz
    exact HasFDerivWithinAt.of_subsingleton hsmall
  · obtain ⟨a, ha⟩ := hlarge.nonempty
    let W : ℝ → ℝ := fun x => V x * x ^ B
    let F : ℝ → ℝ := fun x => ∫ t in a..x, W t
    have hW : ContDiffOn ℝ ∞ W I :=
      hV.mul (contDiffOn_id.pow B)
    have hF : ContDiffOn ℝ ∞ F I :=
      OMA.Work.primitive_contDiffOn hI hlarge hW ha
    have hpow (x : ℝ) (hx : x ∈ I) : x ^ (B + 1) ≠ 0 := by
      apply pow_ne_zero
      intro h
      exact hzero (h ▸ hx)
    refine ⟨fun x => F x / x ^ (B + 1),
      hF.div (contDiffOn_id.pow (B + 1)) hpow, ?_⟩
    intro z hz
    have hd : HasDerivWithinAt F (V z * z ^ B) I z :=
      OMA.Work.primitive_hasDerivWithinAt hI hW.continuousOn ha hz
    exact hd.congr_of_mem
      (fun x hx => div_mul_cancel₀ (F x) (hpow x hx)) hz
