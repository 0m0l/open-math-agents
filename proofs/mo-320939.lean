import OMAStatements.S_mo_320939
import Mathlib
open MeasureTheory OMA.S_mo_320939
private theorem specU (v : V) : (⇑(U v)) =ᵐ[μ] fun y => χ y * v y := MemLp.coeFn_toLp _
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320939.main) := by
  rintro ⟨e⟩
  have hz (s : Sections) : s.val = 0 := by
    apply Lp.ext
    filter_upwards [s.property,Lp.coeFn_zero V 2 μ] with x h k
    rw [k, Pi.zero_apply]
    have hc : Set.Countable {y : ℝ | χ y = χ x} := by
      apply (Set.countable_range (fun n : ℤ => x + n * (2 * Real.pi))).mono
      intro y hy
      obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hy
      exact ⟨n, by have hi := congrArg Complex.im hn; simpa [Complex.add_im,Complex.mul_im,Complex.mul_re] using hi.symm⟩
    have hn : ∀ᵐ y ∂μ, χ y ≠ χ x := by
      apply ae_restrict_of_ae
      exact ae_iff.mpr (by simpa using hc.measure_zero volume)
    apply Lp.ext
    filter_upwards [hn,h,Lp.coeFn_zero ℂ 2 μ] with y hy he h0
    rw [h0, Pi.zero_apply]
    by_contra hv
    exact hy (mul_right_cancel₀ hv he)
  let t : Comm := ⟨ContinuousLinearMap.id ℂ V, fun _ => rfl⟩
  have uz : U 0 = 0 := by
    apply Lp.ext
    filter_upwards [specU 0,Lp.coeFn_zero ℂ 2 μ] with x h k
    change (0 : V) x = (0 : ℂ) at k
    change U 0 x = χ x * (0 : V) x at h
    change U 0 x = (0 : V) x
    rw [h,k,mul_zero]
  let z : Comm := ⟨0, fun _ => uz.symm⟩
  have ht : t = z := e.symm.injective (Subtype.ext ((hz _).trans (hz _).symm))
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  let v : V := (memLp_const (1 : ℂ)).toLp _
  have hv : v = 0 := congrArg (fun a : Comm => a.val v) ht
  have hh := (memLp_const (μ := μ) (p := 2) (1 : ℂ)).coeFn_toLp
  change (⇑v) =ᵐ[μ] _ at hh
  rw [hv] at hh
  have hn : ∀ᵐ x ∂μ, False := by filter_upwards [hh,Lp.coeFn_zero ℂ 2 μ] with x h k; simp_all
  have hm : μ Set.univ = 0 := by simpa using ae_iff.mp hn
  norm_num [μ, Measure.restrict_apply_univ, Real.volume_Icc] at hm
