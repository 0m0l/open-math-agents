import OMAStatements.S_mo_180168

/-!
Test the putative expression on X^d - exp(z)^d. Its value must be
entire in z. Indeed, if an argument of a series is a nonconstant
entire function then its range is unbounded, so that convergence
on that range already forces infinite radius. The quotient of the
selected root by exp(z) is then a bounded entire function. Constancy
is incompatible with replacing exp(z) by a different d-th root.
-/

open Filter Topology Polynomial OMA.S_mo_180168

namespace RootSelector
noncomputable section

private lemma entire_series (f g : ℂ → ℂ) (c : ℕ → ℂ)
    (hg : Differentiable ℂ g)
    (h : ∀ z, Tendsto (fun n => ∑ i ∈ Finset.range n, c i * g z ^ i)
      atTop (𝓝 (f z))) : Differentiable ℂ f := by
  by_cases hb : Bornology.IsBounded (Set.range g)
  · have hf : f = fun _ => f 0 := by
      funext z
      have hz := h z
      rw [hg.apply_eq_apply_of_bounded hb z 0] at hz
      exact tendsto_nhds_unique hz (h 0)
    rw [hf]
    exact differentiable_const _
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hall (z : ℂ) : z ∈ Metric.eball (0 : ℂ) p.radius := by
    obtain ⟨w,hw⟩ : ∃ w, ‖z‖ < ‖g w‖ := by
      by_contra! hle
      apply hb
      refine isBounded_iff_forall_norm_le.mpr ⟨‖z‖,?_⟩
      rintro _ ⟨w,rfl⟩
      exact hle w
    have ht : Tendsto (fun n => c n * g w ^ n) atTop (𝓝 0) := by
      have hs := ((h w).comp (tendsto_add_atTop_nat 1)).sub (h w)
      simpa only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self] using hs
    have hrad : (‖g w‖₊ : ENNReal) ≤ p.radius := by
      apply p.le_radius_of_tendsto (l := 0)
      simpa only [p,FormalMultilinearSeries.ofScalars_norm,coe_nnnorm,norm_mul,norm_pow,
        norm_zero] using ht.norm
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < ‖g w‖₊ from hw)) hrad
  have hpos : 0 < p.radius := by simpa using hall 0
  have he : f = p.sum ∘ g := by
    funext z
    apply tendsto_nhds_unique (h z)
    simpa only [p,Function.comp_apply, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      using (p.hasSum (hall (g z))).tendsto_sum_nat
  rw [he]
  have hp : Differentiable ℂ p.sum :=
    fun z => ((p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem (hall z)).differentiableAt
  exact hp.comp hg

private def family (d : ℕ) (z : ℂ) : Polynomial ℂ := X^d - C (Complex.exp z ^ d)

private lemma good (d : ℕ) (hd : d ≠ 0) (z : ℂ) : Input d (family d z) :=
  ⟨monic_X_pow_sub_C _ hd, natDegree_X_pow_sub_C,
    separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hd) (pow_ne_zero _ (Complex.exp_ne_zero z))⟩

private lemma entire_term {d : ℕ} (hd : d ≠ 0) {f : Polynomial ℂ → ℂ}
    (hf : Term d f) : Differentiable ℂ (fun z => f (family d z)) := by
  induction hf with
  | coeff i =>
    simp only [family, coeff_sub, coeff_C]
    by_cases h : i = 0
    · simp only [if_pos h]
      fun_prop
    · simp only [if_neg h]
      exact differentiable_const _
  | const z => exact differentiable_const _
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | inv _ h h₁ => exact h₁.inv fun z => h _ (good d hd z)
  | series c _ h h₁ => exact entire_series _ _ c h₁ fun z => h _ (good d hd z)
  | hol h g _ hh ih =>
    have hg : Differentiable ℂ (fun z i => g i (family d z)) := differentiable_pi.mpr ih
    intro z
    exact (hh _ (good d hd z)).comp z (hg z)

end
end RootSelector

open RootSelector

theorem OMA.solution : type_of% @OMA.S_mo_180168.main := by
  rintro d hd ⟨f,hf,hr⟩
  have hd₀ : d ≠ 0 := by omega
  let s := fun z => f (family d z)
  have he : Differentiable ℂ s := entire_term hd₀ hf
  have hpow (z : ℂ) : s z ^ d = Complex.exp z ^ d := by
    have h := hr _ (good d hd₀ z)
    rw [IsRoot.def] at h
    change eval (s z) (X^d - C (Complex.exp z ^ d)) = 0 at h
    simpa only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using h
  let g := fun z => s z / Complex.exp z
  have hg : Differentiable ℂ g := he.div Complex.differentiable_exp Complex.exp_ne_zero
  have hb : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    have hg₁ : g z ^ d = 1 := by
      change (s z / Complex.exp z) ^ d = 1
      rw [div_pow, hpow, div_self (pow_ne_zero d (Complex.exp_ne_zero z))]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, Nat.pos_of_ne_zero hd₀, hg₁⟩).norm_eq_one.le
  let w : ℂ := 2 * Real.pi * Complex.I / d
  have hu : IsPrimitiveRoot (Complex.exp w) d := Complex.isPrimitiveRoot_exp d hd₀
  have hw : s w = s 0 := by simp only [s, family, hu.pow_eq_one, Complex.exp_zero, one_pow]
  have hs : s 0 ≠ 0 := by
    intro h
    have h₀ := hpow 0
    rw [h,zero_pow hd₀,Complex.exp_zero,one_pow] at h₀
    exact zero_ne_one h₀
  have e : s w / Complex.exp w = s 0 / Complex.exp 0 :=
    hg.apply_eq_apply_of_bounded hb w 0
  rw [hw, Complex.exp_zero, div_one, div_eq_iff (Complex.exp_ne_zero w)] at e
  exact hu.ne_one hd (mul_left_cancel₀ hs (e.symm.trans (mul_one _).symm))
