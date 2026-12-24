import OMAStatements.S_mo_32213

open MeasureTheory OMA.S_mo_32213

namespace ToeplitzProof

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private lemma mul_ae (g : X → ℂ) (hg : Measurable g) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M) (f : Lp ℂ 2 μ) :
    ⇑(mulL2 g hg M hM hb f) =ᵐ[μ] fun x => g x * f x :=
  MemLp.coeFn_toLp _

private lemma proj (H : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace H]
    (g : X → ℂ) (hg : Measurable g) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M) (f : H) :
    toeplitz H g hg M hM hb f = H.orthogonalProjectionOnto (mulL2 g hg M hM hb f.val) :=
  rfl

end ToeplitzProof

open ToeplitzProof

theorem OMA.solution : type_of% @OMA.S_mo_32213.main := by
  intro X _ μ H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg M hM hb f
    change ‖H.starProjection (mulL2 g hg M hM hb f.val)‖ ≤ M * ‖f.val‖
    refine (H.norm_starProjection_apply_le _).trans ?_
    have h : ‖mulL2 g hg M hM hb f.val‖ ≤ ‖(M : ℂ) • f.val‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [mul_ae g hg M hM hb f.val, Lp.coeFn_smul (M : ℂ) f.val] with x hx hy
      rw [hx, hy, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM] at h
  · intro f
    rw [proj]
    refine Eq.trans ?_ (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self f)
    congr 1
    apply Lp.ext
    filter_upwards [mul_ae (fun _ : X => 1) measurable_const 1 zero_le_one
      (fun _ => by simp) f.val] with x hx
    simpa using hx
  · intro g k hg hk M N hM hN hb hc f
    rw [proj, proj, proj, ← map_add]
    congr 1
    apply Lp.ext
    filter_upwards [mul_ae (fun x => g x + k x) (hg.add hk) (M + N) (add_nonneg hM hN)
      (fun x => (norm_add_le _ _).trans (add_le_add (hb x) (hc x))) f.val,
      Lp.coeFn_add (mulL2 g hg M hM hb f.val) (mulL2 k hk N hN hc f.val),
      mul_ae g hg M hM hb f.val, mul_ae k hk N hN hc f.val] with x hs ha hx hy
    rw [hs, ha, Pi.add_apply, hx, hy, add_mul]
  · intro g hg M hM hb f₁ f₂
    rw [proj, proj, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mul_ae g hg M hM hb f₁.val,
      mul_ae (fun x => starRingEnd ℂ (g x)) (Complex.continuous_conj.measurable.comp hg)
        M hM (fun x => by simpa using hb x) f₂.val] with x hx hy
    rw [hx, hy, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right]
