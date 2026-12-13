import OMAStatements.S_mo_273159

open OMA.S_mo_273159
open Filter
open scoped Topology

namespace OMA.P_mo_273159

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : ℂ → E} {a : ℂ} {s : ℝ} (hh : DifferentiableAt ℂ h (s • a)) :
    HasDerivAt (fun t : ℝ => h (t • a)) (a • deriv h (s • a)) s := by
  have ha : HasDerivAt (fun t : ℝ => t • a) a s := by
    simpa using (hasDerivAt_id s).smul_const a
  have H := (hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s ha
  exact H

lemma second_line {n : ℕ} (h : ℂ → EuclideanSpace ℂ (Fin n))
    (hh : AnalyticAt ℂ h 0) (a : ℂ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => ‖h (t • a)‖ ^ 2) s) 0 =
      2 * (‖a • deriv h 0‖ ^ 2 +
        (inner ℂ (h 0) (a • (a • deriv (deriv h) 0))).re) := by
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) :=
    InnerProductSpace.complexToReal
  have ha : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • a) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have he : (fun s : ℝ => deriv (fun t : ℝ => ‖h (t • a)‖ ^ 2) s) =ᶠ[𝓝 0]
      (fun s : ℝ => 2 * inner ℝ (h (s • a)) (a • deriv h (s • a))) := by
    filter_upwards [ha.eventually hh.eventually_analyticAt] with s hs
    exact (line_deriv hs.differentiableAt).norm_sq.deriv
  rw [he.deriv_eq]
  have h₁ : HasDerivAt (fun t : ℝ => h (t • a)) (a • deriv h 0) 0 := by
    simpa using line_deriv (a := a) (s := 0) (by simpa using hh.differentiableAt)
  have h₂ : HasDerivAt (fun t : ℝ => a • deriv h (t • a))
      (a • (a • deriv (deriv h) 0)) 0 := by
    have H : HasDerivAt (fun t : ℝ => deriv h (t • a))
        (a • deriv (deriv h) 0) 0 := by
      simpa using line_deriv (a := a) (s := 0) (by simpa using hh.deriv.differentiableAt)
    exact H.const_smul a
  rw [((h₁.inner ℝ h₂).const_mul 2).deriv]
  simp only [zero_smul, real_inner_self_eq_norm_sq]
  congr 1
  rw [add_comm]
  rfl

end OMA.P_mo_273159

open OMA.P_mo_273159

theorem OMA.solution : type_of% @OMA.S_mo_273159.main := by
  intro m n U hU g hg p z hz _ N hn
  have noPair : ∀ v ∈ N, Complex.I • v ∈ N → v = 0 := by
    intro v hv hiv
    by_contra hv0
    have hiv0 : Complex.I • v ≠ 0 := smul_ne_zero Complex.I_ne_zero hv0
    let l : ℂ → EuclideanSpace ℂ (Fin m) := fun w => z + w • v
    let h : ℂ → EuclideanSpace ℂ (Fin n) := fun w => g (l w) - p
    have hl : Differentiable ℂ l := by
      dsimp [l]
      fun_prop
    have hopen : IsOpen (l ⁻¹' U) := hU.preimage hl.continuous
    have hmem : (0 : ℂ) ∈ l ⁻¹' U := by simpa [l] using hz
    have hh : AnalyticAt ℂ h 0 := by
      apply DifferentiableOn.analyticAt _ (hopen.mem_nhds hmem)
      exact (hg.comp hl.differentiableOn (fun _ hx => hx)).sub (differentiableOn_const p)
    have e₁ : (fun t : ℝ => ‖h (t • (1 : ℂ))‖ ^ 2) = (fun t : ℝ => ‖g (z + t • v) - p‖ ^ 2) := by
      funext t
      simp [h, l, smul_assoc]
    have e₂ : (fun t : ℝ => ‖h (t • Complex.I)‖ ^ 2) =
        (fun t : ℝ => ‖g (z + t • (Complex.I • v)) - p‖ ^ 2) := by
      funext t
      change ‖g (z + (t • Complex.I) • v) - p‖ ^ 2 = _
      rw [smul_assoc]
    have H₁ := hn v hv hv0
    have H₂ := hn (Complex.I • v) hiv hiv0
    have d₁ := second_line h hh 1
    have d₂ := second_line h hh Complex.I
    rw [e₁] at d₁
    rw [e₂] at d₂
    rw [d₁] at H₁
    rw [d₂] at H₂
    simp only [one_smul] at H₁
    simp only [norm_smul, Complex.norm_I, one_mul, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul, inner_neg_right, Complex.neg_re] at H₂
    nlinarith [sq_nonneg ‖deriv h 0‖]
  let J : EuclideanSpace ℂ (Fin m) →ₗ[ℝ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun v => Complex.I • v
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r x => smul_comm _ _ _ }
  let F : N →ₗ[ℝ] (EuclideanSpace ℂ (Fin m) ⧸ N) := N.mkQ.comp (J.comp N.subtype)
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).2
    intro v hv
    have H : Complex.I • (v : EuclideanSpace ℂ (Fin m)) ∈ N := by
      exact (Submodule.Quotient.mk_eq_zero N).mp hv
    exact Subtype.ext (noPair v v.property H)
  have hd := LinearMap.finrank_le_finrank_of_injective hF
  have hq := N.finrank_quotient_add_finrank
  have hr : Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  omega
