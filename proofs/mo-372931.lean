import OMAStatements.S_mo_372931

open scoped RealInnerProductSpace Laplacian
open InnerProductSpace Filter Topology OMA.S_mo_372931

theorem fund_eq_rpow {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    fundSolFun n y = (‖y‖ ^ 2) ^ (((2 : ℝ) - n) / 2) := by
  unfold fundSolFun
  rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
  congr 1
  ring

theorem fund_contDiffAt {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fundSolFun n) x := by
  have hU : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hev : (fundSolFun n) =ᶠ[𝓝 x] (fun y => (‖y‖ ^ 2) ^ (((2 : ℝ) - n) / 2)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact fund_eq_rpow hy
  have hcomp : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) =>
      (‖y‖ ^ 2) ^ (((2 : ℝ) - n) / 2)) x :=
    (Real.contDiffAt_rpow_const (Or.inl (ne_of_gt hU))).comp x
      ((contDiff_norm_sq ℝ).contDiffAt)
  exact hcomp.congr_of_eventuallyEq hev

theorem fund_fderiv_apply {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fundSolFun n) y v =
      (((2 : ℝ) - n) / 2) * (‖y‖ ^ 2) ^ ((((2 : ℝ) - n) / 2) - 1) *
        (2 * ⟪y, v⟫_ℝ) := by
  set a : ℝ := ((2 : ℝ) - n) / 2 with ha
  have hU : (0 : ℝ) < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  have hev : (fundSolFun n) =ᶠ[𝓝 y] (fun t : ℝ => t ^ a) ∘ (fun z => ‖z‖ ^ 2) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact fund_eq_rpow hz
  have hφ := (Real.hasDerivAt_rpow_const (p := a) (Or.inl (ne_of_gt hU))).hasFDerivAt
  have hcomp := hφ.comp y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hfd := (hcomp.congr_of_eventuallyEq hev).fderiv
  rw [hfd]
  simp [ContinuousLinearMap.comp_apply, mul_comm, mul_assoc, smul_eq_mul]

theorem fund_second_deriv {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((fderiv ℝ (fderiv ℝ (fundSolFun n)) y) v) v =
      (((2 : ℝ) - n) / 2) * ((((2 : ℝ) - n) / 2) - 1) *
        (‖y‖ ^ 2) ^ ((((2 : ℝ) - n) / 2) - 1 - 1) * (2 * ⟪y, v⟫_ℝ) * (2 * ⟪y, v⟫_ℝ) +
      (((2 : ℝ) - n) / 2) * (‖y‖ ^ 2) ^ ((((2 : ℝ) - n) / 2) - 1) *
        (2 * ⟪v, v⟫_ℝ) := by
  have hG2 : ContDiffAt ℝ 1 (fderiv ℝ (fundSolFun n)) y :=
    (fund_contDiffAt hy).fderiv_right (by norm_num)
  have hGdiff' : DifferentiableAt ℝ (fderiv ℝ (fundSolFun n)) y :=
    hG2.differentiableAt (by norm_num)
  have hEq : ((fderiv ℝ (fderiv ℝ (fundSolFun n)) y) v) v =
      fderiv ℝ (fun z => fderiv ℝ (fundSolFun n) z v) y v := by
    have hcomp : HasFDerivAt
        ((ContinuousLinearMap.apply ℝ ℝ v) ∘
          (fderiv ℝ (fundSolFun n)))
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderiv ℝ (fderiv ℝ (fundSolFun n)) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
        hGdiff'.hasFDerivAt
    have hfd := hcomp.fderiv
    have happ := congrFun (congrArg DFunLike.coe hfd) v
    have hfun : (⇑(ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ (fundSolFun n))) =
        (fun z => fderiv ℝ (fundSolFun n) z v) := by
      funext z
      rfl
    rw [hfun] at happ
    simpa using happ.symm
  rw [hEq]
  set a : ℝ := ((2 : ℝ) - n) / 2 with ha
  have hU : (0 : ℝ) < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  have hfder : ∀ᶠ z in 𝓝 y, fderiv ℝ (fundSolFun n) z v =
      a * (‖z‖ ^ 2) ^ (a - 1) * (2 * ⟪z, v⟫_ℝ) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact fund_fderiv_apply hz v
  have hexplicit : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin n) => a * (‖z‖ ^ 2) ^ (a - 1) * (2 * ⟪z, v⟫_ℝ)) y := by
    apply DifferentiableAt.mul
    · apply DifferentiableAt.const_mul
      exact ((Real.contDiffAt_rpow_const (n := 2) (Or.inl (ne_of_gt hU))).comp y
        ((contDiff_norm_sq ℝ).contDiffAt)).differentiableAt (by norm_num)
    · apply DifferentiableAt.const_mul
      have hfun : (fun z : EuclideanSpace ℝ (Fin n) => ⟪z, v⟫_ℝ) =
          fun z => innerSL ℝ v z := by
        funext z
        simp [real_inner_comm]
      rw [hfun]
      exact (innerSL ℝ v).differentiableAt
  have hGdiff : DifferentiableAt ℝ (fun z => fderiv ℝ (fundSolFun n) z v) y :=
    hexplicit.congr_of_eventuallyEq hfder
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hderiv_eq : fderiv ℝ (fun z => fderiv ℝ (fundSolFun n) z v) y v =
      deriv (fun t : ℝ => fderiv ℝ (fundSolFun n) (y + t • v) v) 0 := by
    have h := hGdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    simpa only [Function.comp_def] using h.deriv.symm
  have hline_eq : deriv (fun t : ℝ => fderiv ℝ (fundSolFun n) (y + t • v) v) 0 =
      deriv (fun t : ℝ => a * (‖y + t • v‖ ^ 2) ^ (a - 1) * (2 * ⟪y + t • v, v⟫_ℝ)) 0 := by
    apply Filter.EventuallyEq.deriv_eq
    have htend : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
      have hc := hline.continuousAt
      simpa only [ContinuousAt, zero_smul, add_zero] using hc
    filter_upwards [htend.eventually (isOpen_compl_singleton.mem_nhds hy)] with t ht
    exact fund_fderiv_apply ht v
  have hUderiv : HasDerivAt (fun t : ℝ => ‖y + t • v‖ ^ 2) (2 * ⟪y, v⟫_ℝ) 0 := by
    have h := hline.norm_sq
    simpa using h
  have hpow1 := (Real.hasDerivAt_rpow_const (p := a - 1)
    (Or.inl (ne_of_gt hU))).comp_of_eq (0 : ℝ) hUderiv (by simp)
  have hinner : HasDerivAt (fun t : ℝ => 2 * ⟪y + t • v, v⟫_ℝ) (2 * ⟪v, v⟫_ℝ) 0 := by
    have heq : (fun t : ℝ => 2 * ⟪y + t • v, v⟫_ℝ) =
        fun t => 2 * ⟪y, v⟫_ℝ + (2 * ⟪v, v⟫_ℝ) * t := by
      funext t
      simp [inner_add_left, inner_smul_left, mul_add]
      ring
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪v, v⟫_ℝ)).const_add
      (2 * ⟪y, v⟫_ℝ)
  have hprod := (hpow1.const_mul a).mul hinner
  rw [hderiv_eq, hline_eq]
  have hder := hprod.deriv
  simp only [Pi.mul_apply, Pi.mul_def, Function.comp_apply, zero_smul, add_zero] at hder
  exact hder.trans (by ring)

theorem fund_harmonic {n : ℕ} (hn : 3 ≤ n) :
    HarmonicOnNhd (fundSolFun n) {0}ᶜ := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  refine ⟨fund_contDiffAt hx0, ?_⟩
  filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
  show Δ (fundSolFun n) y = 0
  set a : ℝ := ((2 : ℝ) - n) / 2 with ha
  have hU : (0 : ℝ) < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) with he
  have hΔ := congr_fun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (fundSolFun n)) y
  rw [hΔ]
  have hterm : ∀ i,
      iteratedFDeriv ℝ 2 (fundSolFun n) y ![e i, e i] =
        (4 * a * (a - 1) * (‖y‖ ^ 2) ^ (a - 1 - 1)) * ⟪y, e i⟫_ℝ ^ 2 +
        (2 * a * (‖y‖ ^ 2) ^ (a - 1)) * ⟪e i, e i⟫_ℝ := by
    intro i
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [fund_second_deriv hy (e i)]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hparseval : ∑ i, ⟪y, e i⟫_ℝ ^ 2 = ‖y‖ ^ 2 :=
    OrthonormalBasis.sum_sq_inner_left e y
  have hnorm1 : ∀ i, ⟪e i, e i⟫_ℝ = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i]
    simp
  rw [hparseval]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  simp only [hnorm1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard,
    nsmul_eq_mul, mul_one]
  have hU1 : (‖y‖ ^ 2) ^ (a - 1 - 1) * (‖y‖ ^ 2) = (‖y‖ ^ 2) ^ (a - 1) := by
    have h := Real.rpow_add hU (a - 1 - 1) (1 : ℝ)
    rw [Real.rpow_one] at h
    have hexp : a - 1 - 1 + 1 = a - 1 := by ring
    rw [hexp] at h
    exact h.symm
  have hbracket : (4 : ℝ) * (a - 1) + 2 * (n : ℝ) = 0 := by
    rw [ha]
    ring
  linear_combination (norm := ring_nf) (a * (‖y‖ ^ 2) ^ (a - 1)) * hbracket +
    (4 * a * (a - 1)) * hU1

open OMA.S_mo_372931 in
theorem OMA.solution : type_of% @OMA.S_mo_372931.main := by
  refine ⟨fun n hn => fund_harmonic hn, ?_⟩
  intro D₁ D₂ hV hg x hx
  have hharm : HarmonicOnNhd D₂.extension D₁.Vᶜ := by
    have h := D₂.extension_harmonic
    rwa [hV] at h
  have hbdry : ∀ y ∈ frontier D₁.V, D₂.extension y = D₁.g y := by
    intro y hy
    have hy2 : y ∈ frontier D₂.V := by rw [hV]; exact hy
    rw [D₂.boundary_eq y hy2, hg]
  have hbdd : ∃ C : ℝ, ∀ y ∉ D₁.V, |D₂.extension y| ≤ C := by
    have h := D₂.bounded
    rwa [hV] at h
  exact D₁.extension_unique D₂.extension hharm hbdry hbdd x hx
