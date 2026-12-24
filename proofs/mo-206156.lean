import OMAStatements.S_mo_206156
import Mathlib

/-!
## Disproof of MO-206156

We construct the compact, connected, irreducible, reduced `1`-dimensional complex projective
curve `X ⊂ ℙ⁴(ℂ)` given as the image of `[s : t] ↦ [s^13 : s^9 t^4 : s^8 t^5 + s^6 t^7 :
s t^12 : t^13]` (covered by the two affine charts `U₀ ≃ ℂ⁴` with `(t^4, t^5 + t^7, t^12, t^13)`
and `U₄ ≃ ℂ⁴` with `(s^13, s^9, s^8 + s^6, s)`, having a single non-quasi-homogeneous unibranch
singularity at `t = 0` and smooth locus `X_reg = X \ {p₀} ≃ ℂ`), and exhibit countably many
`ℂ`-linearly independent Dolbeault classes `[η_n] ∈ H^{0, 1}_{∂̄}(X)` (`n ∈ ℕ`) represented by
compactly supported ambient `(0, 1)`-forms `α_n(u) = χ(‖u‖²) u₀^n conj(u₀) d(conj u₁)` on `U₀`.

If a finite linear combination `∑ c_n η_n` equals `∂̄ β` for `β ∈ A^{0, 0}(X)`, then near
`t = 0` we have `β = i* f` for a smooth `f` on a neighborhood of `0 ∈ ℂ⁴` and
`∂_{t̄}(f(t^4, t^5 + t^7, t^12, t^13)) = ∑ c_n t^{4n} (5 t̄^8 + 7 t̄^10)`. For every smooth `f`
and every `m ∈ ℕ`, multivariate Faà di Bruno on the antiholomorphic derivatives of
`∂_t^{4m}(f ∘ γ₀)` equates `(1/9!) ∂_{t̄}^9 ∂_t^{4m}(f ∘ γ₀)(0)` and
`(1/11!) ∂_{t̄}^11 ∂_t^{4m}(f ∘ γ₀)(0)` (both come solely from the `(1, 1, 0, 0)` term
`t̄^4 (t̄^5 + t̄^7) = t̄^9 + t̄^11`), forcing `(5/9) c_m = (7/11) c_m`, hence `c_m = 0`.
Thus `H^{0, 1}_{∂̄}(X)` is infinite-dimensional over `ℂ` (in every universe `Type u` via
`ULift.{u}`).
-/

namespace MO206156Proof

open OMA.S_mo_206156 Complex Filter Topology Set
open scoped BigOperators ContDiff

/-! ### Section 1: The singular rational projective curve in `ℙ⁴(ℂ)` -/

/-- Affine chart parametrization at the singularity `t = 0`:
`γ₀(t) = (t^4, t^5 + t^7, t^12, t^13) ∈ ℂ⁴`. -/
noncomputable def gamma0 (t : ℂ) : Fin 4 → ℂ :=
  ![t ^ 4, t ^ 5 + t ^ 7, t ^ 12, t ^ 13]

/-- Derivative vector of `gamma0`. -/
noncomputable def gamma0Deriv (t : ℂ) : Fin 4 → ℂ :=
  ![4 * t ^ 3, 5 * t ^ 4 + 7 * t ^ 6, 12 * t ^ 11, 13 * t ^ 12]

/-- Affine chart parametrization at infinity `s = 0` (`s = t⁻¹`):
`γ∞(s) = (s^13, s^9, s^8 + s^6, s) ∈ ℂ⁴`. -/
noncomputable def gammaInf (s : ℂ) : Fin 4 → ℂ :=
  ![s ^ 13, s ^ 9, s ^ 8 + s ^ 6, s]

/-- Left inverse to `gamma0` on `range gamma0`. -/
noncomputable def gamma0Inv (u : Fin 4 → ℂ) : ℂ :=
  if u 0 = 0 then 0 else u 3 / u 2

private lemma gamma0Inv_gamma0 (t : ℂ) : gamma0Inv (gamma0 t) = t := by
  by_cases ht : t = 0
  · subst ht; simp [gamma0Inv, gamma0]
  · have h0 : gamma0 t 0 ≠ 0 := by
      change t ^ 4 ≠ 0
      exact pow_ne_zero 4 ht
    have h12 : t ^ 12 ≠ 0 := pow_ne_zero 12 ht
    rw [gamma0Inv, if_neg h0]
    change t ^ 13 / t ^ 12 = t
    have : t ^ 13 = t * t ^ 12 := by ring
    rw [this, mul_div_cancel_right₀ t h12]

private lemma gamma0_injective : Function.Injective gamma0 :=
  Function.LeftInverse.injective gamma0Inv_gamma0

private lemma continuous_gamma0 : Continuous gamma0 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> dsimp [gamma0] <;> fun_prop

private lemma continuous_gammaInf : Continuous gammaInf := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> dsimp [gammaInf] <;> fun_prop

private lemma hasDerivAt_gamma0_coord (t : ℂ) (i : Fin 4) :
    HasDerivAt (fun w => gamma0 w i) (gamma0Deriv t i) t := by
  fin_cases i <;> dsimp [gamma0, gamma0Deriv]
  · exact hasDerivAt_pow 4 t
  · exact (hasDerivAt_pow 5 t).add (hasDerivAt_pow 7 t)
  · exact hasDerivAt_pow 12 t
  · exact hasDerivAt_pow 13 t

private lemma hasFDerivAt_gamma0 (t : ℂ) :
    HasFDerivAt gamma0 ((ContinuousLinearMap.id ℂ ℂ).smulRight (gamma0Deriv t)) t := by
  refine (hasFDerivAt_pi.mpr fun i => (hasDerivAt_gamma0_coord t i).hasFDerivAt).congr_fderiv ?_
  ext i
  simp

private lemma differentiable_gamma0 : Differentiable ℂ gamma0 :=
  fun t => (hasFDerivAt_gamma0 t).differentiableAt

private lemma contDiff_gamma0_real : ContDiff ℝ ∞ gamma0 :=
  (differentiable_gamma0.contDiff (n := (∞ : WithTop ℕ∞))).restrict_scalars ℝ

private lemma differentiable_gammaInf : Differentiable ℂ gammaInf := by
  intro s
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> dsimp [gammaInf] <;> fun_prop

/-- Defining polynomials cutting out `range gamma0` globally in `ℂ⁴`. -/
noncomputable def poly0_a (u : Fin 4 → ℂ) : ℂ := u 2 - u 0 ^ 3
noncomputable def poly0_b (u : Fin 4 → ℂ) : ℂ := u 3 ^ 4 - u 0 ^ 13
noncomputable def poly0_c (u : Fin 4 → ℂ) : ℂ := u 0 ^ 8 * u 1 - u 0 ^ 6 * u 3 - u 3 ^ 3
noncomputable def poly0_d (u : Fin 4 → ℂ) : ℂ :=
  (u 1 ^ 4 - u 0 ^ 5 * (1 + 6 * u 0 + u 0 ^ 2)) ^ 2 - 16 * u 0 ^ 11 * (1 + u 0) ^ 2

private lemma range_gamma0_eq_zeroLocus :
    range gamma0 =
      {u : Fin 4 → ℂ | poly0_a u = 0 ∧ poly0_b u = 0 ∧ poly0_c u = 0 ∧ poly0_d u = 0} := by
  ext u
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [poly0_a, poly0_b, poly0_c, poly0_d, gamma0,
      Matrix.cons_val_zero, Matrix.cons_val] <;> ring
  · rintro ⟨ha, hb, hc, hd⟩
    have hu2 : u 2 = u 0 ^ 3 := sub_eq_zero.mp ha
    have hu3 : u 3 ^ 4 = u 0 ^ 13 := sub_eq_zero.mp hb
    by_cases h0 : u 0 = 0
    · refine ⟨0, ?_⟩
      have h2 : u 2 = 0 := by simp [hu2, h0]
      have h3 : u 3 = 0 := by simpa [h0] using hu3
      have h1 : u 1 = 0 := by simpa [poly0_d, h0] using hd
      ext i
      fin_cases i <;> simp [gamma0, h0, h1, h2, h3]
    · set t : ℂ := u 3 / u 0 ^ 3
      have ht4 : t ^ 4 = u 0 := by
        simp only [t, div_pow, hu3, ← pow_mul]
        have h12 : u 0 ^ 12 ≠ 0 := pow_ne_zero 12 h0
        have : u 0 ^ 13 = u 0 * u 0 ^ 12 := by ring
        rw [this, mul_div_cancel_right₀ _ h12]
      have ht12 : t ^ 12 = u 2 := by
        rw [hu2, ← ht4]; ring
      have ht13 : t ^ 13 = u 3 := by
        have h3 : u 0 ^ 3 ≠ 0 := pow_ne_zero 3 h0
        calc t ^ 13 = t * (t ^ 4) ^ 3 := by ring
          _ = (u 3 / u 0 ^ 3) * u 0 ^ 3 := by rw [ht4]
          _ = u 3 := div_mul_cancel₀ _ h3
      have ht57 : t ^ 5 + t ^ 7 = u 1 := by
        have h8 : u 0 ^ 8 ≠ 0 := pow_ne_zero 8 h0
        apply mul_left_cancel₀ h8
        dsimp only [poly0_c] at hc
        have heq : u 0 ^ 8 * u 1 = u 0 ^ 6 * u 3 + u 3 ^ 3 := by
          linear_combination hc
        rw [heq, ← ht4, ← ht13]
        ring
      refine ⟨t, ?_⟩
      ext i
      fin_cases i <;> simp [gamma0, ht4, ht57, ht12, ht13]

private lemma isAnalytic_range_gamma0 : IsAnalyticSubvariety univ (range gamma0) := by
  classical
  refine ⟨isOpen_univ, subset_univ _, fun x _ => ⟨univ, isOpen_univ, mem_univ x, subset_rfl,
    {poly0_a, poly0_b, poly0_c, poly0_d}, ?_, ?_⟩⟩
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · unfold poly0_a; fun_prop
    · unfold poly0_b; fun_prop
    · unfold poly0_c; fun_prop
    · unfold poly0_d; fun_prop
  · ext u
    simp [range_gamma0_eq_zeroLocus]

/-- Defining polynomials cutting out `range gammaInf` globally in `ℂ⁴`. -/
noncomputable def polyInf_a (v : Fin 4 → ℂ) : ℂ := v 0 - v 3 ^ 13
noncomputable def polyInf_b (v : Fin 4 → ℂ) : ℂ := v 1 - v 3 ^ 9
noncomputable def polyInf_c (v : Fin 4 → ℂ) : ℂ := v 2 - (v 3 ^ 8 + v 3 ^ 6)

private lemma isAnalytic_range_gammaInf : IsAnalyticSubvariety univ (range gammaInf) := by
  classical
  refine ⟨isOpen_univ, subset_univ _, fun x _ => ⟨univ, isOpen_univ, mem_univ x, subset_rfl,
    {polyInf_a, polyInf_b, polyInf_c}, ?_, ?_⟩⟩
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · unfold polyInf_a; fun_prop
    · unfold polyInf_b; fun_prop
    · unfold polyInf_c; fun_prop
  · ext v
    simp only [inter_univ, mem_range, mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, polyInf_a, polyInf_b, polyInf_c,
      sub_eq_zero, mem_ofPred]
    constructor
    · rintro ⟨s, rfl⟩
      simp [gammaInf]
    · rintro ⟨h0, h1, h2⟩
      refine ⟨v 3, ?_⟩
      ext i
      fin_cases i <;> simp [gammaInf, h0, h1, h2]

private lemma continuousOn_gamma0Inv : ContinuousOn gamma0Inv (range gamma0) := by
  rw [Metric.continuousOn_iff]
  rintro _ ⟨t₀, rfl⟩ ε hε
  rw [gamma0Inv_gamma0]
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    have hε' : 0 < min ε 1 := lt_min hε zero_lt_one
    refine ⟨(min ε 1) ^ 4, pow_pos hε' 4, ?_⟩
    rintro _ ⟨t, rfl⟩ hdist
    rw [gamma0Inv_gamma0, dist_zero_right]
    have h0 : ‖t‖ ^ 4 < (min ε 1) ^ 4 := by
      have hle : ‖gamma0 t 0 - gamma0 0 0‖ ≤ dist (gamma0 t) (gamma0 0) := by
        rw [dist_eq_norm]; exact norm_le_pi_norm (gamma0 t - gamma0 0) 0
      have : ‖gamma0 t 0 - gamma0 0 0‖ = ‖t‖ ^ 4 := by simp [gamma0]
      linarith
    have hlt : ‖t‖ < min ε 1 := lt_of_pow_lt_pow_left₀ 4 (le_of_lt hε') h0
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  · set R : ℝ := ‖t₀‖ + 1
    have hR : 0 < R := by positivity
    set K : Set ℂ := Metric.closedBall 0 R \ Metric.ball t₀ ε
    have hKc : IsCompact K := (isCompact_closedBall 0 R).diff Metric.isOpen_ball
    have hKimg : IsClosed (gamma0 '' K) := (hKc.image continuous_gamma0).isClosed
    have hnotmem : gamma0 t₀ ∉ gamma0 '' K := by
      rintro ⟨t, ⟨_, hnt⟩, heq⟩
      rcases gamma0_injective heq with rfl
      exact hnt (Metric.mem_ball_self hε)
    rcases Metric.isOpen_iff.mp hKimg.isOpen_compl (gamma0 t₀) hnotmem with ⟨δ₁, hδ₁, hsub⟩
    set δ : ℝ := min δ₁ (R ^ 4 - ‖t₀‖ ^ 4)
    have hRgt : ‖t₀‖ ^ 4 < R ^ 4 :=
      pow_lt_pow_left₀ (by linarith : ‖t₀‖ < R) (norm_nonneg t₀) (by norm_num)
    have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr hRgt)
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨t, rfl⟩ hdist
    rw [gamma0Inv_gamma0]
    have h0 : ‖t ^ 4 - t₀ ^ 4‖ < R ^ 4 - ‖t₀‖ ^ 4 := by
      have hle : ‖gamma0 t 0 - gamma0 t₀ 0‖ ≤ dist (gamma0 t) (gamma0 t₀) := by
        rw [dist_eq_norm]; exact norm_le_pi_norm (gamma0 t - gamma0 t₀) 0
      have : gamma0 t 0 - gamma0 t₀ 0 = t ^ 4 - t₀ ^ 4 := by simp [gamma0]
      rw [← this]
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hdist (min_le_right _ _))
    have ht4 : ‖t‖ ^ 4 < R ^ 4 := by
      have htri : ‖t ^ 4‖ - ‖t₀ ^ 4‖ ≤ ‖t ^ 4 - t₀ ^ 4‖ := norm_sub_norm_le _ _
      simp only [norm_pow] at htri
      linarith
    have htR : t ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (le_of_lt hR) ht4)
    by_contra hne
    have htK : t ∈ K := ⟨htR, hne⟩
    have hball : gamma0 t ∈ Metric.ball (gamma0 t₀) δ₁ :=
      lt_of_lt_of_le hdist (min_le_left _ _)
    exact hsub hball ⟨t, htK, rfl⟩

/-- Underlying compact space of the curve `X`: the one-point compactification `ℂ ∪ {∞}`. -/
abbrev X0 : Type := OnePoint ℂ

private lemma x0_t2 : T2Space X0 := inferInstance

private lemma x0_secondCountable : SecondCountableTopology X0 :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp [Complex.finrank_real_complex])).secondCountableTopology

/-- Inversion map `s ↦ s⁻¹` from `ℂ` into `OnePoint ℂ` sending `0 ↦ ∞`. -/
noncomputable def invToX0 (s : ℂ) : X0 :=
  if s = 0 then (OnePoint.infty : X0) else ((s⁻¹ : ℂ) : X0)

/-- Inverse of `invToX0` on `X0 \ {0}`, sending `∞ ↦ 0` and `t ↦ t⁻¹`. -/
noncomputable def x0ToInv (x : X0) : ℂ :=
  OnePoint.rec 0 (fun t : ℂ => t⁻¹) x

private lemma invToX0_x0ToInv {x : X0} (hx : x ≠ ((0 : ℂ) : X0)) :
    invToX0 (x0ToInv x) = x := by
  cases x with
  | none =>
    change invToX0 0 = (OnePoint.infty : X0)
    simp [invToX0]
  | some t =>
    have ht : t ≠ 0 := fun h => hx (by rw [h]; rfl)
    change invToX0 t⁻¹ = ((t : ℂ) : X0)
    rw [invToX0, if_neg (inv_ne_zero ht), inv_inv]

private lemma x0ToInv_invToX0 (s : ℂ) : x0ToInv (invToX0 s) = s := by
  by_cases hs : s = 0
  · subst hs
    rw [invToX0, if_pos rfl]
    rfl
  · rw [invToX0, if_neg hs]
    exact inv_inv s

private lemma continuous_invToX0 : Continuous invToX0 := by
  rw [continuous_iff_continuousAt]
  intro s₀
  by_cases hs₀ : s₀ = 0
  · subst hs₀
    rw [ContinuousAt, invToX0, if_pos rfl, OnePoint.nhds_infty_eq, Filter.tendsto_def]
    intro A hA
    rw [Filter.mem_sup, Filter.mem_map, Filter.mem_pure] at hA
    rcases hA with ⟨hco, hinf⟩
    rw [coclosedCompact_eq_cocompact, Filter.mem_cocompact] at hco
    rcases hco with ⟨K, hKc, hKsub⟩
    rcases hKc.isBounded.exists_pos_norm_le with ⟨R, hR, hKR⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR)] with s hs
    by_cases h0 : s = 0
    · simpa [invToX0, h0] using hinf
    · simp only [mem_preimage, invToX0, if_neg h0]
      apply hKsub
      intro hsK
      have hle : ‖s⁻¹‖ ≤ R := hKR s⁻¹ hsK
      have hlt : ‖s‖ < R⁻¹ := by simpa using hs
      have hpos : 0 < ‖s‖ := norm_pos_iff.mpr h0
      have hgt : R < ‖s⁻¹‖ := by
        rw [norm_inv]
        exact (lt_inv_comm₀ hpos hR).mp hlt
      linarith
  · have heq : invToX0 =ᶠ[𝓝 s₀] fun s : ℂ => ((s⁻¹ : ℂ) : X0) := by
      filter_upwards [isOpen_ne.mem_nhds hs₀] with s hs
      simp [invToX0, hs]
    exact ContinuousAt.congr
      (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hs₀)) heq.symm

private lemma continuousOn_x0ToInv : ContinuousOn x0ToInv {((0 : ℂ) : X0)}ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  cases x with
  | none =>
    change ContinuousAt x0ToInv (OnePoint.infty : X0)
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, Filter.tendsto_def]
    intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    rw [Filter.mem_cocompact]
    refine ⟨Metric.closedBall (0 : ℂ) ε⁻¹, isCompact_closedBall _ _, fun t ht => hball ?_⟩
    have hgt : ε⁻¹ < ‖t‖ := not_le.mp (by simpa using ht)
    have hinv : ‖t⁻¹‖ < ε := by
      rw [norm_inv]
      exact inv_lt_of_inv_lt₀ hε hgt
    change dist t⁻¹ 0 < ε
    simpa using hinv
  | some t =>
    have ht : t ≠ 0 := fun h => hx (by rw [← h]; rfl)
    change ContinuousAt x0ToInv ((t : ℂ) : X0)
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_inv₀ ht

/-- Affine model chart `chart0` around the singularity `0 ∈ ℂ ⊂ X0`. -/
noncomputable def chart0 : AnalyticModelChart X0 where
  dim := 4
  source := {(OnePoint.infty : X0)}ᶜ
  ambient := univ
  target := range gamma0
  isOpen_source := isClosed_singleton.isOpen_compl
  isAnalytic := isAnalytic_range_gamma0
  toFun := OnePoint.rec 0 gamma0
  invFun u := ((gamma0Inv u : ℂ) : X0)
  mapsTo x hx := by
    induction x using OnePoint.rec with
    | infty => exact (hx (mem_singleton_iff.mpr rfl)).elim
    | coe t => exact ⟨t, rfl⟩
  inv_mapsTo _ _ := by simp
  left_inv x hx := by
    cases x with
    | none => exact (hx (mem_singleton_iff.mpr rfl)).elim
    | some t => exact congr_arg OnePoint.some (gamma0Inv_gamma0 t)
  right_inv := by
    rintro _ ⟨t, rfl⟩
    change gamma0 (gamma0Inv (gamma0 t)) = gamma0 t
    rw [gamma0Inv_gamma0]
  continuousOn_toFun x hx := by
    induction x using OnePoint.rec with
    | infty => exact (hx (mem_singleton_iff.mpr rfl)).elim
    | coe t =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
      exact continuous_gamma0.continuousAt
  continuousOn_invFun := OnePoint.continuous_coe.comp_continuousOn continuousOn_gamma0Inv

/-- Affine model chart `chartInf` covering `X0 \ {0}`. -/
noncomputable def chartInf : AnalyticModelChart X0 where
  dim := 4
  source := {((0 : ℂ) : X0)}ᶜ
  ambient := univ
  target := range gammaInf
  isOpen_source := isClosed_singleton.isOpen_compl
  isAnalytic := isAnalytic_range_gammaInf
  toFun x := gammaInf (x0ToInv x)
  invFun v := invToX0 (v 3)
  mapsTo x _ := ⟨x0ToInv x, rfl⟩
  inv_mapsTo := by
    rintro _ ⟨s, rfl⟩
    change invToX0 s ≠ ((0 : ℂ) : X0)
    by_cases hs : s = 0
    · rw [invToX0, if_pos hs]; exact OnePoint.infty_ne_coe 0
    · rw [invToX0, if_neg hs]; exact OnePoint.coe_injective.ne (inv_ne_zero hs)
  left_inv x hx := by
    simp only [gammaInf, Matrix.cons_val]
    exact invToX0_x0ToInv hx
  right_inv := by
    rintro _ ⟨s, rfl⟩
    simp only [gammaInf, Matrix.cons_val, x0ToInv_invToX0]
  continuousOn_toFun := continuous_gammaInf.comp_continuousOn continuousOn_x0ToInv
  continuousOn_invFun := (continuous_invToX0.comp (continuous_apply 3)).continuousOn

/-- Ambient holomorphic transition from `chart0` to `chartInf` on `{u | u 3 ≠ 0}`. -/
noncomputable def trans0Inf (u : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![(u 3)⁻¹, u 0 * (u 3)⁻¹, u 1 * (u 3)⁻¹, u 2 * (u 3)⁻¹]

/-- Ambient holomorphic transition from `chartInf` to `chart0` on `{v | v 0 ≠ 0}`. -/
noncomputable def transInf0 (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![v 1 * (v 0)⁻¹, v 2 * (v 0)⁻¹, v 3 * (v 0)⁻¹, (v 0)⁻¹]

private lemma diffOn_trans0Inf : DifferentiableOn ℂ trans0Inf {u : Fin 4 → ℂ | u 3 ≠ 0} := by
  intro u (hu : u 3 ≠ 0)
  have ha : ∀ k : Fin 4, DifferentiableAt ℂ (fun w : Fin 4 → ℂ => w k) u :=
    fun k => differentiableAt_apply k u
  refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_)
  fin_cases i <;> dsimp [trans0Inf]
  · exact (ha 3).inv hu
  · exact (ha 0).mul ((ha 3).inv hu)
  · exact (ha 1).mul ((ha 3).inv hu)
  · exact (ha 2).mul ((ha 3).inv hu)

private lemma diffOn_transInf0 : DifferentiableOn ℂ transInf0 {v : Fin 4 → ℂ | v 0 ≠ 0} := by
  intro v (hv : v 0 ≠ 0)
  have ha : ∀ k : Fin 4, DifferentiableAt ℂ (fun w : Fin 4 → ℂ => w k) v :=
    fun k => differentiableAt_apply k v
  refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_)
  fin_cases i <;> dsimp [transInf0]
  · exact (ha 1).mul ((ha 0).inv hv)
  · exact (ha 2).mul ((ha 0).inv hv)
  · exact (ha 3).mul ((ha 0).inv hv)
  · exact (ha 0).inv hv

private lemma trans0Inf_gamma0 {t : ℂ} (ht : t ≠ 0) :
    trans0Inf (gamma0 t) = gammaInf t⁻¹ := by
  ext i
  fin_cases i <;> dsimp [trans0Inf, gamma0, gammaInf] <;> field_simp [ht]

private lemma transInf0_gammaInf {s : ℂ} (hs : s ≠ 0) :
    transInf0 (gammaInf s) = gamma0 s⁻¹ := by
  ext i
  fin_cases i <;> dsimp [transInf0, gamma0, gammaInf] <;> field_simp [hs]

private lemma holo_id_subvariety {N : ℕ} (V : Set (Fin N → ℂ))
    (φ : (Fin N → ℂ) → (Fin N → ℂ)) (hφ : ∀ u ∈ V, φ u = u) :
    IsHolomorphicOnSubvariety V φ :=
  fun u _ => ⟨univ, isOpen_univ, mem_univ u, id, differentiableOn_id,
    fun w hw => hφ w hw.1⟩

private lemma chart0_dim : chart0.dim = 4 := rfl
private lemma chart0_source : chart0.source = {(OnePoint.infty : X0)}ᶜ := rfl
private lemma chart0_toFun_coe (t : ℂ) : chart0.toFun ((t : ℂ) : X0) = gamma0 t := rfl
private lemma chart0_invFun (u : Fin 4 → ℂ) : chart0.invFun u = ((gamma0Inv u : ℂ) : X0) := rfl
private lemma chartInf_dim : chartInf.dim = 4 := rfl
private lemma chartInf_source : chartInf.source = {((0 : ℂ) : X0)}ᶜ := rfl
private lemma chartInf_toFun (x : X0) : chartInf.toFun x = gammaInf (x0ToInv x) := rfl
private lemma chartInf_invFun (v : Fin 4 → ℂ) : chartInf.invFun v = invToX0 (v 3) := rfl

/-- The reduced complex analytic space structure on the compact singular curve `X0`. -/
noncomputable def curveSpace : ReducedComplexSpace X0 where
  t2 := x0_t2
  secondCountable := x0_secondCountable
  charts := {chart0, chartInf}
  cover x := by
    cases x with
    | none => exact ⟨chartInf, Or.inr rfl, OnePoint.infty_ne_coe 0⟩
    | some t => exact ⟨chart0, Or.inl rfl, (OnePoint.infty_ne_coe t).symm⟩
  compat c₁ hc₁ c₂ hc₂ := by
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · refine holo_id_subvariety _ _ ?_
      rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
      exact chart0.right_inv (chart0.toFun x) (chart0.mapsTo hx)
    · rintro _ ⟨x, ⟨hx0, hxInf⟩, rfl⟩
      cases x with
      | none => exact (hx0 rfl).elim
      | some t =>
        have ht : t ≠ 0 := fun h => hxInf (by rw [← h]; rfl)
        refine ⟨{u : Fin 4 → ℂ | u 3 ≠ 0}, isOpen_ne.preimage (continuous_apply (3 : Fin 4)), ?_,
          trans0Inf, diffOn_trans0Inf, ?_⟩
        · show gamma0 t 3 ≠ 0
          exact pow_ne_zero 13 ht
        · rintro _ ⟨⟨y, ⟨hy0, hyInf⟩, rfl⟩, _⟩
          cases y with
          | none => exact (hy0 rfl).elim
          | some w =>
            have hw : w ≠ 0 := fun h => hyInf (by rw [← h]; rfl)
            change gammaInf (x0ToInv ((gamma0Inv (gamma0 w) : ℂ) : X0)) = trans0Inf (gamma0 w)
            rw [gamma0Inv_gamma0, trans0Inf_gamma0 hw]
            rfl
    · rintro _ ⟨x, ⟨hxInf, hx0⟩, rfl⟩
      cases x with
      | none => exact (hx0 rfl).elim
      | some t =>
        have ht : t ≠ 0 := fun h => hxInf (by rw [← h]; rfl)
        refine ⟨{v : Fin 4 → ℂ | v 0 ≠ 0}, isOpen_ne.preimage (continuous_apply (0 : Fin 4)), ?_,
          transInf0, diffOn_transInf0, ?_⟩
        · show gammaInf t⁻¹ 0 ≠ 0
          exact pow_ne_zero 13 (inv_ne_zero ht)
        · rintro _ ⟨⟨y, ⟨hyInf, hy0⟩, rfl⟩, _⟩
          cases y with
          | none => exact (hy0 rfl).elim
          | some w =>
            have hw : w ≠ 0 := fun h => hyInf (by rw [← h]; rfl)
            change chart0.toFun (invToX0 w⁻¹) = transInf0 (gammaInf w⁻¹)
            have hwi : w⁻¹ ≠ 0 := inv_ne_zero hw
            rw [transInf0_gammaInf hwi, invToX0, if_neg hwi, inv_inv, chart0_toFun_coe]
    · refine holo_id_subvariety _ _ ?_
      rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
      exact chartInf.right_inv (chartInf.toFun x) (chartInf.mapsTo hx)

/-! ### Section 2: Regular locus and regular dimension of `curveSpace` -/

private lemma regChart_image_isOpen {X : Type u} [TopologicalSpace X]
    {S : ReducedComplexSpace X} (r : RegChart S) {U : Set X} (hU : IsOpen U) :
    IsOpen (r.toFun '' (r.source ∩ U)) := by
  have heq : r.toFun '' (r.source ∩ U) = r.target ∩ r.invFun ⁻¹' (r.source ∩ U) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxr, hxU⟩, rfl⟩
      refine ⟨r.mapsTo hxr, ?_⟩
      rw [mem_preimage, r.left_inv x hxr]
      exact ⟨hxr, hxU⟩
    · rintro ⟨hzt, hpre⟩
      exact ⟨r.invFun z, hpre, r.right_inv z hzt⟩
  rw [heq]
  exact r.continuousOn_invFun.isOpen_inter_preimage r.isOpen_target (r.isOpen_source.inter hU)

/-- At any punctured finite point `some t₁ ∈ r.source` (`t₁ ≠ 0`), `r.dim = 1`. -/
private lemma regChart_dim_eq_one_of_mem_ne_zero (r : RegChart curveSpace)
    {x : X0} (hxr : x ∈ r.source) (hx0 : x ≠ ((0 : ℂ) : X0)) :
    r.dim = 1 := by
  have hxInf : x ∈ chartInf.source := hx0
  set z₁ : Fin r.dim → ℂ := r.toFun x
  set s₁ : ℂ := x0ToInv x
  set Ω : Set (Fin r.dim → ℂ) := r.toFun '' (r.source ∩ chartInf.source)
  have hΩ : IsOpen Ω := regChart_image_isOpen r chartInf.isOpen_source
  have hz₁ : z₁ ∈ Ω := ⟨x, ⟨hxr, hxInf⟩, rfl⟩
  have hj : DifferentiableOn ℂ (chartInf.toFun ∘ r.invFun) Ω :=
    r.holomorphic_to_chart chartInf (Or.inr rfl)
  set π : (Fin r.dim → ℂ) → ℂ := fun z => chartInf.toFun (r.invFun z) (3 : Fin 4)
  have hπ : DifferentiableAt ℂ π z₁ :=
    ((differentiableAt_apply (3 : Fin 4) _).comp z₁ (hj.differentiableAt (hΩ.mem_nhds hz₁)) : DifferentiableAt ℂ ((fun v : Fin 4 → ℂ => v 3) ∘ (chartInf.toFun ∘ r.invFun)) z₁)
  have hv₁ : chartInf.toFun x ∈ chartInf.toFun '' (r.source ∩ chartInf.source) :=
    ⟨x, ⟨hxr, hxInf⟩, rfl⟩
  rcases r.holomorphic_from_chart chartInf (Or.inr rfl) (chartInf.toFun x) hv₁ with
    ⟨W, hW, hvW, Φ, hΦ, hΦeq⟩
  set ψ : ℂ → (Fin r.dim → ℂ) := fun s => Φ (gammaInf s)
  have hs₁W : gammaInf s₁ ∈ W := hvW
  have hψ : DifferentiableAt ℂ ψ s₁ :=
    ((hΦ.differentiableAt (hW.mem_nhds hs₁W)).comp s₁ (differentiable_gammaInf s₁) : DifferentiableAt ℂ (Φ ∘ gammaInf) s₁)
  have hπ_of : ∀ y ∈ r.source, π (r.toFun y) = x0ToInv y := by
    intro y hyr
    change chartInf.toFun (r.invFun (r.toFun y)) (3 : Fin 4) = x0ToInv y
    rw [r.left_inv y hyr, chartInf_toFun]
    rfl
  have hπz₁ : π z₁ = s₁ := hπ_of x hxr
  have hcomp1 : (ψ ∘ π) =ᶠ[𝓝 z₁] id := by
    have hpre : π ⁻¹' (gammaInf ⁻¹' W) ∈ 𝓝 z₁ :=
      hπ.continuousAt.preimage_mem_nhds
        ((continuous_gammaInf.isOpen_preimage W hW).mem_nhds (by rwa [hπz₁]))
    filter_upwards [hΩ.mem_nhds hz₁, hpre] with z hz hzW
    rcases hz with ⟨y, ⟨hyr, hyInf⟩, rfl⟩
    have hπy : π (r.toFun y) = x0ToInv y := hπ_of y hyr
    simp only [Function.comp_apply, id_eq, ψ, hπy]
    have hgy : gammaInf (x0ToInv y) ∈ chartInf.toFun '' (r.source ∩ chartInf.source) ∩ W :=
      ⟨⟨y, ⟨hyr, hyInf⟩, rfl⟩, by change gammaInf (π (r.toFun y)) ∈ W at hzW; rwa [hπy] at hzW⟩
    have hfe := (hΦeq _ hgy).symm
    rw [hfe]; change r.toFun (chartInf.invFun (gammaInf (x0ToInv y))) = r.toFun y
    rw [← chartInf_toFun y, chartInf.left_inv y hyInf]
  have hcomp2 : (π ∘ ψ) =ᶠ[𝓝 s₁] id := by
    have hmem1 : invToX0 ⁻¹' r.source ∈ 𝓝 s₁ := by
      refine (continuous_invToX0.isOpen_preimage _ r.isOpen_source).mem_nhds ?_
      change invToX0 (x0ToInv x) ∈ r.source
      rwa [invToX0_x0ToInv hx0]
    have hmem2 : gammaInf ⁻¹' W ∈ 𝓝 s₁ :=
      (continuous_gammaInf.isOpen_preimage W hW).mem_nhds hs₁W
    filter_upwards [hmem1, hmem2] with s hsr hsW
    have hsInf : invToX0 s ∈ chartInf.source := by
      change invToX0 s ≠ ((0 : ℂ) : X0)
      by_cases hs : s = 0
      · rw [invToX0, if_pos hs]; exact OnePoint.infty_ne_coe 0
      · rw [invToX0, if_neg hs]; exact OnePoint.coe_injective.ne (inv_ne_zero hs)
    have hc_to : chartInf.toFun (invToX0 s) = gammaInf s := by
      rw [chartInf_toFun, x0ToInv_invToX0]
    have hgs : gammaInf s ∈ chartInf.toFun '' (r.source ∩ chartInf.source) ∩ W :=
      ⟨⟨invToX0 s, ⟨hsr, hsInf⟩, hc_to⟩, hsW⟩
    simp only [Function.comp_apply, id_eq, ψ]
    have hfe := (hΦeq _ hgs).symm
    rw [hfe]; change π (r.toFun (invToX0 s)) = s
    rw [hπ_of (invToX0 s) hsr, x0ToInv_invToX0]
  have hf1 : (fderiv ℂ ψ s₁).comp (fderiv ℂ π z₁) = ContinuousLinearMap.id ℂ _ := by
    have hψ' : HasFDerivAt ψ (fderiv ℂ ψ s₁) (π z₁) := by rw [hπz₁]; exact hψ.hasFDerivAt
    have h := hψ'.comp z₁ hπ.hasFDerivAt
    have hid : HasFDerivAt (ψ ∘ π) (ContinuousLinearMap.id ℂ _) z₁ :=
      (hasFDerivAt_id z₁).congr_of_eventuallyEq hcomp1
    exact h.unique hid
  have hf2 : (fderiv ℂ π z₁).comp (fderiv ℂ ψ s₁) = ContinuousLinearMap.id ℂ ℂ := by
    have hψs₁ : ψ s₁ = z₁ := (Filter.EventuallyEq.eq_of_nhds hcomp1).trans rfl |> fun hh => by
      simpa [hπz₁] using hh
    have hπ' : HasFDerivAt π (fderiv ℂ π z₁) (ψ s₁) := by rw [hψs₁]; exact hπ.hasFDerivAt
    have h := hπ'.comp s₁ hψ.hasFDerivAt
    have hid : HasFDerivAt (π ∘ ψ) (ContinuousLinearMap.id ℂ ℂ) s₁ :=
      (hasFDerivAt_id s₁).congr_of_eventuallyEq hcomp2
    exact h.unique hid
  let e : (Fin r.dim → ℂ) ≃ₗ[ℂ] ℂ :=
    { toFun := fderiv ℂ π z₁
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := fderiv ℂ ψ s₁
      left_inv := fun v => ContinuousLinearMap.ext_iff.mp hf1 v
      right_inv := fun c => ContinuousLinearMap.ext_iff.mp hf2 c }
  have hfr := e.finrank_eq
  simpa [Module.finrank_fin_fun, Module.finrank_self] using hfr

/-- Local `C²` Taylor bound for holomorphic maps: `f x = f x₀ + fderiv ℂ f x₀ (x - x₀) + O(‖x - x₀‖²)`. -/
private lemma holo_taylor2_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : E → F} {U : Set E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf : DifferentiableOn ℂ f U) :
    ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ x, ‖x - x₀‖ < δ →
      ‖f x - f x₀ - fderiv ℂ f x₀ (x - x₀)‖ ≤ C * ‖x - x₀‖ ^ 2 := by
  have hcont : ContinuousAt f x₀ := hf.continuousOn.continuousAt (hU.mem_nhds hx₀)
  set M : ℝ := ‖f x₀‖ + 1
  have hM0 : 0 ≤ M := by positivity
  have hbdd : ∀ᶠ y in 𝓝 x₀, y ∈ U ∧ ‖f y‖ ≤ M := by
    filter_upwards [hU.mem_nhds hx₀,
      hcont.tendsto (Metric.ball_mem_nhds (f x₀) zero_lt_one)] with y hyU hyb
    refine ⟨hyU, ?_⟩
    have h1 : ‖f y - f x₀‖ < 1 := by simpa [dist_eq_norm] using hyb
    have h2 : ‖f y‖ ≤ ‖f x₀‖ + ‖f y - f x₀‖ := by
      simpa using norm_add_le (f x₀) (f y - f x₀)
    linarith
  rcases Metric.eventually_nhds_iff.mp hbdd with ⟨ρ₀, hρ₀, hρ⟩
  set δ : ℝ := ρ₀ / 3
  have hδ : 0 < δ := by positivity
  set R : ℝ := 2 * δ
  have hR : 0 < R := by positivity
  let Rnn : NNReal := ⟨R, hR.le⟩
  have hRnn : (0 : NNReal) < Rnn := hR
  refine ⟨δ, hδ, 2 * M / R ^ 2, by positivity, fun x hx => ?_⟩
  by_cases hxx : x = x₀
  · subst hxx; simp
  set r : ℝ := ‖x - x₀‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
  set v : E := ((r : ℂ)⁻¹) • (x - x₀)
  have hrv : (r : ℂ) • v = x - x₀ := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
  have hv1 : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hr.ne', r]
  let g : ℂ → F := fun ζ => f (x₀ + ζ • v)
  have hmem : ∀ {ζ : ℂ}, ‖ζ‖ < ρ₀ → x₀ + ζ • v ∈ U ∧ ‖g ζ‖ ≤ M := by
    intro ζ hζ
    apply hρ
    simpa [dist_eq_norm, norm_smul, hv1] using hζ
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 ρ₀) := by
    intro ζ hζ
    have hlin : DifferentiableAt ℂ (fun z : ℂ => x₀ + z • v) ζ :=
      (differentiableAt_id.smul_const v).const_add x₀
    have hz : ‖ζ‖ < ρ₀ := by simpa using hζ
    exact ((hf.differentiableAt (hU.mem_nhds (hmem hz).1)).comp ζ hlin).differentiableWithinAt
  have hRlt : R < ρ₀ := by dsimp only [R, δ]; linarith
  have hsub : Metric.closedBall (0 : ℂ) Rnn ⊆ Metric.ball (0 : ℂ) ρ₀ := by
    intro ζ hζ
    have hz : ‖ζ‖ ≤ R := by
      have h0 : dist ζ 0 ≤ R := Metric.mem_closedBall.mp hζ
      rwa [dist_zero_right] at h0
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hp : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R) 0 Rnn :=
    (hg_diff.mono hsub).hasFPowerSeriesOnBall hRnn
  have hcoeff : ∀ n : ℕ, ‖cauchyPowerSeries g 0 R n‖ ≤ M * R⁻¹ ^ n := by
    intro n
    have h1 := norm_cauchyPowerSeries_le g 0 R n
    have hint : ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖ ≤
        ∫ _ : ℝ in (0 : ℝ)..2 * Real.pi, M := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_
        intervalIntegrable_const fun θ _ => ?_
      · have hgc : Continuous (fun θ : ℝ => ‖g (circleMap 0 R θ)‖) := by
          refine continuous_norm.comp (continuous_iff_continuousAt.mpr fun θ => ?_)
          have hcm : circleMap 0 R θ ∈ Metric.ball (0 : ℂ) ρ₀ := by
            simp [circleMap, abs_of_pos hR, hRlt]
          exact (hg_diff.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds hcm)).comp (continuous_circleMap 0 R).continuousAt
        exact hgc.intervalIntegrable _ _
      · exact (hmem (by simp [circleMap, abs_of_pos hR, hRlt])).2
    have hint' : (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖ ≤ M := by
      calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖
          ≤ (2 * Real.pi)⁻¹ * ∫ _ : ℝ in (0 : ℝ)..2 * Real.pi, M :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = M := by
            simp [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            field_simp [Real.pi_pos.ne']
    rw [abs_of_pos hR] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hint' (by positivity))
  set w : ℂ := (r : ℂ)
  have hwnorm : ‖w‖ = r := by simp [w, abs_of_pos hr]
  have hrltR : r < R := by dsimp only [R]; linarith
  have hw_mem : w ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    change ‖w‖ < R
    rwa [hwnorm]
  have hsum0 : HasSum (fun n : ℕ => cauchyPowerSeries g 0 R n (fun _ => w)) (f x) := by
    have hs := hp.hasSum hw_mem
    have hgw : g (0 + w) = f x := by simp [g, w, hrv]
    rwa [hgw] at hs
  have hp0 : cauchyPowerSeries g 0 R 0 (fun _ => w) = f x₀ := by
    simpa [g] using hp.coeff_zero (fun _ => w)
  have hgd0 : HasDerivAt g (fderiv ℂ f x₀ v) 0 := by
    have h1 : HasDerivAt (fun ζ : ℂ => x₀ + ζ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x₀
    have h2 : HasFDerivAt f (fderiv ℂ f x₀) (x₀ + (0 : ℂ) • v) := by
      simpa using (hf.differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℂ) h1
  have hp1 : cauchyPowerSeries g 0 R 1 (fun _ => w) = fderiv ℂ f x₀ (x - x₀) := by
    have hd : deriv g 0 = cauchyPowerSeries g 0 R 1 (fun _ => 1) :=
      hp.hasFPowerSeriesAt.hasStrictDerivAt.hasDerivAt.deriv
    have hlin : cauchyPowerSeries g 0 R 1 (fun _ => w) =
        w • cauchyPowerSeries g 0 R 1 (fun _ => 1) := by
      have heq : (fun _ : Fin 1 => w) =
          Function.update (fun _ : Fin 1 => (1 : ℂ)) 0 (w • (1 : ℂ)) := by
        ext i; simp [Subsingleton.elim i 0]
      rw [heq, (cauchyPowerSeries g 0 R 1).map_update_smul _ 0 w (1 : ℂ), Function.update_eq_self]
    rw [hlin, ← hd, hgd0.deriv, ← map_smul, hrv]
  have hsum2 : HasSum (fun n : ℕ => cauchyPowerSeries g 0 R (n + 2) (fun _ => w))
      (f x - f x₀ - fderiv ℂ f x₀ (x - x₀)) := by
    have hs := (hasSum_nat_add_iff' 2).mpr hsum0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp0, hp1] at hs
    have hsub_eq : f x - (f x₀ + fderiv ℂ f x₀ (x - x₀)) =
        f x - f x₀ - fderiv ℂ f x₀ (x - x₀) := (sub_sub _ _ _).symm
    rwa [hsub_eq] at hs
  have hterm : ∀ n : ℕ, ‖cauchyPowerSeries g 0 R (n + 2) (fun _ => w)‖ ≤
      (M * (r / R) ^ 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hle : ‖cauchyPowerSeries g 0 R (n + 2) (fun _ => w)‖ ≤
        ‖cauchyPowerSeries g 0 R (n + 2)‖ * r ^ (n + 2) := by
      simpa only [Finset.prod_const, Finset.card_fin, hwnorm] using
        (cauchyPowerSeries g 0 R (n + 2)).le_opNorm (fun _ => w)
    have hc := mul_le_mul_of_nonneg_right (hcoeff (n + 2)) (pow_nonneg hr.le (n + 2))
    have hrr : r / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR two_pos]; dsimp only [R]; linarith
    have hpow : (r / R) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hrr n
    calc ‖cauchyPowerSeries g 0 R (n + 2) (fun _ => w)‖
        ≤ (M * R⁻¹ ^ (n + 2)) * r ^ (n + 2) := hle.trans hc
      _ = (M * (r / R) ^ 2) * (r / R) ^ n := by rw [div_eq_mul_inv]; ring
      _ ≤ (M * (r / R) ^ 2) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hgeom : Summable (fun n : ℕ => (M * (r / R) ^ 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_norm : ‖f x - f x₀ - fderiv ℂ f x₀ (x - x₀)‖ ≤
      ∑' n : ℕ, (M * (r / R) ^ 2) * (1 / 2 : ℝ) ^ n := by
    rw [← hsum2.tsum_eq]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom)).trans
      (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom) hgeom)
  have hval : (∑' n : ℕ, (M * (r / R) ^ 2) * (1 / 2 : ℝ) ^ n) = (2 * M / R ^ 2) * r ^ 2 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    field_simp [hR.ne']
    ring
  rwa [hval] at htsum_norm

private lemma both_zero_of_cubic_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u₀ u₁ : E} {δ Ctot : ℝ} (hδ : 0 < δ)
    (hlim4 : ∀ ε : ℝ, 0 < ε → ε < δ → ‖u₀ + (ε : ℂ) • u₁‖ ≤ Ctot * ε ^ 3) :
    u₀ = 0 ∧ u₁ = 0 := by
  have hu₀ : u₀ = 0 := by
    have htend : Tendsto (fun ε : ℝ => ‖u₀ + (ε : ℂ) • u₁‖) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (g := fun ε : ℝ => Ctot * ε ^ 3)
        (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using hlim4 ε hε.1 hε.2
      · have h0 : Tendsto (fun ε : ℝ => Ctot * ε ^ 3) (𝓝 0) (𝓝 (Ctot * 0 ^ 3)) :=
          ((continuous_pow 3).const_mul Ctot).continuousAt
        simpa using h0.mono_left nhdsWithin_le_nhds
    have hc : Continuous (fun ε : ℝ => ‖u₀ + (ε : ℂ) • u₁‖) :=
      continuous_norm.comp (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
    have hcont : Tendsto (fun ε : ℝ => ‖u₀ + (ε : ℂ) • u₁‖) (𝓝[>] 0) (𝓝 ‖u₀‖) := by
      have h0 : Tendsto (fun ε : ℝ => ‖u₀ + (ε : ℂ) • u₁‖) (𝓝 0)
          (𝓝 ‖u₀ + ((0 : ℝ) : ℂ) • u₁‖) := hc.continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact norm_eq_zero.mp (tendsto_nhds_unique hcont htend)
  refine ⟨hu₀, ?_⟩
  have htend : Tendsto (fun _ : ℝ => ‖u₁‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun ε : ℝ => Ctot * ε ^ 2)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have h := hlim4 ε hε.1 hε.2
      rw [hu₀, zero_add, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1] at h
      exact le_of_mul_le_mul_left (by linarith : ε * ‖u₁‖ ≤ ε * (Ctot * ε ^ 2)) hε.1
    · have h0 : Tendsto (fun ε : ℝ => Ctot * ε ^ 2) (𝓝 0) (𝓝 (Ctot * 0 ^ 2)) :=
        ((continuous_pow 2).const_mul Ctot).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend)

private lemma not_rank_one_factor_e0_e1 {d : ℕ} (hd : d = 1)
    (Lj : (Fin d → ℂ) →L[ℂ] (Fin 4 → ℂ)) (z₀ z₁ : Fin d → ℂ)
    (he0 : Lj z₀ = Pi.single 0 1) (he1 : Lj z₁ = Pi.single 1 1) : False := by
  let idx0 : Fin d := ⟨0, by omega⟩
  have hspan : ∀ v : Fin d → ℂ, v = (v idx0) • Pi.single idx0 1 := by
    intro v; ext k; have hk : k = idx0 := Fin.ext (by omega); subst hk; simp
  have hw0 : (z₀ idx0) • Lj (Pi.single idx0 1) = Pi.single 0 1 := by
    rw [← map_smul, ← hspan z₀, he0]
  have hw1 : (z₁ idx0) • Lj (Pi.single idx0 1) = Pi.single 1 1 := by
    rw [← map_smul, ← hspan z₁, he1]
  have hc0 : z₀ idx0 ≠ 0 := fun hc =>
    (zero_ne_one' ℂ) (by simpa [hc] using congr_fun hw0 0)
  have hw_at_1 : Lj (Pi.single idx0 1) 1 = 0 :=
    (mul_eq_zero.mp (by simpa using congr_fun hw0 1)).resolve_left hc0
  exact (zero_ne_one' ℂ) (by simpa [hw_at_1] using congr_fun hw1 1)

/-- The origin `((0 : ℂ) : X0)` is singular: no `RegChart curveSpace` contains it. -/
private lemma zero_not_mem_regChart (r : RegChart curveSpace) :
    ((0 : ℂ) : X0) ∉ r.source := by
  intro h0r
  have hopen_t : IsOpen {t : ℂ | ((t : ℂ) : X0) ∈ r.source} :=
    OnePoint.continuous_coe.isOpen_preimage _ r.isOpen_source
  rcases Metric.isOpen_iff.mp hopen_t 0 h0r with ⟨δ₀, hδ₀, hball0⟩
  have hthalf : ((δ₀ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := by
    simp [Complex.norm_real, abs_of_pos hδ₀, half_lt_self hδ₀]
  have hne : (((δ₀ / 2 : ℝ) : ℂ) : X0) ≠ ((0 : ℂ) : X0) :=
    OnePoint.coe_injective.ne (Complex.ofReal_ne_zero.mpr (by positivity))
  have hdim : r.dim = 1 := regChart_dim_eq_one_of_mem_ne_zero r (hball0 hthalf) hne
  have h0c : ((0 : ℂ) : X0) ∈ chart0.source := (OnePoint.infty_ne_coe 0).symm
  set z₀ : Fin r.dim → ℂ := r.toFun ((0 : ℂ) : X0)
  set Ω : Set (Fin r.dim → ℂ) := r.toFun '' (r.source ∩ chart0.source)
  have hΩ : IsOpen Ω := regChart_image_isOpen r chart0.isOpen_source
  have hz₀ : z₀ ∈ Ω := ⟨((0 : ℂ) : X0), ⟨h0r, h0c⟩, rfl⟩
  set j : (Fin r.dim → ℂ) → (Fin 4 → ℂ) := chart0.toFun ∘ r.invFun
  have hj : DifferentiableOn ℂ j Ω := r.holomorphic_to_chart chart0 (Or.inl rfl)
  have hg0 : gamma0 0 = 0 := by ext i; fin_cases i <;> simp [gamma0]
  have hc0_zero : chart0.toFun ((0 : ℂ) : X0) = 0 := hg0
  have hjz₀ : j z₀ = 0 := by
    change chart0.toFun (r.invFun (r.toFun ((0 : ℂ) : X0))) = 0
    rw [r.left_inv _ h0r, hc0_zero]
  have hu₀ : chart0.toFun ((0 : ℂ) : X0) ∈ chart0.toFun '' (r.source ∩ chart0.source) :=
    ⟨((0 : ℂ) : X0), ⟨h0r, h0c⟩, rfl⟩
  rcases r.holomorphic_from_chart chart0 (Or.inl rfl) _ hu₀ with ⟨W, hW, h0W, Φ, hΦ, hΦeq⟩
  have h0W' : (0 : Fin 4 → ℂ) ∈ W := by rwa [hc0_zero] at h0W
  have hΦ0 : Φ 0 = z₀ := by
    have hmem : (0 : Fin 4 → ℂ) ∈ chart0.toFun '' (r.source ∩ chart0.source) ∩ W :=
      ⟨by rwa [hc0_zero] at hu₀, h0W'⟩
    have hh : Φ 0 = r.toFun ((gamma0Inv 0 : ℂ) : X0) := (hΦeq 0 hmem).symm
    have hgi0 : gamma0Inv 0 = 0 := by rw [← hg0, gamma0Inv_gamma0]
    rwa [hgi0] at hh
  rcases holo_taylor2_bound hW h0W' hΦ with ⟨δ₁, hδ₁, C₁, hC₁, hTΦ⟩
  rcases holo_taylor2_bound hΩ hz₀ hj with ⟨δ₂, hδ₂, C₂, hC₂, hTj⟩
  set LΦ := fderiv ℂ Φ 0
  set Lj := fderiv ℂ j z₀
  have hcont_g : ContinuousAt gamma0 0 := continuous_gamma0.continuousAt
  rcases Metric.continuousAt_iff.mp hcont_g (min δ₁ 1) (lt_min hδ₁ zero_lt_one) with ⟨δ₃, hδ₃, hg3⟩
  have hmemW : gamma0 ⁻¹' W ∈ 𝓝 (0 : ℂ) :=
    (continuous_gamma0.isOpen_preimage W hW).mem_nhds (by show gamma0 0 ∈ W; rwa [hg0])
  rcases Metric.mem_nhds_iff.mp hmemW with ⟨δ₄, hδ₄, hg4⟩
  have hΦ_cont0 : ContinuousAt Φ (gamma0 0) := by
    rw [hg0]; exact (hΦ.differentiableAt (hW.mem_nhds h0W')).continuousAt
  have hcont_Φg : ContinuousAt (Φ ∘ gamma0) 0 := hΦ_cont0.comp hcont_g
  rcases Metric.continuousAt_iff.mp hcont_Φg δ₂ hδ₂ with ⟨δ₅, hδ₅, hg5⟩
  set δ : ℝ := min (min δ₀ δ₃) (min (min δ₄ δ₅) (1 / 2))
  have hδ : 0 < δ := by positivity
  -- Bound `‖gamma0 t - Lj (LΦ (gamma0 t))‖ ≤ K * ‖t‖^8` for `‖t‖ < δ`.
  have hnorm_g : ∀ t : ℂ, ‖t‖ ≤ 1 → ‖gamma0 t‖ ≤ 2 * ‖t‖ ^ 4 := by
    intro t ht
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i => ?_
    have hp : ∀ k : ℕ, 4 ≤ k → ‖t‖ ^ k ≤ ‖t‖ ^ 4 := fun k hk =>
      pow_le_pow_of_le_one (norm_nonneg t) ht hk
    fin_cases i <;> dsimp [gamma0]
    · rw [norm_pow]; linarith [norm_nonneg (t ^ 4), pow_nonneg (norm_nonneg t) 4]
    · calc ‖t ^ 5 + t ^ 7‖ ≤ ‖t ^ 5‖ + ‖t ^ 7‖ := norm_add_le _ _
        _ = ‖t‖ ^ 5 + ‖t‖ ^ 7 := by rw [norm_pow, norm_pow]
        _ ≤ ‖t‖ ^ 4 + ‖t‖ ^ 4 := add_le_add (hp 5 (by omega)) (hp 7 (by omega))
        _ = 2 * ‖t‖ ^ 4 := by ring
    · rw [norm_pow]; linarith [hp 12 (by omega), pow_nonneg (norm_nonneg t) 4]
    · rw [norm_pow]; linarith [hp 13 (by omega), pow_nonneg (norm_nonneg t) 4]
  set M₁ : ℝ := 2 * ‖LΦ‖ + 4 * C₁
  set K : ℝ := 4 * ‖Lj‖ * C₁ + C₂ * M₁ ^ 2
  have hmain : ∀ t : ℂ, ‖t‖ < δ →
      ‖gamma0 t - Lj (LΦ (gamma0 t))‖ ≤ K * ‖t‖ ^ 8 := by
    intro t ht
    have ht0 : ‖t‖ < δ₀ := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
    have ht3 : ‖t‖ < δ₃ := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
    have ht4 : ‖t‖ < δ₄ :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have ht5 : ‖t‖ < δ₅ :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hth : ‖t‖ ≤ 1 := by
      have : ‖t‖ < 1 / 2 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have htr : ((t : ℂ) : X0) ∈ r.source := hball0 (by simpa using ht0)
    have htc : ((t : ℂ) : X0) ∈ chart0.source := (OnePoint.infty_ne_coe t).symm
    have hgW : gamma0 t ∈ W := hg4 (by simpa using ht4)
    have hΦgt : Φ (gamma0 t) = r.toFun ((t : ℂ) : X0) := by
      have hm : gamma0 t ∈ chart0.toFun '' (r.source ∩ chart0.source) ∩ W :=
        ⟨⟨((t : ℂ) : X0), ⟨htr, htc⟩, chart0_toFun_coe t⟩, hgW⟩
      have hh : Φ (gamma0 t) = r.toFun ((gamma0Inv (gamma0 t) : ℂ) : X0) := (hΦeq (gamma0 t) hm).symm
      rwa [gamma0Inv_gamma0] at hh
    have hjΦ : j (Φ (gamma0 t)) = gamma0 t := by
      rw [hΦgt]; change chart0.toFun (r.invFun (r.toFun ((t : ℂ) : X0))) = gamma0 t
      rw [r.left_inv _ htr]; rfl
    have hgn : ‖gamma0 t‖ ≤ 2 * ‖t‖ ^ 4 := hnorm_g t hth
    have hgd1 : ‖gamma0 t - 0‖ < δ₁ := by
      have hh := hg3 (by simpa using ht3)
      rw [hg0, dist_eq_norm] at hh
      exact lt_of_lt_of_le hh (min_le_left _ _)
    have hr1 : ‖Φ (gamma0 t) - z₀ - LΦ (gamma0 t)‖ ≤ C₁ * ‖gamma0 t‖ ^ 2 := by
      let gt : Fin chart0.dim → ℂ := gamma0 t
      have hh : ‖Φ gt - Φ 0 - LΦ (gt - 0)‖ ≤ C₁ * ‖gt - 0‖ ^ 2 := hTΦ gt hgd1
      rwa [sub_zero, hΦ0] at hh
    have hr1' : ‖Φ (gamma0 t) - z₀ - LΦ (gamma0 t)‖ ≤ 4 * C₁ * ‖t‖ ^ 8 := by
      calc ‖Φ (gamma0 t) - z₀ - LΦ (gamma0 t)‖ ≤ C₁ * ‖gamma0 t‖ ^ 2 := hr1
        _ ≤ C₁ * (2 * ‖t‖ ^ 4) ^ 2 := by gcongr
        _ = 4 * C₁ * ‖t‖ ^ 8 := by ring
    have hΦn : ‖Φ (gamma0 t) - z₀‖ ≤ M₁ * ‖t‖ ^ 4 := by
      have htri : ‖Φ (gamma0 t) - z₀‖ ≤
          ‖LΦ (gamma0 t)‖ + ‖Φ (gamma0 t) - z₀ - LΦ (gamma0 t)‖ := by
        simpa using norm_add_le (LΦ (gamma0 t)) (Φ (gamma0 t) - z₀ - LΦ (gamma0 t))
      have hL : ‖LΦ (gamma0 t)‖ ≤ 2 * ‖LΦ‖ * ‖t‖ ^ 4 := by
        calc ‖LΦ (gamma0 t)‖ ≤ ‖LΦ‖ * ‖gamma0 t‖ := LΦ.le_opNorm _
          _ ≤ ‖LΦ‖ * (2 * ‖t‖ ^ 4) := by gcongr
          _ = 2 * ‖LΦ‖ * ‖t‖ ^ 4 := by ring
      have ht84 : ‖t‖ ^ 8 ≤ ‖t‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg t) hth (by omega)
      have hr1'' : 4 * C₁ * ‖t‖ ^ 8 ≤ 4 * C₁ * ‖t‖ ^ 4 := by
        exact mul_le_mul_of_nonneg_left ht84 (by positivity)
      calc ‖Φ (gamma0 t) - z₀‖ ≤ 2 * ‖LΦ‖ * ‖t‖ ^ 4 + 4 * C₁ * ‖t‖ ^ 4 := by linarith
        _ = M₁ * ‖t‖ ^ 4 := by ring
    have hΦd2 : ‖Φ (gamma0 t) - z₀‖ < δ₂ := by
      have hh : dist (Φ (gamma0 t)) z₀ < δ₂ := by
        have h0 : Φ (gamma0 0) = z₀ := by rw [hg0]; exact hΦ0
        rw [← h0]; exact hg5 (by simpa using ht5)
      rwa [dist_eq_norm] at hh
    have hr2 : ‖gamma0 t - Lj (Φ (gamma0 t) - z₀)‖ ≤ C₂ * ‖Φ (gamma0 t) - z₀‖ ^ 2 := by
      have hh := hTj (Φ (gamma0 t)) hΦd2
      rw [hjΦ, hjz₀, sub_zero] at hh; exact hh
    have hM1 : 0 ≤ M₁ := by positivity
    have hr2' : ‖gamma0 t - Lj (Φ (gamma0 t) - z₀)‖ ≤ C₂ * M₁ ^ 2 * ‖t‖ ^ 8 := by
      calc ‖gamma0 t - Lj (Φ (gamma0 t) - z₀)‖ ≤ C₂ * ‖Φ (gamma0 t) - z₀‖ ^ 2 := hr2
        _ ≤ C₂ * (M₁ * ‖t‖ ^ 4) ^ 2 := by gcongr
        _ = C₂ * M₁ ^ 2 * ‖t‖ ^ 8 := by ring
    have hsplit : gamma0 t - Lj (LΦ (gamma0 t)) =
        (gamma0 t - Lj (Φ (gamma0 t) - z₀)) + Lj (Φ (gamma0 t) - z₀ - LΦ (gamma0 t)) := by
      simp [map_sub]
    rw [hsplit]
    have hnt1 := norm_add_le (gamma0 t - Lj (Φ (gamma0 t) - z₀)) (Lj (Φ (gamma0 t) - z₀ - LΦ (gamma0 t)))
    have hnt2 := Lj.le_opNorm (Φ (gamma0 t) - z₀ - LΦ (gamma0 t))
    have hnt3 : ‖Lj‖ * ‖Φ (gamma0 t) - z₀ - LΦ (gamma0 t)‖ ≤ ‖Lj‖ * (4 * C₁ * ‖t‖ ^ 8) :=
      mul_le_mul_of_nonneg_left hr1' (norm_nonneg Lj)
    have hkdef : C₂ * M₁ ^ 2 * ‖t‖ ^ 8 + ‖Lj‖ * (4 * C₁ * ‖t‖ ^ 8) = K * ‖t‖ ^ 8 := by
      dsimp only [K]; ring
    linarith
  -- Extract degree-4 and degree-5 coefficients of `gamma0 t - (Lj ∘ LΦ) (gamma0 t)` along `t : ℝ`.
  set A : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) := ContinuousLinearMap.id ℂ _ - Lj.comp LΦ
  set e₀ : Fin 4 → ℂ := Pi.single 0 1
  set e₁ : Fin 4 → ℂ := Pi.single 1 1
  set e₂ : Fin 4 → ℂ := Pi.single 2 1
  set e₃ : Fin 4 → ℂ := Pi.single 3 1
  set v₀ := A e₀; set v₁ := A e₁; set v₂ := A e₂; set v₃ := A e₃
  set Ctot : ℝ := ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + K
  have hlim4 : ∀ ε : ℝ, 0 < ε → ε < δ →
      ‖v₀ + (ε : ℂ) • v₁‖ ≤ Ctot * ε ^ 3 := by
    intro ε hε hεδ
    have hε1 : ε ≤ 1 := by
      have : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hdecomp : gamma0 (ε : ℂ) =
        ((ε : ℂ) ^ 4) • (e₀ + (ε : ℂ) • e₁) +
          (((ε : ℂ) ^ 7) • e₁ + (((ε : ℂ) ^ 12) • e₂ + ((ε : ℂ) ^ 13) • e₃)) := by
      ext i
      fin_cases i <;> dsimp [gamma0, e₀, e₁, e₂, e₃] <;> simp <;> try ring
    have hnε1 : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    have hnε : ∀ m : ℕ, ‖(ε : ℂ) ^ m‖ = ε ^ m := fun m => by rw [norm_pow, hnε1]
    have hAg : ‖A (gamma0 (ε : ℂ))‖ ≤ K * ε ^ 8 := by
      have hm := hmain (ε : ℂ) (by rwa [hnε1])
      rwa [hnε1] at hm
    set mainT : Fin 4 → ℂ := ((ε : ℂ) ^ 4) • (v₀ + (ε : ℂ) • v₁)
    set tailT : Fin 4 → ℂ := ((ε : ℂ) ^ 7) • v₁ + (((ε : ℂ) ^ 12) • v₂ + ((ε : ℂ) ^ 13) • v₃)
    have hmap : A (gamma0 (ε : ℂ)) = mainT + tailT := by
      rw [hdecomp]; simp only [map_add, map_smul, mainT, tailT, v₀, v₁, v₂, v₃]
    have htail : ‖tailT‖ ≤ (‖v₁‖ + ‖v₂‖ + ‖v₃‖) * ε ^ 7 := by
      have h1 : ‖tailT‖ ≤ ε ^ 7 * ‖v₁‖ + (ε ^ 12 * ‖v₂‖ + ε ^ 13 * ‖v₃‖) := by
        have ha := norm_add_le (((ε : ℂ) ^ 7) • v₁) (((ε : ℂ) ^ 12) • v₂ + ((ε : ℂ) ^ 13) • v₃)
        have hb := norm_add_le (((ε : ℂ) ^ 12) • v₂) (((ε : ℂ) ^ 13) • v₃)
        rw [norm_smul, hnε 7] at ha
        rw [norm_smul, norm_smul, hnε 12, hnε 13] at hb
        linarith
      have hb2 : ε ^ 12 * ‖v₂‖ ≤ ε ^ 7 * ‖v₂‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le hε1 (by omega)) (norm_nonneg v₂)
      have hb3 : ε ^ 13 * ‖v₃‖ ≤ ε ^ 7 * ‖v₃‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le hε1 (by omega)) (norm_nonneg v₃)
      linarith
    have htri : ε ^ 4 * ‖v₀ + (ε : ℂ) • v₁‖ ≤ ‖A (gamma0 (ε : ℂ))‖ + ‖tailT‖ := by
      have hn := norm_sub_le (mainT + tailT) tailT
      rw [add_sub_cancel_right, ← hmap] at hn
      have hm4 : ‖mainT‖ = ε ^ 4 * ‖v₀ + (ε : ℂ) • v₁‖ := by
        rw [norm_smul, hnε 4]
      rw [← hm4]; exact hn
    have hKnn : 0 ≤ K := by dsimp only [K]; positivity
    have hK8 : K * ε ^ 8 ≤ K * ε ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 (by omega)) hKnn
    have hmul : ε ^ 4 * ‖v₀ + (ε : ℂ) • v₁‖ ≤ ε ^ 4 * (Ctot * ε ^ 3) :=
      calc ε ^ 4 * ‖v₀ + (ε : ℂ) • v₁‖
          ≤ ‖A (gamma0 (ε : ℂ))‖ + ‖tailT‖ := htri
        _ ≤ K * ε ^ 7 + (‖v₁‖ + ‖v₂‖ + ‖v₃‖) * ε ^ 7 := add_le_add (hAg.trans hK8) htail
        _ = ε ^ 4 * (Ctot * ε ^ 3) := by dsimp only [Ctot]; ring
    exact le_of_mul_le_mul_left hmul (pow_pos hε 4)
  rcases both_zero_of_cubic_bound hδ hlim4 with ⟨hAe0, hAe1⟩
  exact not_rank_one_factor_e0_e1 hdim Lj (LΦ e₀) (LΦ e₁)
    (sub_eq_zero.mp hAe0).symm (sub_eq_zero.mp hAe1).symm

/-- Every nonempty `RegChart curveSpace` has `dim = 1`. -/
private lemma regChart_dim_eq_one (r : RegChart curveSpace)
    {z : Fin r.dim → ℂ} (hz : z ∈ r.target) : r.dim = 1 :=
  regChart_dim_eq_one_of_mem_ne_zero r (r.inv_mapsTo hz)
    (fun h => zero_not_mem_regChart r (h ▸ r.inv_mapsTo hz))

/-- Explicit regular chart on the punctured finite plane `ℂ \ {0} ⊂ X0`. -/
noncomputable def puncRegChart : RegChart curveSpace where
  dim := 1
  source := {(OnePoint.infty : X0), ((0 : ℂ) : X0)}ᶜ
  target := {v : Fin 1 → ℂ | v 0 ≠ 0}
  isOpen_source := (Set.toFinite _).isClosed.isOpen_compl
  isOpen_target := isOpen_ne.preimage (continuous_apply 0)
  toFun := OnePoint.rec 0 (fun t : ℂ => fun _ : Fin 1 => t)
  invFun v := ((v 0 : ℂ) : X0)
  mapsTo x hx := by
    induction x using OnePoint.rec with
    | infty => exact (hx (by simp)).elim
    | coe t =>
      have ht : t ≠ 0 := fun h => hx (by simp [h])
      exact ht
  inv_mapsTo v (hv : v 0 ≠ 0) := by
    simp [(OnePoint.infty_ne_coe _).symm, hv]
  left_inv x hx := by
    induction x using OnePoint.rec with
    | infty => exact (hx (by simp)).elim
    | coe t => rfl
  right_inv v _ := by ext i; rw [Subsingleton.elim i 0]; rfl
  continuousOn_toFun x hx := by
    induction x using OnePoint.rec with
    | infty => exact (hx (by simp)).elim
    | coe t =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
      exact (continuous_pi fun _ => continuous_id).continuousAt
  continuousOn_invFun := (OnePoint.continuous_coe.comp (continuous_apply 0)).continuousOn
  holomorphic_to_chart c hc := by
    rcases hc with rfl | rfl
    · intro v _
      have : (chart0.toFun ∘ fun w : Fin 1 → ℂ => ((w 0 : ℂ) : X0)) = fun w => gamma0 (w 0) := rfl
      rw [this]
      exact (differentiable_gamma0.comp (differentiable_apply 0) v).differentiableWithinAt
    · rintro v ⟨x, ⟨hxs, _⟩, rfl⟩
      induction x using OnePoint.rec with
      | infty => exact (hxs (by simp)).elim
      | coe t =>
        have ht : t ≠ 0 := fun h => hxs (by simp [h])
        have hfn : (chartInf.toFun ∘ fun w : Fin 1 → ℂ => ((w 0 : ℂ) : X0)) =
            fun w => gammaInf (w 0)⁻¹ := rfl
        rw [hfn]
        set v0 : Fin 1 → ℂ := fun _ => t
        have ha0 : DifferentiableAt ℂ (fun w : Fin 1 → ℂ => w 0) v0 :=
          differentiableAt_apply 0 v0
        exact ((differentiable_gammaInf t⁻¹).comp v0 (ha0.inv ht)).differentiableWithinAt
  holomorphic_from_chart c hc := by
    rcases hc with rfl | rfl
    · rintro _ ⟨x, ⟨hxs, _⟩, rfl⟩
      cases x with
      | none => exact (hxs (Or.inl rfl)).elim
      | some t =>
        have ht : t ≠ 0 := fun h => hxs (Or.inr (by rw [h]; rfl))
        let Φ0 : (Fin 4 → ℂ) → (Fin 1 → ℂ) := fun u _ => u 3 * (u 2)⁻¹
        refine ⟨{u : Fin 4 → ℂ | u 2 ≠ 0}, isOpen_ne.preimage (continuous_apply (2 : Fin 4)),
          show gamma0 t 2 ≠ 0 from pow_ne_zero 12 ht, Φ0, ?_, ?_⟩
        · intro (u : Fin 4 → ℂ) hu
          have hu2 : u 2 ≠ 0 := hu
          have ha : ∀ k : Fin 4, DifferentiableAt ℂ (fun w : Fin 4 → ℂ => w k) u :=
            fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).differentiableAt
          exact DifferentiableAt.differentiableWithinAt
            (differentiableAt_pi.mpr fun _ => (ha 3).mul ((ha 2).inv hu2))
        · rintro _ ⟨⟨y, ⟨hys, _⟩, rfl⟩, _⟩
          cases y with
          | none => exact (hys (Or.inl rfl)).elim
          | some w =>
            have hw : w ≠ 0 := fun h => hys (Or.inr (by rw [h]; rfl))
            ext i
            change gamma0Inv (gamma0 w) = w ^ 13 * (w ^ 12)⁻¹
            rw [gamma0Inv_gamma0]; field_simp [hw]
    · rintro _ ⟨x, ⟨hxs, _⟩, rfl⟩
      cases x with
      | none => exact (hxs (Or.inl rfl)).elim
      | some t =>
        have ht : t ≠ 0 := fun h => hxs (Or.inr (by rw [h]; rfl))
        let ΦI : (Fin 4 → ℂ) → (Fin 1 → ℂ) := fun v _ => (v 3)⁻¹
        refine ⟨{v : Fin 4 → ℂ | v 3 ≠ 0}, isOpen_ne.preimage (continuous_apply (3 : Fin 4)),
          show gammaInf t⁻¹ 3 ≠ 0 from inv_ne_zero ht, ΦI, ?_, ?_⟩
        · intro (v : Fin 4 → ℂ) hv
          have hv3 : v 3 ≠ 0 := hv
          have ha3 : DifferentiableAt ℂ (fun w : Fin 4 → ℂ => w 3) v :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3).differentiableAt
          exact DifferentiableAt.differentiableWithinAt
            (differentiableAt_pi.mpr fun _ => ha3.inv hv3)
        · rintro _ ⟨⟨y, ⟨hys, _⟩, rfl⟩, _⟩
          cases y with
          | none => exact (hys (Or.inl rfl)).elim
          | some w =>
            have hwi : w⁻¹ ≠ 0 := inv_ne_zero (fun h => hys (Or.inr (by rw [h]; rfl)))
            ext i
            have hinv_eq : invToX0 w⁻¹ = (((w⁻¹)⁻¹ : ℂ) : X0) := if_neg hwi
            let recFn : X0 → (Fin 1 → ℂ) := OnePoint.rec 0 (fun z : ℂ => fun _ : Fin 1 => z)
            change recFn (invToX0 w⁻¹) i = (w⁻¹)⁻¹
            rw [hinv_eq]; rfl

/-! ### Section 3: Explicit computation of `rawDbar` and Dolbeault exactness -/

private lemma integral_exp_two_I :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
  have hderiv : ∀ θ : ℝ, HasDerivAt
      (fun s : ℝ => ((2 : ℂ) * Complex.I)⁻¹ * Complex.exp ((2 : ℂ) * (s : ℂ) * Complex.I))
      (Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I)) θ := by
    intro θ
    have h1 : HasDerivAt (fun s : ℝ => (2 : ℂ) * (s : ℂ) * Complex.I)
        ((2 : ℂ) * Complex.I) θ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((2 : ℂ) * Complex.I)
    have h2 := (h1.cexp).const_mul ((2 : ℂ) * Complex.I)⁻¹
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hcancel : ((2 : ℂ) * Complex.I)⁻¹ * (Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)) = Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    exact hcancel ▸ h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    ((by continuity : Continuous fun θ : ℝ =>
      Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _)]
  have hper : Complex.exp ((2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp 0 := by
    rw [Complex.exp_zero]
    have : (2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (2 : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hper' : Complex.exp ((2 : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) * Complex.I) = 1 := by
    rw [hper, Complex.exp_zero]
  have h0' : Complex.exp ((2 : ℂ) * (((0 : ℝ) : ℂ)) * Complex.I) = 1 := by simp
  rw [hper', h0', sub_self]

/-- For any `ℝ`-linear map `L : V →L[ℝ] ℂ`, averaging `e^{iθ} L(e^{iθ} v)` over `[0, 2π]`
gives the `(0, 1)`-part `2⁻¹ * (L v + i * L (i • v))`. -/
private lemma avg_exp_I_apply {d : ℕ} (L : (Fin d → ℂ) →L[ℝ] ℂ) (v : Fin d → ℂ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((θ : ℂ) * Complex.I) * L (Complex.exp ((θ : ℂ) * Complex.I) • v)) =
      (2 : ℂ)⁻¹ * (L v + Complex.I * L (Complex.I • v)) := by
  set a : ℂ := (2 : ℂ)⁻¹ * (L v - Complex.I * L (Complex.I • v))
  set b : ℂ := (2 : ℂ)⁻¹ * (L v + Complex.I * L (Complex.I • v))
  have hlin : ∀ θ : ℝ,
      Complex.exp ((θ : ℂ) * Complex.I) * L (Complex.exp ((θ : ℂ) * Complex.I) • v) =
        Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) * a + b := by
    intro θ
    set c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
      have : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      conv_lhs => rw [this]
      rw [add_smul, mul_smul]
      rfl
    have hL : L (c • v) = (c.re : ℂ) * L v + (c.im : ℂ) * L (Complex.I • v) := by
      rw [hc, map_add, L.map_smul, L.map_smul]
      simp [Complex.real_smul]
    have hcsq : Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) = c ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hconj : c * ((c.re : ℂ) - (c.im : ℂ) * Complex.I) = 1 := by
      have h1 : (c.re : ℂ) - (c.im : ℂ) * Complex.I = starRingEnd ℂ c := by
        simp [Complex.ext_iff]
      have h2 : starRingEnd ℂ c = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]; congr 1; simp
      rw [h1, h2, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcre : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    rw [hL, hcsq]
    simp only [a, b]
    calc c * ((c.re : ℂ) * L v + (c.im : ℂ) * L (Complex.I • v))
        = c * ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
            ((2 : ℂ)⁻¹ * (L v - Complex.I * L (Complex.I • v))) +
          c * ((c.re : ℂ) - (c.im : ℂ) * Complex.I) *
            ((2 : ℂ)⁻¹ * (L v + Complex.I * L (Complex.I • v))) := by
          ring_nf; norm_num
      _ = c ^ 2 * ((2 : ℂ)⁻¹ * (L v - Complex.I * L (Complex.I • v))) +
            (2 : ℂ)⁻¹ * (L v + Complex.I * L (Complex.I • v)) := by
          rw [← hcre, hconj]; ring
  simp_rw [hlin]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) * a)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun _ : ℝ => b) MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
    integral_exp_two_I, zero_mul, zero_add, intervalIntegral.integral_const]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hpi]

/-- Explicit formula for `rawDbar` on `(0, 0)`-forms. -/
private lemma rawDbar_zero_zero {d : ℕ} (α : CForm d 0) (x : Fin d → ℂ)
    (v : Fin 1 → (Fin d → ℂ)) :
    rawDbar (p := 0) (q := 0) α x v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun u => α u Fin.elim0) x (v 0) +
        Complex.I * fderiv ℝ (fun u => α u Fin.elim0) x (Complex.I • v 0)) := by
  have hα : α = fun u => ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
      (α u Fin.elim0) := by
    ext u w
    change α u w = α u Fin.elim0
    congr 1
    exact Subsingleton.elim w Fin.elim0
  have hext : ∀ w : Fin 1 → (Fin d → ℂ),
      extDeriv α x w = fderiv ℝ (fun u => α u Fin.elim0) x (w 0) := by
    intro w
    conv_lhs => rw [hα]
    rw [extDeriv_constOfIsEmpty]
    simp
  unfold rawDbar
  have hsimp : ∀ θ : ℝ,
      Complex.exp (-(((0 : ℕ) : ℤ) - ((0 + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
    intro θ; congr 1; push_cast; ring
  have hbody : ∀ θ : ℝ,
      Complex.exp (-((((0 : ℕ) : ℤ) - ((0 + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
        extDeriv α x (fun i => Complex.exp ((θ : ℂ) * Complex.I) • v i) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (fderiv ℝ (fun u => α u Fin.elim0) x) (Complex.exp ((θ : ℂ) * Complex.I) • v 0) := by
    intro θ
    rw [hext]
    congr 2; push_cast; ring
  simp_rw [hbody]
  exact avg_exp_I_apply (fderiv ℝ (fun u => α u Fin.elim0) x) (v 0)

/-- `rawDbar` vanishes on any `(0, 1)`-form in dimension `d = 1` (since `⋀^{0, 2} (ℂ¹)* = 0`). -/
private lemma rawDbar_zero_one_dim_one {d : ℕ} (hd : d = 1) (α : CForm d 1)
    (x : Fin d → ℂ) (hα : DifferentiableAt ℝ α x)
    (hbi : ∀ᶠ u in 𝓝 x, IsBidegree 0 1 (α u))
    (v : Fin 2 → (Fin d → ℂ)) :
    rawDbar (p := 0) (q := 1) α x v = 0 := by
  subst hd
  set e : Fin 1 → ℂ := fun _ => 1
  set f : (Fin 1 → ℂ) → ℂ := fun u => α u (fun _ => e)
  have hval : ∀ w : Fin 1 → (Fin 1 → ℂ),
      (fun u => α u w) =ᶠ[𝓝 x] fun u => starRingEnd ℂ (w 0 0) * f u := by
    intro w
    filter_upwards [hbi] with u hu
    have hw : w = fun _ => (w 0 0) • e := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [e]
    conv_lhs => rw [hw]
    simpa [f] using hu (w 0 0) (fun _ => e)
  have hbody : ∀ θ : ℝ,
      Complex.exp (-((((0 : ℕ) : ℤ) - ((1 + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
        extDeriv α x (fun i => Complex.exp ((θ : ℂ) * Complex.I) • v i) =
      starRingEnd ℂ (v 1 0) *
        (Complex.exp ((θ : ℂ) * Complex.I) *
          fderiv ℝ f x (Complex.exp ((θ : ℂ) * Complex.I) • v 0)) -
      starRingEnd ℂ (v 0 0) *
        (Complex.exp ((θ : ℂ) * Complex.I) *
          fderiv ℝ f x (Complex.exp ((θ : ℂ) * Complex.I) • v 1)) := by
    intro θ
    set c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    rw [extDeriv_apply hα, Fin.sum_univ_two]
    have hr0 : (Fin.removeNth (0 : Fin 2) fun i => c • v i) = fun _ => c • v 1 := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    have hr1 : (Fin.removeNth (1 : Fin 2) fun i => c • v i) = fun _ => c • v 0 := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    rw [hr0, hr1]
    have hdf : DifferentiableAt ℝ f x :=
      DifferentiableAt.comp (g := ContinuousAlternatingMap.apply ℝ (Fin 1 → ℂ) ℂ (fun _ => e))
        (f := α) x (ContinuousLinearMap.differentiableAt _) hα
    have hfd1 : fderiv ℝ (fun u => α u (fun _ => c • v 1)) x =
        starRingEnd ℂ (c * v 1 0) • fderiv ℝ f x := by
      rw [Filter.EventuallyEq.fderiv_eq (hval (fun _ => c • v 1))]
      simpa using fderiv_const_mul hdf (starRingEnd ℂ (c * v 1 0))
    have hfd0 : fderiv ℝ (fun u => α u (fun _ => c • v 0)) x =
        starRingEnd ℂ (c * v 0 0) • fderiv ℝ f x := by
      rw [Filter.EventuallyEq.fderiv_eq (hval (fun _ => c • v 0))]
      simpa using fderiv_const_mul hdf (starRingEnd ℂ (c * v 0 0))
    rw [hfd1, hfd0]
    have hexp2 : Complex.exp (-((((0 : ℕ) : ℤ) - ((1 + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        c * c := by
      simp only [c, ← Complex.exp_add]; congr 1; push_cast; ring
    have hcc : c * starRingEnd ℂ c = 1 := by
      have : starRingEnd ℂ c = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]; congr 1; simp
      rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hexp2]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    calc c * c * (starRingEnd ℂ c * starRingEnd ℂ (v 1 0) * fderiv ℝ f x (c • v 0) +
          -(starRingEnd ℂ c * starRingEnd ℂ (v 0 0) * fderiv ℝ f x (c • v 1)))
        = (c * starRingEnd ℂ c) *
            (starRingEnd ℂ (v 1 0) * (c * fderiv ℝ f x (c • v 0)) -
             starRingEnd ℂ (v 0 0) * (c * fderiv ℝ f x (c • v 1))) := by ring
      _ = _ := by rw [hcc, one_mul]
  unfold rawDbar
  simp_rw [hbody]
  set g0 : ℝ → ℂ := fun θ =>
    Complex.exp ((θ : ℂ) * Complex.I) *
      fderiv ℝ f x (Complex.exp ((θ : ℂ) * Complex.I) • v 0)
  set g1 : ℝ → ℂ := fun θ =>
    Complex.exp ((θ : ℂ) * Complex.I) *
      fderiv ℝ f x (Complex.exp ((θ : ℂ) * Complex.I) • v 1)
  have hi0 : IntervalIntegrable (fun θ => starRingEnd ℂ (v 1 0) * g0 θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ => starRingEnd ℂ (v 0 0) * g1 θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have ha0 := avg_exp_I_apply (fderiv ℝ f x) (v 0)
  have ha1 := avg_exp_I_apply (fderiv ℝ f x) (v 1)
  have hanti : ∀ w : Fin 1 → ℂ,
      (2 : ℂ)⁻¹ * (fderiv ℝ f x w + Complex.I * fderiv ℝ f x (Complex.I • w)) =
        starRingEnd ℂ (w 0) *
          ((2 : ℂ)⁻¹ * (fderiv ℝ f x e + Complex.I * fderiv ℝ f x (Complex.I • e))) := by
    intro w
    set L := fderiv ℝ f x
    have hw : w = (w 0).re • e + (w 0).im • (Complex.I • e) := by
      ext j; rw [Subsingleton.elim j 0]
      apply Complex.ext <;> simp [e]
    have hIw : Complex.I • w = (-(w 0).im) • e + (w 0).re • (Complex.I • e) := by
      ext j; rw [Subsingleton.elim j 0]
      apply Complex.ext <;> simp [e]
    have hLw : L w = ((w 0).re : ℂ) * L e + ((w 0).im : ℂ) * L (Complex.I • e) := by
      conv_lhs => rw [hw]
      simp [map_add, L.map_smul, Complex.real_smul]
    have hLIw : L (Complex.I • w) =
        (-((w 0).im : ℂ)) * L e + ((w 0).re : ℂ) * L (Complex.I • e) := by
      conv_lhs => rw [hIw]
      simp [map_add, L.map_smul, Complex.real_smul]
    have hconj : starRingEnd ℂ (w 0) = ((w 0).re : ℂ) - ((w 0).im : ℂ) * Complex.I := by
      simp [Complex.ext_iff]
    rw [hLw, hLIw, hconj]
    ring_nf; norm_num
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (starRingEnd ℂ (v 1 0) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g0 θ) -
         starRingEnd ℂ (v 0 0) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g1 θ))
      = starRingEnd ℂ (v 1 0) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g0 θ) -
        starRingEnd ℂ (v 0 0) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g1 θ) := by
        ring
    _ = _ := by rw [ha0, ha1, hanti (v 0), hanti (v 1)]; ring

/-- `IsKingDolbeaultForm` is closed under `0`, `+`, and `ℂ`-scalar multiplication. -/
private lemma isKingDolbeaultForm_zero {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (p q : ℕ) :
    IsKingDolbeaultForm S p q 0 := by
  refine ⟨fun _ _ _ => rfl, fun c hc x hx =>
    ⟨c.ambient, c.isAnalytic.1, c.isAnalytic.2.1 (c.mapsTo hx), subset_rfl,
      0, contDiffOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by ext; simp [formPullback]⟩⟩

private lemma isKingDolbeaultForm_add {X : Type u} [TopologicalSpace X]
    {S : ReducedComplexSpace X} {p q : ℕ} {η₁ η₂ : RegFormRaw S (p + q)}
    (h₁ : IsKingDolbeaultForm S p q η₁) (h₂ : IsKingDolbeaultForm S p q η₂) :
    IsKingDolbeaultForm S p q (η₁ + η₂) := by
  refine ⟨fun r z hz => by simp [h₁.1 r z hz, h₂.1 r z hz], fun c hc x hx => ?_⟩
  rcases h₁.2 c hc x hx with ⟨W₁, hW₁, hx₁, hsub₁, α₁, hα₁, hbi₁, heq₁⟩
  rcases h₂.2 c hc x hx with ⟨W₂, hW₂, hx₂, _, α₂, hα₂, hbi₂, heq₂⟩
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hx₁, hx₂⟩, inter_subset_left.trans hsub₁, α₁ + α₂,
    (hα₁.mono inter_subset_left).add (hα₂.mono inter_subset_right),
    fun u hu c' v => by
      simp [hbi₁ u hu.1 c' v, hbi₂ u hu.2 c' v, mul_add],
    fun r y hy hyW => by
      ext v
      simp [heq₁ r y hy hyW.1, heq₂ r y hy hyW.2, formPullback]⟩

private lemma isKingDolbeaultForm_smul {X : Type u} [TopologicalSpace X]
    {S : ReducedComplexSpace X} {p q : ℕ} (a : ℂ) {η : RegFormRaw S (p + q)}
    (h : IsKingDolbeaultForm S p q η) :
    IsKingDolbeaultForm S p q (a • η) := by
  refine ⟨fun r z hz => by ext v; simp [h.1 r z hz], fun c hc x hx => ?_⟩
  rcases h.2 c hc x hx with ⟨W, hW, hxW, hsub, α, hα, hbi, heq⟩
  refine ⟨W, hW, hxW, hsub, a • α, contDiffOn_const.smul hα,
    fun u hu c' v => by simp [hbi u hu c' v]; ring,
    fun r y hy hyW => by ext v; simp [heq r y hy hyW, formPullback]⟩

private lemma isKingDolbeaultForm_zero_differentiableAt {X : Type u} [TopologicalSpace X]
    {S : ReducedComplexSpace X} {β : RegFormRaw S 0} (hβ : IsKingDolbeaultForm S 0 0 β)
    (r : RegChart S) {z : Fin r.dim → ℂ} (hz : z ∈ r.target) :
    DifferentiableAt ℝ (fun u => β r u Fin.elim0) z := by
  set y : X := r.invFun z
  have hyr : y ∈ r.source := r.inv_mapsTo hz
  rcases S.cover y with ⟨c, hc, hyc⟩
  rcases hβ.2 c hc y hyc with ⟨W, hW, hyW, _, α, hα, _, heq⟩
  set Ω : Set (Fin r.dim → ℂ) := r.toFun '' (r.source ∩ c.source)
  have hΩ : IsOpen Ω := regChart_image_isOpen r c.isOpen_source
  have hzΩ : z ∈ Ω := ⟨y, ⟨hyr, hyc⟩, r.right_inv z hz⟩
  have hj : DifferentiableOn ℂ (c.toFun ∘ r.invFun) Ω := r.holomorphic_to_chart c hc
  have hjz : DifferentiableAt ℂ (c.toFun ∘ r.invFun) z := hj.differentiableAt (hΩ.mem_nhds hzΩ)
  have hpre : (c.toFun ∘ r.invFun) ⁻¹' W ∈ 𝓝 z :=
    hjz.continuousAt.preimage_mem_nhds (hW.mem_nhds hyW)
  have hloc : (fun u => β r u Fin.elim0) =ᶠ[𝓝 z]
      fun u => α ((c.toFun ∘ r.invFun) u) Fin.elim0 := by
    filter_upwards [hΩ.mem_nhds hzΩ, hpre] with u hu huW
    rcases hu with ⟨y', ⟨hy'r, hy'c⟩, rfl⟩
    have hy'W : c.toFun y' ∈ W := by
      simpa [Function.comp_apply, r.left_inv y' hy'r] using huW
    rw [heq r y' ⟨hy'r, hy'c⟩ hy'W]
    change α _ _ = α _ Fin.elim0
    congr 1
    funext i; exact Fin.elim0 i
  have hαz : DifferentiableAt ℝ (fun w => α w Fin.elim0) ((c.toFun ∘ r.invFun) z) :=
    ((ContinuousAlternatingMap.apply ℝ (Fin c.dim → ℂ) ℂ Fin.elim0).differentiableAt.comp _
      ((hα.contDiffAt (hW.mem_nhds (by simpa [y] using hyW))).differentiableAt (by simp)) : DifferentiableAt ℝ (_ ∘ α) _)
  exact ((hαz.comp z (hjz.restrictScalars ℝ) : DifferentiableAt ℝ ((fun w => α w Fin.elim0) ∘ (c.toFun ∘ r.invFun)) z)).congr_of_eventuallyEq hloc

private lemma mem_dolbeaultExact_zero_one_iff {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (ξ : RegFormEval S (0 + 1)) :
    ξ ∈ dolbeaultExact S 0 1 ↔ ∃ η, IsDolbeaultExact S 0 1 η ∧ regFormEval η = ξ := by
  refine ⟨fun h => ?_, fun ⟨η, hη, hξ⟩ => hξ ▸ Submodule.subset_span ⟨η, hη, rfl⟩⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · rintro _ ⟨η, hη, rfl⟩; exact ⟨η, hη, rfl⟩
  · exact ⟨0, ⟨0, isKingDolbeaultForm_zero S 0 0, fun _ _ _ => rfl, fun r z _ v => by
      simp [rawDbar_zero_zero]⟩, rfl⟩
  · rintro _ _ _ _ ⟨η₁, ⟨β₁, hβ₁, ho₁, hi₁⟩, rfl⟩ ⟨η₂, ⟨β₂, hβ₂, ho₂, hi₂⟩, rfl⟩
    refine ⟨η₁ + η₂, ⟨β₁ + β₂, isKingDolbeaultForm_add hβ₁ hβ₂,
      fun r z hz => by simp [ho₁ r z hz, ho₂ r z hz], fun r z hz v => ?_⟩, rfl⟩
    have hd₁ := isKingDolbeaultForm_zero_differentiableAt hβ₁ r hz
    have hd₂ := isKingDolbeaultForm_zero_differentiableAt hβ₂ r hz
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, hi₁ r z hz v, hi₂ r z hz v,
      rawDbar_zero_zero]
    change _ = (2 : ℂ)⁻¹ *
      (fderiv ℝ ((fun u => β₁ r u Fin.elim0) + (fun u => β₂ r u Fin.elim0)) z (v 0) +
       Complex.I * fderiv ℝ ((fun u => β₁ r u Fin.elim0) + (fun u => β₂ r u Fin.elim0)) z
         (Complex.I • v 0))
    rw [fderiv_add hd₁ hd₂]
    simp only [add_apply]
    ring
  · rintro a _ _ ⟨η, ⟨β, hβ, ho, hi⟩, rfl⟩
    refine ⟨a • η, ⟨a • β, isKingDolbeaultForm_smul a hβ,
      fun r z hz => by ext v; simp [ho r z hz], fun r z hz v => ?_⟩, rfl⟩
    have hd := isKingDolbeaultForm_zero_differentiableAt hβ r hz
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      hi r z hz v, rawDbar_zero_zero]
    change _ = (2 : ℂ)⁻¹ *
      (fderiv ℝ (fun u => a * β r u Fin.elim0) z (v 0) +
       Complex.I * fderiv ℝ (fun u => a * β r u Fin.elim0) z (Complex.I • v 0))
    rw [fderiv_const_mul hd a]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Section 4: The infinite family of smooth `(0, 1)`-forms `η_n ∈ A^{0, 1}(X0)` -/

/-- Smooth cutoff `χ : ℝ → ℝ` equal to `1` on `{r | |r| ≤ 1/4}` and `0` on `{r | 1/2 ≤ |r|}`. -/
noncomputable def cutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth squared `ℓ²`-norm `∑ i, ((u i).re² + (u i).im²)` on `ℂ⁴`. -/
noncomputable def sqNorm4 (u : Fin 4 → ℂ) : ℝ :=
  ∑ i : Fin 4, ((u i).re ^ 2 + (u i).im ^ 2)

private lemma contDiff_sqNorm4 : ContDiff ℝ ∞ sqNorm4 := by
  unfold sqNorm4
  refine ContDiff.sum fun i _ => ?_
  have hre : ContDiff ℝ ∞ (fun u : Fin 4 → ℂ => (u i).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
  have him : ContDiff ℝ ∞ (fun u : Fin 4 → ℂ => (u i).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
  exact (hre.pow 2).add (him.pow 2)

private lemma cutoff_one_of_sqNorm_le {u : Fin 4 → ℂ} (h : sqNorm4 u ≤ 1 / 4) :
    cutoffBump (sqNorm4 u) = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  have hnn : 0 ≤ sqNorm4 u := Finset.sum_nonneg fun i _ => by positivity
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact h

private lemma cutoff_zero_of_sqNorm_ge {u : Fin 4 → ℂ} (h : 1 / 2 ≤ sqNorm4 u) :
    cutoffBump (sqNorm4 u) = 0 := by
  apply cutoffBump.zero_of_le_dist
  have hnn : 0 ≤ sqNorm4 u := Finset.sum_nonneg fun i _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact h

/-- The constant continuous alternating `(0, 1)`-form `d(conj u₁)` on `ℂ⁴`. -/
noncomputable def dConjU1 : (Fin 4 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 4 → ℂ) ℂ (0 : Fin 1)
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 1))

private lemma dConjU1_apply (v : Fin 1 → (Fin 4 → ℂ)) :
    dConjU1 v = starRingEnd ℂ (v 0 1) := rfl

/-- Ambient smooth `(0, 1)`-form `α_n(u) = χ(sqNorm4 u) * u₀^n * conj(u₀) * d(conj u₁)` on `ℂ⁴`. -/
noncomputable def alphaForm (n : ℕ) : CForm 4 1 :=
  fun u => (((cutoffBump (sqNorm4 u) : ℝ) : ℂ) * u 0 ^ n * starRingEnd ℂ (u 0)) • dConjU1

private lemma contDiff_alphaForm (n : ℕ) : ContDiff ℝ ∞ (alphaForm n) := by
  unfold alphaForm
  have hχ : ContDiff ℝ ∞ (fun u : Fin 4 → ℂ => ((cutoffBump (sqNorm4 u) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (cutoffBump.contDiff.comp contDiff_sqNorm4)
  have hu0 : ContDiff ℝ ∞ (fun u : Fin 4 → ℂ => u 0) := contDiff_apply ℝ ℂ 0
  have hconj : ContDiff ℝ ∞ (fun u : Fin 4 → ℂ => starRingEnd ℂ (u 0)) :=
    (Complex.conjCLE.contDiff).comp hu0
  exact ((hχ.mul (hu0.pow n)).mul hconj).smul contDiff_const

private lemma isBidegree_alphaForm (n : ℕ) (u : Fin 4 → ℂ) :
    IsBidegree 0 1 (alphaForm n u) := by
  intro c v
  simp only [alphaForm, ContinuousAlternatingMap.smul_apply, dConjU1_apply, Pi.smul_apply,
    smul_eq_mul, map_mul, pow_zero, pow_one, one_mul]
  ring

private lemma alphaForm_eq_zero_of_norm_u0_ge_one (n : ℕ) {u : Fin 4 → ℂ} (h : 1 ≤ ‖u 0‖) :
    alphaForm n u = 0 := by
  have hsq : 1 / 2 ≤ sqNorm4 u := by
    have h0 : ((u 0).re ^ 2 + (u 0).im ^ 2) ≤ sqNorm4 u :=
      Finset.single_le_sum (f := fun i : Fin 4 => (u i).re ^ 2 + (u i).im ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ 0)
    have hn : 1 ≤ (u 0).re ^ 2 + (u 0).im ^ 2 := by
      have hns : ‖u 0‖ ^ 2 = (u 0).re ^ 2 + (u 0).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith
    linarith
  rw [alphaForm, cutoff_zero_of_sqNorm_ge hsq]; ext v; simp

/-- Smoothness of `formPullback` for `1`-forms. -/
private lemma contDiffAt_formPullback_one {d₁ d₂ : ℕ}
    {Φ : (Fin d₁ → ℂ) → (Fin d₂ → ℂ)} {α : CForm d₂ 1} {x : Fin d₁ → ℂ}
    (hΦ : ContDiffAt ℝ ∞ Φ x) (hα : ContDiffAt ℝ ∞ α (Φ x)) :
    ContDiffAt ℝ ∞ (formPullback Φ α) x := by
  let iso₁ : ((Fin d₁ → ℂ) →L[ℝ] ℂ) ≃ₗᵢ[ℝ] ((Fin d₁ → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  let iso₂ : ((Fin d₂ → ℂ) →L[ℝ] ℂ) ≃ₗᵢ[ℝ] ((Fin d₂ → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  let compB := ContinuousLinearMap.compL ℝ (Fin d₁ → ℂ) (Fin d₂ → ℂ) ℂ
  have hfn : formPullback Φ α = fun u =>
      iso₁ ((compB (iso₂.symm (α (Φ u)))) (fderiv ℝ Φ u)) := by
    ext u w
    have hα_app : ∀ y : Fin d₂ → ℂ, (iso₂.symm (α (Φ u))) y = α (Φ u) (fun _ => y) := by
      intro y
      have h := congr_arg (fun θ => θ (fun _ => y)) (iso₂.apply_symm_apply (α (Φ u)))
      change (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d₂ → ℂ) ℂ (0 : Fin 1)
        (iso₂.symm (α (Φ u)))) (fun _ => y) = α (Φ u) (fun _ => y) at h
      simpa using h
    have hrhs : (iso₁ ((compB (iso₂.symm (α (Φ u)))) (fderiv ℝ Φ u))) w =
        (iso₂.symm (α (Φ u))) (fderiv ℝ Φ u (w 0)) := by
      change (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d₁ → ℂ) ℂ (0 : Fin 1)
        ((compB (iso₂.symm (α (Φ u)))) (fderiv ℝ Φ u))) w = _
      simp [compB]
    rw [hrhs, hα_app]
    dsimp [formPullback]
    congr 1; ext i; rw [Subsingleton.elim i 0]; rfl
  rw [hfn]
  have h1 : ContDiffAt ℝ ∞ (fun u => iso₂.symm (α (Φ u))) x :=
    iso₂.symm.contDiff.contDiffAt.comp x (hα.comp x hΦ)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ Φ) x := hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact iso₁.contDiff.contDiffAt.comp x
    (compB.isBoundedBilinearMap.contDiff.contDiffAt.comp x (h1.prodMk h2))

open Classical in
/-- Global restricted `(0, 1)`-form `η_n ∈ A^{0, 1}(X0)` induced by `alphaForm n`. -/
noncomputable def etaForm (n : ℕ) : RegFormRaw curveSpace (0 + 1) :=
  fun r z =>
    if z ∈ r.target then
      if r.invFun z = (OnePoint.infty : X0) then 0
      else formPullback (chart0.toFun ∘ r.invFun) (alphaForm n) z
    else 0

private lemma isKingDolbeault_etaForm (n : ℕ) :
    IsKingDolbeaultForm curveSpace 0 1 (etaForm n) := by
  refine ⟨fun r z hz => by simp [etaForm, hz], fun c hc x hx => ?_⟩
  rcases hc with rfl | rfl
  · refine ⟨univ, isOpen_univ, mem_univ _, subset_rfl, alphaForm n,
      (contDiff_alphaForm n).contDiffOn, fun u _ => isBidegree_alphaForm n u,
      fun r y ⟨hyr, hyc⟩ _ => ?_⟩
    have hz : r.toFun y ∈ r.target := r.mapsTo hyr
    have hne : r.invFun (r.toFun y) ≠ (OnePoint.infty : X0) := by
      rw [r.left_inv y hyr]; exact hyc
    simp [etaForm, hz, hne]
  · induction x using OnePoint.rec with
    | infty =>
      set W : Set (Fin 4 → ℂ) := {v | ‖v 3‖ < 1}
      have hW : IsOpen W := isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 4))) continuous_const
      have h0W : chartInf.toFun (OnePoint.infty : X0) ∈ W := by show ‖(0 : ℂ)‖ < 1; norm_num
      refine ⟨W, hW, h0W, subset_univ _, 0, contDiffOn_const,
        fun _ _ _ _ => by simp, fun r y ⟨hyr, hyc⟩ hyW => ?_⟩
      have hz : r.toFun y ∈ r.target := r.mapsTo hyr
      have hpull0 : formPullback (chartInf.toFun ∘ r.invFun) (0 : CForm chartInf.dim 1) (r.toFun y) = 0 := by
        ext; simp [formPullback]
      rw [hpull0]
      classical
      simp only [etaForm, hz, if_true]
      split_ifs with hinf
      · rfl
      · induction y using OnePoint.rec with
        | infty => exact (hinf (r.left_inv _ hyr)).elim
        | coe t =>
          have ht : t ≠ 0 := fun h => hyc (by simp [h])
          have htinv : ‖t⁻¹‖ < 1 := hyW
          have ht1 : 1 ≤ ‖t‖ := by
            rw [norm_inv] at htinv
            have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
            exact le_of_lt ((inv_lt_one₀ hpos).mp htinv)
          have hu0 : 1 ≤ ‖(chart0.toFun (r.invFun (r.toFun ((t : ℂ) : X0)))) (0 : Fin 4)‖ := by
            rw [r.left_inv _ hyr]
            change 1 ≤ ‖t ^ 4‖; rw [norm_pow]
            exact one_le_pow₀ ht1
          have haz : alphaForm n (chart0.toFun (r.invFun (r.toFun ((t : ℂ) : X0)))) = 0 :=
            alphaForm_eq_zero_of_norm_u0_ge_one n hu0
          ext w; change (alphaForm n (chart0.toFun (r.invFun (r.toFun ((t : ℂ) : X0))))) _ = 0; rw [haz]; rfl
    | coe t =>
      have ht : t ≠ 0 := fun h => hx (by simp [h])
      set W : Set (Fin 4 → ℂ) := {v | v 0 ≠ 0}
      have hW : IsOpen W := isOpen_ne.preimage (continuous_apply (0 : Fin 4))
      have hxW : chartInf.toFun ((t : ℂ) : X0) ∈ W := pow_ne_zero 13 (inv_ne_zero ht)
      set αInf : CForm 4 1 := formPullback transInf0 (alphaForm n)
      have htr_smooth : ContDiffOn ℝ ∞ transInf0 W := by
        refine contDiffOn_pi.mpr fun k => ?_
        have hproj : ∀ j : Fin 4, ContDiffOn ℝ ∞ (fun v : Fin 4 → ℂ => v j) W :=
          fun j => (contDiff_apply ℝ ℂ j).contDiffOn
        have hinv : ContDiffOn ℝ ∞ (fun v : Fin 4 → ℂ => (v 0)⁻¹) W :=
          (hproj 0).inv fun v hv => hv
        fin_cases k
        · exact (hproj 1).mul hinv
        · exact (hproj 2).mul hinv
        · exact (hproj 3).mul hinv
        · exact hinv
      have hαInf : ContDiffOn ℝ ∞ αInf W := fun v hv =>
        (contDiffAt_formPullback_one (htr_smooth.contDiffAt (hW.mem_nhds hv))
          (contDiff_alphaForm n).contDiffAt).contDiffWithinAt
      have hbiInf : ∀ v ∈ W, IsBidegree 0 1 (αInf v) := by
        intro v hv c w
        have hcd : DifferentiableAt ℂ transInf0 v :=
          diffOn_transInf0.differentiableAt (hW.mem_nhds hv)
        have hlin : fderiv ℝ transInf0 v = (fderiv ℂ transInf0 v).restrictScalars ℝ :=
          hcd.hasFDerivAt.restrictScalars ℝ |>.fderiv
        simp only [αInf, formPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, hlin]
        have hsmul : (⇑((fderiv ℂ transInf0 v).restrictScalars ℝ) ∘ fun i => c • w i) =
            c • fun i => (fderiv ℂ transInf0 v) (w i) := by
          ext i k; exact congr_fun ((fderiv ℂ transInf0 v).map_smul c (w i)) k
        rw [hsmul]; exact isBidegree_alphaForm n (transInf0 v) c _
      refine ⟨W, hW, hxW, subset_univ _, αInf, hαInf, hbiInf, fun r y ⟨hyr, hyc⟩ hyW => ?_⟩
      have hz : r.toFun y ∈ r.target := r.mapsTo hyr
      have hyne : y ≠ (OnePoint.infty : X0) := by
        intro hyi; subst hyi
        exact hyW (show gammaInf 0 0 = 0 by simp [gammaInf])
      have hinv_ne : r.invFun (r.toFun y) ≠ (OnePoint.infty : X0) := by rwa [r.left_inv y hyr]
      dsimp only [etaForm, αInf, formPullback]
      rw [if_pos hz, if_neg hinv_ne]
      set Ω : Set (Fin r.dim → ℂ) := r.toFun '' (r.source ∩ chartInf.source)
      have hΩ : IsOpen Ω := regChart_image_isOpen r chartInf.isOpen_source
      have hzΩ : r.toFun y ∈ Ω := ⟨y, ⟨hyr, hyc⟩, rfl⟩
      have hjInf : DifferentiableAt ℂ (chartInf.toFun ∘ r.invFun) (r.toFun y) :=
        (r.holomorphic_to_chart chartInf (Or.inr rfl)).differentiableAt (hΩ.mem_nhds hzΩ)
      have hyW' : (chartInf.toFun ∘ r.invFun) (r.toFun y) ∈ W := by
        change chartInf.toFun (r.invFun (r.toFun y)) ∈ W
        rwa [r.left_inv y hyr]
      have hpreW : (chartInf.toFun ∘ r.invFun) ⁻¹' W ∈ 𝓝 (r.toFun y) :=
        hjInf.continuousAt.preimage_mem_nhds (hW.mem_nhds hyW')
      have heq_fn : (chart0.toFun ∘ r.invFun) =ᶠ[𝓝 (r.toFun y)]
          transInf0 ∘ (chartInf.toFun ∘ r.invFun) := by
        filter_upwards [hΩ.mem_nhds hzΩ, hpreW] with u hu huW
        rcases hu with ⟨y', ⟨hy'r, hy'c⟩, rfl⟩
        change chartInf.toFun (r.invFun (r.toFun y')) ∈ W at huW
        rw [r.left_inv y' hy'r] at huW
        change chart0.toFun (r.invFun (r.toFun y')) =
          transInf0 (chartInf.toFun (r.invFun (r.toFun y')))
        rw [r.left_inv y' hy'r]
        induction y' using OnePoint.rec with
        | infty => exact (huW (show gammaInf 0 0 = 0 by simp [gammaInf])).elim
        | coe w =>
          have hw : w ≠ 0 := fun h => hy'c (by simp [h])
          change gamma0 w = transInf0 (gammaInf w⁻¹)
          simpa only [inv_inv] using (transInf0_gammaInf (inv_ne_zero hw)).symm
      have hval : (chart0.toFun ∘ r.invFun) (r.toFun y) =
          transInf0 ((chartInf.toFun ∘ r.invFun) (r.toFun y)) := heq_fn.eq_of_nhds
      have htr_d : DifferentiableAt ℝ transInf0 ((chartInf.toFun ∘ r.invFun) (r.toFun y)) :=
        (diffOn_transInf0.differentiableAt (hW.mem_nhds hyW')).restrictScalars ℝ
      have hfd_eq : fderiv ℝ (chart0.toFun ∘ r.invFun) (r.toFun y) =
          (fderiv ℝ transInf0 ((chartInf.toFun ∘ r.invFun) (r.toFun y))).comp
            (fderiv ℝ (chartInf.toFun ∘ r.invFun) (r.toFun y)) := by
        rw [heq_fn.fderiv_eq]
        exact fderiv_comp (r.toFun y) htr_d (hjInf.restrictScalars ℝ)
      ext w
      change alphaForm n ((chart0.toFun ∘ r.invFun) (r.toFun y))
          (fderiv ℝ (chart0.toFun ∘ r.invFun) (r.toFun y) ∘ w) = _
      rw [hval, hfd_eq]; rfl

private lemma contDiffOn_of_diffOn_dim_one {d : ℕ} (hd : d = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : (Fin d → ℂ) → E} {Ω : Set (Fin d → ℂ)} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) : ContDiffOn ℝ ∞ f Ω := by
  subst hd
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have hg : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' Ω) :=
    hf.comp e.symm.differentiableOn fun _ h => h
  have hgc : ContDiffOn ℝ ∞ (f ∘ e.symm) (e.symm ⁻¹' Ω) :=
    (hg.contDiffOn (n := ∞) (hΩ.preimage e.symm.continuous)).restrict_scalars ℝ
  have hec : ContDiffOn ℝ ∞ (e : (Fin 1 → ℂ) → ℂ) Ω :=
    (contDiff_apply ℝ ℂ (0 : Fin 1)).contDiffOn
  have hcomp : ContDiffOn ℝ ∞ ((f ∘ e.symm) ∘ e) Ω :=
    hgc.comp hec fun x hx => by change e.symm (e x) ∈ Ω; rwa [e.symm_apply_apply]
  exact hcomp.congr fun x _ => by simp

private lemma isDolbeaultClosed_etaForm (n : ℕ) :
    IsDolbeaultClosed curveSpace 0 1 (etaForm n) := by
  have hk := isKingDolbeault_etaForm n
  refine ⟨hk, fun r z hz v => ?_⟩
  have hdim : r.dim = 1 := regChart_dim_eq_one r hz
  set y : X0 := r.invFun z
  have hyr : y ∈ r.source := r.inv_mapsTo hz
  rcases curveSpace.cover y with ⟨c, hc, hyc⟩
  rcases hk.2 c hc y hyc with ⟨W, hW, hyW, _, α, hα, hbi, heq⟩
  set Ω : Set (Fin r.dim → ℂ) := r.toFun '' (r.source ∩ c.source)
  have hΩ : IsOpen Ω := regChart_image_isOpen r c.isOpen_source
  have hzΩ : z ∈ Ω := ⟨y, ⟨hyr, hyc⟩, r.right_inv z hz⟩
  have hj : DifferentiableOn ℂ (c.toFun ∘ r.invFun) Ω := r.holomorphic_to_chart c hc
  have hj_smooth : ContDiffOn ℝ ∞ (c.toFun ∘ r.invFun) Ω :=
    contDiffOn_of_diffOn_dim_one hdim hΩ hj
  have hjz : ContDiffAt ℝ ∞ (c.toFun ∘ r.invFun) z := hj_smooth.contDiffAt (hΩ.mem_nhds hzΩ)
  have hpre : (c.toFun ∘ r.invFun) ⁻¹' W ∈ 𝓝 z :=
    hjz.continuousAt.preimage_mem_nhds (hW.mem_nhds hyW)
  have hloc : etaForm n r =ᶠ[𝓝 z] formPullback (c.toFun ∘ r.invFun) α := by
    filter_upwards [hΩ.mem_nhds hzΩ, hpre] with u hu huW
    rcases hu with ⟨y', ⟨hy'r, hy'c⟩, rfl⟩
    exact heq r y' ⟨hy'r, hy'c⟩ (by simpa [Function.comp_apply, r.left_inv y' hy'r] using huW)
  have hdiff : DifferentiableAt ℝ (etaForm n r) z :=
    ((contDiffAt_formPullback_one hjz (hα.contDiffAt (hW.mem_nhds hyW))).differentiableAt
      (by simp)).congr_of_eventuallyEq hloc
  have hbi_loc : ∀ᶠ u in 𝓝 z, IsBidegree 0 1 (etaForm n r u) := by
    filter_upwards [hloc, hΩ.mem_nhds hzΩ, hpre] with u hlu hu huW a w
    rw [hlu]
    have hju : DifferentiableAt ℂ (c.toFun ∘ r.invFun) u := hj.differentiableAt (hΩ.mem_nhds hu)
    have hlin : fderiv ℝ (c.toFun ∘ r.invFun) u =
        (fderiv ℂ (c.toFun ∘ r.invFun) u).restrictScalars ℝ :=
      hju.hasFDerivAt.restrictScalars ℝ |>.fderiv
    simp only [formPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, hlin]
    have hsm : (⇑((fderiv ℂ (c.toFun ∘ r.invFun) u).restrictScalars ℝ) ∘ fun i => a • w i) =
        a • fun i => (fderiv ℂ (c.toFun ∘ r.invFun) u) (w i) := by
      ext i k; exact congr_fun ((fderiv ℂ (c.toFun ∘ r.invFun) u).map_smul a (w i)) k
    rw [hsm]; exact hbi _ huW a _
  exact rawDbar_zero_one_dim_one hdim (etaForm n r) z hdiff hbi_loc v

/-! ### Section 5: Wirtinger calculus & multivariate Faà di Bruno obstruction -/

/-- Holomorphic Wirtinger derivative `∂_t h = 2⁻¹ (dh(1) - i dh(i))` on `ℂ`. -/
noncomputable def dHol (h : ℂ → ℂ) (t : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ h t 1 - Complex.I * fderiv ℝ h t Complex.I)

/-- Antiholomorphic Wirtinger derivative `∂_{t̄} h = 2⁻¹ (dh(1) + i dh(i))` on `ℂ`. -/
noncomputable def dBar (h : ℂ → ℂ) (t : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ h t 1 + Complex.I * fderiv ℝ h t Complex.I)

/-- Holomorphic partial Wirtinger derivative `∂_{u_j} F` on `ℂ⁴`. -/
noncomputable def pHol (j : Fin 4) (F : (Fin 4 → ℂ) → ℂ) (u : Fin 4 → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ F u (Pi.single j 1) - Complex.I * fderiv ℝ F u (Pi.single j Complex.I))

/-- Antiholomorphic partial Wirtinger derivative `∂_{ū_j} F` on `ℂ⁴`. -/
noncomputable def pBar (j : Fin 4) (F : (Fin 4 → ℂ) → ℂ) (u : Fin 4 → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ F u (Pi.single j 1) + Complex.I * fderiv ℝ F u (Pi.single j Complex.I))

private lemma contDiffOn_dHol {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) : ContDiffOn ℝ ∞ (dHol h) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ h) U := fun t ht =>
    ((hh.contDiffAt (hU.mem_nhds ht)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have h1 : ContDiffOn ℝ ∞ (fun t => fderiv ℝ h t 1) U :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have hI : ContDiffOn ℝ ∞ (fun t => fderiv ℝ h t Complex.I) U :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

private lemma contDiffOn_dBar {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) : ContDiffOn ℝ ∞ (dBar h) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ h) U := fun t ht =>
    ((hh.contDiffAt (hU.mem_nhds ht)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have h1 : ContDiffOn ℝ ∞ (fun t => fderiv ℝ h t 1) U :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have hI : ContDiffOn ℝ ∞ (fun t => fderiv ℝ h t Complex.I) U :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
  exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))

private lemma contDiffOn_pHol (j : Fin 4) {F : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) : ContDiffOn ℝ ∞ (pHol j F) W := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) W := fun u hu =>
    ((hF.contDiffAt (hW.mem_nhds hu)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have h1 : ContDiffOn ℝ ∞ (fun u => fderiv ℝ F u (Pi.single j 1)) W :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℂ) : Fin 4 → ℂ)).contDiff.comp_contDiffOn hfd
  have hI : ContDiffOn ℝ ∞ (fun u => fderiv ℝ F u (Pi.single j Complex.I)) W :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single j Complex.I : Fin 4 → ℂ)).contDiff.comp_contDiffOn hfd
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

private lemma contDiffOn_pBar (j : Fin 4) {F : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) : ContDiffOn ℝ ∞ (pBar j F) W := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) W := fun u hu =>
    ((hF.contDiffAt (hW.mem_nhds hu)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have h1 : ContDiffOn ℝ ∞ (fun u => fderiv ℝ F u (Pi.single j 1)) W :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℂ) : Fin 4 → ℂ)).contDiff.comp_contDiffOn hfd
  have hI : ContDiffOn ℝ ∞ (fun u => fderiv ℝ F u (Pi.single j Complex.I)) W :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single j Complex.I : Fin 4 → ℂ)).contDiff.comp_contDiffOn hfd
  exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))

private lemma dHol_congr {h₁ h₂ : ℂ → ℂ} {t : ℂ} (h : h₁ =ᶠ[𝓝 t] h₂) :
    dHol h₁ t = dHol h₂ t := by
  simp [dHol, h.fderiv_eq]

private lemma dBar_congr {h₁ h₂ : ℂ → ℂ} {t : ℂ} (h : h₁ =ᶠ[𝓝 t] h₂) :
    dBar h₁ t = dBar h₂ t := by
  simp [dBar, h.fderiv_eq]

private lemma dHol_add {h₁ h₂ : ℂ → ℂ} {t : ℂ}
    (d₁ : DifferentiableAt ℝ h₁ t) (d₂ : DifferentiableAt ℝ h₂ t) :
    dHol (fun w => h₁ w + h₂ w) t = dHol h₁ t + dHol h₂ t := by
  unfold dHol
  change (2 : ℂ)⁻¹ * (fderiv ℝ (h₁ + h₂) t 1 - Complex.I * fderiv ℝ (h₁ + h₂) t Complex.I) = _
  rw [fderiv_add d₁ d₂]; simp; ring

private lemma dBar_add {h₁ h₂ : ℂ → ℂ} {t : ℂ}
    (d₁ : DifferentiableAt ℝ h₁ t) (d₂ : DifferentiableAt ℝ h₂ t) :
    dBar (fun w => h₁ w + h₂ w) t = dBar h₁ t + dBar h₂ t := by
  unfold dBar
  change (2 : ℂ)⁻¹ * (fderiv ℝ (h₁ + h₂) t 1 + Complex.I * fderiv ℝ (h₁ + h₂) t Complex.I) = _
  rw [fderiv_add d₁ d₂]; simp; ring

private lemma dHol_mul {h₁ h₂ : ℂ → ℂ} {t : ℂ}
    (d₁ : DifferentiableAt ℝ h₁ t) (d₂ : DifferentiableAt ℝ h₂ t) :
    dHol (fun w => h₁ w * h₂ w) t = dHol h₁ t * h₂ t + h₁ t * dHol h₂ t := by
  unfold dHol
  change (2 : ℂ)⁻¹ * (fderiv ℝ (h₁ * h₂) t 1 - Complex.I * fderiv ℝ (h₁ * h₂) t Complex.I) = _
  rw [fderiv_mul d₁ d₂]; simp [smul_eq_mul]; ring

private lemma dBar_mul {h₁ h₂ : ℂ → ℂ} {t : ℂ}
    (d₁ : DifferentiableAt ℝ h₁ t) (d₂ : DifferentiableAt ℝ h₂ t) :
    dBar (fun w => h₁ w * h₂ w) t = dBar h₁ t * h₂ t + h₁ t * dBar h₂ t := by
  unfold dBar
  change (2 : ℂ)⁻¹ * (fderiv ℝ (h₁ * h₂) t 1 + Complex.I * fderiv ℝ (h₁ * h₂) t Complex.I) = _
  rw [fderiv_mul d₁ d₂]; simp [smul_eq_mul]; ring

private lemma dHol_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {t : ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    dHol (fun w => ∑ i ∈ s, f i w) t = ∑ i ∈ s, dHol (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dHol]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [dHol_add (hd a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi => hd i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hd i (Finset.mem_insert_of_mem hi)]

private lemma dBar_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {t : ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    dBar (fun w => ∑ i ∈ s, f i w) t = ∑ i ∈ s, dBar (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dBar]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [dBar_add (hd a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi => hd i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hd i (Finset.mem_insert_of_mem hi)]

private lemma dHol_of_hasDerivAt {φ : ℂ → ℂ} {c t : ℂ} (h : HasDerivAt φ c t) :
    dHol φ t = c := by
  rw [dHol, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (2 : ℂ)⁻¹ * ((1 : ℂ) * c - Complex.I * (Complex.I * c)) = c
  rw [← mul_assoc Complex.I, Complex.I_mul_I]; ring

private lemma dBar_of_hasDerivAt {φ : ℂ → ℂ} {c t : ℂ} (h : HasDerivAt φ c t) :
    dBar φ t = 0 := by
  rw [dBar, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (2 : ℂ)⁻¹ * ((1 : ℂ) * c + Complex.I * (Complex.I * c)) = 0
  rw [← mul_assoc Complex.I, Complex.I_mul_I]; ring

private lemma dBar_conj_of_hasDerivAt {φ : ℂ → ℂ} {c t : ℂ} (h : HasDerivAt φ c t) :
    dBar (fun w => starRingEnd ℂ (φ w)) t = starRingEnd ℂ c := by
  have hf : HasFDerivAt (fun w => starRingEnd ℂ (φ w))
      (Complex.conjCLE.toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℂ ℂ).smulRight c).restrictScalars ℝ)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp t (h.hasFDerivAt.restrictScalars ℝ)
  rw [dBar, hf.fderiv]
  change (2 : ℂ)⁻¹ * (starRingEnd ℂ ((1 : ℂ) * c) + Complex.I * starRingEnd ℂ (Complex.I * c)) = _
  simp only [one_mul, map_mul, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

private lemma dHol_conj_of_hasDerivAt {φ : ℂ → ℂ} {c t : ℂ} (h : HasDerivAt φ c t) :
    dHol (fun w => starRingEnd ℂ (φ w)) t = 0 := by
  have hf : HasFDerivAt (fun w => starRingEnd ℂ (φ w))
      (Complex.conjCLE.toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℂ ℂ).smulRight c).restrictScalars ℝ)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp t (h.hasFDerivAt.restrictScalars ℝ)
  rw [dHol, hf.fderiv]
  change (2 : ℂ)⁻¹ * (starRingEnd ℂ ((1 : ℂ) * c) - Complex.I * starRingEnd ℂ (Complex.I * c)) = 0
  simp only [one_mul, map_mul, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-- Second-derivative symmetry gives commutativity of `dHol` and `dBar` on `C^∞` functions. -/
private lemma snd_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : x ∈ U) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  have hcd : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have happ : ∀ u : E,
      fderiv ℝ (fun y => fderiv ℝ f y u) x =
        (ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ f) x) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  rw [happ w, happ v]
  have hev : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually hev hfd.hasFDerivAt v w

private lemma dHol_dBar_comm {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) : EqOn (dHol (dBar h)) (dBar (dHol h)) U := by
  intro t ht
  have hfd : DifferentiableAt ℝ (fderiv ℝ h) t :=
    ((hh.contDiffAt (hU.mem_nhds ht)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ h y 1) t :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).differentiableAt.comp t hfd
  have hdI : DifferentiableAt ℝ (fun y => fderiv ℝ h y Complex.I) t :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiableAt.comp t hfd
  have hs := snd_fderiv_comm hU hh ht 1 Complex.I
  have h1 : fderiv ℝ (dBar h) t =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fun y => fderiv ℝ h y 1) t +
        Complex.I • fderiv ℝ (fun y => fderiv ℝ h y Complex.I) t) :=
    ((hd1.hasFDerivAt.add (hdI.hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  have h2 : fderiv ℝ (dHol h) t =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fun y => fderiv ℝ h y 1) t -
        Complex.I • fderiv ℝ (fun y => fderiv ℝ h y Complex.I) t) :=
    ((hd1.hasFDerivAt.sub (hdI.hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  simp only [dHol, dBar, h1, h2, smul_apply, add_apply, sub_apply, smul_eq_mul, hs]
  ring

private lemma dHol_dBar_iter_comm {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) (a b : ℕ) :
    EqOn (dHol^[a] (dBar^[b] h)) (dBar^[b] (dHol^[a] h)) U := by
  have h1 : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g U → ∀ k,
      EqOn (dHol (dBar^[k] g)) (dBar^[k] (dHol g)) U := by
    intro g hg k
    induction k generalizing g with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro t ht
      simp only [Function.iterate_succ_apply]
      have heq : dHol (dBar^[k] (dBar g)) =ᶠ[𝓝 t] dBar^[k] (dBar (dHol g)) := by
        filter_upwards [hU.mem_nhds ht] with w hw
        rw [ih (contDiffOn_dBar hU hg) hw]
        have hcomm : dHol (dBar g) =ᶠ[𝓝 w] dBar (dHol g) := by
          filter_upwards [hU.mem_nhds hw] with z hz using dHol_dBar_comm hU hg hz
        clear ih
        exact (by
          have : ∀ m {f₁ f₂ : ℂ → ℂ} {y : ℂ}, f₁ =ᶠ[𝓝 y] f₂ → dBar^[m] f₁ y = dBar^[m] f₂ y := by
            intro m
            induction m with
            | zero => exact fun h => h.eq_of_nhds
            | succ m ihm =>
              intro f₁ f₂ y hf
              simp only [Function.iterate_succ_apply']
              exact dBar_congr (hf.eventually_nhds.mono fun _ hu => ihm hu)
          exact this k hcomm)
      exact heq.eq_of_nhds
  induction a generalizing h with
  | zero => exact fun _ _ => rfl
  | succ a ih =>
    intro t ht
    simp only [Function.iterate_succ_apply]
    have hloc : dHol^[a] (dHol (dBar^[b] h)) =ᶠ[𝓝 t] dHol^[a] (dBar^[b] (dHol h)) := by
      have : ∀ m {f₁ f₂ : ℂ → ℂ} {y : ℂ}, f₁ =ᶠ[𝓝 y] f₂ → dHol^[m] f₁ y = dHol^[m] f₂ y := by
        intro m
        induction m with
        | zero => exact fun h => h.eq_of_nhds
        | succ m ihm =>
          intro f₁ f₂ y hf
          simp only [Function.iterate_succ_apply']
          exact dHol_congr (hf.eventually_nhds.mono fun _ hu => ihm hu)
      filter_upwards [hU.mem_nhds ht] with w hw
      exact this a (by filter_upwards [hU.mem_nhds hw] with z hz using h1 hh b hz)
    rw [hloc.eq_of_nhds]
    exact ih (contDiffOn_dHol hU hh) ht

private lemma pBar_comm (j l : Fin 4) {F : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) :
    EqOn (pBar j (pBar l F)) (pBar l (pBar j F)) W := by
  intro u hu
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) u :=
    ((hF.contDiffAt (hW.mem_nhds hu)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have hd : ∀ v : Fin 4 → ℂ, DifferentiableAt ℝ (fun y => fderiv ℝ F y v) u := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp u hfd
  have hs11 := snd_fderiv_comm hW hF hu (Pi.single j 1) (Pi.single l 1)
  have hs1I := snd_fderiv_comm hW hF hu (Pi.single j 1) (Pi.single l Complex.I)
  have hsI1 := snd_fderiv_comm hW hF hu (Pi.single j Complex.I) (Pi.single l 1)
  have hsII := snd_fderiv_comm hW hF hu (Pi.single j Complex.I) (Pi.single l Complex.I)
  have hfp : ∀ k : Fin 4, fderiv ℝ (pBar k F) u =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fun y => fderiv ℝ F y (Pi.single k 1)) u +
        Complex.I • fderiv ℝ (fun y => fderiv ℝ F y (Pi.single k Complex.I)) u) := fun k =>
    (((hd _).hasFDerivAt.add ((hd _).hasFDerivAt.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  simp only [pBar, hfp j, hfp l, smul_apply, add_apply, smul_eq_mul, hs11, hs1I, hsI1, hsII]
  ring

private lemma dHol_comp_gamma0 {F : (Fin 4 → ℂ) → ℂ} {t : ℂ}
    (hF : DifferentiableAt ℝ F (gamma0 t)) :
    dHol (F ∘ gamma0) t = ∑ j : Fin 4, gamma0Deriv t j * pHol j F (gamma0 t) := by
  set L := fderiv ℝ F (gamma0 t)
  have hg : HasFDerivAt gamma0
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (gamma0Deriv t)).restrictScalars ℝ) t :=
    (hasFDerivAt_gamma0 t).restrictScalars ℝ
  have hcomp : fderiv ℝ (F ∘ gamma0) t =
      L.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (gamma0Deriv t)).restrictScalars ℝ) :=
    (hF.hasFDerivAt.comp t hg).fderiv
  have hvec : ∀ w : Fin 4 → ℂ, L w =
      ∑ j : Fin 4, (((w j).re : ℂ) * L (Pi.single j 1) +
        ((w j).im : ℂ) * L (Pi.single j Complex.I)) := by
    intro w
    have hw : w = ∑ j : Fin 4, ((w j).re • (Pi.single j (1 : ℂ) : Fin 4 → ℂ) +
        (w j).im • (Pi.single j Complex.I : Fin 4 → ℂ)) := by
      ext k; apply Complex.ext <;> simp [Finset.sum_apply, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im]
    conv_lhs => rw [hw]
    simp [map_sum, map_add, L.map_smul, Complex.real_smul]
  rw [dHol, hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  rw [hvec (gamma0Deriv t), hvec (Complex.I • gamma0Deriv t)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set c := gamma0Deriv t j
  have hcre : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hire : ((Complex.I • gamma0Deriv t) j).re = -c.im := by simp [c]
  have hiim : ((Complex.I • gamma0Deriv t) j).im = c.re := by simp [c]
  rw [hire, hiim]
  unfold pHol
  change (2 : ℂ)⁻¹ * ((((c.re : ℂ) * L (Pi.single j 1) + (c.im : ℂ) * L (Pi.single j Complex.I)) -
      Complex.I * (((-c.im : ℝ) : ℂ) * L (Pi.single j 1) +
        (c.re : ℂ) * L (Pi.single j Complex.I)))) =
    c * ((2 : ℂ)⁻¹ * (L (Pi.single j 1) - Complex.I * L (Pi.single j Complex.I)))
  conv_rhs => rw [hcre]
  push_cast
  ring_nf; rw [Complex.I_sq]; ring

private lemma dBar_comp_gamma0 {F : (Fin 4 → ℂ) → ℂ} {t : ℂ}
    (hF : DifferentiableAt ℝ F (gamma0 t)) :
    dBar (F ∘ gamma0) t =
      ∑ j : Fin 4, starRingEnd ℂ (gamma0Deriv t j) * pBar j F (gamma0 t) := by
  set L := fderiv ℝ F (gamma0 t)
  have hg : HasFDerivAt gamma0
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (gamma0Deriv t)).restrictScalars ℝ) t :=
    (hasFDerivAt_gamma0 t).restrictScalars ℝ
  have hcomp : fderiv ℝ (F ∘ gamma0) t =
      L.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (gamma0Deriv t)).restrictScalars ℝ) :=
    (hF.hasFDerivAt.comp t hg).fderiv
  have hvec : ∀ w : Fin 4 → ℂ, L w =
      ∑ j : Fin 4, (((w j).re : ℂ) * L (Pi.single j 1) +
        ((w j).im : ℂ) * L (Pi.single j Complex.I)) := by
    intro w
    have hw : w = ∑ j : Fin 4, ((w j).re • (Pi.single j (1 : ℂ) : Fin 4 → ℂ) +
        (w j).im • (Pi.single j Complex.I : Fin 4 → ℂ)) := by
      ext k; apply Complex.ext <;> simp [Finset.sum_apply, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im]
    conv_lhs => rw [hw]
    simp [map_sum, map_add, L.map_smul, Complex.real_smul]
  rw [dBar, hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  rw [hvec (gamma0Deriv t), hvec (Complex.I • gamma0Deriv t)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set c := gamma0Deriv t j
  have hcconj : starRingEnd ℂ c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  have hire : ((Complex.I • gamma0Deriv t) j).re = -c.im := by simp [c]
  have hiim : ((Complex.I • gamma0Deriv t) j).im = c.re := by simp [c]
  rw [hire, hiim, hcconj]
  unfold pBar
  change (2 : ℂ)⁻¹ * ((((c.re : ℂ) * L (Pi.single j 1) + (c.im : ℂ) * L (Pi.single j Complex.I)) +
      Complex.I * (((-c.im : ℝ) : ℂ) * L (Pi.single j 1) +
        (c.re : ℂ) * L (Pi.single j Complex.I)))) =
    ((c.re : ℂ) - (c.im : ℂ) * Complex.I) *
      ((2 : ℂ)⁻¹ * (L (Pi.single j 1) + Complex.I * L (Pi.single j Complex.I)))
  push_cast
  ring_nf; rw [Complex.I_sq]; ring

/-- Coordinate polynomials of `gamma0` and their derivatives. -/
noncomputable def gamma0Poly : Fin 4 → Polynomial ℂ :=
  ![Polynomial.X ^ 4, Polynomial.X ^ 5 + Polynomial.X ^ 7,
    Polynomial.X ^ 12, Polynomial.X ^ 13]

private lemma gamma0Poly_eval (j : Fin 4) (t : ℂ) :
    (gamma0Poly j).eval t = gamma0 t j := by
  fin_cases j <;> simp [gamma0Poly, gamma0]

private lemma gamma0Poly_deriv_eval (j : Fin 4) (t : ℂ) :
    (gamma0Poly j).derivative.eval t = gamma0Deriv t j := by
  fin_cases j <;> dsimp [gamma0Poly, gamma0Deriv] <;> simp [Polynomial.derivative_pow]

private lemma gamma0Poly_eval_zero (j : Fin 4) : (gamma0Poly j).eval 0 = 0 := by
  fin_cases j <;> simp [gamma0Poly]

/-- Iterated antiholomorphic partial `∂_{ū₀}^{r 0} ∂_{ū₁}^{r 1} ∂_{ū₂}^{r 2} ∂_{ū₃}^{r 3} F`. -/
noncomputable def pBarIter (r : Fin 4 → ℕ) (F : (Fin 4 → ℂ) → ℂ) : (Fin 4 → ℂ) → ℂ :=
  (pBar 0)^[r 0] ((pBar 1)^[r 1] ((pBar 2)^[r 2] ((pBar 3)^[r 3] F)))

private lemma pBar_iter_congr (j : Fin 4) (k : ℕ) {F₁ F₂ : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (h : EqOn F₁ F₂ W) : EqOn ((pBar j)^[k] F₁) ((pBar j)^[k] F₂) W := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro u hu
    simp only [Function.iterate_succ_apply']
    have hev : (pBar j)^[k] F₁ =ᶠ[𝓝 u] (pBar j)^[k] F₂ := by
      filter_upwards [hW.mem_nhds hu] with w hw using ih hw
    simp [pBar, hev.fderiv_eq]

private lemma contDiffOn_pBar_iter (j : Fin 4) (k : ℕ) {F : (Fin 4 → ℂ) → ℂ}
    {W : Set (Fin 4 → ℂ)} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) :
    ContDiffOn ℝ ∞ ((pBar j)^[k] F) W := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_pBar j hW ih

private lemma contDiffOn_pBarIter (r : Fin 4 → ℕ) {F : (Fin 4 → ℂ) → ℂ}
    {W : Set (Fin 4 → ℂ)} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) :
    ContDiffOn ℝ ∞ (pBarIter r F) W :=
  contDiffOn_pBar_iter 0 (r 0) hW (contDiffOn_pBar_iter 1 (r 1) hW
    (contDiffOn_pBar_iter 2 (r 2) hW (contDiffOn_pBar_iter 3 (r 3) hW hF)))

private lemma pBar_pBar_iter_comm (j l : Fin 4) (k : ℕ) {F : (Fin 4 → ℂ) → ℂ}
    {W : Set (Fin 4 → ℂ)} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) :
    EqOn (pBar j ((pBar l)^[k] F)) ((pBar l)^[k] (pBar j F)) W := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro u hu
    simp only [Function.iterate_succ_apply']
    have h1 := pBar_comm j l hW (contDiffOn_pBar_iter l k hW hF) hu
    rw [h1]
    exact pBar_iter_congr l 1 hW ih hu

private lemma pBar_pBarIter (j : Fin 4) (r : Fin 4 → ℕ) {F : (Fin 4 → ℂ) → ℂ}
    {W : Set (Fin 4 → ℂ)} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) :
    EqOn (pBar j (pBarIter r F)) (pBarIter (r + Pi.single j 1) F) W := by
  set F3 := (pBar 3)^[r 3] F
  set F2 := (pBar 2)^[r 2] F3
  set F1 := (pBar 1)^[r 1] F2
  have h3 : ContDiffOn ℝ ∞ F3 W := contDiffOn_pBar_iter 3 (r 3) hW hF
  have h2 : ContDiffOn ℝ ∞ F2 W := contDiffOn_pBar_iter 2 (r 2) hW h3
  have h1 : ContDiffOn ℝ ∞ F1 W := contDiffOn_pBar_iter 1 (r 1) hW h2
  fin_cases j
  · intro u _; simp [pBarIter, Function.iterate_succ_apply']
  · intro u hu
    change pBar 1 (pBarIter r F) u = pBarIter (r + Pi.single 1 1) F u
    have hre : r + Pi.single 1 1 = ![r 0, r 1 + 1, r 2, r 3] := by ext i; fin_cases i <;> simp
    rw [hre]; simp only [pBarIter, Matrix.cons_val_zero, Matrix.cons_val, Function.iterate_succ_apply']
    exact pBar_pBar_iter_comm 1 0 (r 0) hW h1 hu
  · intro u hu
    change pBar 2 (pBarIter r F) u = pBarIter (r + Pi.single 2 1) F u
    have hre : r + Pi.single 2 1 = ![r 0, r 1, r 2 + 1, r 3] := by ext i; fin_cases i <;> simp
    rw [hre]; simp only [pBarIter, Matrix.cons_val_zero, Matrix.cons_val, Function.iterate_succ_apply']
    exact (pBar_pBar_iter_comm 2 0 (r 0) hW h1 hu).trans
      (pBar_iter_congr 0 (r 0) hW (pBar_pBar_iter_comm 2 1 (r 1) hW h2) hu)
  · intro u hu
    change pBar 3 (pBarIter r F) u = pBarIter (r + Pi.single 3 1) F u
    have hre : r + Pi.single 3 1 = ![r 0, r 1, r 2, r 3 + 1] := by ext i; fin_cases i <;> simp
    rw [hre]; simp only [pBarIter, Matrix.cons_val_zero, Matrix.cons_val, Function.iterate_succ_apply']
    exact (pBar_pBar_iter_comm 3 0 (r 0) hW h1 hu).trans
      (pBar_iter_congr 0 (r 0) hW ((pBar_pBar_iter_comm 3 1 (r 1) hW h2).trans
        (pBar_iter_congr 1 (r 1) hW (pBar_pBar_iter_comm 3 2 (r 2) hW h3))) hu)

/-- Multivariate Faà di Bruno coefficient polynomials along `gamma0Poly`. -/
noncomputable def faaPoly : ℕ → (Fin 4 → ℕ) → Polynomial ℂ
  | 0, r => if r = 0 then 1 else 0
  | k + 1, r =>
      (faaPoly k r).derivative +
        ∑ j : Fin 4,
          if r j = 0 then 0 else (gamma0Poly j).derivative * faaPoly k (r - Pi.single j 1)

private lemma faaPoly_eq_zero_of_lt {k : ℕ} {r : Fin 4 → ℕ} (h : k < ∑ j : Fin 4, r j) :
    faaPoly k r = 0 := by
  induction k generalizing r with
  | zero =>
    have hr : r ≠ 0 := by rintro rfl; simp at h
    simp [faaPoly, hr]
  | succ k ih =>
    simp only [faaPoly]
    rw [ih (by omega), Polynomial.derivative_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rfl
    · have hsum : ∑ i : Fin 4, (r - Pi.single j 1 : Fin 4 → ℕ) i = (∑ i : Fin 4, r i) - 1 := by
        have hadd : (r - Pi.single j 1) + Pi.single j 1 = r := by
          ext i
          by_cases hij : i = j
          · subst hij; simp; omega
          · simp [Pi.single_eq_of_ne hij]
        have hsum_add := congr_arg (fun f : Fin 4 → ℕ => ∑ i : Fin 4, f i) hadd
        have hsingle : ∑ i : Fin 4, (Pi.single j (1 : ℕ) : Fin 4 → ℕ) i = 1 := by simp
        simp only [Pi.add_apply, Finset.sum_add_distrib, hsingle] at hsum_add
        omega
      rw [ih (by omega), mul_zero]

/-- Finite box `{r : Fin 4 → ℕ | ∀ j, r j ≤ k}` containing the support of `faaPoly k`. -/
def idxBox (k : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.range (k + 1)

private lemma mem_idxBox_of_faaPoly_ne_zero {k : ℕ} {r : Fin 4 → ℕ}
    (h : faaPoly k r ≠ 0) : r ∈ idxBox k := by
  have hle : ∑ j : Fin 4, r j ≤ k := not_lt.mp fun hlt => h (faaPoly_eq_zero_of_lt hlt)
  simp only [idxBox, Fintype.mem_piFinset, Finset.mem_range]
  intro j
  have : r j ≤ ∑ i : Fin 4, r i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Exact `k`-fold antiholomorphic Faà di Bruno expansion of `F ∘ gamma0`. -/
private lemma dBar_iter_comp_gamma0 {F : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) (k : ℕ) :
    EqOn (dBar^[k] (F ∘ gamma0))
      (fun t => ∑ r ∈ idxBox k,
        (faaPoly k r).eval (starRingEnd ℂ t) * pBarIter r F (gamma0 t))
      (gamma0 ⁻¹' W) := by
  have hU : IsOpen (gamma0 ⁻¹' W) := continuous_gamma0.isOpen_preimage W hW
  induction k with
  | zero =>
    intro t _
    have h0 : (0 : Fin 4 → ℕ) ∈ idxBox 0 :=
      Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr Nat.zero_lt_one
    dsimp only
    rw [Finset.sum_eq_single (0 : Fin 4 → ℕ)]
    · simp [faaPoly, pBarIter]
    · intro r _ hr; simp [faaPoly, hr]
    · intro h; exact (h h0).elim
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    have hev : dBar^[k] (F ∘ gamma0) =ᶠ[𝓝 t]
        fun w => ∑ r ∈ idxBox k,
          (faaPoly k r).eval (starRingEnd ℂ w) * pBarIter r F (gamma0 w) := by
      filter_upwards [hU.mem_nhds ht] with w hw using ih hw
    rw [dBar_congr hev]
    have hdiff_p : ∀ P : Polynomial ℂ,
        HasDerivAt (fun w => (P.map (starRingEnd ℂ)).eval w)
          ((P.map (starRingEnd ℂ)).derivative.eval t) t :=
      fun P => (P.map (starRingEnd ℂ)).hasDerivAt t
    have hconj_eval : ∀ (P : Polynomial ℂ) (w : ℂ),
        P.eval (starRingEnd ℂ w) = starRingEnd ℂ ((P.map (starRingEnd ℂ)).eval w) := by
      intro P w
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.map_add, hp, hq]
      | monomial n a => simp
    have hdBar_P : ∀ P : Polynomial ℂ,
        dBar (fun w => P.eval (starRingEnd ℂ w)) t =
          P.derivative.eval (starRingEnd ℂ t) := by
      intro P
      simp_rw [hconj_eval P]
      rw [dBar_conj_of_hasDerivAt (hdiff_p P), Polynomial.derivative_map, ← hconj_eval]
    have hdiff_F : ∀ r : Fin 4 → ℕ, DifferentiableAt ℝ (pBarIter r F) (gamma0 t) := fun r =>
      ((contDiffOn_pBarIter r hW hF).contDiffAt (hW.mem_nhds ht)).differentiableAt (by simp)
    have hdiff_P : ∀ P : Polynomial ℂ,
        DifferentiableAt ℝ (fun w => P.eval (starRingEnd ℂ w)) t := fun P => by
      simp_rw [hconj_eval P]
      exact Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp t
        ((hdiff_p P).differentiableAt.restrictScalars ℝ)
    have hdg0 : DifferentiableAt ℝ gamma0 t := contDiff_gamma0_real.contDiffAt.differentiableAt (by simp)
    have hdiff_Fg : ∀ r : Fin 4 → ℕ, DifferentiableAt ℝ (fun w => pBarIter r F (gamma0 w)) t :=
      fun r => (hdiff_F r).comp t hdg0
    rw [dBar_sum (idxBox k) (fun r w => (faaPoly k r).eval (starRingEnd ℂ w) * pBarIter r F (gamma0 w))
      (fun r _ => (hdiff_P (faaPoly k r)).mul (hdiff_Fg r))]
    have hterm : ∀ r ∈ idxBox k,
        dBar (fun w => (faaPoly k r).eval (starRingEnd ℂ w) * pBarIter r F (gamma0 w)) t =
          (faaPoly k r).derivative.eval (starRingEnd ℂ t) * pBarIter r F (gamma0 t) +
            ∑ j : Fin 4,
              ((gamma0Poly j).derivative * faaPoly k r).eval (starRingEnd ℂ t) *
                pBarIter (r + Pi.single j 1) F (gamma0 t) := by
      intro r _
      rw [dBar_mul (hdiff_P (faaPoly k r)) (hdiff_Fg r),
        hdBar_P (faaPoly k r)]
      have hcr : dBar (fun w => pBarIter r F (gamma0 w)) t =
          ∑ j : Fin 4, starRingEnd ℂ (gamma0Deriv t j) *
            pBarIter (r + Pi.single j 1) F (gamma0 t) := by
        change dBar (pBarIter r F ∘ gamma0) t = _
        rw [dBar_comp_gamma0 (hdiff_F r)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pBar_pBarIter j r hW hF ht]
      rw [hcr, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge : (gamma0Poly j).derivative.eval (starRingEnd ℂ t) =
          starRingEnd ℂ (gamma0Deriv t j) := by
        rw [gamma0Poly_deriv_eval]; fin_cases j <;> dsimp [gamma0Deriv] <;> simp [map_pow, map_mul, map_add, map_ofNat]
      simp only [Polynomial.eval_mul, hge]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Match with `∑ r ∈ idxBox (k + 1), (faaPoly (k + 1) r).eval (conj t) * pBarIter r F (gamma0 t)`.
    have hsub_box : idxBox k ⊆ idxBox (k + 1) := by
      intro r hr
      simp only [idxBox, Fintype.mem_piFinset, Finset.mem_range] at hr ⊢
      exact fun j => Nat.lt_succ_of_lt (hr j)
    have hs1 : ∑ r ∈ idxBox k,
          (faaPoly k r).derivative.eval (starRingEnd ℂ t) * pBarIter r F (gamma0 t) =
        ∑ r ∈ idxBox (k + 1),
          (faaPoly k r).derivative.eval (starRingEnd ℂ t) * pBarIter r F (gamma0 t) :=
      Finset.sum_subset hsub_box fun r _ hr => by
        have hzero : faaPoly k r = 0 :=
          not_imp_comm.mp mem_idxBox_of_faaPoly_ne_zero hr
        simp [hzero]
    rw [hs1, Finset.sum_comm]
    have hs2 : ∀ j : Fin 4,
        (∑ r ∈ idxBox k,
          ((gamma0Poly j).derivative * faaPoly k r).eval (starRingEnd ℂ t) *
            pBarIter (r + Pi.single j 1) F (gamma0 t)) =
        ∑ r' ∈ idxBox (k + 1),
          (if r' j = 0 then (0 : Polynomial ℂ)
           else (gamma0Poly j).derivative * faaPoly k (r' - Pi.single j 1)).eval (starRingEnd ℂ t) *
            pBarIter r' F (gamma0 t) := by
      intro j
      classical
      let term : (Fin 4 → ℕ) → ℂ := fun r' =>
        ((gamma0Poly j).derivative * faaPoly k (r' - Pi.single j 1)).eval (starRingEnd ℂ t) *
          pBarIter r' F (gamma0 t)
      have hrhs_f :
          (∑ r' ∈ idxBox (k + 1),
            (if r' j = 0 then (0 : Polynomial ℂ)
             else (gamma0Poly j).derivative * faaPoly k (r' - Pi.single j 1)).eval
               (starRingEnd ℂ t) * pBarIter r' F (gamma0 t)) =
          ∑ r' ∈ (idxBox (k + 1)).filter (fun r' => r' j ≠ 0), term r' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases h0 : r' j = 0 <;> simp [h0, term]
      rw [hrhs_f]
      have hsub_f : ((idxBox k).image (fun r => r + Pi.single j 1)) ⊆
          (idxBox (k + 1)).filter (fun r' => r' j ≠ 0) := by
        intro r' hr'
        rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
        simp only [Finset.mem_filter, idxBox, Fintype.mem_piFinset, Finset.mem_range] at hr ⊢
        refine ⟨fun i => ?_, by simp⟩
        by_cases hij : i = j
        · subst hij; have := hr i; simp; omega
        · have := hr i; simp [Pi.single_eq_of_ne hij]; omega
      have hinj : Function.Injective (fun r : Fin 4 → ℕ => r + Pi.single j 1) := by
        intro r₁ r₂ h
        ext i
        have := congr_fun h i
        simp only [Pi.add_apply] at this
        omega
      have hadd_sub : ∀ r : Fin 4 → ℕ, r + Pi.single j 1 - Pi.single j 1 = r := by
        intro r; ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      symm
      rw [← Finset.sum_subset hsub_f, Finset.sum_image (fun r₁ _ r₂ _ h => hinj h)]
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp [term, hadd_sub]
      · intro r' hr' hnot
        rcases Finset.mem_filter.mp hr' with ⟨_, hjne⟩
        have hrec : r' - Pi.single j 1 + Pi.single j 1 = r' := by
          ext i
          by_cases hij : i = j
          · subst hij; simp; omega
          · simp [Pi.single_eq_of_ne hij]
        have hnotk : r' - Pi.single j 1 ∉ idxBox k := fun hm =>
          hnot (Finset.mem_image.mpr ⟨r' - Pi.single j 1, hm, hrec⟩)
        have hz : faaPoly k (r' - Pi.single j 1) = 0 :=
          not_imp_comm.mp mem_idxBox_of_faaPoly_ne_zero hnotk
        simp [term, hz]
    simp_rw [hs2]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [faaPoly, Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum, add_mul, Finset.sum_mul]

/-- Bivariate shift-difference `g(X + Y) - g(X) ∈ (ℂ[X])[Y]` (inner `X`, outer `Y`). -/
noncomputable def shiftDiff (g : Polynomial ℂ) : Polynomial (Polynomial ℂ) :=
  (g.map Polynomial.C).comp (Polynomial.C Polynomial.X + Polynomial.X) -
    Polynomial.C g

/-- Generating polynomial `G_r(X, Y) = ∏ j, (r_j !)⁻¹ (g_j(X + Y) - g_j(X))^{r_j}`. -/
noncomputable def faaGen (r : Fin 4 → ℕ) : Polynomial (Polynomial ℂ) :=
  ∏ j : Fin 4,
    Polynomial.C (Polynomial.C ((r j).factorial : ℂ)⁻¹) * (shiftDiff (gamma0Poly j)) ^ (r j)

/-- Coefficientwise `X`-derivative on `(ℂ[X])[Y]`. -/
noncomputable def coeffDeriv (Q : Polynomial (Polynomial ℂ)) : Polynomial (Polynomial ℂ) :=
  Q.sum fun n p => Polynomial.monomial n p.derivative

private lemma coeff_coeffDeriv (Q : Polynomial (Polynomial ℂ)) (k : ℕ) :
    (coeffDeriv Q).coeff k = (Q.coeff k).derivative := by
  rw [coeffDeriv, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ Q.support
  · rw [Finset.sum_eq_single k (fun b _ hb => if_neg hb) (fun h => (h hk).elim), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : b = k => hk (h ▸ hb))),
      Polynomial.notMem_support_iff.mp hk, Polynomial.derivative_zero]

private lemma coeffDeriv_add (A B : Polynomial (Polynomial ℂ)) :
    coeffDeriv (A + B) = coeffDeriv A + coeffDeriv B := by
  ext k; simp [coeff_coeffDeriv]

private lemma coeffDeriv_sub (A B : Polynomial (Polynomial ℂ)) :
    coeffDeriv (A - B) = coeffDeriv A - coeffDeriv B := by
  ext k; simp [coeff_coeffDeriv]

private lemma coeffDeriv_mul (A B : Polynomial (Polynomial ℂ)) :
    coeffDeriv (A * B) = coeffDeriv A * B + A * coeffDeriv B := by
  ext k
  simp [coeff_coeffDeriv, Polynomial.coeff_mul, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

private lemma coeffDeriv_C (p : Polynomial ℂ) :
    coeffDeriv (Polynomial.C p) = Polynomial.C p.derivative := by
  ext k; cases k <;> simp [coeff_coeffDeriv]

private lemma coeffDeriv_X : coeffDeriv (Polynomial.X : Polynomial (Polynomial ℂ)) = 0 := by
  ext k
  simp only [coeff_coeffDeriv, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

private lemma coeffDeriv_pow (A : Polynomial (Polynomial ℂ)) (m : ℕ) :
    coeffDeriv (A ^ m) =
      ((m : ℕ) : Polynomial (Polynomial ℂ)) * A ^ (m - 1) * coeffDeriv A := by
  induction m with
  | zero => ext k; simp [coeff_coeffDeriv, Polynomial.coeff_one]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, coeffDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      ring

private lemma map_deriv_shiftDiff (g : Polynomial ℂ) :
    coeffDeriv (shiftDiff g) =
      (shiftDiff g).derivative - Polynomial.C g.derivative := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsd : shiftDiff (p + q) = shiftDiff p + shiftDiff q := by
      simp only [shiftDiff, Polynomial.map_add, Polynomial.add_comp, Polynomial.C_add]; ring
    rw [hsd, coeffDeriv_add, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.C_add, hp, hq]; ring
  | monomial n a =>
    have hsd : shiftDiff (Polynomial.monomial n a) =
        Polynomial.C (Polynomial.C a) * (Polynomial.C Polynomial.X + Polynomial.X) ^ n -
          Polynomial.C (Polynomial.C a * Polynomial.X ^ n) := by
      rw [shiftDiff, Polynomial.map_monomial, Polynomial.monomial_comp,
        ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [hsd, ← Polynomial.C_mul_X_pow_eq_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, sub_self, Polynomial.derivative_C, map_zero]
      simpa using coeffDeriv_C 0
    | succ n =>
      have hd1 : coeffDeriv (Polynomial.C (Polynomial.C a) *
          (Polynomial.C Polynomial.X + Polynomial.X) ^ (n + 1)) =
          Polynomial.C (Polynomial.C a) * (((n + 1 : ℕ) : Polynomial (Polynomial ℂ)) *
            (Polynomial.C Polynomial.X + Polynomial.X) ^ n) := by
        rw [coeffDeriv_mul, coeffDeriv_C, Polynomial.derivative_C, map_zero, zero_mul, zero_add,
          coeffDeriv_pow, coeffDeriv_add, coeffDeriv_C, Polynomial.derivative_X, map_one,
          coeffDeriv_X, add_zero, mul_one, Nat.add_sub_cancel]
      have hd2 : coeffDeriv (Polynomial.C (Polynomial.C a * Polynomial.X ^ (n + 1))) =
          Polynomial.C ((Polynomial.C a * Polynomial.X ^ (n + 1)).derivative) := coeffDeriv_C _
      have hd3 : (Polynomial.C (Polynomial.C a) *
          (Polynomial.C Polynomial.X + Polynomial.X) ^ (n + 1)).derivative =
          Polynomial.C (Polynomial.C a) * (((n + 1 : ℕ) : Polynomial (Polynomial ℂ)) *
            (Polynomial.C Polynomial.X + Polynomial.X) ^ n) := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_C,
          Polynomial.derivative_X, zero_add, mul_one, Nat.add_sub_cancel]
        push_cast; simp only [Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]
      have hd1' : coeffDeriv (Polynomial.C (Polynomial.C a) *
          (Polynomial.C Polynomial.X + Polynomial.X) ^ (n + 1)) =
          Polynomial.C (Polynomial.C a) * (((n + 1 : ℕ) : Polynomial (Polynomial ℂ)) *
            (Polynomial.C Polynomial.X + Polynomial.X) ^ n) := by
        rw [hd1]
      rw [coeffDeriv_sub, hd1', hd2, Polynomial.derivative_sub, hd3, Polynomial.derivative_C,
        sub_zero]

private lemma poly_diff_deriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℂ)) :
    coeffDeriv (∏ i ∈ s, f i) - (∏ i ∈ s, f i).derivative =
      ∑ i ∈ s, (coeffDeriv (f i) - (f i).derivative) * ∏ l ∈ s.erase i, f l := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : coeffDeriv 1 = 0 := by
      rw [← Polynomial.C_1, coeffDeriv_C, Polynomial.derivative_one, map_zero]
    simp [h1]
  | @insert a s ha ih =>
    have hstep : coeffDeriv (f a * ∏ i ∈ s, f i) - (f a * ∏ i ∈ s, f i).derivative =
        (coeffDeriv (f a) - (f a).derivative) * (∏ i ∈ s, f i) +
          f a * (coeffDeriv (∏ i ∈ s, f i) - (∏ i ∈ s, f i).derivative) := by
      rw [coeffDeriv_mul, Polynomial.derivative_mul]; ring
    rw [Finset.prod_insert ha, hstep, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi => ?_)
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have hnot : a ∉ s.erase i := fun hm => ha (Finset.mem_of_mem_erase hm)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert hnot]
    generalize coeffDeriv (f i) - (f i).derivative = d
    generalize ∏ l ∈ s.erase i, f l = p
    exact (mul_left_comm (f a) d p)

private lemma prod_factor_sub_single {R : Type*} [CommRing R]
    (factor : Fin 4 → ℕ → R) (g : Fin 4 → R) (df : Fin 4 → ℕ → R)
    (hdf : ∀ j m, df j m = -(if m = 0 then 0 else g j * factor j (m - 1)))
    (r : Fin 4 → ℕ) :
    (∑ j : Fin 4, df j (r j) * ∏ l ∈ Finset.univ.erase j, factor l (r l)) =
      -(∑ j : Fin 4,
          if r j = 0 then 0
          else g j * ∏ l : Fin 4, factor l (r l - (Pi.single j 1 : Fin 4 → ℕ) l)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hdf j (r j)]
  split_ifs with hj
  · simp
  · rw [neg_mul, mul_assoc]
    refine congr_arg Neg.neg (congr_arg (g j * ·) ?_)
    rw [← Finset.mul_prod_erase Finset.univ (fun l => factor l (r l - (Pi.single j 1 : Fin 4 → ℕ) l))
      (Finset.mem_univ j)]
    refine congr_arg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun l hl => ?_)
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl)]

private lemma map_deriv_faaGen (r : Fin 4 → ℕ) :
    coeffDeriv (faaGen r) =
      (faaGen r).derivative -
        ∑ j : Fin 4,
          if r j = 0 then 0
          else Polynomial.C (gamma0Poly j).derivative * faaGen (r - Pi.single j 1) := by
  let factor : Fin 4 → ℕ → Polynomial (Polynomial ℂ) := fun j m =>
    Polynomial.C (Polynomial.C (m.factorial : ℂ)⁻¹) * (shiftDiff (gamma0Poly j)) ^ m
  have hf_diff : ∀ (j : Fin 4) (m : ℕ),
      coeffDeriv (factor j m) - (factor j m).derivative =
        -(if m = 0 then 0 else Polynomial.C (gamma0Poly j).derivative * factor j (m - 1)) := by
    intro j m
    cases m with
    | zero =>
      have h1 : coeffDeriv 1 = 0 := by
        rw [← Polynomial.C_1, coeffDeriv_C, Polynomial.derivative_one, map_zero]
      simp [factor, h1]
    | succ m =>
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (((m + 1).factorial : ℂ)⁻¹) * ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((m + 1 : ℕ) : ℂ)⁻¹,
          mul_assoc, inv_mul_cancel₀ hm1, mul_one]
      have hfacC : Polynomial.C (Polynomial.C (((m + 1).factorial : ℂ)⁻¹)) *
          ((m + 1 : ℕ) : Polynomial (Polynomial ℂ)) =
          Polynomial.C (Polynomial.C (m.factorial : ℂ)⁻¹) := by
        rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
          ← Polynomial.C_mul, hfac]
      have hc_map : ∀ (a : ℂ) (P : Polynomial (Polynomial ℂ)),
          coeffDeriv (Polynomial.C (Polynomial.C a) * P) =
            Polynomial.C (Polynomial.C a) * coeffDeriv P := by
        intro a P; rw [coeffDeriv_mul, coeffDeriv_C, Polynomial.derivative_C, map_zero, zero_mul, zero_add]
      simp only [factor, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [hc_map, coeffDeriv_pow, map_deriv_shiftDiff, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_pow]
      calc Polynomial.C (Polynomial.C (((m + 1).factorial : ℂ)⁻¹)) *
            (((m + 1 : ℕ) : Polynomial (Polynomial ℂ)) * shiftDiff (gamma0Poly j) ^ m *
              ((shiftDiff (gamma0Poly j)).derivative -
                Polynomial.C (gamma0Poly j).derivative)) -
          Polynomial.C (Polynomial.C (((m + 1).factorial : ℂ)⁻¹)) *
            (((m + 1 : ℕ) : Polynomial (Polynomial ℂ)) * shiftDiff (gamma0Poly j) ^ m *
              (shiftDiff (gamma0Poly j)).derivative)
          = -(Polynomial.C (gamma0Poly j).derivative *
              ((Polynomial.C (Polynomial.C (((m + 1).factorial : ℂ)⁻¹)) *
                ((m + 1 : ℕ) : Polynomial (Polynomial ℂ))) *
                shiftDiff (gamma0Poly j) ^ m)) := by ring
        _ = _ := by rw [hfacC]
  have hconv : ∀ {G : Type} [AddCommGroup G] {a b c : G}, a - b = -c → a = b - c :=
    fun h => by rw [sub_eq_add_neg, ← h, add_sub_cancel]
  exact hconv ((poly_diff_deriv_prod (Finset.univ : Finset (Fin 4))
    (fun j => factor j (r j))).trans
      (prod_factor_sub_single factor (fun j => Polynomial.C (gamma0Poly j).derivative)
        (fun j m => coeffDeriv (factor j m) - (factor j m).derivative) hf_diff r))

private lemma faaGen_coeff_eq_faaPoly (k : ℕ) (r : Fin 4 → ℕ) :
    (faaGen r).coeff k * Polynomial.C (k.factorial : ℂ) = faaPoly k r := by
  induction k generalizing r with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, map_one, mul_one, faaPoly, faaGen,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    by_cases hr : r = 0
    · subst hr; simp
    · rw [if_neg hr]
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, r j ≠ 0 := Function.ne_iff.mp hr
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hs0 : (shiftDiff (gamma0Poly j)).eval 0 = 0 := by
        simp [shiftDiff, Polynomial.eval_comp, Polynomial.eval_map]
      simp [hs0, zero_pow hj]
  | succ k ih =>
    have hmd := congr_arg (fun Q : Polynomial (Polynomial ℂ) => Q.coeff k) (map_deriv_faaGen r)
    simp only [coeff_coeffDeriv, Polynomial.coeff_sub, Polynomial.coeff_derivative,
      Polynomial.finsetSum_coeff] at hmd
    have hmul := congr_arg (· * Polynomial.C (k.factorial : ℂ)) hmd
    have hderiv_ih : ((faaGen r).coeff k).derivative * Polynomial.C (k.factorial : ℂ) =
        (faaPoly k r).derivative := by
      rw [← ih r, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]
    have hsucc : (faaGen r).coeff (k + 1) * ((k : Polynomial ℂ) + 1) *
        Polynomial.C (k.factorial : ℂ) =
        (faaGen r).coeff (k + 1) * Polynomial.C ((k + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Polynomial.C_mul]; simp only [Polynomial.C_eq_natCast]; push_cast; ring
    have hsum : (∑ j : Fin 4,
          (if r j = 0 then (0 : Polynomial (Polynomial ℂ))
           else Polynomial.C (gamma0Poly j).derivative * faaGen (r - Pi.single j 1)).coeff k) *
        Polynomial.C (k.factorial : ℂ) =
        ∑ j : Fin 4,
          if r j = 0 then 0
          else (gamma0Poly j).derivative * faaPoly k (r - Pi.single j 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · simp
      · rw [Polynomial.coeff_C_mul, mul_assoc, ih]
    rw [sub_mul, hderiv_ih, hsucc, hsum] at hmul
    rw [faaPoly]
    linear_combination -hmul

private lemma faaPoly_eval_zero (k : ℕ) (r : Fin 4 → ℕ) :
    (k.factorial : ℂ)⁻¹ * (faaPoly k r).eval 0 =
      (∏ j : Fin 4,
        Polynomial.C ((r j).factorial : ℂ)⁻¹ * (gamma0Poly j) ^ (r j)).coeff k := by
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 := congr_arg (Polynomial.eval 0) (faaGen_coeff_eq_faaPoly k r)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1
  have h2 : (k.factorial : ℂ)⁻¹ * (faaPoly k r).eval 0 = ((faaGen r).coeff k).eval 0 := by
    rw [← h1, mul_comm (Polynomial.eval 0 ((faaGen r).coeff k)), ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [h2]
  have hmap : ((faaGen r).coeff k).eval 0 =
      ((faaGen r).map (Polynomial.evalRingHom 0)).coeff k := by
    simp [Polynomial.coeff_map]
  rw [hmap]
  congr 1
  unfold faaGen
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsd : (shiftDiff (gamma0Poly j)).map (Polynomial.evalRingHom 0) = gamma0Poly j := by
    have hcomp : ∀ g : Polynomial ℂ,
        ((g.map Polynomial.C).comp (Polynomial.C Polynomial.X + Polynomial.X)).map
          (Polynomial.evalRingHom 0) = g := by
      intro g
      induction g using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.map_add, Polynomial.add_comp, hp, hq]
      | monomial n a => simp [Polynomial.map_monomial, Polynomial.monomial_comp, Polynomial.C_mul_X_pow_eq_monomial]
    simp [shiftDiff, hcomp, gamma0Poly_eval_zero j]
  simp [hsd]

/-- Specialized evaluation of `(k!)⁻¹ * (faaPoly k r).eval 0` for `k = 9` and `k = 11`:
in BOTH cases only `r = ![1, 1, 0, 0]` contributes, with coefficient `1`. -/
private lemma prod_gamma0Poly_coeff_9_11 (r : Fin 4 → ℕ) :
    let P : Polynomial ℂ :=
      ∏ j : Fin 4, Polynomial.C ((r j).factorial : ℂ)⁻¹ * (gamma0Poly j) ^ (r j)
    let r11 : Fin 4 → ℕ := ![1, 1, 0, 0]
    P.coeff 9 = (if r = r11 then 1 else 0) ∧
    P.coeff 11 = (if r = r11 then 1 else 0) := by
  intro P r11
  have hP : P =
      Polynomial.C (((r 0).factorial : ℂ)⁻¹ * ((r 1).factorial : ℂ)⁻¹ *
        ((r 2).factorial : ℂ)⁻¹ * ((r 3).factorial : ℂ)⁻¹) *
      (Polynomial.X ^ (4 * r 0 + 12 * r 2 + 13 * r 3) *
        (Polynomial.X ^ 5 + Polynomial.X ^ 7) ^ (r 1)) := by
    simp only [P, Fin.prod_univ_four, gamma0Poly, Matrix.cons_val_zero, Matrix.cons_val,
      ← pow_mul, pow_add, Polynomial.C_mul]
    ring
  by_cases hbound : 4 * r 0 + 5 * r 1 + 12 * r 2 + 13 * r 3 ≤ 11
  · have hr2 : r 2 = 0 := by omega
    have hr3 : r 3 = 0 := by omega
    have hr1 : r 1 ≤ 2 := by omega
    have hr0 : r 0 ≤ 2 := by omega
    have hcases : (r 0 = 0 ∧ r 1 = 0) ∨ (r 0 = 1 ∧ r 1 = 0) ∨ (r 0 = 2 ∧ r 1 = 0) ∨
        (r 0 = 0 ∧ r 1 = 1) ∨ (r 0 = 0 ∧ r 1 = 2) ∨ (r 0 = 1 ∧ r 1 = 1) := by omega
    have hne_of : ∀ a b, r 0 = a → r 1 = b → ¬(a = 1 ∧ b = 1) → r ≠ r11 := by
      rintro a b ha hb hab heq
      apply hab
      exact ⟨by simpa [r11, ha] using congr_fun heq 0,
             by simpa [r11, hb] using congr_fun heq 1⟩
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [if_neg (hne_of 0 0 h0 h1 (by omega)), hP, h0, h1, hr2, hr3]; simp [Polynomial.coeff_one]
    · rw [if_neg (hne_of 1 0 h0 h1 (by omega)), hP, h0, h1, hr2, hr3]; simp [Polynomial.coeff_X_pow]
    · rw [if_neg (hne_of 2 0 h0 h1 (by omega)), hP, h0, h1, hr2, hr3]; simp [Polynomial.coeff_X_pow]
    · rw [if_neg (hne_of 0 1 h0 h1 (by omega)), hP, h0, h1, hr2, hr3]
      simp [Polynomial.coeff_X_pow]
    · rw [if_neg (hne_of 0 2 h0 h1 (by omega)), hP, h0, h1, hr2, hr3]
      have hsq : (Polynomial.X ^ 5 + Polynomial.X ^ 7 : Polynomial ℂ) ^ 2 =
          Polynomial.X ^ 10 + Polynomial.C 2 * Polynomial.X ^ 12 + Polynomial.X ^ 14 := by
        rw [show (Polynomial.C (2 : ℂ)) = 2 from rfl]; ring
      rw [hsq]; simp [Polynomial.coeff_X_pow]
    · have heq : r = r11 := by ext i; fin_cases i <;> simp [r11, h0, h1, hr2, hr3]
      rw [if_pos heq, hP, h0, h1, hr2, hr3]
      have h911 : (Polynomial.X ^ 4 * (Polynomial.X ^ 5 + Polynomial.X ^ 7) : Polynomial ℂ) =
          Polynomial.X ^ 9 + Polynomial.X ^ 11 := by ring
      simp [h911, Polynomial.coeff_X_pow]
  · have hne : r ≠ r11 := by
      rintro rfl
      simp [r11] at hbound
    rw [if_neg hne, hP]
    have hfactor : Polynomial.X ^ 5 + Polynomial.X ^ 7 =
        (Polynomial.X : Polynomial ℂ) ^ 5 * (1 + Polynomial.X ^ 2) := by ring
    set M : ℕ := 4 * r 0 + 12 * r 2 + 13 * r 3 + 5 * r 1
    have hpow : (Polynomial.X : Polynomial ℂ) ^ (4 * r 0 + 12 * r 2 + 13 * r 3) *
        (Polynomial.X ^ 5 + Polynomial.X ^ 7) ^ (r 1) =
        Polynomial.X ^ M * (1 + Polynomial.X ^ 2) ^ (r 1) := by
      rw [hfactor, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    rw [hpow]
    have hM9 : 9 < M := by omega
    have hM11 : 11 < M := by omega
    refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (not_le_of_gt hM9), mul_zero]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (not_le_of_gt hM11), mul_zero]

/-- Core identity on any single smooth `F`: `(9!)⁻¹ ∂_{t̄}^9(F ∘ γ₀)(0) = (11!)⁻¹ ∂_{t̄}^11(F ∘ γ₀)(0)`. -/
private lemma dBar_9_eq_11_single {F : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (h0W : (0 : Fin 4 → ℂ) ∈ W) (hF : ContDiffOn ℝ ∞ F W) :
    ((9 : ℕ).factorial : ℂ)⁻¹ * dBar^[9] (F ∘ gamma0) 0 =
      ((11 : ℕ).factorial : ℂ)⁻¹ * dBar^[11] (F ∘ gamma0) 0 := by
  have hg0 : gamma0 0 = 0 := by ext i; fin_cases i <;> simp [gamma0]
  have h0pre : (0 : ℂ) ∈ gamma0 ⁻¹' W := by simpa [hg0] using h0W
  set r11 : Fin 4 → ℕ := ![1, 1, 0, 0]
  have heval : ∀ k : ℕ,
      (k.factorial : ℂ)⁻¹ * dBar^[k] (F ∘ gamma0) 0 =
        ∑ r ∈ idxBox k,
          ((∏ j : Fin 4,
            Polynomial.C ((r j).factorial : ℂ)⁻¹ * (gamma0Poly j) ^ (r j)).coeff k) *
            pBarIter r F 0 := by
    intro k
    rw [dBar_iter_comp_gamma0 hW hF k h0pre]; dsimp only
    rw [map_zero, hg0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, faaPoly_eval_zero]
  rw [heval 9, heval 11]
  have hr9 : r11 ∈ idxBox 9 := by
    simp only [idxBox, Fintype.mem_piFinset, Finset.mem_range]
    intro i; fin_cases i <;> simp [r11]
  have hr11 : r11 ∈ idxBox 11 := by
    simp only [idxBox, Fintype.mem_piFinset, Finset.mem_range]
    intro i; fin_cases i <;> simp [r11]
  have hc9 : ∀ r : Fin 4 → ℕ,
      (∏ j : Fin 4, Polynomial.C ((r j).factorial : ℂ)⁻¹ * (gamma0Poly j) ^ (r j)).coeff 9 =
        if r = r11 then 1 else 0 := fun r => (prod_gamma0Poly_coeff_9_11 r).1
  have hc11 : ∀ r : Fin 4 → ℕ,
      (∏ j : Fin 4, Polynomial.C ((r j).factorial : ℂ)⁻¹ * (gamma0Poly j) ^ (r j)).coeff 11 =
        if r = r11 then 1 else 0 := fun r => (prod_gamma0Poly_coeff_9_11 r).2
  have hs9 : ∑ r ∈ idxBox 9,
      ((∏ j : Fin 4, Polynomial.C ((r j).factorial : ℂ)⁻¹ * (gamma0Poly j) ^ (r j)).coeff 9) *
        pBarIter r F 0 = pBarIter r11 F 0 := by
    rw [Finset.sum_eq_single r11]
    · rw [hc9, if_pos rfl, one_mul]
    · intro r _ hne; rw [hc9, if_neg hne, zero_mul]
    · intro h; exact (h hr9).elim
  have hs11 : ∑ r ∈ idxBox 11,
      ((∏ j : Fin 4, Polynomial.C ((r j).factorial : ℂ)⁻¹ * (gamma0Poly j) ^ (r j)).coeff 11) *
        pBarIter r F 0 = pBarIter r11 F 0 := by
    rw [Finset.sum_eq_single r11]
    · rw [hc11, if_pos rfl, one_mul]
    · intro r _ hne; rw [hc11, if_neg hne, zero_mul]
    · intro h; exact (h hr11).elim
  rw [hs9, hs11]

/-- Finite sums of `P(t) * F(γ₀(t))` (`P ∈ ℂ[t]`, `F` smooth on `W`) are closed under `dHol`
and inherit the `(9!)⁻¹ ∂_{t̄}^9 = (11!)⁻¹ ∂_{t̄}^11` relation at `0`. -/
private def IsHolComb (W : Set (Fin 4 → ℂ)) (h : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Polynomial ℂ) (F : Fin m → (Fin 4 → ℂ) → ℂ),
    (∀ i, ContDiffOn ℝ ∞ (F i) W) ∧
    EqOn h (fun t => ∑ i : Fin m, (P i).eval t * F i (gamma0 t)) (gamma0 ⁻¹' W)

private lemma isHolComb_dHol {W : Set (Fin 4 → ℂ)} (hW : IsOpen W) {h : ℂ → ℂ}
    (hh : IsHolComb W h) : IsHolComb W (dHol h) := by
  rcases hh with ⟨m, P, F, hF, heq⟩
  have hU : IsOpen (gamma0 ⁻¹' W) := continuous_gamma0.isOpen_preimage W hW
  let e : Fin (m + m * 4) ≃ Fin m ⊕ (Fin m × Fin 4) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  let P' : Fin (m + m * 4) → Polynomial ℂ := fun k =>
    match e k with
    | Sum.inl i => (P i).derivative
    | Sum.inr (i, j) => P i * (gamma0Poly j).derivative
  let F' : Fin (m + m * 4) → (Fin 4 → ℂ) → ℂ := fun k =>
    match e k with
    | Sum.inl i => F i
    | Sum.inr (i, j) => pHol j (F i)
  refine ⟨m + m * 4, P', F', ?_, ?_⟩
  · intro k
    simp only [F']
    cases e k with
    | inl i => exact hF i
    | inr ij => exact contDiffOn_pHol ij.2 hW (hF ij.1)
  · intro t ht
    have hev : h =ᶠ[𝓝 t] fun w => ∑ i : Fin m, (P i).eval w * F i (gamma0 w) := by
      filter_upwards [hU.mem_nhds ht] with w hw using heq hw
    rw [dHol_congr hev]
    have hdP : ∀ i, DifferentiableAt ℝ (fun w => (P i).eval w) t := fun i =>
      ((P i).hasDerivAt t).differentiableAt.restrictScalars ℝ
    have hdF : ∀ i, DifferentiableAt ℝ (F i) (gamma0 t) := fun i =>
      ((hF i).contDiffAt (hW.mem_nhds ht)).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ gamma0 t :=
      contDiff_gamma0_real.contDiffAt.differentiableAt (by simp)
    have hdFg : ∀ i, DifferentiableAt ℝ (fun w => F i (gamma0 w)) t := fun i => (hdF i).comp t hdg
    rw [dHol_sum Finset.univ (fun i w => (P i).eval w * F i (gamma0 w)) fun i _ => (hdP i).mul (hdFg i)]
    have hstep : ∀ i : Fin m,
        dHol (fun w => (P i).eval w * F i (gamma0 w)) t =
          (P i).derivative.eval t * F i (gamma0 t) +
            ∑ j : Fin 4, (P i * (gamma0Poly j).derivative).eval t *
              pHol j (F i) (gamma0 t) := by
      intro i
      rw [dHol_mul (hdP i) (hdFg i), dHol_of_hasDerivAt ((P i).hasDerivAt t)]
      change _ + (P i).eval t * dHol (F i ∘ gamma0) t = _
      rw [dHol_comp_gamma0 (hdF i), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Polynomial.eval_mul, gamma0Poly_deriv_eval, mul_assoc]
    simp_rw [hstep, Finset.sum_add_distrib]
    symm
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, P', F', Equiv.apply_symm_apply]

private lemma isHolComb_dHol_iter {F : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) (K : ℕ) :
    IsHolComb W (dHol^[K] (F ∘ gamma0)) := by
  induction K with
  | zero =>
    exact ⟨1, fun _ => 1, fun _ => F, fun _ => hF, fun t _ => by simp⟩
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    exact isHolComb_dHol hW ih

private lemma dBar_iter_poly_mul (P : Polynomial ℂ) {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) :
    EqOn (dBar^[k] (fun t => P.eval t * g t)) (fun t => P.eval t * dBar^[k] g t) U := by
  have hg_k : ∀ m, ContDiffOn ℝ ∞ (dBar^[m] g) U := by
    intro m; induction m with
    | zero => exact hg
    | succ m ih => rw [Function.iterate_succ_apply']; exact contDiffOn_dBar hU ih
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : dBar^[k] (fun w => P.eval w * g w) =ᶠ[𝓝 t] fun w => P.eval w * dBar^[k] g w := by
      filter_upwards [hU.mem_nhds ht] with w hw using ih hw
    rw [dBar_congr hev,
      dBar_mul ((P.hasDerivAt t).differentiableAt.restrictScalars ℝ)
        (((hg_k k).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)),
      dBar_of_hasDerivAt (P.hasDerivAt t), zero_mul, zero_add]

private lemma dBar_iter_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) (k : ℕ) :
    EqOn (dBar^[k] (fun t => ∑ i ∈ s, f i t)) (fun t => ∑ i ∈ s, dBar^[k] (f i) t) U := by
  have hfk : ∀ m, ∀ i ∈ s, ContDiffOn ℝ ∞ (dBar^[m] (f i)) U := by
    intro m; induction m with
    | zero => exact hf
    | succ m ih =>
      intro i hi; rw [Function.iterate_succ_apply']; exact contDiffOn_dBar hU (ih i hi)
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    have hev : dBar^[k] (fun w => ∑ i ∈ s, f i w) =ᶠ[𝓝 t]
        fun w => ∑ i ∈ s, dBar^[k] (f i) w := by
      filter_upwards [hU.mem_nhds ht] with w hw using ih hw
    rw [dBar_congr hev, dBar_sum s _ fun i hi =>
      ((hfk k i hi).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)]
    simp [Function.iterate_succ_apply']

private lemma dBar_iter_congr_open {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : EqOn f₁ f₂ U) (k : ℕ) : EqOn (dBar^[k] f₁) (dBar^[k] f₂) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro t ht
    simp only [Function.iterate_succ_apply']
    exact dBar_congr (by filter_upwards [hU.mem_nhds ht] with w hw using ih hw)

private lemma dHol_iter_congr_open {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : EqOn f₁ f₂ U) (k : ℕ) : EqOn (dHol^[k] f₁) (dHol^[k] f₂) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro t ht
    simp only [Function.iterate_succ_apply']
    exact dHol_congr (by filter_upwards [hU.mem_nhds ht] with w hw using ih hw)

/-- Full Taylor-ratio obstruction: for any `C^∞` ambient function `f` near `0 ∈ ℂ⁴` and any `K`,
`(9!)⁻¹ ∂_t^K ∂_{t̄}^9(f ∘ γ₀)(0) = (11!)⁻¹ ∂_t^K ∂_{t̄}^11(f ∘ γ₀)(0)`. -/
private lemma obstruction_9_eq_11 {f : (Fin 4 → ℂ) → ℂ} {W : Set (Fin 4 → ℂ)}
    (hW : IsOpen W) (h0W : (0 : Fin 4 → ℂ) ∈ W) (hf : ContDiffOn ℝ ∞ f W) (K : ℕ) :
    ((9 : ℕ).factorial : ℂ)⁻¹ * dHol^[K] (dBar^[9] (f ∘ gamma0)) 0 =
      ((11 : ℕ).factorial : ℂ)⁻¹ * dHol^[K] (dBar^[11] (f ∘ gamma0)) 0 := by
  have hU : IsOpen (gamma0 ⁻¹' W) := continuous_gamma0.isOpen_preimage W hW
  have hg0 : gamma0 0 = 0 := by ext i; fin_cases i <;> simp [gamma0]
  have h0U : (0 : ℂ) ∈ gamma0 ⁻¹' W := by simpa [hg0] using h0W
  have hfg : ContDiffOn ℝ ∞ (f ∘ gamma0) (gamma0 ⁻¹' W) :=
    hf.comp contDiff_gamma0_real.contDiffOn fun _ h => h
  rw [dHol_dBar_iter_comm hU hfg K 9 h0U, dHol_dBar_iter_comm hU hfg K 11 h0U]
  rcases isHolComb_dHol_iter hW hf K with ⟨m, P, F, hF, heq⟩
  have hval : ∀ k : ℕ,
      (k.factorial : ℂ)⁻¹ * dBar^[k] (dHol^[K] (f ∘ gamma0)) 0 =
        ∑ i : Fin m, (P i).eval 0 * ((k.factorial : ℂ)⁻¹ * dBar^[k] (F i ∘ gamma0) 0) := by
    intro k
    rw [dBar_iter_congr_open hU heq k h0U,
      dBar_iter_sum Finset.univ (fun i t => (P i).eval t * F i (gamma0 t)) hU (fun i _ =>
        (((Differentiable.contDiff (n := ∞) (fun w => ((P i).hasDerivAt w).differentiableAt)).restrict_scalars ℝ).contDiffOn).mul
          ((hF i).comp contDiff_gamma0_real.contDiffOn fun _ h => h)) k h0U,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := dBar_iter_poly_mul (P i) hU
      ((hF i).comp contDiff_gamma0_real.contDiffOn fun _ h => h) k h0U
    change (k.factorial : ℂ)⁻¹ * dBar^[k] (fun t => (P i).eval t * (F i ∘ gamma0) t) 0 = _
    rw [hi]; ring
  rw [hval 9, hval 11]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dBar_9_eq_11_single hW h0W (hF i)]

/-- Monomial differentiation `∂_t^K ∂_{t̄}^L (t^a * conj(t)^b)`. -/
private lemma dHol_iter_pow (a K : ℕ) :
    dHol^[K] (fun t : ℂ => t ^ a) =
      fun t => (Nat.descFactorial a K : ℂ) * t ^ (a - K) := by
  induction K with
  | zero => ext t; simp
  | succ K ih =>
    ext t
    rw [Function.iterate_succ_apply', ih]
    by_cases hle : a - K = 0
    · have : a ≤ K := by omega
      have h0 : Nat.descFactorial a K = 0 ∨ a - K = 0 := Or.inr hle
      rw [hle, Nat.descFactorial_succ, hle]
      simp only [pow_zero, mul_one, zero_mul, Nat.cast_zero]
      exact dHol_of_hasDerivAt (hasDerivAt_const t _)
    · have hd : HasDerivAt (fun w : ℂ => (Nat.descFactorial a K : ℂ) * w ^ (a - K))
          ((Nat.descFactorial a K : ℂ) * (((a - K : ℕ) : ℂ) * t ^ (a - K - 1))) t :=
        (hasDerivAt_pow (a - K) t).const_mul _
      rw [dHol_of_hasDerivAt hd, Nat.descFactorial_succ, Nat.sub_add_eq]
      push_cast; ring

private lemma dBar_iter_conj_pow (b L : ℕ) :
    dBar^[L] (fun t : ℂ => (starRingEnd ℂ t) ^ b) =
      fun t => (Nat.descFactorial b L : ℂ) * (starRingEnd ℂ t) ^ (b - L) := by
  induction L with
  | zero => ext t; simp
  | succ L ih =>
    ext t
    rw [Function.iterate_succ_apply', ih]
    by_cases hle : b - L = 0
    · rw [hle, Nat.descFactorial_succ, hle]
      simp only [pow_zero, mul_one, zero_mul, Nat.cast_zero]
      exact dBar_of_hasDerivAt (hasDerivAt_const t _)
    · have hfn : (fun w : ℂ => (Nat.descFactorial b L : ℂ) * (starRingEnd ℂ w) ^ (b - L)) =
          fun w => starRingEnd ℂ ((Nat.descFactorial b L : ℂ) * w ^ (b - L)) := by
        ext w; simp
      rw [hfn, dBar_conj_of_hasDerivAt ((hasDerivAt_pow (b - L) t).const_mul _),
        Nat.descFactorial_succ, Nat.sub_add_eq]
      simp; ring

private lemma dHol_dBar_monomial_zero (a b K L : ℕ) :
    dHol^[K] (dBar^[L] (fun t : ℂ => t ^ a * (starRingEnd ℂ t) ^ b)) 0 =
      if a = K ∧ b = L then (K.factorial : ℂ) * (L.factorial : ℂ) else 0 := by
  have h1 : dBar^[L] (fun t : ℂ => t ^ a * (starRingEnd ℂ t) ^ b) =
      fun t => t ^ a * ((Nat.descFactorial b L : ℂ) * (starRingEnd ℂ t) ^ (b - L)) := by
    ext t
    have hcb : ContDiffOn ℝ ∞ (fun w : ℂ => (starRingEnd ℂ w) ^ b) univ :=
      ((Complex.conjCLE.contDiff).pow b).contDiffOn
    have h := dBar_iter_poly_mul (Polynomial.X ^ a) isOpen_univ hcb L (mem_univ t)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [h, dBar_iter_conj_pow]
  rw [h1]
  have h2 : ∀ M : ℕ,
      dHol^[M] (fun t : ℂ => t ^ a *
        ((Nat.descFactorial b L : ℂ) * (starRingEnd ℂ t) ^ (b - L))) =
      fun t => dHol^[M] (fun w : ℂ => w ^ a) t *
        ((Nat.descFactorial b L : ℂ) * (starRingEnd ℂ t) ^ (b - L)) := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      ext t
      rw [Function.iterate_succ_apply', ih]
      have hd1 : DifferentiableAt ℝ (dHol^[M] fun w : ℂ => w ^ a) t := by
        rw [dHol_iter_pow]
        exact (((hasDerivAt_pow _ t).const_mul _).differentiableAt).restrictScalars ℝ
      have hconj_fn : (fun w : ℂ =>
            (Nat.descFactorial b L : ℂ) * (starRingEnd ℂ w) ^ (b - L)) =
          fun w => starRingEnd ℂ ((Nat.descFactorial b L : ℂ) * w ^ (b - L)) := by
        ext w; simp
      have hd2 : DifferentiableAt ℝ
          (fun w : ℂ => (Nat.descFactorial b L : ℂ) * (starRingEnd ℂ w) ^ (b - L)) t := by
        rw [hconj_fn]
        exact Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp t
          ((((hasDerivAt_pow _ t).const_mul _).differentiableAt).restrictScalars ℝ)
      rw [dHol_mul hd1 hd2]
      have hz2 : dHol (fun w : ℂ =>
          (Nat.descFactorial b L : ℂ) * (starRingEnd ℂ w) ^ (b - L)) t = 0 := by
        rw [hconj_fn]
        exact dHol_conj_of_hasDerivAt ((hasDerivAt_pow _ t).const_mul _)
      rw [hz2, mul_zero, add_zero, Function.iterate_succ_apply']
  rw [h2 K, dHol_iter_pow]
  by_cases hab : a = K ∧ b = L
  · rcases hab with ⟨rfl, rfl⟩
    simp [Nat.descFactorial_self]
  · dsimp only; rw [if_neg hab, map_zero]
    by_cases ha : a = K
    · have hb : b ≠ L := fun h => hab ⟨ha, h⟩
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

private lemma dHol_iter_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (K : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    dHol^[K] (fun t => ∑ i ∈ s, f i t) = fun t => ∑ i ∈ s, dHol^[K] (f i) t := by
  have hfk : ∀ m, ∀ i ∈ s, ContDiff ℝ ∞ (dHol^[m] (f i)) := by
    intro m; induction m with
    | zero => exact hf
    | succ m ih =>
      intro i hi; rw [Function.iterate_succ_apply']
      exact contDiffOn_univ.mp
        (contDiffOn_dHol isOpen_univ (ih i hi).contDiffOn)
  induction K with
  | zero => rfl
  | succ K ih =>
    ext t
    rw [Function.iterate_succ_apply', ih, dHol_sum s _ fun i hi =>
      (hfk K i hi).contDiffAt.differentiableAt (by simp)]
    simp [Function.iterate_succ_apply']

private lemma dHol_iter_const_mul (c : ℂ) (f : ℂ → ℂ) (K : ℕ) (hf : ContDiff ℝ ∞ f) :
    dHol^[K] (fun t => c * f t) = fun t => c * dHol^[K] f t := by
  have hfk : ∀ m, ContDiff ℝ ∞ (dHol^[m] f) := by
    intro m; induction m with
    | zero => exact hf
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact contDiffOn_univ.mp (contDiffOn_dHol isOpen_univ ih.contDiffOn)
  induction K with
  | zero => rfl
  | succ K ih =>
    ext t
    rw [Function.iterate_succ_apply', ih,
      dHol_mul (differentiableAt_const c) ((hfk K).contDiffAt.differentiableAt (by simp)),
      dHol_of_hasDerivAt (hasDerivAt_const t c), zero_mul, zero_add,
      Function.iterate_succ_apply']

private lemma dBar_iter_const_mul (c : ℂ) (f : ℂ → ℂ) (L : ℕ) (hf : ContDiff ℝ ∞ f) :
    dBar^[L] (fun t => c * f t) = fun t => c * dBar^[L] f t := by
  have hfk : ∀ m, ContDiff ℝ ∞ (dBar^[m] f) := by
    intro m; induction m with
    | zero => exact hf
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact contDiffOn_univ.mp (contDiffOn_dBar isOpen_univ ih.contDiffOn)
  induction L with
  | zero => rfl
  | succ L ih =>
    ext t
    rw [Function.iterate_succ_apply', ih,
      dBar_mul (differentiableAt_const c) ((hfk L).contDiffAt.differentiableAt (by simp)),
      dBar_of_hasDerivAt (hasDerivAt_const t c), zero_mul, zero_add,
      Function.iterate_succ_apply']

/-! ### Section 6: Linear independence of `{[η_n]}_{n ∈ ℕ}` in `H^{0, 1}_{∂̄}(X0)` -/

/-- The Dolbeault cohomology class `[η_n] ∈ H^{0, 1}_{∂̄}(curveSpace)`. -/
noncomputable def etaClass (n : ℕ) : dolbeaultCohomology curveSpace 0 1 :=
  Submodule.Quotient.mk
    ⟨regFormEval (etaForm n), Submodule.subset_span ⟨etaForm n, isDolbeaultClosed_etaForm n, rfl⟩⟩

private lemma linearIndependent_etaClass : LinearIndependent ℂ etaClass := by
  rw [linearIndependent_iff']
  intro F c hsum
  have hmem : (∑ n ∈ F, c n • regFormEval (etaForm n)) ∈ dolbeaultExact curveSpace 0 1 := by
    let qmap := ((dolbeaultExact curveSpace 0 1).comap (dolbeaultClosed curveSpace 0 1).subtype).mkQ
    have hq : qmap (∑ n ∈ F, c n • (⟨regFormEval (etaForm n),
          Submodule.subset_span ⟨etaForm n, isDolbeaultClosed_etaForm n, rfl⟩⟩ :
          dolbeaultClosed curveSpace 0 1)) = 0 := by
      rw [map_sum]; simpa only [qmap, Submodule.mkQ_apply, etaClass, map_smul] using hsum
    change Submodule.Quotient.mk _ = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
    simpa using hq
  rcases (mem_dolbeaultExact_zero_one_iff curveSpace _).mp hmem with ⟨ηsum, ⟨β, hβ, _, hβeq⟩, hηeval⟩
  have hβeq' : ∀ r z, z ∈ r.target → ∀ v,
      (∑ n ∈ F, c n • etaForm n) r z v = rawDbar (p := 0) (q := 0) (β r) z v := by
    intro r z hz v
    have h1 := congr_fun (congr_fun (congr_fun hηeval r) z) v
    have hsum_app : (∑ n ∈ F, c n • etaForm n) r z v = ∑ n ∈ F, c n * etaForm n r z v := by
      have : ∀ (s : Finset ℕ), (∑ n ∈ s, c n • etaForm n) r z v = ∑ n ∈ s, c n * etaForm n r z v := by
        intro s; induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      exact this F
    have h1' : ηsum r z v = ∑ n ∈ F, c n * etaForm n r z v := by
      simpa [regFormEval, Finset.sum_apply] using h1
    rw [hsum_app, ← h1', hβeq r z hz v]
  -- Pull back `β` near the singular point `((0 : ℂ) : X0)` in `chart0`.
  have h0c : ((0 : ℂ) : X0) ∈ chart0.source := (OnePoint.infty_ne_coe 0).symm
  rcases hβ.2 chart0 (Or.inl rfl) ((0 : ℂ) : X0) h0c with ⟨W, hW, h0W, _, α, hα, _, hαeq⟩
  have hg0 : gamma0 0 = 0 := by ext i; fin_cases i <;> simp [gamma0]
  have h0W' : (0 : Fin 4 → ℂ) ∈ W := by rw [chart0_toFun_coe, hg0] at h0W; exact h0W
  set f : (Fin 4 → ℂ) → ℂ := fun u => α u Fin.elim0
  have hf : ContDiffOn ℝ ∞ f W :=
    (ContinuousAlternatingMap.apply ℝ (Fin 4 → ℂ) ℂ Fin.elim0).contDiff.comp_contDiffOn hα
  have hU : IsOpen (gamma0 ⁻¹' W) := continuous_gamma0.isOpen_preimage W hW
  rcases Metric.isOpen_iff.mp hU 0 (by show gamma0 0 ∈ W; rwa [hg0]) with ⟨δ₁, hδ₁, hballW⟩
  have hsq0 : sqNorm4 (gamma0 0) < 1 / 4 := by
    rw [hg0]; unfold sqNorm4; norm_num
  have hopen_sq : IsOpen {t : ℂ | sqNorm4 (gamma0 t) < 1 / 4} :=
    isOpen_lt (contDiff_sqNorm4.continuous.comp continuous_gamma0) continuous_const
  rcases Metric.isOpen_iff.mp hopen_sq 0 hsq0 with ⟨δ₂, hδ₂, hballSq⟩
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set rhs : ℂ → ℂ := fun t =>
    ∑ n ∈ F, c n * (5 * (t ^ (4 * n) * (starRingEnd ℂ t) ^ 8) +
      7 * (t ^ (4 * n) * (starRingEnd ℂ t) ^ 10))
  -- For `0 < ‖t‖ < δ`, evaluate `∑ c_n η_n = ∂̄ β` on `puncRegChart` at `fun _ => t` and `fun _ => 1`.
  have hpde_punc : ∀ t : ℂ, t ≠ 0 → ‖t‖ < δ → dBar (f ∘ gamma0) t = rhs t := by
    intro t ht htδ
    have htW : gamma0 t ∈ W :=
      hballW (by simpa using lt_of_lt_of_le htδ (min_le_left _ _))
    have htSq : sqNorm4 (gamma0 t) ≤ 1 / 4 :=
      le_of_lt (hballSq (by simpa using lt_of_lt_of_le htδ (min_le_right _ _)))
    set z : Fin 1 → ℂ := fun _ => t
    set e1 : Fin 1 → (Fin 1 → ℂ) := fun _ => fun _ => 1
    have hzt : z ∈ puncRegChart.target := ht
    have heq := (hβeq' puncRegChart z hzt e1).symm
    -- RHS of `heq` is `rhs t`:
    have hlhs : (∑ n ∈ F, c n • etaForm n) puncRegChart z e1 = rhs t := by
      have hne_inf : puncRegChart.invFun z ≠ (OnePoint.infty : X0) := (OnePoint.infty_ne_coe t).symm
      have hfn : chart0.toFun ∘ puncRegChart.invFun = fun w : Fin 1 → ℂ => gamma0 (w 0) := rfl
      have hfd : fderiv ℝ (fun w : Fin 1 → ℂ => gamma0 (w 0)) z (fun _ => 1) =
          gamma0Deriv t := by
        have h1 : HasFDerivAt (fun w : Fin 1 → ℂ => w 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0) z :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
        have h2 : HasFDerivAt (fun w : Fin 1 → ℂ => gamma0 (w 0)) _ z :=
          HasFDerivAt.comp (g := gamma0) (f := fun w : Fin 1 → ℂ => w 0) z
            ((hasFDerivAt_gamma0 t).restrictScalars ℝ) h1
        rw [h2.fderiv]; simp
      have heval_n : ∀ n : ℕ, etaForm n puncRegChart z e1 =
          5 * (t ^ (4 * n) * (starRingEnd ℂ t) ^ 8) +
            7 * (t ^ (4 * n) * (starRingEnd ℂ t) ^ 10) := by
        intro n
        have het : etaForm n puncRegChart z =
            formPullback (fun w : Fin 1 → ℂ => gamma0 (w 0)) (alphaForm n) z := by
          classical
          have hzt' : (z : Fin puncRegChart.dim → ℂ) ∈ puncRegChart.target := hzt
          have h1 : etaForm n puncRegChart z =
              (if puncRegChart.invFun z = (OnePoint.infty : X0) then 0
               else formPullback (chart0.toFun ∘ puncRegChart.invFun) (alphaForm n) z) := by
            unfold etaForm; exact dif_pos hzt'
          rw [h1, if_neg hne_inf]
          exact congr_arg (fun g => formPullback g (alphaForm n) z) hfn
        rw [het]
        change alphaForm n (gamma0 t) (fun _ => fderiv ℝ (fun w : Fin 1 → ℂ => gamma0 (w 0)) z (fun _ => 1)) = _
        rw [hfd]
        have hcut : cutoffBump (sqNorm4 (gamma0 t)) = 1 := cutoff_one_of_sqNorm_le htSq
        change (((cutoffBump (sqNorm4 (gamma0 t)) : ℝ) : ℂ) * (t ^ 4) ^ n * starRingEnd ℂ (t ^ 4)) *
            starRingEnd ℂ (5 * t ^ 4 + 7 * t ^ 6) = _
        rw [hcut]
        simp only [Complex.ofReal_one, one_mul, ← pow_mul, map_pow, map_add, map_mul, map_ofNat]
        ring
      have hsum_app : ∀ s : Finset ℕ, (∑ n ∈ s, c n • etaForm n) puncRegChart z e1 = ∑ n ∈ s, c n * etaForm n puncRegChart z e1 := by
        intro s; induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hsum_app F]; simp only [heval_n, rhs]
    -- LHS of `heq` is `dBar (f ∘ gamma0) t`:
    have hrhs : rawDbar (p := 0) (q := 0) (β puncRegChart) z e1 = dBar (f ∘ gamma0) t := by
      rw [rawDbar_zero_zero (β puncRegChart) z e1]
      have hloc : (fun w : Fin 1 → ℂ => β puncRegChart w Fin.elim0) =ᶠ[𝓝 z]
          fun w : Fin 1 → ℂ => f (gamma0 (w 0)) := by
        have h1 : {w : Fin 1 → ℂ | w 0 ≠ 0} ∈ 𝓝 z :=
          (isOpen_ne.preimage (continuous_apply 0)).mem_nhds ht
        have h2 : {w : Fin 1 → ℂ | ‖w 0‖ < δ₁} ∈ 𝓝 z :=
          (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).mem_nhds
            (lt_of_lt_of_le htδ (min_le_left _ _))
        filter_upwards [h1, h2] with w hw1 hw2
        set y : X0 := ((w 0 : ℂ) : X0)
        have hyr : y ∈ puncRegChart.source := by
          simp [puncRegChart, y, (OnePoint.infty_ne_coe _).symm, hw1]
        have hyc : y ∈ chart0.source := (OnePoint.infty_ne_coe _).symm
        have hyW : chart0.toFun y ∈ W := hballW (by simpa using hw2)
        have htw : puncRegChart.toFun y = w := by
          change (fun _ : Fin 1 => w 0) = w; ext i; rw [Subsingleton.elim i 0]
        have hpt : β puncRegChart (puncRegChart.toFun y) Fin.elim0 = f (gamma0 (w 0)) := by
          have h0 := congr_arg (fun θ => θ Fin.elim0) (hαeq puncRegChart y ⟨hyr, hyc⟩ hyW)
          change β puncRegChart (puncRegChart.toFun y) Fin.elim0 =
            α (chart0.toFun (puncRegChart.invFun (puncRegChart.toFun y))) _ at h0
          rw [puncRegChart.left_inv y hyr] at h0
          have hfe : (fderiv ℝ (chart0.toFun ∘ puncRegChart.invFun) (puncRegChart.toFun y) ∘
              (Fin.elim0 : Fin 0 → Fin puncRegChart.dim → ℂ)) = Fin.elim0 := by
            ext i; exact Fin.elim0 i
          exact h0.trans (congr_arg (α (gamma0 (w 0))) hfe)
        have htw' : puncRegChart.toFun y = (w : Fin puncRegChart.dim → ℂ) := htw
        rwa [htw'] at hpt
      have hfd_eq : fderiv ℝ (fun u : Fin puncRegChart.dim → ℂ => β puncRegChart u Fin.elim0) z =
          fderiv ℝ (fun w : Fin 1 → ℂ => f (gamma0 (w 0))) z := hloc.fderiv_eq
      rw [hfd_eq]
      have hfg_d : DifferentiableAt ℝ (f ∘ gamma0) t :=
        ((hf.contDiffAt (hW.mem_nhds htW)).differentiableAt (by simp)).comp t
          (contDiff_gamma0_real.contDiffAt.differentiableAt (by simp))
      have hproj : HasFDerivAt (fun w : Fin 1 → ℂ => w 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
      have hcomp : fderiv ℝ (fun w : Fin 1 → ℂ => (f ∘ gamma0) (w 0)) z =
          (fderiv ℝ (f ∘ gamma0) t).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0) :=
        (hfg_d.hasFDerivAt.comp z hproj).fderiv
      change (2 : ℂ)⁻¹ *
        (fderiv ℝ (fun w : Fin 1 → ℂ => (f ∘ gamma0) (w 0)) z (e1 0) +
         Complex.I * fderiv ℝ (fun w : Fin 1 → ℂ => (f ∘ gamma0) (w 0)) z (Complex.I • e1 0)) = _
      rw [hcomp]
      simp [dBar, e1]
    rw [← hrhs, heq, hlhs]
  -- Extend `dBar (f ∘ gamma0) = rhs` across `t = 0` by continuity on `Metric.ball 0 δ`.
  have hcont_rhs : ContDiff ℝ ∞ rhs := by
    refine ContDiff.sum fun n _ => contDiff_const.mul ?_
    have hc1 : ContDiff ℝ ∞ (fun t : ℂ => t) := contDiff_id
    have hc2 : ContDiff ℝ ∞ (fun t : ℂ => starRingEnd ℂ t) :=
      (Complex.conjCLE.contDiff)
    exact (contDiff_const.mul ((hc1.pow _).mul (hc2.pow 8))).add
      (contDiff_const.mul ((hc1.pow _).mul (hc2.pow 10)))
  have hpde : EqOn (dBar (f ∘ gamma0)) rhs (Metric.ball 0 δ) := by
    intro t ht
    have ht' : ‖t‖ < δ := by simpa using ht
    by_cases h0 : t = 0
    · subst h0
      have hfg_ball : ContDiffOn ℝ ∞ (f ∘ gamma0) (Metric.ball 0 δ) :=
        hf.comp contDiff_gamma0_real.contDiffOn fun w hw =>
          hballW (Metric.ball_subset_ball (min_le_left _ _) hw)
      have hc_l : ContinuousAt (dBar (f ∘ gamma0)) 0 :=
        (contDiffOn_dBar Metric.isOpen_ball hfg_ball).continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      have hc_r : ContinuousAt rhs 0 := hcont_rhs.continuous.continuousAt
      have hseq : Tendsto (fun k : ℕ => ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have hreal : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact (Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp hreal)
      have heq_seq : ∀ k : ℕ,
          dBar (f ∘ gamma0) ((δ / ((k : ℝ) + 2) : ℝ) : ℂ) =
            rhs ((δ / ((k : ℝ) + 2) : ℝ) : ℂ) := by
        intro k
        have hpos : 0 < δ / ((k : ℝ) + 2) := by positivity
        have hlt : δ / ((k : ℝ) + 2) < δ :=
          div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact hpde_punc _ (Complex.ofReal_ne_zero.mpr hpos.ne')
          (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos])
      exact tendsto_nhds_unique (hc_l.tendsto.comp hseq)
        ((hc_r.tendsto.comp hseq).congr fun k => (heq_seq k).symm)
    · exact hpde_punc t h0 ht'
  -- Differentiate both sides and apply `obstruction_9_eq_11` with `K = 4 * m`!
  intro m hm
  have hobs := obstruction_9_eq_11 hW h0W' hf (4 * m)
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ
  have hlhs_eq : ∀ L : ℕ,
      dHol^[4 * m] (dBar^[L + 1] (f ∘ gamma0)) 0 = dHol^[4 * m] (dBar^[L] rhs) 0 := by
    intro L
    simp only [Function.iterate_succ_apply]
    exact dHol_iter_congr_open Metric.isOpen_ball
      (dBar_iter_congr_open Metric.isOpen_ball hpde L) (4 * m) h0ball
  rw [hlhs_eq 8, hlhs_eq 10] at hobs
  -- Evaluate `dHol^[4 * m] (dBar^[L] rhs) 0` for `L = 8` and `L = 10`:
  have hrhs_eval : ∀ L : ℕ,
      dHol^[4 * m] (dBar^[L] rhs) 0 =
        c m * (((4 * m).factorial : ℂ) * (L.factorial : ℂ) *
          (if L = 8 then 5 else if L = 10 then 7 else 0)) := by
    intro L
    have hmon_cd : ∀ a b : ℕ,
        ContDiff ℝ ∞ (fun t : ℂ => t ^ a * (starRingEnd ℂ t) ^ b) := fun a b =>
      (contDiff_id.pow a).mul ((Complex.conjCLE.contDiff).pow b)
    have hterm_cd : ∀ n : ℕ, ContDiff ℝ ∞ (fun t : ℂ =>
        c n * (5 * (t ^ (4 * n) * (starRingEnd ℂ t) ^ 8) +
          7 * (t ^ (4 * n) * (starRingEnd ℂ t) ^ 10))) := fun n =>
      contDiff_const.mul ((contDiff_const.mul (hmon_cd _ 8)).add
        (contDiff_const.mul (hmon_cd _ 10)))
    have hB : dBar^[L] rhs = fun t => ∑ n ∈ F,
        c n * (5 * dBar^[L] (fun w : ℂ => w ^ (4 * n) * (starRingEnd ℂ w) ^ 8) t +
          7 * dBar^[L] (fun w : ℂ => w ^ (4 * n) * (starRingEnd ℂ w) ^ 10) t) := by
      ext t
      have hs := dBar_iter_sum F (fun n w =>
        c n * (5 * (w ^ (4 * n) * (starRingEnd ℂ w) ^ 8) +
          7 * (w ^ (4 * n) * (starRingEnd ℂ w) ^ 10))) isOpen_univ
        (fun n _ => (hterm_cd n).contDiffOn) L (mem_univ t)
      change dBar^[L] rhs t = _ at hs
      rw [hs]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [dBar_iter_const_mul (c n) _ L
        ((contDiff_const.mul (hmon_cd _ 8)).add (contDiff_const.mul (hmon_cd _ 10)))]
      have hadd := dBar_iter_sum (Finset.univ : Finset (Fin 2))
        ![fun w => 5 * (w ^ (4 * n) * (starRingEnd ℂ w) ^ 8),
          fun w => 7 * (w ^ (4 * n) * (starRingEnd ℂ w) ^ 10)] isOpen_univ
        (fun i _ => by
          fin_cases i <;> dsimp <;>
            exact (contDiff_const.mul (hmon_cd _ _)).contDiffOn) L (mem_univ t)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hadd
      dsimp only
      have hc5 := congr_fun (dBar_iter_const_mul 5 _ L (hmon_cd (4 * n) 8)) t
      have hc7 := congr_fun (dBar_iter_const_mul 7 _ L (hmon_cd (4 * n) 10)) t
      exact congr_arg (c n * ·) (hadd.trans (congr_arg₂ (· + ·) hc5 hc7))
    have hB_cd : ∀ a b : ℕ,
        ContDiff ℝ ∞ (dBar^[L] fun w : ℂ => w ^ a * (starRingEnd ℂ w) ^ b) := by
      intro a b; clear hB
      induction L with
      | zero => exact hmon_cd a b
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact contDiffOn_univ.mp (contDiffOn_dBar isOpen_univ ih.contDiffOn)
    rw [hB, dHol_iter_sum F _ (4 * m) fun n _ =>
      contDiff_const.mul ((contDiff_const.mul (hB_cd _ 8)).add
        (contDiff_const.mul (hB_cd _ 10)))]
    simp only
    rw [Finset.sum_eq_single m]
    · rw [dHol_iter_const_mul (c m) _ (4 * m)
        ((contDiff_const.mul (hB_cd _ 8)).add (contDiff_const.mul (hB_cd _ 10)))]
      have hadd := congr_fun (dHol_iter_sum (Finset.univ : Finset (Fin 2))
        ![fun w => 5 * dBar^[L] (fun z : ℂ => z ^ (4 * m) * (starRingEnd ℂ z) ^ 8) w,
          fun w => 7 * dBar^[L] (fun z : ℂ => z ^ (4 * m) * (starRingEnd ℂ z) ^ 10) w] (4 * m)
        (fun i _ => by
          fin_cases i <;> dsimp <;> exact contDiff_const.mul (hB_cd _ _))) 0
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hadd
      dsimp only
      have hc5 := congr_fun (dHol_iter_const_mul 5 _ (4 * m) (hB_cd (4 * m) 8)) 0
      have hc7 := congr_fun (dHol_iter_const_mul 7 _ (4 * m) (hB_cd (4 * m) 10)) 0
      rw [hadd, hc5, hc7,
        dHol_dBar_monomial_zero (4 * m) 8 (4 * m) L,
        dHol_dBar_monomial_zero (4 * m) 10 (4 * m) L]
      by_cases hL8 : L = 8
      · subst hL8
        have h108 : (10 : ℕ) ≠ 8 := by omega
        simp only [h108, and_self, and_false, ↓reduceIte]; ring
      · by_cases hL10 : L = 10
        · subst hL10
          have h810 : (8 : ℕ) ≠ 10 := by omega
          have h108 : (10 : ℕ) ≠ 8 := by omega
          simp only [h810, h108, and_self, and_false, ↓reduceIte]; ring
        · have h8 : 8 ≠ L := Ne.symm hL8
          have h10 : 10 ≠ L := Ne.symm hL10
          simp [hL8, hL10, h8, h10]
    · intro n _ hnm
      rw [dHol_iter_const_mul (c n) _ (4 * m)
        ((contDiff_const.mul (hB_cd _ 8)).add (contDiff_const.mul (hB_cd _ 10)))]
      have hadd := congr_fun (dHol_iter_sum (Finset.univ : Finset (Fin 2))
        ![fun w => 5 * dBar^[L] (fun z : ℂ => z ^ (4 * n) * (starRingEnd ℂ z) ^ 8) w,
          fun w => 7 * dBar^[L] (fun z : ℂ => z ^ (4 * n) * (starRingEnd ℂ z) ^ 10) w] (4 * m)
        (fun i _ => by
          fin_cases i <;> dsimp <;> exact contDiff_const.mul (hB_cd _ _))) 0
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hadd
      have h4 : 4 * n ≠ 4 * m := by omega
      dsimp only
      have hc5 := congr_fun (dHol_iter_const_mul 5 _ (4 * m) (hB_cd (4 * n) 8)) 0
      have hc7 := congr_fun (dHol_iter_const_mul 7 _ (4 * m) (hB_cd (4 * n) 10)) 0
      rw [hadd, hc5, hc7,
        dHol_dBar_monomial_zero (4 * n) 8 (4 * m) L,
        dHol_dBar_monomial_zero (4 * n) 10 (4 * m) L]
      simp [h4]
    · intro h; exact (h hm).elim
  rw [hrhs_eval 8, hrhs_eval 10] at hobs
  simp only [if_true, show (10 : ℕ) ≠ 8 by omega, if_false] at hobs
  have hf8 : ((9 : ℕ).factorial : ℂ)⁻¹ * ((8 : ℕ).factorial : ℂ) = (9 : ℂ)⁻¹ := by
    have h8 : ((8 : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 8)
    have h9 : ((9 : ℕ).factorial : ℂ) = 9 * ((8 : ℕ).factorial : ℂ) := by
      rw [show (9 : ℕ) = 8 + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    rw [h9, mul_inv, mul_assoc, inv_mul_cancel₀ h8, mul_one]
  have hf10 : ((11 : ℕ).factorial : ℂ)⁻¹ * ((10 : ℕ).factorial : ℂ) = (11 : ℂ)⁻¹ := by
    have h10 : ((10 : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 10)
    have h11 : ((11 : ℕ).factorial : ℂ) = 11 * ((10 : ℕ).factorial : ℂ) := by
      rw [show (11 : ℕ) = 10 + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    rw [h11, mul_inv, mul_assoc, inv_mul_cancel₀ h10, mul_one]
  have hlin : c m * ((4 * m).factorial : ℂ) * ((5 : ℂ) / 9 - (7 : ℂ) / 11) = 0 := by
    have h1 : ((9 : ℕ).factorial : ℂ)⁻¹ *
        (c m * (((4 * m).factorial : ℂ) * ((8 : ℕ).factorial : ℂ) * 5)) =
        c m * ((4 * m).factorial : ℂ) * ((5 : ℂ) / 9) := by
      calc _ = c m * ((4 * m).factorial : ℂ) *
              ((((9 : ℕ).factorial : ℂ)⁻¹ * ((8 : ℕ).factorial : ℂ)) * 5) := by ring
        _ = _ := by rw [hf8]; ring
    have h2 : ((11 : ℕ).factorial : ℂ)⁻¹ *
        (c m * (((4 * m).factorial : ℂ) * ((10 : ℕ).factorial : ℂ) * 7)) =
        c m * ((4 * m).factorial : ℂ) * ((7 : ℂ) / 11) := by
      calc _ = c m * ((4 * m).factorial : ℂ) *
              ((((11 : ℕ).factorial : ℂ)⁻¹ * ((10 : ℕ).factorial : ℂ)) * 7) := by ring
        _ = _ := by rw [hf10]; ring
    rw [h1, h2] at hobs
    linear_combination hobs
  have hrat : ((5 : ℂ) / 9 - (7 : ℂ) / 11) ≠ 0 := by norm_num
  have hfac : ((4 * m).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (4 * m))
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hrat)).resolve_right hfac)

private lemma not_finite_dolbeault_curveSpace :
    ¬ Module.Finite ℂ (dolbeaultCohomology curveSpace 0 1) := by
  intro hfin
  exact Infinite.not_finite (linearIndependent_etaClass.finite)

/-! ### Section 7: Universe lifting `X0` to `ULift.{u} X0` -/

/-- Lift an `AnalyticModelChart X0` along `Equiv.ulift : ULift.{u} X0 ≃ X0`. -/
noncomputable def liftModelChart (c : AnalyticModelChart X0) :
    AnalyticModelChart (ULift.{u} X0) where
  dim := c.dim
  source := ULift.down ⁻¹' c.source
  ambient := c.ambient
  target := c.target
  isOpen_source := c.isOpen_source.preimage continuous_uliftDown
  isAnalytic := c.isAnalytic
  toFun x := c.toFun x.down
  invFun u := ULift.up (c.invFun u)
  mapsTo _ hx := c.mapsTo hx
  inv_mapsTo _ hu := c.inv_mapsTo hu
  left_inv x hx := congr_arg ULift.up (c.left_inv x.down hx)
  right_inv u hu := c.right_inv u hu
  continuousOn_toFun := c.continuousOn_toFun.comp continuous_uliftDown.continuousOn fun _ h => h
  continuousOn_invFun := continuous_uliftUp.comp_continuousOn c.continuousOn_invFun

/-- Lift `curveSpace` to a `ReducedComplexSpace (ULift.{u} X0)`. -/
noncomputable def liftCurveSpace : ReducedComplexSpace (ULift.{u} X0) where
  t2 := Homeomorph.ulift.symm.t2Space
  secondCountable := by have := x0_secondCountable; exact Homeomorph.ulift.secondCountableTopology
  charts := liftModelChart '' curveSpace.charts
  cover x := by
    rcases curveSpace.cover x.down with ⟨c, hc, hx⟩
    exact ⟨liftModelChart c, ⟨c, hc, rfl⟩, hx⟩
  compat := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩
    have himg : (liftModelChart c₁).toFun ''
        ((liftModelChart c₁).source ∩ (liftModelChart c₂).source) =
        c₁.toFun '' (c₁.source ∩ c₂.source) := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.down, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨ULift.up y, hy, rfl⟩
    rw [himg]
    exact curveSpace.compat c₁ hc₁ c₂ hc₂

/-- Lower a `RegChart liftCurveSpace` to a `RegChart curveSpace`. -/
noncomputable def lowerRegChart (r : RegChart liftCurveSpace.{u}) : RegChart curveSpace where
  dim := r.dim
  source := ULift.up ⁻¹' r.source
  target := r.target
  isOpen_source := r.isOpen_source.preimage continuous_uliftUp
  isOpen_target := r.isOpen_target
  toFun y := r.toFun (ULift.up y)
  invFun z := (r.invFun z).down
  mapsTo _ hy := r.mapsTo hy
  inv_mapsTo _ hz := r.inv_mapsTo hz
  left_inv y hy := congr_arg ULift.down (r.left_inv (ULift.up y) hy)
  right_inv z hz := r.right_inv z hz
  continuousOn_toFun := r.continuousOn_toFun.comp continuous_uliftUp.continuousOn fun _ h => h
  continuousOn_invFun := continuous_uliftDown.comp_continuousOn r.continuousOn_invFun
  holomorphic_to_chart c hc := by
    have himg : (fun y => r.toFun (ULift.up y)) '' ((ULift.up ⁻¹' r.source) ∩ c.source) =
        r.toFun '' (r.source ∩ (liftModelChart c).source) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨ULift.up y, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.down, hx, rfl⟩
    rw [himg]
    exact r.holomorphic_to_chart (liftModelChart c) ⟨c, hc, rfl⟩
  holomorphic_from_chart c hc := by
    have himg : c.toFun '' ((ULift.up ⁻¹' r.source) ∩ c.source) =
        (liftModelChart c).toFun '' (r.source ∩ (liftModelChart c).source) := by
      ext u; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨ULift.up y, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.down, hx, rfl⟩
    rw [himg]
    exact r.holomorphic_from_chart (liftModelChart c) ⟨c, hc, rfl⟩

/-- Lift a `RegChart curveSpace` to a `RegChart liftCurveSpace`. -/
noncomputable def liftRegChart (r : RegChart curveSpace) : RegChart liftCurveSpace.{u} where
  dim := r.dim
  source := ULift.down ⁻¹' r.source
  target := r.target
  isOpen_source := r.isOpen_source.preimage continuous_uliftDown
  isOpen_target := r.isOpen_target
  toFun x := r.toFun x.down
  invFun z := ULift.up (r.invFun z)
  mapsTo _ hx := r.mapsTo hx
  inv_mapsTo _ hz := r.inv_mapsTo hz
  left_inv x hx := congr_arg ULift.up (r.left_inv x.down hx)
  right_inv z hz := r.right_inv z hz
  continuousOn_toFun := r.continuousOn_toFun.comp continuous_uliftDown.continuousOn fun _ h => h
  continuousOn_invFun := continuous_uliftUp.comp_continuousOn r.continuousOn_invFun
  holomorphic_to_chart := by
    rintro _ ⟨c, hc, rfl⟩
    have himg : (fun x : ULift.{u} X0 => r.toFun x.down) ''
        ((ULift.down ⁻¹' r.source) ∩ (liftModelChart c).source) =
        r.toFun '' (r.source ∩ c.source) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.down, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨ULift.up y, hy, rfl⟩
    rw [himg]
    exact r.holomorphic_to_chart c hc
  holomorphic_from_chart := by
    rintro _ ⟨c, hc, rfl⟩
    have himg : (liftModelChart c).toFun ''
        ((ULift.down ⁻¹' r.source) ∩ (liftModelChart c).source) =
        c.toFun '' (r.source ∩ c.source) := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.down, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨ULift.up y, hy, rfl⟩
    rw [himg]
    exact r.holomorphic_from_chart c hc

private lemma not_finite_dolbeault_liftCurveSpace :
    ¬ Module.Finite ℂ (dolbeaultCohomology liftCurveSpace.{u} 0 1) := by
  intro hfin
  let upForm : ℕ → RegFormRaw liftCurveSpace.{u} (0 + 1) :=
    fun n r => etaForm n (lowerRegChart r)
  have hup_closed : ∀ n : ℕ, IsDolbeaultClosed liftCurveSpace.{u} 0 1 (upForm n) := by
    intro n
    have hc0 := isDolbeaultClosed_etaForm n
    refine ⟨⟨fun r z hz => hc0.1.1 (lowerRegChart r) z hz, ?_⟩,
      fun r z hz v => hc0.2 (lowerRegChart r) z hz v⟩
    rintro _ ⟨c, hc, rfl⟩ x hx
    rcases hc0.1.2 c hc x.down hx with ⟨W, hW, hxW, hsub, α, hα, hbi, heq⟩
    exact ⟨W, hW, hxW, hsub, α, hα, hbi, fun r y hy hyW => heq (lowerRegChart r) y.down hy hyW⟩
  let upClass : ℕ → dolbeaultCohomology liftCurveSpace.{u} 0 1 := fun n =>
    Submodule.Quotient.mk
      ⟨regFormEval (upForm n), Submodule.subset_span ⟨upForm n, hup_closed n, rfl⟩⟩
  have hli : LinearIndependent ℂ upClass := by
    rw [linearIndependent_iff']
    intro F c hsum
    have hmem : (∑ n ∈ F, c n • regFormEval (upForm n)) ∈
        dolbeaultExact liftCurveSpace.{u} 0 1 := by
      let qmap := ((dolbeaultExact liftCurveSpace.{u} 0 1).comap
        (dolbeaultClosed liftCurveSpace.{u} 0 1).subtype).mkQ
      have hq : qmap (∑ n ∈ F, c n • (⟨regFormEval (upForm n),
            Submodule.subset_span ⟨upForm n, hup_closed n, rfl⟩⟩ :
            dolbeaultClosed liftCurveSpace.{u} 0 1)) = 0 := by
        rw [map_sum]; simpa only [qmap, Submodule.mkQ_apply, upClass, map_smul] using hsum
      change Submodule.Quotient.mk _ = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
      simpa using hq
    rcases (mem_dolbeaultExact_zero_one_iff liftCurveSpace.{u} _).mp hmem with
      ⟨ηu, ⟨β, hβ, _, hβeq⟩, hηu⟩
    let β0 : RegFormRaw curveSpace (0 + 0) := fun r => β (liftRegChart r)
    have hβ0 : IsKingDolbeaultForm curveSpace 0 0 β0 := by
      refine ⟨fun r z hz => hβ.1 (liftRegChart r) z hz, fun c₀ hc₀ y hy => ?_⟩
      rcases hβ.2 (liftModelChart c₀) ⟨c₀, hc₀, rfl⟩ (ULift.up y) hy with
        ⟨W, hW, hyW, hsub, α, hα, hbi, heq⟩
      exact ⟨W, hW, hyW, hsub, α, hα, hbi,
        fun r y' hy' hy'W => heq (liftRegChart r) (ULift.up y') hy' hy'W⟩
    have hex0 : IsDolbeaultExact curveSpace 0 1 (∑ n ∈ F, c n • etaForm n) := by
      refine ⟨β0, hβ0, fun r z hz => by
        ext v; simp [Finset.sum_apply, (isKingDolbeault_etaForm _).1 r z hz],
        fun r z hz v => ?_⟩
      have h := hβeq (liftRegChart r) z hz v
      have hev := congr_fun (congr_fun (congr_fun hηu (liftRegChart r)) z) v
      have hsum_app : (∑ n ∈ F, c n • etaForm n) r z v = ∑ n ∈ F, c n * etaForm n r z v := by
        have haux : ∀ s : Finset ℕ, (∑ n ∈ s, c n • etaForm n) r z v =
            ∑ n ∈ s, c n * etaForm n r z v := fun s => by
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        exact haux F
      have hev' : ηu (liftRegChart r) z v = ∑ n ∈ F, c n * etaForm n r z v := by
        have hrhs' : ∀ s : Finset ℕ, (∑ n ∈ s, c n • regFormEval (upForm n)) (liftRegChart r) z v = ∑ n ∈ s, c n * etaForm n r z v := by
          intro s; induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [← hrhs' F]; exact hev
      rw [hsum_app, ← hev', h]; rfl
    have hq0 : ∑ n ∈ F, c n • etaClass n = 0 := by
      let sumSub : dolbeaultClosed curveSpace 0 1 :=
        ∑ n ∈ F, c n • ⟨regFormEval (etaForm n),
          Submodule.subset_span ⟨etaForm n, isDolbeaultClosed_etaForm n, rfl⟩⟩
      have heval_sum : regFormEval (∑ n ∈ F, c n • etaForm n) = sumSub.1 := by
        ext r z v
        simp [sumSub, regFormEval, Finset.sum_apply]
      have hm0 : sumSub ∈
          (dolbeaultExact curveSpace 0 1).comap (dolbeaultClosed curveSpace 0 1).subtype := by
        change sumSub.1 ∈ dolbeaultExact curveSpace 0 1
        rw [← heval_sum]
        exact Submodule.subset_span ⟨_, hex0, rfl⟩
      let qmap := ((dolbeaultExact curveSpace 0 1).comap
        (dolbeaultClosed curveSpace 0 1).subtype).mkQ
      have hmk : qmap sumSub = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm0
      dsimp only [sumSub] at hmk
      rw [map_sum] at hmk
      simpa only [qmap, Submodule.mkQ_apply, etaClass, map_smul] using hmk
    exact linearIndependent_iff'.mp linearIndependent_etaClass F c hq0
  exact Infinite.not_finite hli.finite

end MO206156Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206156.main) := by
  intro h
  exact MO206156Proof.not_finite_dolbeault_liftCurveSpace
    ((@h (ULift MO206156Proof.X0) inferInstance
      ⟨by rw [← Set.range_eq_univ.mpr ULift.up_surjective]
          exact isCompact_range
            (f := (ULift.up : MO206156Proof.X0 → ULift MO206156Proof.X0))
            continuous_uliftUp⟩
      MO206156Proof.liftCurveSpace).2 0 1)
