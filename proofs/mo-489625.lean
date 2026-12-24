import OMAStatements.S_mo_489625

/-!
# Disproof of MathOverflow 489625

Both statements fail simultaneously for an explicit rank-`2`, graded-polarisable, quasi-unipotent
variation of `ℚ`-mixed Hodge structure `𝕍` over the punctured unit disc `Δ*`:

- Underlying `ℚ`-local system: fiber `ℚ²` with monodromy `T(x₀, x₁) = (x₀, -x₁)` (so `T² = I` is
  unipotent and the monodromy logarithm `N = 0` trivially admits the relative weight filtration
  `M = W`).
- Weight filtration: `W_k = 0` for `k < 0`, `W_0 = W_1 = ℚ e₀` (pure of weight `0`, type `(0, 0)`,
  polarised by `x₀ y₀`), and `W_k = ℚ²` for `k ≥ 2` (`Gr^W_2 ≅ ℚ e₁`, pure of weight `2`, type
  `(1, 1)`, `T`-invariantly polarised by `x₁ y₁`).
- Hodge filtration on the universal cover `ℍ`: `F^p = ℂ²` for `p ≤ 0`,
  `F^1(u) = ℂ · (e₀ + exp(-π i u) e₁)` (equivariant since `exp(-π i (u + 1)) = -exp(-π i u)`,
  and Griffiths transverse since `F^0 = ℂ²`), and `F^p = 0` for `p ≥ 2`. (Note that after the
  degree-`2` unipotent base change `z = w²`, `F^1` becomes `𝒪_{Δ_w}(w e₀ + e₁)`, which extends
  smoothly across `w = 0`, so `𝕍` is also Kashiwara-admissible.)

For the standard upper canonical-extension splitting `τ_u` with `Re(τ_u) ∈ (-1, 0]`, we have
`τ_u(0) = 0` and `τ_u(1/2) = -1/2`; Deligne's canonical extension `𝒱̂_{τ_u}` has global `𝒪_Δ`-frame
`(e₀, exp(-π i u) e₁)`, and setting `F̂^1 = 𝒪_Δ · (e₀ + exp(-π i u) e₁)` yields globally free
bigraded pieces `Gr^p_{F̂} Gr^W_k 𝒱̂_{τ_u}` for all `k, p ∈ ℤ`. Thus `𝕍` is `τ_u`-admissible (and
hence admissible for the unique upper splitting).

For the modified splitting `τ_b` of `ℂ → ℂ/ℤ` agreeing with `τ_u` outside `0 + ℤ` and sending
`0 + ℤ ↦ 1` (so `τ_b(0) = 1` and `τ_b(1/2) = -1/2`), Deligne's canonical extension `𝒱̂_{τ_b}` has
global `𝒪_Δ`-frame `(z e₀, exp(-π i u) e₁)`. On `𝒱̂_{τ_b}` (and, by Deligne's uniqueness of
`τ_b`-canonical extensions proved via radial moderate growth, Riemann's removable singularity
theorem, and `dslope` Sylvester descent, on every `τ_b`-canonical extension of `𝕍`), no subbundle
extension `F̂` of `F` has `Gr^0_{F̂} Gr^W_2` locally free around `0`: its generic rank on `Δ*` is
`0`, yet any section of `F̂^1` near `0` satisfies `f₁(z) = z f₀(z)` and vanishes in `Gr^W_2|_0`,
so `exp(-π i u) e₁ ∉ F̂^1 + W_1` near `0`. This simultaneously refutes both
`AdmissibilityIndependentOfSplitting` and `ExtendsToEveryLogExtension`.
-/

namespace Mo489625Disproof

open Filter Topology Set Matrix OMA.S_mo_489625

noncomputable section

/-! ### Section 1: Splittings of `ℂ → ℂ/ℤ` -/

private def upperRep (z : ℂ) : ℂ := z - (⌈z.re⌉ : ℂ)

private lemma upperRep_add_int (z : ℂ) (n : ℤ) : upperRep (z + (n : ℂ)) = upperRep z := by
  have hre : (z + (n : ℂ)).re = z.re + (n : ℝ) := by simp
  simp only [upperRep, hre, Int.ceil_add_intCast, Int.cast_add]
  ring

private def stdUpper (c : CModZ) : ℂ :=
  Quotient.liftOn' c upperRep fun a b hab => by
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    have hb : b = a + (n : ℂ) := by
      have h1 : (n : ℂ) = -a + b := by simpa only [zsmul_eq_mul, mul_one] using hn
      linear_combination -h1
    rw [hb, upperRep_add_int]

private lemma stdUpper_mk (z : ℂ) : stdUpper (QuotientAddGroup.mk z) = upperRep z := rfl

private lemma isUpperSplitting_stdUpper : IsUpperSplitting stdUpper := by
  refine ⟨fun c => Quotient.inductionOn' c fun z => ?_,
    fun c => Quotient.inductionOn' c fun z => ?_⟩
  · rw [stdUpper_mk, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨⌈z.re⌉, ?_⟩
    simp only [upperRep, zsmul_eq_mul, mul_one]
    ring
  · rw [stdUpper_mk]
    have hre : (upperRep z).re = z.re - (⌈z.re⌉ : ℝ) := by simp [upperRep]
    rw [hre]
    exact ⟨by linarith [Int.ceil_lt_add_one z.re], by linarith [Int.le_ceil z.re]⟩

private lemma eq_stdUpper_of_isUpperSplitting {τ : CModZ → ℂ} (hτ : IsUpperSplitting τ) :
    τ = stdUpper := by
  funext c
  have hmk : (QuotientAddGroup.mk (τ c) : CModZ) = QuotientAddGroup.mk (stdUpper c) := by
    rw [hτ.1 c, isUpperSplitting_stdUpper.1 c]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmk
  obtain ⟨n, hn⟩ := hmk
  have hdiff : stdUpper c - τ c = (n : ℂ) := by
    have h1 : (n : ℂ) = -τ c + stdUpper c := by simpa using hn
    linear_combination -h1
  have hnre : (n : ℝ) = (stdUpper c).re - (τ c).re := by
    have := congrArg Complex.re hdiff
    simpa using this.symm
  have h1 := hτ.2 c
  have h2 := isUpperSplitting_stdUpper.2 c
  have hlt1 : (n : ℝ) < 1 := by linarith
  have hgt1 : (-1 : ℝ) < (n : ℝ) := by linarith
  have hn1 : n < 1 := by exact_mod_cast hlt1
  have hn2 : -1 < n := by exact_mod_cast hgt1
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at hdiff
  linear_combination -hdiff

private lemma stdUpper_zero : stdUpper (0 : CModZ) = 0 := by
  have h : stdUpper (QuotientAddGroup.mk (0 : ℂ)) = upperRep 0 := rfl
  have hu : upperRep 0 = 0 := by simp [upperRep]
  exact h.trans hu

private lemma stdUpper_half : stdUpper (QuotientAddGroup.mk (1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
  rw [stdUpper_mk, upperRep]
  have hre : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
  have hceil : ⌈(1 / 2 : ℝ)⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hre, hceil]
  norm_num

private def badSplit (c : CModZ) : ℂ :=
  if c = QuotientAddGroup.mk 0 then 1 else stdUpper c

private lemma isSplitting_badSplit : IsSplitting badSplit := by
  intro c
  dsimp [badSplit]
  split_ifs with h
  · rw [h]
    change (QuotientAddGroup.mk (1 : ℂ) : CModZ) = QuotientAddGroup.mk (0 : ℂ)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-1, by simp⟩
  · exact isUpperSplitting_stdUpper.1 c

private lemma badSplit_zero : badSplit (0 : CModZ) = 1 :=
  if_pos rfl

private lemma mk_half_ne_mk_zero :
    (QuotientAddGroup.mk (1 / 2 : ℂ) : CModZ) ≠ QuotientAddGroup.mk 0 := by
  intro h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨n, hn⟩ := h
  have hre : (n : ℝ) = -(1 / 2 : ℝ) := by
    have h1 := congrArg Complex.re hn
    simp only [zsmul_eq_mul, mul_one, Complex.intCast_re] at h1
    have h2 : (-(1 / 2 : ℂ) + 0).re = -(1 / 2 : ℝ) := by norm_num
    linarith
  have h2n : (2 * n : ℤ) = (-1 : ℤ) := by
    have : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma badSplit_half : badSplit (QuotientAddGroup.mk (1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
  rw [badSplit, if_neg mk_half_ne_mk_zero, stdUpper_half]

private lemma not_mem_range_add_int {τ : CModZ → ℂ} (hτ : IsSplitting τ) {α : ℂ}
    (hα : α ∈ Set.range τ) {n : ℤ} (hn : n ≠ 0) : α + (n : ℂ) ∉ Set.range τ := by
  rcases hα with ⟨c₁, rfl⟩
  rintro ⟨c₂, hc₂⟩
  have hmk : (QuotientAddGroup.mk (τ c₁ + (n : ℂ)) : CModZ) = QuotientAddGroup.mk (τ c₁) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    ring
  have hc : c₂ = c₁ := by
    rw [← hτ c₂, ← hτ c₁, ← hmk, hc₂]
  subst hc
  have h0 : (n : ℂ) = 0 := by linear_combination -hc₂
  exact hn (Int.cast_eq_zero.mp h0)

/-! ### Section 2: Universal cover `covMap : ℍ → Δ*` and local holomorphic descent -/

private def twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private lemma twoPiI_ne_zero : twoPiI ≠ 0 := by
  dsimp [twoPiI]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma hasDerivAt_covMap (u : ℂ) : HasDerivAt covMap (twoPiI * covMap u) u := by
  have hlin : HasDerivAt (fun w : ℂ => twoPiI * w) (twoPiI * 1) u :=
    (hasDerivAt_id u).const_mul twoPiI
  rw [mul_one] at hlin
  have hexp : HasDerivAt covMap (covMap u * twoPiI) u := hlin.cexp
  rwa [mul_comm] at hexp

private lemma differentiable_covMap : Differentiable ℂ covMap :=
  fun u => (hasDerivAt_covMap u).differentiableAt

private lemma covMap_ne_zero (u : ℂ) : covMap u ≠ 0 :=
  Complex.exp_ne_zero _

private lemma covMap_add_int (u : ℂ) (n : ℤ) : covMap (u + (n : ℂ)) = covMap u := by
  change Complex.exp (twoPiI * (u + (n : ℂ))) = Complex.exp (twoPiI * u)
  have hexp : twoPiI * (u + (n : ℂ)) = twoPiI * u + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp [twoPiI]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma covMap_add_one (u : ℂ) : covMap (u + 1) = covMap u := by
  simpa using covMap_add_int u 1

private lemma norm_covMap (u : ℂ) : ‖covMap u‖ = Real.exp (-2 * Real.pi * u.im) := by
  change ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * u)‖ = _
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma covMap_mem_punctDisc_iff (u : ℂ) : covMap u ∈ punctDisc ↔ u ∈ upperHalfPlane := by
  simp only [punctDisc, unitDisc, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
    Set.mem_singleton_iff,
    covMap_ne_zero, not_false_eq_true, and_true, norm_covMap, Real.exp_lt_one_iff]
  change -2 * Real.pi * u.im < 0 ↔ 0 < u.im
  exact ⟨fun h => by nlinarith [Real.pi_pos], fun h => by nlinarith [Real.pi_pos]⟩

private lemma exists_covMap_eq {z : ℂ} (hz : z ∈ punctDisc) :
    ∃ u ∈ upperHalfPlane, covMap u = z := by
  have hzne : z ≠ 0 := hz.2
  let u : ℂ := Complex.log z / twoPiI
  have hcov : covMap u = z := by
    change Complex.exp (twoPiI * (Complex.log z / twoPiI)) = z
    rw [mul_div_cancel₀ _ twoPiI_ne_zero, Complex.exp_log hzne]
  exact ⟨u, (covMap_mem_punctDisc_iff u).mp (hcov.symm ▸ hz), hcov⟩

private lemma periodic_add_int {U : Set ℂ} {h : ℂ → ℂ}
    (hper : ∀ u : ℂ, covMap u ∈ U → h (u + 1) = h u) :
    ∀ (n : ℤ) (u : ℂ), covMap u ∈ U → h (u + (n : ℂ)) = h u := by
  intro n
  induction n using Int.induction_on with
  | zero => intro u _; simp
  | succ k ih =>
      intro u hu
      have hk : covMap (u + ((k : ℤ) : ℂ)) ∈ U := (covMap_add_int u (k : ℤ)).symm ▸ hu
      have heq : u + (((k : ℕ) + 1 : ℤ) : ℂ) = (u + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
      rw [heq, hper _ hk]
      exact ih u hu
  | pred k ih =>
      intro u hu
      have hk : covMap (u + ((-(k : ℕ) - 1 : ℤ) : ℂ)) ∈ U :=
        (covMap_add_int u (-(k : ℕ) - 1 : ℤ)).symm ▸ hu
      have heq : (u + ((-(k : ℕ) - 1 : ℤ) : ℂ)) + 1 = u + ((-(k : ℕ) : ℤ) : ℂ) := by
        push_cast; ring
      rw [← hper _ hk, heq]
      exact ih u hu

private lemma exists_holo_of_periodic {U : Set ℂ} (hUo : IsOpen U) (hUp : U ⊆ punctDisc)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (covMap ⁻¹' U))
    (hper : ∀ u : ℂ, covMap u ∈ U → h (u + 1) = h u) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ u : ℂ, covMap u ∈ U → f (covMap u) = h u := by
  let f : ℂ → ℂ := fun z => h (Complex.log z / twoPiI)
  have hfeq : ∀ u : ℂ, covMap u ∈ U → f (covMap u) = h u := by
    intro u hu
    let v : ℂ := Complex.log (covMap u) / twoPiI
    have hv : covMap v = covMap u := by
      change Complex.exp (twoPiI * (Complex.log (covMap u) / twoPiI)) = covMap u
      rw [mul_div_cancel₀ _ twoPiI_ne_zero, Complex.exp_log (covMap_ne_zero u)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hv
    have huv : v = u + (n : ℂ) := by
      apply mul_left_cancel₀ twoPiI_ne_zero
      have h1 : twoPiI * v = twoPiI * u + (n : ℂ) * twoPiI := hn
      linear_combination h1
    change h v = h u
    rw [huv, periodic_add_int hper n u hu]
  refine ⟨f, fun z₀ hz₀ => ?_, hfeq⟩
  have hz₀_ne : z₀ ≠ 0 := (hUp hz₀).2
  obtain ⟨u₀, _, hu₀⟩ := exists_covMap_eq (hUp hz₀)
  let L : ℂ → ℂ := fun z => u₀ + Complex.log (z / z₀) / twoPiI
  have hLz₀ : L z₀ = u₀ := by simp [L, div_self hz₀_ne]
  have hcovL : ∀ z : ℂ, z ≠ 0 → covMap (L z) = z := by
    intro z hz
    change Complex.exp (twoPiI * (u₀ + Complex.log (z / z₀) / twoPiI)) = z
    rw [mul_add, Complex.exp_add, mul_div_cancel₀ _ twoPiI_ne_zero,
      Complex.exp_log (div_ne_zero hz hz₀_ne)]
    change covMap u₀ * (z / z₀) = z
    rw [hu₀, mul_div_cancel₀ _ hz₀_ne]
  have hslit : z₀ / z₀ ∈ Complex.slitPlane := by
    rw [div_self hz₀_ne]; exact Complex.one_mem_slitPlane
  have hlog_div : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z / z₀)) z₀ :=
    DifferentiableAt.comp (g := Complex.log) (f := fun z : ℂ => z / z₀) z₀
      (Complex.differentiableAt_log hslit) (differentiableAt_fun_id.div_const z₀)
  have hLdiff : DifferentiableAt ℂ L z₀ :=
    (hlog_div.div_const twoPiI).const_add u₀
  have hhdiff : DifferentiableAt ℂ h (L z₀) := by
    rw [hLz₀]
    exact hh.differentiableAt ((hUo.preimage differentiable_covMap.continuous).mem_nhds
      (by change covMap u₀ ∈ U; rwa [hu₀]))
  have hcomp : DifferentiableAt ℂ (h ∘ L) z₀ := hhdiff.comp z₀ hLdiff
  have hev : f =ᶠ[𝓝 z₀] (h ∘ L) := by
    filter_upwards [hUo.mem_nhds hz₀] with z hz
    have hzne : z ≠ 0 := (hUp hz).2
    have hcz : covMap (L z) ∈ U := by rwa [hcovL z hzne]
    simpa only [Function.comp_apply, hcovL z hzne] using hfeq (L z) hcz
  exact (hev.differentiableAt_iff.mpr hcomp).differentiableWithinAt

private lemma eqOn_of_eqOn_diff_zero {U : Set ℂ} (hUo : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (heq : ∀ z ∈ U \ {(0 : ℂ)}, f z = g z) : ∀ z ∈ U, f z = g z := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 0 hz
    let seq : ℕ → ℂ := fun n => ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hmem : ∀ n : ℕ, seq n ∈ U \ {(0 : ℂ)} := fun n => by
      have hpos : 0 < ε / ((n : ℝ) + 2) := div_pos hε (by positivity)
      have hlt : ε / ((n : ℝ) + 2) < ε :=
        div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine ⟨hball ?_, Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact hlt
    have htend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
      rwa [Complex.ofReal_zero] at hc
    have htf : Tendsto (f ∘ seq) atTop (𝓝 (f 0)) :=
      (hf.continuousOn.continuousAt (hUo.mem_nhds hz)).tendsto.comp htend
    have htg : Tendsto (g ∘ seq) atTop (𝓝 (g 0)) :=
      (hg.continuousOn.continuousAt (hUo.mem_nhds hz)).tendsto.comp htend
    have hfg : f ∘ seq = g ∘ seq := funext fun n => heq (seq n) (hmem n)
    rw [hfg] at htf
    exact tendsto_nhds_unique htf htg
  · exact heq z ⟨hz, hz0⟩

private lemma logDeriv_mul_sec {d : ℕ} {U : Set ℂ} (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {b : ℂ → CpxVec d}
    (hb : DifferentiableOn ℂ b (covMap ⁻¹' (U \ {(0 : ℂ)})))
    {u : ℂ} (hu : covMap u ∈ U \ {(0 : ℂ)}) :
    OMA.S_mo_489625.logDeriv (fun w => f (covMap w) • b w) u =
      (covMap u * deriv f (covMap u)) • b u + f (covMap u) • OMA.S_mo_489625.logDeriv b u := by
  have hfAt : HasDerivAt f (deriv f (covMap u)) (covMap u) :=
    (hf.differentiableAt (hUo.mem_nhds hu.1)).hasDerivAt
  have hfc : HasDerivAt (fun w => f (covMap w)) (deriv f (covMap u) * (twoPiI * covMap u)) u :=
    hfAt.comp u (hasDerivAt_covMap u)
  have hopen_pre : IsOpen (covMap ⁻¹' (U \ {(0 : ℂ)})) :=
    (hUo.sdiff isClosed_singleton).preimage differentiable_covMap.continuous
  have hbAt : HasDerivAt b (deriv b u) u :=
    (hb.differentiableAt (hopen_pre.mem_nhds hu)).hasDerivAt
  have hprod : HasDerivAt (fun w => f (covMap w) • b w)
      (f (covMap u) • deriv b u + (deriv f (covMap u) * (twoPiI * covMap u)) • b u) u :=
    hfc.smul hbAt
  unfold OMA.S_mo_489625.logDeriv
  rw [hprod.deriv, smul_add, smul_smul, mul_comm _ (f (covMap u)), ← smul_smul, add_comm]
  congr 1
  have hscalar : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (deriv f (covMap u) * (twoPiI * covMap u)) =
      covMap u * deriv f (covMap u) := by
    change twoPiI⁻¹ * (deriv f (covMap u) * (twoPiI * covMap u)) = covMap u * deriv f (covMap u)
    have hne := twoPiI_ne_zero
    field_simp
  rw [smul_smul, hscalar]

/-! ### Section 3: The counterexample graded-polarisable VMHS `exVMHS` -/

private def e0Q : RatVec 2 := ![1, 0]
private def e0C : CpxVec 2 := ![1, 0]
private def e1C : CpxVec 2 := ![0, 1]

private def exT : RatVec 2 ≃ₗ[ℚ] RatVec 2 where
  toFun v := ![v 0, -v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  invFun v := ![v 0, -v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

private lemma complexifyMap_exT (v : CpxVec 2) :
    complexifyMap exT.toLinearMap v = ![v 0, -v 1] := by
  ext i
  fin_cases i <;> simp [complexifyMap, Fin.sum_univ_two, exT]

private def exW (k : ℤ) : Submodule ℚ (RatVec 2) :=
  if k < 0 then ⊥ else if k < 2 then Submodule.span ℚ {e0Q} else ⊤

private lemma complexifySub_bot : complexifySub (⊥ : Submodule ℚ (RatVec 2)) = ⊥ := by
  have h0 : ratToCpx (0 : RatVec 2) = 0 := by ext i; fin_cases i <;> simp [ratToCpx]
  simp [complexifySub, h0]

private lemma complexifySub_span_e0 :
    complexifySub (Submodule.span ℚ {e0Q}) = Submodule.span ℂ {e0C} := by
  apply le_antisymm
  · rw [complexifySub, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    obtain ⟨q, rfl⟩ := hv
    refine ⟨(q : ℂ), ?_⟩
    ext i; fin_cases i <;> simp [ratToCpx, e0Q, e0C]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨e0Q, Submodule.subset_span rfl, ?_⟩
    ext i; fin_cases i <;> simp [ratToCpx, e0Q, e0C]

private lemma complexifySub_top : complexifySub (⊤ : Submodule ℚ (RatVec 2)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • e0C + v 1 • e1C := by ext i; fin_cases i <;> simp [e0C, e1C]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · refine Submodule.subset_span ⟨![1, 0], trivial, ?_⟩
    ext i; fin_cases i <;> simp [ratToCpx, e0C]
  · refine Submodule.subset_span ⟨![0, 1], trivial, ?_⟩
    ext i; fin_cases i <;> simp [ratToCpx, e1C]

private lemma mem_span_e0C_iff (v : CpxVec 2) :
    v ∈ Submodule.span ℂ {e0C} ↔ v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp [e0C]
  · intro h1; refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [e0C, h1]

private def halfSec (u : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I * u)

private lemma halfSec_ne_zero (u : ℂ) : halfSec u ≠ 0 :=
  Complex.exp_ne_zero _

private lemma hasDerivAt_halfSec (u : ℂ) :
    HasDerivAt halfSec (-(Real.pi : ℂ) * Complex.I * halfSec u) u := by
  let c : ℂ := -(Real.pi : ℂ) * Complex.I
  have hlin : HasDerivAt (fun w : ℂ => c * w) (c * 1) u := (hasDerivAt_id u).const_mul c
  rw [mul_one] at hlin
  have hexp : HasDerivAt halfSec (halfSec u * c) u := hlin.cexp
  rwa [mul_comm] at hexp

private lemma differentiable_halfSec : Differentiable ℂ halfSec :=
  fun u => (hasDerivAt_halfSec u).differentiableAt

private lemma halfSec_add_one (u : ℂ) : halfSec (u + 1) = -halfSec u := by
  dsimp [halfSec]
  have h1 : -(Real.pi : ℂ) * Complex.I * (u + 1) =
      -(Real.pi : ℂ) * Complex.I * u + (-(Real.pi : ℂ) * Complex.I) := by ring
  have hneg : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h1, Complex.exp_add, hneg, mul_neg_one]

private def genF1 (u : ℂ) : CpxVec 2 := ![1, halfSec u]

private lemma mem_span_genF1_iff (u : ℂ) (v : CpxVec 2) :
    v ∈ Submodule.span ℂ {genF1 u} ↔ v 1 = v 0 * halfSec u := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp [genF1]
  · intro h; refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [genF1, h]

private lemma differentiable_genF1 : Differentiable ℂ genF1 := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_const 1
  · exact differentiable_halfSec

private def exF (u : ℂ) (p : ℤ) : Submodule ℂ (CpxVec 2) :=
  if p ≤ 0 then ⊤ else if p = 1 then Submodule.span ℂ {genF1 u} else ⊥

private lemma exW_filt : IsFiniteIncFiltration exW := by
  refine ⟨fun a b hab => ?_, ⟨-1, fun k hk => ?_⟩, ⟨2, fun k hk => ?_⟩⟩
  · dsimp [exW]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  · simp [exW, show k < 0 by omega]
  · simp [exW, show ¬ k < 0 by omega, show ¬ k < 2 by omega]

private lemma exW_inv (k : ℤ) : (exW k).map exT.toLinearMap = exW k := by
  dsimp [exW]
  split_ifs
  · simp
  · rw [Submodule.map_span]
    have h0 : exT e0Q = e0Q := by ext i; fin_cases i <;> simp [exT, e0Q]
    simp [h0]
  · ext v
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
    exact ⟨exT.symm v, exT.apply_symm_apply v⟩

private lemma ex_pure_graded (u : ℂ) (k : ℤ) : IsPureWeightGraded exW (exF u) k := by
  have hsub : ∀ h : exW (k - 1) = exW k, IsPureWeightGraded exW (exF u) k := by
    intro heq p
    have hall : ∀ z : GrWC exW k, z = 0 := by
      intro z
      obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change v ∈ complexifySub (exW (k - 1))
      rwa [heq]
    refine ⟨fun x _ _ => hall x, fun z => ?_⟩
    refine ⟨0, ⟨0, by simp, rfl⟩, 0, ⟨0, ?_, rfl⟩, by simp [hall z]⟩
    have hc0 : conjVec (0 : CpxVec 2) = 0 := by ext i; fin_cases i <;> simp [conjVec]
    change conjVec (0 : CpxVec 2) ∈ exF u (k + 1 - p)
    rw [hc0]; exact Submodule.zero_mem _
  by_cases hk0 : k < 0
  · exact hsub (by simp [exW, hk0, show k - 1 < 0 by omega])
  by_cases hke0 : k = 0
  · subst hke0
    have hW0 : complexifySub (exW 0) = Submodule.span ℂ {e0C} := by
      simp [exW, complexifySub_span_e0]
    have hWm1 : complexifySub (exW (0 - 1)) = ⊥ := by simp [exW, complexifySub_bot]
    have hFcap : ∀ q : ℤ, 1 ≤ q → ∀ x : ↥(complexifySub (exW 0)),
        x.val ∈ exF u q → x.val = 0 := by
      intro q hq x hx
      have hx1 : x.val 1 = 0 := (mem_span_e0C_iff x.val).mp (hW0 ▸ x.2)
      by_cases hq1 : q = 1
      · subst hq1
        simp only [exF, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte] at hx
        rw [mem_span_genF1_iff] at hx
        have hx0 : x.val 0 = 0 :=
          (mul_eq_zero.mp (hx.symm.trans hx1)).resolve_right (halfSec_ne_zero u)
        ext i; fin_cases i <;> assumption
      · simp only [exF, show ¬ q ≤ 0 by omega, hq1, ↓reduceIte, Submodule.mem_bot] at hx
        exact hx
    have hCcap : ∀ q : ℤ, 1 ≤ q → ∀ x : ↥(complexifySub (exW 0)),
        conjVec x.val ∈ exF u q → x.val = 0 := by
      intro q hq x hx
      have hcW : conjVec x.val ∈ complexifySub (exW 0) := by
        have hx1 : x.val 1 = 0 := (mem_span_e0C_iff x.val).mp (hW0 ▸ x.2)
        have hmem : conjVec x.val ∈ Submodule.span ℂ {e0C} := by
          rw [mem_span_e0C_iff]; simp [conjVec, hx1]
        exact (SetLike.ext_iff.mp hW0 (conjVec x.val)).mpr hmem
      have h0 := hFcap q hq ⟨conjVec x.val, hcW⟩ hx
      ext i
      have hi := congrFun h0 i
      simp only [conjVec, Pi.zero_apply, star_eq_zero] at hi
      exact hi
    have hzeroC : conjVec (0 : CpxVec 2) = 0 := by ext i; fin_cases i <;> simp [conjVec]
    intro p
    by_cases hp : p ≤ 0
    · have hq : 1 ≤ 0 + 1 - p := by omega
      refine ⟨fun x _ hxC => ?_, fun z => ?_⟩
      · rcases hxC with ⟨y, hy, rfl⟩
        have hy0 : y = 0 := Subtype.ext (hCcap _ hq y hy)
        simp [hy0]
      · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        refine ⟨Submodule.mkQ _ w, ⟨w, by simp [exF, hp], rfl⟩,
          0, ⟨0, show conjVec (0 : CpxVec 2) ∈ exF u (0 + 1 - p) by
            rw [hzeroC]; exact Submodule.zero_mem _, rfl⟩,
          by simp⟩
    · have hp1 : 1 ≤ p := by omega
      have hq : 0 + 1 - p ≤ 0 := by omega
      refine ⟨fun x hxF _ => ?_, fun z => ?_⟩
      · rcases hxF with ⟨y, hy, rfl⟩
        have hy0 : y = 0 := Subtype.ext (hFcap _ hp1 y hy)
        simp [hy0]
      · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        refine ⟨0, ⟨0, Submodule.zero_mem _, rfl⟩,
          Submodule.mkQ _ w, ⟨w, show conjVec w.val ∈ exF u (0 + 1 - p) by
            rw [exF, if_pos hq]; trivial, rfl⟩, by simp⟩
  by_cases hk1 : k = 1
  · subst hk1; exact hsub (by simp [exW])
  by_cases hk2 : k = 2
  · subst hk2
    have hW2 : complexifySub (exW 2) = ⊤ := by simp [exW, complexifySub_top]
    have hW1 : complexifySub (exW (2 - 1)) = Submodule.span ℂ {e0C} := by
      simp [exW, complexifySub_span_e0]
    have hzeroC : conjVec (0 : CpxVec 2) = 0 := by ext i; fin_cases i <;> simp [conjVec]
    have hFtop : ∀ q : ℤ, q ≤ 1 → ∀ z : GrWC exW 2, z ∈ grHodgeSub exW (exF u) 2 q := by
      intro q hq z
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      by_cases hq0 : q ≤ 0
      · exact ⟨w, by simp [exF, hq0], rfl⟩
      · have hq1 : q = 1 := by omega
        subst hq1
        let c : ℂ := w.val 1 / halfSec u
        let y : ↥(complexifySub (exW 2)) := ⟨c • genF1 u, hW2 ▸ trivial⟩
        refine ⟨y, ?_, ?_⟩
        · simp [exF, y, Submodule.mem_span_singleton]
        · apply (Submodule.Quotient.eq _).mpr
          change y.val - w.val ∈ complexifySub (exW (2 - 1))
          rw [hW1, mem_span_e0C_iff]
          simp [y, genF1, c, div_mul_cancel₀ _ (halfSec_ne_zero u)]
    have hCtop : ∀ q : ℤ, q ≤ 1 → ∀ z : GrWC exW 2, z ∈ grConjHodgeSub exW (exF u) 2 q := by
      intro q hq z
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      by_cases hq0 : q ≤ 0
      · exact ⟨w, by simp [exF, hq0], rfl⟩
      · have hq1 : q = 1 := by omega
        subst hq1
        let c : ℂ := star (w.val 1) / halfSec u
        let y : ↥(complexifySub (exW 2)) := ⟨conjVec (c • genF1 u), hW2 ▸ trivial⟩
        have hconj_invol : conjVec y.val = c • genF1 u := by
          ext i; fin_cases i <;> simp [y, conjVec]
        refine ⟨y, ?_, ?_⟩
        · change conjVec y.val ∈ exF u 1
          rw [hconj_invol]
          simp [exF, Submodule.mem_span_singleton]
        · apply (Submodule.Quotient.eq _).mpr
          change y.val - w.val ∈ complexifySub (exW (2 - 1))
          rw [hW1, mem_span_e0C_iff]
          have hy1 : y.val 1 = w.val 1 := by
            change star (c * halfSec u) = w.val 1
            rw [div_mul_cancel₀ _ (halfSec_ne_zero u), star_star]
          simp [hy1]
    intro p
    by_cases hp : p ≤ 1
    · have hq : 2 ≤ 2 + 1 - p := by omega
      have hCzero : ∀ x ∈ grConjHodgeSub exW (exF u) 2 (2 + 1 - p), x = 0 := by
        rintro _ ⟨y, hy, rfl⟩
        change conjVec y.val ∈ exF u (2 + 1 - p) at hy
        simp only [exF, show ¬ 2 + 1 - p ≤ 0 by omega, show 2 + 1 - p ≠ 1 by omega,
          ↓reduceIte, Submodule.mem_bot] at hy
        have hy0 : y = 0 := Subtype.ext (by
          ext i; have := congrFun hy i; simpa [conjVec] using this)
        simp [hy0]
      exact ⟨fun x _ hxC => hCzero x hxC, fun z =>
        ⟨z, hFtop p hp z, 0,
          ⟨0, show conjVec (0 : CpxVec 2) ∈ exF u (2 + 1 - p) by
            rw [hzeroC]; exact Submodule.zero_mem _, rfl⟩,
          by simp⟩⟩
    · have hp2 : 2 ≤ p := by omega
      have hq : 2 + 1 - p ≤ 1 := by omega
      have hFzero : ∀ x ∈ grHodgeSub exW (exF u) 2 p, x = 0 := by
        rintro _ ⟨y, hy, rfl⟩
        change y.val ∈ exF u p at hy
        simp only [exF, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega, ↓reduceIte,
          Submodule.mem_bot] at hy
        have hy0 : y = 0 := Subtype.ext hy
        simp [hy0]
      exact ⟨fun x hxF _ => hFzero x hxF, fun z =>
        ⟨0, ⟨0, Submodule.zero_mem _, rfl⟩, z, hCtop _ hq z, by simp⟩⟩
  · exact hsub (by
      have h3 : 3 ≤ k := by omega
      simp [exW, show ¬ k - 1 < 0 by omega, show ¬ k - 1 < 2 by omega,
        show ¬ k < 0 by omega, show ¬ k < 2 by omega])

private def coordBilin (idx : Fin 2) : RatVec 2 →ₗ[ℚ] RatVec 2 →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x idx * y idx)
    (fun _ _ _ => add_mul _ _ _)
    (fun _ _ _ => mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _)
    (fun _ _ _ => mul_left_comm _ _ _)

private lemma evalBilinC_coord (idx : Fin 2) (x y : CpxVec 2) :
    evalBilinC (coordBilin idx) x y = x idx * y idx := by
  fin_cases idx <;> simp [evalBilinC, coordBilin, Fin.sum_univ_two]

private lemma ex_graded_polarizable (k : ℤ) :
    ∃ B : RatVec 2 →ₗ[ℚ] RatVec 2 →ₗ[ℚ] ℚ, IsGradedPolarization exT exW exF k B := by
  by_cases hk0 : k = 0
  · subst hk0
    have hWm1 : exW (0 - 1) = ⊥ := by simp [exW]
    have hW0C : complexifySub (exW 0) = Submodule.span ℂ {e0C} := by
      simp [exW, complexifySub_span_e0]
    refine ⟨coordBilin 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx _ _; rw [hWm1, Submodule.mem_bot] at hx; subst hx; simp [coordBilin]
    · intro _ _ y hy; rw [hWm1, Submodule.mem_bot] at hy; subst hy; simp [coordBilin]
    · intro x _ y _; simp [coordBilin, mul_comm]
    · intro x _ y _; simp [coordBilin, exT]
    · intro u _ p x y hxF hxW hyF hyW
      rw [evalBilinC_coord]
      have hkill : ∀ q : ℤ, 1 ≤ q → ∀ v : CpxVec 2,
          v ∈ exF u q → v ∈ complexifySub (exW 0) → v 0 = 0 := by
        intro q hq v hvF hvW
        have hv1 : v 1 = 0 := (mem_span_e0C_iff v).mp (hW0C ▸ hvW)
        by_cases hq1 : q = 1
        · subst hq1
          simp only [exF, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte,
            mem_span_genF1_iff] at hvF
          exact (mul_eq_zero.mp (hvF.symm.trans hv1)).resolve_right (halfSec_ne_zero u)
        · simp only [exF, show ¬ q ≤ 0 by omega, hq1, ↓reduceIte, Submodule.mem_bot] at hvF
          simp [hvF]
      by_cases hp : 1 ≤ p
      · simp [hkill p hp x hxF hxW]
      · simp [hkill (0 + 1 - p) (by omega) y hyF hyW]
    · intro u _ p q hpq x _ hxF hxC hne
      have hp0 : p ≤ 0 := by
        by_contra h
        rcases hxF with ⟨y, hy, heq⟩
        have hy1 : y.val 1 = 0 := (mem_span_e0C_iff y.val).mp (hW0C ▸ y.2)
        have hy0 : y.val = 0 := by
          by_cases hp1 : p = 1
          · subst hp1
            simp only [exF, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte,
              mem_span_genF1_iff] at hy
            have h0 := (mul_eq_zero.mp (hy.symm.trans hy1)).resolve_right (halfSec_ne_zero u)
            ext i; fin_cases i <;> assumption
          · simp only [exF, show ¬ p ≤ 0 by omega, hp1, ↓reduceIte, Submodule.mem_bot] at hy
            exact hy
        exact hne (heq.symm.trans (by simp [show y = 0 from Subtype.ext hy0]))
      have hq0 : q ≤ 0 := by
        by_contra h
        rcases hxC with ⟨y, hy, heq⟩
        have hy1 : (conjVec y.val) 1 = 0 := by
          have := (mem_span_e0C_iff y.val).mp (hW0C ▸ y.2); simp [conjVec, this]
        have hy0 : y.val = 0 := by
          by_cases hq1 : q = 1
          · subst hq1
            simp only [exF, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte,
              mem_span_genF1_iff] at hy
            have h0 := (mul_eq_zero.mp (hy.symm.trans hy1)).resolve_right (halfSec_ne_zero u)
            ext i; fin_cases i
            · simpa [conjVec] using h0
            · exact (mem_span_e0C_iff y.val).mp (hW0C ▸ y.2)
          · simp only [exF, show ¬ q ≤ 0 by omega, hq1, ↓reduceIte, Submodule.mem_bot] at hy
            ext i; have := congrFun hy i; simpa [conjVec] using this
        exact hne (heq.symm.trans (by simp [show y = 0 from Subtype.ext hy0]))
      have hpe : p = 0 := by omega
      have hqe : q = 0 := by omega
      subst hpe; subst hqe
      have hx0_ne : x.val 0 ≠ 0 := by
        intro h0
        have hx1 : x.val 1 = 0 := (mem_span_e0C_iff x.val).mp (hW0C ▸ x.2)
        have hxv : x = 0 := Subtype.ext (by ext i; fin_cases i <;> assumption)
        exact hne (by simp [hxv])
      rw [evalBilinC_coord]
      simp only [sub_self, zpow_zero, one_mul, conjVec, Complex.star_def,
        Complex.mul_conj, Complex.ofReal_im, Complex.ofReal_re, true_and]
      exact Complex.normSq_pos.mpr hx0_ne
  by_cases hk2 : k = 2
  · subst hk2
    have hW1 : exW (2 - 1) = Submodule.span ℚ {e0Q} := by simp [exW]
    have hW1C : complexifySub (exW (2 - 1)) = Submodule.span ℂ {e0C} := by
      simp [exW, complexifySub_span_e0]
    have hv1_zero : ∀ v ∈ exW (2 - 1), v 1 = 0 := by
      intro v hv
      rw [hW1, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩; simp [e0Q]
    refine ⟨coordBilin 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx _ _; simp [coordBilin, hv1_zero x hx]
    · intro _ _ y hy; simp [coordBilin, hv1_zero y hy]
    · intro x _ y _; simp [coordBilin, mul_comm]
    · intro x _ y _; simp [coordBilin, exT]
    · intro u _ p x y hxF _ hyF _
      rw [evalBilinC_coord]
      by_cases hp : 2 ≤ p
      · simp only [exF, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega, ↓reduceIte,
          Submodule.mem_bot] at hxF
        simp [hxF]
      · have hq : 2 ≤ 2 + 1 - p := by omega
        simp only [exF, show ¬ 2 + 1 - p ≤ 0 by omega, show 2 + 1 - p ≠ 1 by omega,
          ↓reduceIte, Submodule.mem_bot] at hyF
        simp [hyF]
    · intro u _ p q hpq x _ hxF hxC hne
      have hp1 : p ≤ 1 := by
        by_contra h
        rcases hxF with ⟨y, hy, heq⟩
        simp only [exF, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega, ↓reduceIte,
          Submodule.mem_bot] at hy
        exact hne (heq.symm.trans (by simp [show y = 0 from Subtype.ext hy]))
      have hq1 : q ≤ 1 := by
        by_contra h
        rcases hxC with ⟨y, hy, heq⟩
        change conjVec y.val ∈ exF u q at hy
        simp only [exF, show ¬ q ≤ 0 by omega, show q ≠ 1 by omega, ↓reduceIte,
          Submodule.mem_bot] at hy
        have hy0 : y = 0 := Subtype.ext (by
          ext i; have := congrFun hy i; simpa [conjVec] using this)
        exact hne (heq.symm.trans (by simp [hy0]))
      have hpe : p = 1 := by omega
      have hqe : q = 1 := by omega
      subst hpe; subst hqe
      have hx1_ne : x.val 1 ≠ 0 := by
        intro h1
        apply hne
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        change x.val ∈ complexifySub (exW (2 - 1))
        rwa [hW1C, mem_span_e0C_iff]
      rw [evalBilinC_coord]
      simp only [sub_self, zpow_zero, one_mul, conjVec, Complex.star_def,
        Complex.mul_conj, Complex.ofReal_im, Complex.ofReal_re, true_and]
      exact Complex.normSq_pos.mpr hx1_ne
  · have heqW : exW (k - 1) = exW k := by
      by_cases h1 : k < 0
      · simp [exW, h1, show k - 1 < 0 by omega]
      · by_cases h2 : k = 1
        · subst h2; simp [exW]
        · simp [exW, show ¬ k - 1 < 0 by omega, show ¬ k - 1 < 2 by omega,
            show ¬ k < 0 by omega, show ¬ k < 2 by omega]
    refine ⟨0, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => by simp,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => by simp [evalBilinC], ?_⟩
    intro _ _ _ _ _ x _ _ _ hne
    exfalso
    apply hne
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change x.val ∈ complexifySub (exW (k - 1))
    rw [heqW]
    exact x.2

private def exVMHS : GradedPolarizableVMHS 2 where
  monodromy := exT
  weight := exW
  hodge := exF
  weight_filt := exW_filt
  weight_inv := exW_inv
  hodge_antitone := fun u _ a b hab => by
    dsimp [exF]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  hodge_low := ⟨0, fun u _ p hp => by simp [exF, hp]⟩
  hodge_high := ⟨2, fun u _ p hp => by
    simp [exF, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega]⟩
  hodge_equivariant := fun u _ p v => by
    dsimp [exF]
    split_ifs with hp0 hp1
    · simp
    · simp only [mem_span_genF1_iff, complexifyMap_exT, halfSec_add_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg]
      exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [← h, neg_neg]⟩
    · simp only [Submodule.mem_bot, complexifyMap_exT]
      constructor <;> intro h
      · simp [h]
      · ext i
        fin_cases i
        · exact congrFun h 0
        · exact neg_eq_zero.mp (congrFun h 1)
  hodge_holomorphic := fun p u₀ hu₀ => by
    have hstd_diff : ∀ i : Fin 2, DifferentiableOn ℂ (![(fun _ : ℂ => e0C), fun _ => e1C] i)
        upperHalfPlane := fun i => by fin_cases i <;> exact differentiableOn_const _
    have hstd_li : ∀ u : ℂ,
        LinearIndependent ℂ (fun i : Fin 2 => (![(fun _ : ℂ => e0C), fun _ => e1C] i) u) :=
      fun _ => by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 := congrFun hc j
      fin_cases j <;> simpa [Fin.sum_univ_two, e0C, e1C] using h0
    by_cases hp0 : p ≤ 0
    · refine ⟨upperHalfPlane, 2, le_rfl, ![(fun _ => e0C), fun _ => e1C],
        isOpen_lt continuous_const Complex.continuous_im, Subset.rfl, hu₀,
        hstd_diff, fun u _ => hstd_li u, fun u _ => ?_⟩
      simp only [exF, hp0, ↓reduceIte]
      symm
      rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • e0C + v 1 • e1C := by ext i; fin_cases i <;> simp [e0C, e1C]
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    by_cases hp1 : p = 1
    · subst hp1
      refine ⟨upperHalfPlane, 1, by omega, ![genF1, fun _ => e0C],
        isOpen_lt continuous_const Complex.continuous_im, Subset.rfl, hu₀,
        fun i => by
          fin_cases i
          · exact differentiable_genF1.differentiableOn
          · exact differentiableOn_const _,
        fun u _ => ?_, fun u _ => ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro c hc j
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, genF1, e0C, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_one, mul_zero, add_zero, Pi.zero_apply] at h0 h1
        have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right (halfSec_ne_zero u)
        have hc1 : c 1 = 0 := by simpa [hc0] using h0
        fin_cases j <;> assumption
      · simp only [exF, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte]
        congr 1
        ext v
        simp [Fin.castLE]
    · refine ⟨upperHalfPlane, 0, Nat.zero_le 2, ![(fun _ => e0C), fun _ => e1C],
        isOpen_lt continuous_const Complex.continuous_im, Subset.rfl, hu₀,
        hstd_diff, fun u _ => hstd_li u, fun u _ => ?_⟩
      simp [exF, hp0, hp1]
  griffiths := fun U p s hUo _ _ hs u hu => by
    by_cases hp1 : p ≤ 1
    · simp [exF, show p - 1 ≤ 0 by omega]
    · have hzero : s =ᶠ[𝓝 u] (fun _ : ℂ => (0 : CpxVec 2)) := by
        filter_upwards [hUo.mem_nhds hu] with w hw
        have hsw := hs w hw
        simpa [exF, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega] using hsw
      rw [hzero.deriv_eq, deriv_const]
      exact Submodule.zero_mem _
  pure_graded := fun u _ k => ex_pure_graded u k
  graded_polarizable := ex_graded_polarizable

private lemma exVMHS_quasiUnip :
    ∃ e : ℕ, 0 < e ∧ ∃ m : ℕ,
      (exVMHS.monodromy.toLinearMap ^ e - LinearMap.id) ^ m = 0 ∧
      ∃ M : ℤ → Submodule ℚ (RatVec 2),
        IsRelativeWeightFiltration (monodromyLog exVMHS.monodromy e m) exVMHS.weight M := by
  have hsq : exT.toLinearMap ^ 2 - LinearMap.id = 0 := by
    ext j i
    fin_cases j <;> fin_cases i <;> simp [sq, exT]
  refine ⟨2, zero_lt_two, 1, by simp [exVMHS, hsq], exW, ?_⟩
  have hlog : monodromyLog exVMHS.monodromy 2 1 = 0 := by
    simp [monodromyLog, exVMHS, hsq]
  rw [hlog]
  refine ⟨exW_filt, fun j => by simp, fun k r => ?_⟩
  cases r with
  | zero =>
      refine ⟨fun y hy => ⟨y, by simpa using hy, by simp⟩,
        fun x _ hx => by simpa using hx⟩
  | succ n =>
      have hpow : (0 : RatVec 2 →ₗ[ℚ] RatVec 2) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
      rw [hpow]
      refine ⟨fun y hy => ⟨0, Submodule.zero_mem _, ?_⟩, fun x hx _ => ?_⟩
      · simp only [LinearMap.zero_apply, zero_sub, neg_mem_iff]
        exact Submodule.mem_sup_right (exW_filt.1 (by omega : k - ((n + 1 : ℕ) : ℤ) ≤ k - 1) hy.1)
      · exact Submodule.mem_sup_left ⟨exW_filt.1 (by omega : k ≤ k + ((n + 1 : ℕ) : ℤ) - 1) hx.2,
          hx.2⟩

/-! ### Section 4: Diagonal logarithmic extensions `diagExt 0` and `diagExt 1` -/

private def frameVec (a : ℕ) : Fin 2 → ℂ → CpxVec 2
  | 0 => fun u => ![(covMap u) ^ a, 0]
  | 1 => fun u => ![0, halfSec u]

private lemma frameVec_isVSec (a : ℕ) (U : Set ℂ) (j : Fin 2) :
    IsVSec exVMHS U (frameVec a j) := by
  fin_cases j
  · refine ⟨?_, fun u _ => ?_⟩
    · rw [differentiableOn_pi]
      intro i
      fin_cases i
      · exact (differentiable_covMap.pow a).differentiableOn
      · exact differentiableOn_const 0
    · change complexifyMap exT.toLinearMap ![(covMap (u + 1)) ^ a, 0] = ![(covMap u) ^ a, 0]
      rw [complexifyMap_exT, covMap_add_one]
      ext i; fin_cases i <;> simp
  · refine ⟨?_, fun u _ => ?_⟩
    · rw [differentiableOn_pi]
      intro i
      fin_cases i
      · exact differentiableOn_const 0
      · exact differentiable_halfSec.differentiableOn
    · change complexifyMap exT.toLinearMap ![0, halfSec (u + 1)] = ![0, halfSec u]
      rw [complexifyMap_exT, halfSec_add_one]
      ext i; fin_cases i <;> simp

private lemma logDeriv_frameVec_zero (a : ℕ) (u : ℂ) :
    OMA.S_mo_489625.logDeriv (frameVec a 0) u = (a : ℂ) • frameVec a 0 u := by
  have hd : HasDerivAt (frameVec a 0) ((twoPiI * (a : ℂ)) • frameVec a 0 u) u := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · cases a with
      | zero => simpa [frameVec] using hasDerivAt_const u (1 : ℂ)
      | succ k =>
          have hp : HasDerivAt (fun w => covMap w ^ (k + 1))
              (((k + 1 : ℕ) : ℂ) * covMap u ^ (k + 1 - 1) * (twoPiI * covMap u)) u :=
            (hasDerivAt_covMap u).pow (k + 1)
          have hdeq : ((k + 1 : ℕ) : ℂ) * covMap u ^ (k + 1 - 1) * (twoPiI * covMap u) =
              twoPiI * ((k + 1 : ℕ) : ℂ) * covMap u ^ (k + 1) := by
            rw [Nat.add_sub_cancel, pow_succ]; ring
          rw [hdeq] at hp
          exact hp
    · simpa [frameVec] using hasDerivAt_const u (0 : ℂ)
  unfold OMA.S_mo_489625.logDeriv
  rw [hd.deriv, smul_smul]
  congr 1
  change twoPiI⁻¹ * (twoPiI * (a : ℂ)) = (a : ℂ)
  rw [← mul_assoc, inv_mul_cancel₀ twoPiI_ne_zero, one_mul]

private lemma logDeriv_frameVec_one (a : ℕ) (u : ℂ) :
    OMA.S_mo_489625.logDeriv (frameVec a 1) u = (-(1 / 2 : ℂ)) • frameVec a 1 u := by
  have hd : HasDerivAt (frameVec a 1)
      ((-(Real.pi : ℂ) * Complex.I) • frameVec a 1 u) u := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [frameVec] using hasDerivAt_const u (0 : ℂ)
    · simpa [frameVec] using hasDerivAt_halfSec u
  unfold OMA.S_mo_489625.logDeriv
  rw [hd.deriv, smul_smul]
  congr 1
  change twoPiI⁻¹ * (-(Real.pi : ℂ) * Complex.I) = -(1 / 2 : ℂ)
  dsimp [twoPiI]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp

private def diagSec (a : ℕ) (U : Set ℂ) : Set (ℂ → CpxVec 2) :=
  {s | IsVSec exVMHS (U \ {(0 : ℂ)}) s ∧
    ∃ f : Fin 2 → ℂ → ℂ, (∀ j : Fin 2, DifferentiableOn ℂ (f j) U) ∧
      ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} →
        s u = ∑ j : Fin 2, f j (covMap u) • frameVec a j u}

private lemma sum_frameVec_apply (a : ℕ) (f : Fin 2 → ℂ → ℂ) (u : ℂ) :
    (∑ j : Fin 2, f j (covMap u) • frameVec a j u) =
      ![f 0 (covMap u) * (covMap u) ^ a, f 1 (covMap u) * halfSec u] := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two, frameVec]

private lemma frameVec_mem_diagSec (a : ℕ) (U : Set ℂ) (j : Fin 2) :
    frameVec a j ∈ diagSec a U := by
  refine ⟨frameVec_isVSec a (U \ {(0 : ℂ)}) j,
    fun i => if i = j then (fun _ => 1) else (fun _ => 0),
    fun i => by dsimp; split_ifs <;> exact differentiableOn_const _,
    fun u _ => ?_⟩
  fin_cases j <;> simp [Fin.sum_univ_two]

private lemma diagSec_unique (a : ℕ) {U' : Set ℂ} (hUo : IsOpen U') (hUd : U' ⊆ unitDisc)
    {f g : Fin 2 → ℂ → ℂ}
    (hf : ∀ j : Fin 2, DifferentiableOn ℂ (f j) U')
    (hg : ∀ j : Fin 2, DifferentiableOn ℂ (g j) U')
    (heq : ∀ u : ℂ, covMap u ∈ U' \ {(0 : ℂ)} →
      ∑ j : Fin 2, f j (covMap u) • frameVec a j u =
        ∑ j : Fin 2, g j (covMap u) • frameVec a j u) :
    ∀ j : Fin 2, ∀ z ∈ U', f j z = g j z := by
  intro j
  refine eqOn_of_eqOn_diff_zero hUo (hf j) (hg j) fun z hz => ?_
  have hzp : z ∈ punctDisc := ⟨hUd hz.1, hz.2⟩
  obtain ⟨u, _, hcov⟩ := exists_covMap_eq hzp
  have hu : covMap u ∈ U' \ {(0 : ℂ)} := hcov.symm ▸ hz
  have hsum := heq u hu
  simp only [sum_frameVec_apply] at hsum
  fin_cases j
  · have h0 := congrFun hsum 0
    simp only [Matrix.cons_val_zero] at h0
    rw [← hcov]
    exact mul_right_cancel₀ (pow_ne_zero a (covMap_ne_zero u)) h0
  · have h1 := congrFun hsum 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    rw [← hcov]
    exact mul_right_cancel₀ (halfSec_ne_zero u) h1

private lemma isLocalBasis_diagSec (a : ℕ) {U : Set ℂ} (hUd : U ⊆ unitDisc) :
    IsLocalBasis exVMHS (diagSec a) U 2 (frameVec a) :=
  ⟨frameVec_mem_diagSec a U,
    fun _ _ _ _ => Iff.rfl,
    fun _ hU'o hU'sub _ _ hf hg heq => diagSec_unique a hU'o (hU'sub.trans hUd) hf hg heq⟩

private lemma linComb_isVSec (a : ℕ) {U : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hf : ∀ j : Fin 2, DifferentiableOn ℂ (f j) U) :
    IsVSec exVMHS (U \ {(0 : ℂ)}) (fun u => ∑ j : Fin 2, f j (covMap u) • frameVec a j u) := by
  have hdiff : ∀ j : Fin 2, DifferentiableOn ℂ (fun u => f j (covMap u) • frameVec a j u)
      (covMap ⁻¹' (U \ {(0 : ℂ)})) := fun j =>
    ((hf j).mono sdiff_subset |>.comp differentiable_covMap.differentiableOn
      (fun _ hu => hu)).smul (frameVec_isVSec a (U \ {(0 : ℂ)}) j).1
  refine ⟨?_, fun u hu => ?_⟩
  · have hfn : (fun u => ∑ j : Fin 2, f j (covMap u) • frameVec a j u) =
        (fun u => f 0 (covMap u) • frameVec a 0 u + f 1 (covMap u) • frameVec a 1 u) :=
      funext fun _ => Fin.sum_univ_two _
    rw [hfn]
    exact (hdiff 0).add (hdiff 1)
  · simp only [map_sum, map_smul, covMap_add_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(frameVec_isVSec a (U \ {(0 : ℂ)}) j).2 u hu]

private def diagExt (a : ℕ) : LogExtension exVMHS where
  sec := diagSec a
  restrict := fun _ V _ _ hVU _ _ hs => by
    rcases hs with ⟨hvs, f, hf, heq⟩
    exact ⟨⟨hvs.1.mono (preimage_mono (sdiff_subset_sdiff_left hVU)),
        fun u hu => hvs.2 u ⟨hVU hu.1, hu.2⟩⟩,
      f, fun j => (hf j).mono hVU, fun u hu => heq u ⟨hVU hu.1, hu.2⟩⟩
  on_punctured := fun U hUo hUp => by
    have hdiff0 : U \ {(0 : ℂ)} = U :=
      sdiff_eq_left.mpr <| Set.disjoint_singleton_right.mpr fun h0 => (hUp h0).2 rfl
    ext s
    simp only [diagSec, hdiff0, mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hs => ⟨hs, ?_⟩⟩
    have hs0_diff : DifferentiableOn ℂ (fun u => s u 0 / (covMap u) ^ a) (covMap ⁻¹' U) :=
      ((differentiableOn_pi.mp hs.1 0).div (differentiable_covMap.pow a).differentiableOn
        fun u _ => pow_ne_zero a (covMap_ne_zero u))
    have hs0_per : ∀ u, covMap u ∈ U →
        s (u + 1) 0 / (covMap (u + 1)) ^ a = s u 0 / (covMap u) ^ a := fun u hu => by
      have heq := congrFun (hs.2 u hu) 0
      simp only [exVMHS, complexifyMap_exT, Matrix.cons_val_zero] at heq
      rw [covMap_add_one, heq]
    have hs1_diff : DifferentiableOn ℂ (fun u => s u 1 / halfSec u) (covMap ⁻¹' U) :=
      (differentiableOn_pi.mp hs.1 1).div differentiable_halfSec.differentiableOn
        fun u _ => halfSec_ne_zero u
    have hs1_per : ∀ u, covMap u ∈ U →
        s (u + 1) 1 / halfSec (u + 1) = s u 1 / halfSec u := fun u hu => by
      have heq := congrFun (hs.2 u hu) 1
      simp only [exVMHS, complexifyMap_exT, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq
      have hs1 : s (u + 1) 1 = -s u 1 := by linear_combination -heq
      rw [hs1, halfSec_add_one, neg_div_neg_eq]
    obtain ⟨f0, hf0, heq0⟩ := exists_holo_of_periodic hUo hUp hs0_diff hs0_per
    obtain ⟨f1, hf1, heq1⟩ := exists_holo_of_periodic hUo hUp hs1_diff hs1_per
    refine ⟨![f0, f1], fun j => by fin_cases j <;> assumption, fun u hu => ?_⟩
    rw [sum_frameVec_apply]
    ext i
    fin_cases i
    · simp [heq0 u hu, div_mul_cancel₀ _ (pow_ne_zero a (covMap_ne_zero u))]
    · simp [heq1 u hu, div_mul_cancel₀ _ (halfSec_ne_zero u)]
  locally_free := fun z₀ hz₀ =>
    ⟨unitDisc, 2, frameVec a, Metric.isOpen_ball, Subset.rfl, hz₀,
      isLocalBasis_diagSec a Subset.rfl⟩
  log_conn := fun U hUo _ s hs => by
    obtain ⟨_, f, hf, hs_eq⟩ := hs
    let g0 : ℂ → ℂ := fun z => z * deriv (f 0) z + (a : ℂ) * f 0 z
    let g1 : ℂ → ℂ := fun z => z * deriv (f 1) z + (-(1 / 2 : ℂ)) * f 1 z
    have hg0 : DifferentiableOn ℂ g0 U :=
      (differentiableOn_id.mul ((hf 0).deriv hUo)).add ((hf 0).const_mul (a : ℂ))
    have hg1 : DifferentiableOn ℂ g1 U :=
      (differentiableOn_id.mul ((hf 1).deriv hUo)).add ((hf 1).const_mul (-(1 / 2 : ℂ)))
    have hlog_eq : ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} →
        OMA.S_mo_489625.logDeriv s u = ∑ j : Fin 2, (![g0, g1] j) (covMap u) • frameVec a j u := by
      intro u hu
      have hopen : IsOpen (covMap ⁻¹' (U \ {(0 : ℂ)})) :=
        (hUo.sdiff isClosed_singleton).preimage differentiable_covMap.continuous
      have hev : s =ᶠ[𝓝 u] (fun w => f 0 (covMap w) • frameVec a 0 w +
          f 1 (covMap w) • frameVec a 1 w) := by
        filter_upwards [hopen.mem_nhds hu] with w hw
        simpa only [Fin.sum_univ_two] using hs_eq w hw
      have hd0 : DifferentiableAt ℂ (fun w => f 0 (covMap w) • frameVec a 0 w) u :=
        (((hf 0).differentiableAt (hUo.mem_nhds hu.1)).comp u
          (differentiable_covMap u)).smul
          ((frameVec_isVSec a (U \ {(0 : ℂ)}) 0).1.differentiableAt (hopen.mem_nhds hu))
      have hd1 : DifferentiableAt ℂ (fun w => f 1 (covMap w) • frameVec a 1 w) u :=
        (((hf 1).differentiableAt (hUo.mem_nhds hu.1)).comp u
          (differentiable_covMap u)).smul
          ((frameVec_isVSec a (U \ {(0 : ℂ)}) 1).1.differentiableAt (hopen.mem_nhds hu))
      have hadd : OMA.S_mo_489625.logDeriv s u =
          OMA.S_mo_489625.logDeriv (fun w => f 0 (covMap w) • frameVec a 0 w) u +
          OMA.S_mo_489625.logDeriv (fun w => f 1 (covMap w) • frameVec a 1 w) u := by
        unfold OMA.S_mo_489625.logDeriv; rw [hev.deriv_eq, deriv_fun_add hd0 hd1, smul_add]
      rw [hadd,
        logDeriv_mul_sec hUo (hf 0) (frameVec_isVSec a _ 0).1 hu,
        logDeriv_mul_sec hUo (hf 1) (frameVec_isVSec a _ 1).1 hu,
        logDeriv_frameVec_zero, logDeriv_frameVec_one]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, g0, g1, add_smul, smul_smul,
        mul_comm (f 0 (covMap u)), mul_comm (f 1 (covMap u))]
    have hcomb := linComb_isVSec a (f := ![g0, g1])
      (fun j => by fin_cases j <;> assumption)
    refine ⟨⟨hcomb.1.congr fun u hu => hlog_eq u hu, fun u hu => ?_⟩,
      ![g0, g1], fun j => by fin_cases j <;> assumption, hlog_eq⟩
    have hu1 : covMap (u + 1) ∈ U \ {(0 : ℂ)} := by rwa [covMap_add_one]
    rw [hlog_eq (u + 1) hu1, hlog_eq u hu]
    exact hcomb.2 u hu

private def diagResMat (a : ℕ) : Fin 2 → Fin 2 → ℂ → ℂ :=
  fun i j _ => if i = 0 ∧ j = 0 then (a : ℂ) else if i = 1 ∧ j = 1 then -(1 / 2 : ℂ) else 0

private lemma isCanonical_diagExt {a : ℕ} {τ : CModZ → ℂ}
    (ha : (a : ℂ) ∈ Set.range τ) (hhalf : -(1 / 2 : ℂ) ∈ Set.range τ) :
    IsCanonicalExtension τ exVMHS (diagExt a) := by
  refine ⟨unitDisc, 2, frameVec a, diagResMat a, Metric.isOpen_ball, Subset.rfl,
    Metric.mem_ball_self zero_lt_one, isLocalBasis_diagSec a Subset.rfl,
    fun _ _ => differentiableOn_const _, fun j u _ => ?_, fun μ ⟨v, hvne, hmul⟩ => ?_⟩
  · fin_cases j
    · change OMA.S_mo_489625.logDeriv (frameVec a 0) u = _
      rw [logDeriv_frameVec_zero, Fin.sum_univ_two]; simp [diagResMat]
    · change OMA.S_mo_489625.logDeriv (frameVec a 1) u = _
      rw [logDeriv_frameVec_one, Fin.sum_univ_two]; simp [diagResMat]
  · by_cases hv0 : v 0 ≠ 0
    · have h0 : (a : ℂ) * v 0 = μ * v 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagResMat] using congrFun hmul 0
      have hμ : μ = (a : ℂ) := mul_right_cancel₀ hv0 h0.symm
      exact hμ ▸ ha
    · have hv0' : v 0 = 0 := not_ne_iff.mp hv0
      have hv1 : v 1 ≠ 0 := fun hv1 => hvne (by ext i; fin_cases i <;> assumption)
      have h1 : -(1 / 2 : ℂ) * v 1 = μ * v 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagResMat] using congrFun hmul 1
      have hμ : μ = -(1 / 2 : ℂ) := mul_right_cancel₀ hv1 h1.symm
      exact hμ ▸ hhalf

private lemma isCanonical_upper : IsCanonicalExtension stdUpper exVMHS (diagExt 0) :=
  isCanonical_diagExt ⟨0, by simpa using stdUpper_zero⟩
    ⟨QuotientAddGroup.mk (1 / 2 : ℂ), stdUpper_half⟩

private lemma isCanonical_bad : IsCanonicalExtension badSplit exVMHS (diagExt 1) :=
  isCanonical_diagExt ⟨0, by simpa using badSplit_zero⟩
    ⟨QuotientAddGroup.mk (1 / 2 : ℂ), badSplit_half⟩

/-! ### Section 5: `exVMHS` is `stdUpper`-admissible -/

private lemma genF1_eq_frame0 (u : ℂ) : genF1 u = frameVec 0 0 u + frameVec 0 1 u := by
  ext i; fin_cases i <;> simp [genF1, frameVec]

private lemma genF1_isVSec (U : Set ℂ) : IsVSec exVMHS U genF1 := by
  refine ⟨differentiable_genF1.differentiableOn, fun u _ => ?_⟩
  change complexifyMap exT.toLinearMap ![1, halfSec (u + 1)] = ![1, halfSec u]
  rw [complexifyMap_exT, halfSec_add_one]
  ext i; fin_cases i <;> simp

private def upperFhat (p : ℤ) (U : Set ℂ) : Set (ℂ → CpxVec 2) :=
  if p ≤ 0 then diagSec 0 U
  else if p = 1 then
    {s | IsVSec exVMHS (U \ {(0 : ℂ)}) s ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧
        ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} → s u = f (covMap u) • genF1 u}
  else
    {s ∈ diagSec 0 U | ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} → s u = 0}

private lemma upperFhat1_sub (U : Set ℂ) : upperFhat 1 U ⊆ diagSec 0 U := by
  rintro s hs
  simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq] at hs
  rcases hs with ⟨hvs, f, hf, heq⟩
  refine ⟨hvs, ![f, f], fun j => by fin_cases j <;> exact hf, fun u hu => ?_⟩
  rw [heq u hu, genF1_eq_frame0, Fin.sum_univ_two]
  simp [smul_add]

private lemma zero_mem_diagSec (a : ℕ) (U : Set ℂ) : (0 : ℂ → CpxVec 2) ∈ diagSec a U :=
  ⟨⟨differentiableOn_const 0, fun _ _ => by simp⟩,
    fun _ => 0, fun _ => differentiableOn_const 0, fun _ _ => by simp⟩

private lemma zero_mem_upperFhat (p : ℤ) (U : Set ℂ) : (0 : ℂ → CpxVec 2) ∈ upperFhat p U := by
  dsimp [upperFhat]
  split_ifs
  · exact zero_mem_diagSec 0 U
  · exact ⟨⟨differentiableOn_const 0, fun _ _ => by simp⟩,
      0, differentiableOn_const 0, fun _ _ => by simp⟩
  · exact ⟨zero_mem_diagSec 0 U, fun _ _ => rfl⟩

private lemma sub_mem_diagSec (a : ℕ) {U : Set ℂ} {s₁ s₂ : ℂ → CpxVec 2}
    (h₁ : s₁ ∈ diagSec a U) (h₂ : s₂ ∈ diagSec a U) :
    (fun u => s₁ u - s₂ u) ∈ diagSec a U := by
  rcases h₁ with ⟨hv₁, f₁, hf₁, he₁⟩
  rcases h₂ with ⟨hv₂, f₂, hf₂, he₂⟩
  refine ⟨⟨hv₁.1.sub hv₂.1, fun u hu => by simp [map_sub, hv₁.2 u hu, hv₂.2 u hu]⟩,
    fun j z => f₁ j z - f₂ j z, fun j => (hf₁ j).sub (hf₂ j), fun u hu => ?_⟩
  simp only [he₁ u hu, he₂ u hu, Fin.sum_univ_two, sub_smul]
  abel

private lemma smul_mem_diagSec (a : ℕ) {U : Set ℂ} {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U)
    {s : ℂ → CpxVec 2} (hs : s ∈ diagSec a U) :
    (fun u => c (covMap u) • s u) ∈ diagSec a U := by
  rcases hs with ⟨hv, f, hf, he⟩
  refine ⟨⟨((hc.mono sdiff_subset).comp differentiable_covMap.differentiableOn
      fun _ hu => hu).smul hv.1,
      fun u hu => by simp [map_smul, covMap_add_one, hv.2 u hu]⟩,
    fun j z => c z * f j z, fun j => hc.mul (hf j), fun u hu => ?_⟩
  simp [he u hu, Fin.sum_univ_two, smul_add, mul_smul]

private lemma adaptedBasis_upper : IsLocalBasis exVMHS (diagSec 0) unitDisc 2
    ![genF1, frameVec 0 0] := by
  have hb0 : genF1 ∈ diagSec 0 unitDisc :=
    upperFhat1_sub unitDisc ⟨genF1_isVSec _, fun _ => 1, differentiableOn_const 1,
      fun _ _ => by simp⟩
  refine ⟨fun j => by fin_cases j; exact hb0; exact frameVec_mem_diagSec 0 unitDisc 0,
    fun U' _ _ s => ?_, fun U' hU'o hU'sub f g hf hg heq => ?_⟩
  · constructor
    · rintro ⟨hvs, f, hf, heq⟩
      refine ⟨hvs, ![f 1, fun z => f 0 z - f 1 z],
        fun j => by fin_cases j; exact hf 1; exact (hf 0).sub (hf 1), fun u hu => ?_⟩
      rw [heq u hu]
      ext i; fin_cases i <;> simp [Fin.sum_univ_two, frameVec, genF1]
    · rintro ⟨hvs, f, hf, heq⟩
      refine ⟨hvs, ![fun z => f 0 z + f 1 z, f 0],
        fun j => by fin_cases j; exact (hf 0).add (hf 1); exact hf 0, fun u hu => ?_⟩
      rw [heq u hu]
      ext i; fin_cases i <;> simp [Fin.sum_univ_two, frameVec, genF1]
  · have htr := diagSec_unique 0 hU'o hU'sub
      (f := ![fun z => f 0 z + f 1 z, f 0]) (g := ![fun z => g 0 z + g 1 z, g 0])
      (fun j => by fin_cases j; exact (hf 0).add (hf 1); exact hf 0)
      (fun j => by fin_cases j; exact (hg 0).add (hg 1); exact hg 0)
      (fun u hu => by
        have h := heq u hu
        ext i
        have hi := congrFun h i
        fin_cases i <;> simpa [Fin.sum_univ_two, frameVec, genF1, add_mul] using hi)
    intro j z hz
    have h0 : f 0 z = g 0 z := htr 1 z hz
    fin_cases j
    · exact h0
    · have h01 : f 0 z + f 1 z = g 0 z + g 1 z := htr 0 z hz
      change f 1 z = g 1 z
      linear_combination h01 - h0

private lemma hasNiceHodgeExtension_upper : HasNiceHodgeExtension exVMHS (diagExt 0) := by
  have hsub : ∀ (p : ℤ) (U : Set ℂ), upperFhat p U ⊆ (diagExt 0).sec U := by
    intro p U
    by_cases hp0 : p ≤ 0
    · simp [upperFhat, hp0, diagExt]
    by_cases hp1 : p = 1
    · subst hp1; exact upperFhat1_sub U
    · simp only [upperFhat, hp0, hp1, ↓reduceIte, diagExt]; exact fun _ h => h.1
  have hzero_gr : ∀ (k p : ℤ),
      (∀ U' : Set ℂ, IsOpen U' → U' ⊆ unitDisc →
        ∀ s ∈ grNumSec exVMHS (diagExt 0) upperFhat k p U',
        s ∈ grDenSec exVMHS (diagExt 0) upperFhat k p U') →
      IsLocalGrBasis exVMHS (diagExt 0) upperFhat k p unitDisc 0 Fin.elim0 := by
    intro k p hall
    refine ⟨fun j => Fin.elim0 j, fun U' hU'o hU'd s hs =>
      ⟨Fin.elim0, fun j => Fin.elim0 j, by simpa using hall U' hU'o hU'd s hs⟩,
      fun _ _ _ _ _ _ _ _ j => Fin.elim0 j⟩
  refine ⟨upperFhat, fun p U _ _ => hsub p U, ?_,
    ⟨0, fun p hp U _ _ => by simp [upperFhat, hp, diagExt]⟩,
    ⟨2, fun p hp U _ _ => by
      simp [upperFhat, diagExt, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega]⟩,
    ?_, ?_, ?_⟩
  · intro p q hpq U _ _ s hs
    by_cases hp0 : p ≤ 0
    · simpa [upperFhat, hp0, diagExt] using hsub q U hs
    by_cases hp1 : p = 1
    · subst hp1
      by_cases hq1 : q = 1
      · subst hq1; exact hs
      · have hq2 : 2 ≤ q := by omega
        simp only [upperFhat, show ¬ q ≤ 0 by omega, hq1, ↓reduceIte, mem_ofPred_eq] at hs
        simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq]
        exact ⟨hs.1.1, 0, differentiableOn_const 0, fun u hu => by simp [hs.2 u hu]⟩
    · have hq2 : 2 ≤ q := by omega
      simpa [upperFhat, hp0, hp1, show ¬ q ≤ 0 by omega, show q ≠ 1 by omega] using hs
  · intro p U hUo hUp
    have hdiff0 : U \ {(0 : ℂ)} = U :=
      sdiff_eq_left.mpr <| Set.disjoint_singleton_right.mpr fun h0 => (hUp h0).2 rfl
    by_cases hp0 : p ≤ 0
    · simp [upperFhat, hp0, diagExt, exVMHS, exF]
    by_cases hp1 : p = 1
    · subst hp1
      ext s
      simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, hdiff0, mem_ofPred_eq,
        exVMHS, exF, mem_span_genF1_iff]
      constructor
      · rintro ⟨hvs, f, hf, heq⟩
        refine ⟨upperFhat1_sub U ⟨by rwa [hdiff0], f, hf, by simpa [hdiff0] using heq⟩,
          fun u hu => by simp [heq u hu, genF1]⟩
      · rintro ⟨hs, hmem⟩
        rcases hs with ⟨hvs, f, hf, heq⟩
        rw [hdiff0] at hvs heq
        refine ⟨hvs, f 0, hf 0, fun u hu => ?_⟩
        have hsu := heq u hu
        rw [sum_frameVec_apply] at hsu
        have hrel := hmem u hu
        rw [hsu] at hrel ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          pow_zero, mul_one] at hrel ⊢
        ext i; fin_cases i <;> simp [genF1, hrel]
    · simp [upperFhat, hp0, hp1, hdiff0, diagExt, exVMHS, exF]
  · intro p z₀ hz₀
    by_cases hp0 : p ≤ 0
    · refine ⟨unitDisc, 2, 2, le_rfl, frameVec 0, Metric.isOpen_ball, Subset.rfl, hz₀,
        isLocalBasis_diagSec 0 Subset.rfl, fun U' _ _ s => by simp [upperFhat, hp0, diagSec]⟩
    by_cases hp1 : p = 1
    · subst hp1
      refine ⟨unitDisc, 2, 1, by omega, ![genF1, frameVec 0 0], Metric.isOpen_ball, Subset.rfl,
        hz₀, adaptedBasis_upper, fun U' _ _ s => ?_⟩
      simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq,
        Fin.sum_univ_one, Fin.castLE_zero, Matrix.cons_val_zero]
      exact and_congr_right fun _ =>
        ⟨fun ⟨f, hf, he⟩ => ⟨fun _ => f, fun _ => hf, he⟩,
          fun ⟨f, hf, he⟩ => ⟨f 0, hf 0, he⟩⟩
    · refine ⟨unitDisc, 2, 0, Nat.zero_le 2, frameVec 0, Metric.isOpen_ball, Subset.rfl, hz₀,
        isLocalBasis_diagSec 0 Subset.rfl, fun U' _ _ s => ?_⟩
      simp only [upperFhat, hp0, hp1, ↓reduceIte, mem_ofPred_eq, Fin.sum_univ_zero]
      constructor
      · rintro ⟨hs, hz⟩; exact ⟨hs.1, Fin.elim0, fun j => Fin.elim0 j, hz⟩
      · rintro ⟨hvs, _, _, hz⟩
        exact ⟨⟨hvs, fun _ => 0, fun _ => differentiableOn_const 0, fun u hu => by simp [hz u hu]⟩,
          hz⟩
  · intro k p z₀ hz₀
    refine ⟨unitDisc, ?_⟩
    have hzero_den : ∀ (k' p' : ℤ) (U' : Set ℂ) (s : ℂ → CpxVec 2),
        s ∈ (diagExt 0).sec U' → (∀ u, covMap u ∈ U' \ {(0 : ℂ)} → s u = 0) →
        s ∈ grDenSec exVMHS (diagExt 0) upperFhat k' p' U' := fun k' p' U' s hs hz =>
      ⟨hs, 0, ⟨zero_mem_upperFhat (p' + 1) U', zero_mem_diagSec 0 U',
          fun _ _ => Submodule.zero_mem _⟩,
        0, ⟨zero_mem_diagSec 0 U', fun _ _ => Submodule.zero_mem _⟩,
        fun u hu => by simp [hz u hu]⟩
    have hsameW : ∀ h : exW (k - 1) = exW k,
        ∃ (m : ℕ) (g : Fin m → ℂ → CpxVec 2),
          IsOpen unitDisc ∧ unitDisc ⊆ unitDisc ∧ z₀ ∈ unitDisc ∧
          IsLocalGrBasis exVMHS (diagExt 0) upperFhat k p unitDisc m g := fun h =>
      ⟨0, Fin.elim0, Metric.isOpen_ball, Subset.rfl, hz₀, hzero_gr k p fun U' _ _ s hs =>
        ⟨hsub p U' hs.1, 0, ⟨zero_mem_upperFhat (p + 1) U', zero_mem_diagSec 0 U',
            fun _ _ => Submodule.zero_mem _⟩,
          s, ⟨hs.2.1, fun u hu => by simpa only [exVMHS, h] using hs.2.2 u hu⟩,
          fun _ _ => (zero_add _).symm⟩⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hW0C : complexifySub (exVMHS.weight 0) = Submodule.span ℂ {e0C} := by
        simp [exVMHS, exW, complexifySub_span_e0]
      by_cases hpm : p ≤ -1
      · exact ⟨0, Fin.elim0, Metric.isOpen_ball, Subset.rfl, hz₀,
          hzero_gr 0 p fun U' _ _ s hs =>
            ⟨hsub p U' hs.1, s,
              ⟨by simpa [upperFhat, diagExt, show p + 1 ≤ 0 by omega] using hs.2.1, hs.2⟩,
              0, ⟨zero_mem_diagSec 0 U', fun _ _ => Submodule.zero_mem _⟩,
              fun _ _ => (add_zero _).symm⟩⟩
      by_cases hp0 : p = 0
      · subst hp0
        have hg0 : frameVec 0 0 ∈ grNumSec exVMHS (diagExt 0) upperFhat 0 0 unitDisc := by
          refine ⟨by simpa [upperFhat] using frameVec_mem_diagSec 0 unitDisc 0,
            frameVec_mem_diagSec 0 unitDisc 0, fun u _ => ?_⟩
          rw [hW0C, mem_span_e0C_iff]; simp [frameVec]
        have hnum1_zero : ∀ (U' : Set ℂ) (s : ℂ → CpxVec 2),
            s ∈ grNumSec exVMHS (diagExt 0) upperFhat 0 1 U' →
            ∀ u, covMap u ∈ U' \ {(0 : ℂ)} → s u = 0 := by
          intro U' s hs u hu
          have hs1 := hs.1
          simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq] at hs1
          rcases hs1 with ⟨_, f, _, heq⟩
          have hw := hs.2.2 u hu
          rw [hW0C, mem_span_e0C_iff, heq u hu] at hw
          simp only [genF1, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            smul_eq_mul] at hw
          have hf0 : f (covMap u) = 0 := (mul_eq_zero.mp hw).resolve_right (halfSec_ne_zero u)
          simp [heq u hu, hf0]
        refine ⟨1, fun _ => frameVec 0 0, Metric.isOpen_ball, Subset.rfl, hz₀,
          fun _ => hg0, fun U' _ _ s hs => ?_, fun U' hU'o hU'd c₁ c₂ hc₁ hc₂ hden j => ?_⟩
        · rcases hs.2.1 with ⟨hvs, f, hf, heq⟩
          refine ⟨fun _ => f 0, fun _ => hf 0, hzero_den 0 0 U' _
            (sub_mem_diagSec 0 ⟨hvs, f, hf, heq⟩
              (by simpa using smul_mem_diagSec 0 (hf 0) (frameVec_mem_diagSec 0 U' 0)))
            fun u hu => ?_⟩
          have hw := hs.2.2 u hu
          rw [hW0C, mem_span_e0C_iff, heq u hu, sum_frameVec_apply] at hw
          have hf1 : f 1 (covMap u) = 0 :=
            (mul_eq_zero.mp hw).resolve_right (halfSec_ne_zero u)
          simp [heq u hu, Fin.sum_univ_two, frameVec, hf1]
        · fin_cases j
          refine eqOn_of_eqOn_diff_zero hU'o (hc₁ 0) (hc₂ 0) fun z hz => ?_
          obtain ⟨u, _, hcov⟩ := exists_covMap_eq ⟨hU'd hz.1, hz.2⟩
          have hu : covMap u ∈ U' \ {(0 : ℂ)} := hcov.symm ▸ hz
          rcases hden with ⟨_, s₁, hs₁, s₂, hs₂, hsum⟩
          have hs1z := hnum1_zero U' s₁ hs₁ u hu
          have hs2z : s₂ u = 0 := by
            have := hs₂.2 u hu
            simpa [exVMHS, exW, complexifySub_bot] using this
          have h0 := congrFun (hsum u hu) 0
          simp only [Fin.sum_univ_one, hs1z, hs2z, add_zero, frameVec, pow_zero,
            Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, Pi.zero_apply] at h0
          rw [← hcov]
          exact sub_eq_zero.mp h0
      · refine ⟨0, Fin.elim0, Metric.isOpen_ball, Subset.rfl, hz₀,
          hzero_gr 0 p fun U' _ _ s hs => hzero_den 0 p U' s (hsub p U' hs.1) fun u hu => ?_⟩
        by_cases hp1 : p = 1
        · subst hp1
          have hs1 := hs.1
          simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq] at hs1
          rcases hs1 with ⟨_, f, _, heq⟩
          have hw := hs.2.2 u hu
          rw [hW0C, mem_span_e0C_iff, heq u hu] at hw
          have hf0 : f (covMap u) = 0 :=
            (mul_eq_zero.mp (by simpa [genF1] using hw)).resolve_right (halfSec_ne_zero u)
          simp [heq u hu, hf0]
        · have hs2 := hs.1
          simp only [upperFhat, show ¬ p ≤ 0 by omega, hp1, ↓reduceIte, mem_ofPred_eq] at hs2
          exact hs2.2 u hu
    by_cases hk2 : k = 2
    · subst hk2
      have hW2C : complexifySub (exVMHS.weight 2) = ⊤ := by simp [exVMHS, exW, complexifySub_top]
      have hW1C : complexifySub (exVMHS.weight (2 - 1)) = Submodule.span ℂ {e0C} := by
        simp [exVMHS, exW, complexifySub_span_e0]
      by_cases hp0 : p ≤ 0
      · refine ⟨0, Fin.elim0, Metric.isOpen_ball, Subset.rfl, hz₀,
          hzero_gr 2 p fun U' _ _ s hs => ?_⟩
        rcases hs.2.1 with ⟨hvs, f, hf, heq⟩
        let s₁ : ℂ → CpxVec 2 := fun u => f 1 (covMap u) • genF1 u
        let s₂ : ℂ → CpxVec 2 := fun u => (f 0 (covMap u) - f 1 (covMap u)) • frameVec 0 0 u
        have hs₁_f1 : s₁ ∈ upperFhat 1 U' := by
          simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq]
          exact ⟨(smul_mem_diagSec 0 (hf 1)
            (upperFhat1_sub U' ⟨genF1_isVSec _, fun _ => 1, differentiableOn_const 1,
              fun _ _ => by simp⟩)).1, f 1, hf 1, fun _ _ => rfl⟩
        have hs₁_fp : s₁ ∈ upperFhat (p + 1) U' := by
          by_cases hpe : p = 0
          · subst hpe; exact hs₁_f1
          · simpa [upperFhat, show p + 1 ≤ 0 by omega] using upperFhat1_sub U' hs₁_f1
        have hs₂_d : s₂ ∈ diagSec 0 U' :=
          smul_mem_diagSec 0 ((hf 0).sub (hf 1)) (frameVec_mem_diagSec 0 U' 0)
        refine ⟨⟨hvs, f, hf, heq⟩,
          s₁, ⟨hs₁_fp, upperFhat1_sub U' hs₁_f1, fun _ _ => by simp [hW2C]⟩,
          s₂, ⟨hs₂_d, fun u _ => by rw [hW1C, mem_span_e0C_iff]; simp [s₂, frameVec]⟩,
          fun u hu => ?_⟩
        rw [heq u hu, sum_frameVec_apply]
        ext i; fin_cases i <;> simp [s₁, s₂, genF1, frameVec]
      by_cases hp1 : p = 1
      · subst hp1
        have hgen_f1 : ∀ U' : Set ℂ, genF1 ∈ upperFhat 1 U' := fun U' => by
          simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq]
          exact ⟨genF1_isVSec _, fun _ => 1, differentiableOn_const 1, fun _ _ => by simp⟩
        refine ⟨1, fun _ => genF1, Metric.isOpen_ball, Subset.rfl, hz₀,
          fun _ => ⟨hgen_f1 unitDisc, upperFhat1_sub unitDisc (hgen_f1 unitDisc),
            fun _ _ => by simp [hW2C]⟩,
          fun U' _ _ s hs => ?_, fun U' hU'o hU'd c₁ c₂ hc₁ hc₂ hden j => ?_⟩
        · have hs1 := hs.1
          simp only [upperFhat, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, mem_ofPred_eq] at hs1
          rcases hs1 with ⟨_, f, hf, heq⟩
          refine ⟨fun _ => f, fun _ => hf, hzero_den 2 1 U' _
            (sub_mem_diagSec 0 hs.2.1
              (by simpa using smul_mem_diagSec 0 hf (upperFhat1_sub U' (hgen_f1 U'))))
            fun u hu => by simp [heq u hu]⟩
        · fin_cases j
          refine eqOn_of_eqOn_diff_zero hU'o (hc₁ 0) (hc₂ 0) fun z hz => ?_
          obtain ⟨u, _, hcov⟩ := exists_covMap_eq ⟨hU'd hz.1, hz.2⟩
          have hu : covMap u ∈ U' \ {(0 : ℂ)} := hcov.symm ▸ hz
          rcases hden with ⟨_, s₁, hs₁, s₂, hs₂, hsum⟩
          have hs1z : s₁ u = 0 := hs₁.1.2 u hu
          have hs2_1 : s₂ u 1 = 0 := (mem_span_e0C_iff _).mp (hW1C ▸ hs₂.2 u hu)
          have h1 := congrFun (hsum u hu) 1
          simp only [Fin.sum_univ_one, hs1z, zero_add, hs2_1, genF1, Pi.smul_apply,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h1
          rw [← hcov]
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (halfSec_ne_zero u))
      · refine ⟨0, Fin.elim0, Metric.isOpen_ball, Subset.rfl, hz₀,
          hzero_gr 2 p fun U' _ _ s hs => hzero_den 2 p U' s (hsub p U' hs.1) fun u hu => ?_⟩
        have hs2 := hs.1
        simp only [upperFhat, hp0, hp1, ↓reduceIte, mem_ofPred_eq] at hs2
        exact hs2.2 u hu
    · exact hsameW (by
        by_cases h1 : k < 0
        · simp [exW, h1, show k - 1 < 0 by omega]
        · by_cases h2 : k = 1
          · subst h2; simp [exW]
          · simp [exW, show ¬ k - 1 < 0 by omega, show ¬ k - 1 < 2 by omega,
              show ¬ k < 0 by omega, show ¬ k < 2 by omega])

private lemma isTauAdmissible_stdUpper : IsTauAdmissible stdUpper exVMHS :=
  ⟨exVMHS_quasiUnip, diagExt 0, isCanonical_upper, hasNiceHodgeExtension_upper⟩

/-! ### Section 6: Failure of nice Hodge extension on `diagExt 1` (and locally equal bundles) -/

private lemma localBasis_rank_eq_two {Wext : LogExtension exVMHS} {U : Set ℂ} {r : ℕ}
    {b : Fin r → ℂ → CpxVec 2} (hUo : IsOpen U) (hUd : U ⊆ unitDisc)
    (hb : IsLocalBasis exVMHS Wext.sec U r b) {z₁ : ℂ} (hz₁ : z₁ ∈ U \ {(0 : ℂ)}) :
    r = 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUo.sdiff isClosed_singleton) z₁ hz₁
  let U' : Set ℂ := Metric.ball z₁ δ
  have hU'o : IsOpen U' := Metric.isOpen_ball
  have hU'sub : U' ⊆ U := fun z hz => (hball hz).1
  have hU'p : U' ⊆ punctDisc := fun z hz => ⟨hUd (hball hz).1, (hball hz).2⟩
  have hz₁U' : z₁ ∈ U' := Metric.mem_ball_self hδ
  obtain ⟨u₁, _, hcov₁⟩ := exists_covMap_eq (hU'p hz₁U')
  have hu₁ : covMap u₁ ∈ U' \ {(0 : ℂ)} := ⟨hcov₁.symm ▸ hz₁U', (hU'p (hcov₁.symm ▸ hz₁U')).2⟩
  have hli : LinearIndependent ℂ (fun j : Fin r => b j u₁) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hspan_sec : ∀ k : Fin 2, ∃ f : Fin r → ℂ → ℂ,
        (∀ i, DifferentiableOn ℂ (f i) U') ∧
        ∀ u, covMap u ∈ U' \ {(0 : ℂ)} →
          frameVec 0 k u = ∑ i : Fin r, f i (covMap u) • b i u := by
      intro k
      have hmem : frameVec 0 k ∈ Wext.sec U' := by
        rw [Wext.on_punctured U' hU'o hU'p]
        exact frameVec_isVSec 0 U' k
      exact ((hb.2.1 U' hU'o hU'sub (frameVec 0 k)).mp hmem).2
    have hsp : Submodule.span ℂ (Set.range fun i : Fin r => b i u₁) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨f0, _, hf0⟩ := hspan_sec 0
      obtain ⟨f1, _, hf1⟩ := hspan_sec 1
      have hv : v = v 0 • frameVec 0 0 u₁ + (v 1 / halfSec u₁) • frameVec 0 1 u₁ := by
        ext i; fin_cases i <;> simp [frameVec, div_mul_cancel₀ _ (halfSec_ne_zero u₁)]
      rw [hv, hf0 u₁ hu₁, hf1 u₁ hu₁]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_) <;>
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    -- Use uniqueness directly only if we avoid needing r ≤ 2 first:
    -- Actually wait: deduce c j = 0 via evaluation of a dual/local relation? Even simpler below!
    by_contra hcj
    -- Pick a smaller ball where b j has analytic coefficients in frameVec 0:
    have hb_in : ∀ i : Fin r, ∃ g : Fin 2 → ℂ → ℂ,
        (∀ k, DifferentiableOn ℂ (g k) U') ∧
        ∀ u, covMap u ∈ U' \ {(0 : ℂ)} →
          b i u = ∑ k : Fin 2, g k (covMap u) • frameVec 0 k u := by
      intro i
      have hbi : IsVSec exVMHS (U' \ {(0 : ℂ)}) (b i) :=
        ((hb.2.1 U' hU'o hU'sub (b i)).mp
          ((hb.2.1 U' hU'o hU'sub (b i)).mpr
            ⟨((hb.2.1 U hUo Subset.rfl (b i)).mp (hb.1 i)).1.1.mono
                (preimage_mono (sdiff_subset_sdiff_left hU'sub)) |> fun hd =>
              ⟨hd, fun u hu => ((hb.2.1 U hUo Subset.rfl (b i)).mp (hb.1 i)).1.2 u
                ⟨hU'sub hu.1, hu.2⟩⟩,
              fun l _ => if l = i then 1 else 0,
              fun _ => by dsimp; split_ifs <;> exact differentiableOn_const _,
              fun _ _ => by simp⟩)).1
      have hdiff0 : U' \ {(0 : ℂ)} = U' :=
      sdiff_eq_left.mpr <| Set.disjoint_singleton_right.mpr fun h0 => (hU'p h0).2 rfl
      rw [hdiff0] at hbi
      have hm : b i ∈ (diagExt 0).sec U' := by
        rw [(diagExt 0).on_punctured U' hU'o hU'p]; exact hbi
      exact hm.2
    choose g hg_diff hg_eq using hb_in
    obtain ⟨f0, hf0_diff, hf0_eq⟩ := hspan_sec 0
    obtain ⟨f1, hf1_diff, hf1_eq⟩ := hspan_sec 1
    let φ : Fin r → ℂ → ℂ := fun i z =>
      c i - (∑ l : Fin r, c l * g l 0 z) * f0 i z - (∑ l : Fin r, c l * g l 1 z) * f1 i z
    have hφ_diff : ∀ i : Fin r, DifferentiableOn ℂ (φ i) U' := fun i =>
      ((differentiableOn_const (c i)).sub
        ((DifferentiableOn.fun_sum fun l _ => (hg_diff l 0).const_mul (c l)).mul (hf0_diff i))).sub
        ((DifferentiableOn.fun_sum fun l _ => (hg_diff l 1).const_mul (c l)).mul (hf1_diff i))
    have hφ_sum : ∀ u, covMap u ∈ U' \ {(0 : ℂ)} →
        ∑ i : Fin r, φ i (covMap u) • b i u = ∑ i : Fin r, (0 : ℂ) • b i u := by
      intro u hu
      simp only [φ, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
        ← hf0_eq u hu, ← hf1_eq u hu, zero_smul, Finset.sum_const_zero]
      have hcb : ∑ i : Fin r, c i • b i u =
          (∑ l : Fin r, c l * g l 0 (covMap u)) • frameVec 0 0 u +
          (∑ l : Fin r, c l * g l 1 (covMap u)) • frameVec 0 1 u := by
        calc ∑ i : Fin r, c i • b i u
            = ∑ i : Fin r, c i • (g i 0 (covMap u) • frameVec 0 0 u +
                g i 1 (covMap u) • frameVec 0 1 u) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hg_eq i u hu, Fin.sum_univ_two]
          _ = _ := by
                simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
      rw [hcb]; abel
    have hφ0 : φ j z₁ = 0 := hb.2.2 U' hU'o hU'sub φ (fun _ _ => (0 : ℂ)) hφ_diff
      (fun _ => differentiableOn_const (0 : ℂ)) hφ_sum j z₁ hz₁U'
    have hsum0 : ∑ l : Fin r, c l * g l 0 z₁ = 0 := by
      have h0 := congrFun hc 0
      have hexp : (∑ l : Fin r, c l • b l u₁) 0 = ∑ l : Fin r, c l * g l 0 z₁ := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hg_eq l u₁ hu₁, sum_frameVec_apply, hcov₁]
        simp
      exact hexp.symm.trans h0
    have hsum1 : ∑ l : Fin r, c l * g l 1 z₁ = 0 := by
      have h1 := congrFun hc 1
      have hexp : (∑ l : Fin r, c l • b l u₁) 1 = (∑ l : Fin r, c l * g l 1 z₁) * halfSec u₁ := by
        rw [Finset.sum_mul]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hg_eq l u₁ hu₁, sum_frameVec_apply, hcov₁]
        simp [mul_assoc]
      exact (mul_eq_zero.mp (hexp.symm.trans h1)).resolve_right (halfSec_ne_zero u₁)
    simp only [φ, hsum0, hsum1, zero_mul, sub_zero] at hφ0
    exact hcj hφ0
  have hsp : Submodule.span ℂ (Set.range fun i : Fin r => b i u₁) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hm0 : frameVec 0 0 ∈ Wext.sec U' := by
      rw [Wext.on_punctured U' hU'o hU'p]; exact frameVec_isVSec 0 U' 0
    have hm1 : frameVec 0 1 ∈ Wext.sec U' := by
      rw [Wext.on_punctured U' hU'o hU'p]; exact frameVec_isVSec 0 U' 1
    obtain ⟨f0, _, hf0⟩ := ((hb.2.1 U' hU'o hU'sub (frameVec 0 0)).mp hm0).2
    obtain ⟨f1, _, hf1⟩ := ((hb.2.1 U' hU'o hU'sub (frameVec 0 1)).mp hm1).2
    have hv : v = v 0 • frameVec 0 0 u₁ + (v 1 / halfSec u₁) • frameVec 0 1 u₁ := by
      ext i; fin_cases i <;> simp [frameVec, div_mul_cancel₀ _ (halfSec_ne_zero u₁)]
    rw [hv, hf0 u₁ hu₁, hf1 u₁ hu₁]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_) <;>
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bas : Module.Basis (Fin r) ℂ (CpxVec 2) := Module.Basis.mk hli hsp.ge
  have hfr := Module.finrank_eq_card_basis bas
  simpa [Module.finrank_fin_fun] using hfr.symm

private lemma not_hasNiceHodgeExtension_of_local_eq_bad (Wext : LogExtension exVMHS)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (heq : ∀ U' : Set ℂ, IsOpen U' → U' ⊆ Metric.ball (0 : ℂ) R → Wext.sec U' = diagSec 1 U') :
    ¬ HasNiceHodgeExtension exVMHS Wext := by
  rintro ⟨Fhat, hsub, _, _, _, honp, hsubb, hgr⟩
  have h0D : (0 : ℂ) ∈ unitDisc := Metric.mem_ball_self zero_lt_one
  obtain ⟨U₀, r₀, r₀', hr₀, b₀, hU₀o, hU₀d, h0U₀, hb₀, had₀⟩ := hsubb 0 0 h0D
  obtain ⟨U₁, r₁, r₁', hr₁, b₁, hU₁o, hU₁d, h0U₁, hb₁, had₁⟩ := hsubb 1 0 h0D
  obtain ⟨Ug, m, g, hUgo, hUgd, h0Ug, hgb⟩ := hgr 2 0 0 h0D
  have hopen_int : IsOpen (Metric.ball (0 : ℂ) R ∩ U₀ ∩ U₁ ∩ Ug) :=
    ((Metric.isOpen_ball.inter hU₀o).inter hU₁o).inter hUgo
  have h0_int : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R ∩ U₀ ∩ U₁ ∩ Ug :=
    ⟨⟨⟨Metric.mem_ball_self hR0, h0U₀⟩, h0U₁⟩, h0Ug⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hopen_int 0 h0_int
  let B : Set ℂ := Metric.ball (0 : ℂ) ε
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBR : B ⊆ Metric.ball (0 : ℂ) R := fun z hz => (hεsub hz).1.1.1
  have hBU₀ : B ⊆ U₀ := fun z hz => (hεsub hz).1.1.2
  have hBU₁ : B ⊆ U₁ := fun z hz => (hεsub hz).1.2
  have hBUg : B ⊆ Ug := fun z hz => (hεsub hz).2
  have hBd : B ⊆ unitDisc := hBR.trans (Metric.ball_subset_ball hR1)
  -- A small punctured open disc D ⊆ B \ {0}
  let z₁ : ℂ := ((ε / 2 : ℝ) : ℂ)
  let D : Set ℂ := Metric.ball z₁ (ε / 4)
  have hDo : IsOpen D := Metric.isOpen_ball
  have hDB : D ⊆ B := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    calc dist z 0 ≤ dist z z₁ + dist z₁ 0 := dist_triangle _ _ _
      _ < ε / 4 + ε / 2 := by
          have hz1 : dist z₁ 0 = ε / 2 := by
            rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
          linarith
      _ < ε := by linarith
  have hDne0 : ∀ z ∈ D, z ≠ 0 := by
    intro z hz h0
    subst h0
    have hlt : dist (0 : ℂ) z₁ < ε / 4 := hz
    have heqz : dist (0 : ℂ) z₁ = ε / 2 := by
      rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    linarith
  have hDp : D ⊆ punctDisc := fun z hz => ⟨hBd (hDB hz), hDne0 z hz⟩
  have hz₁D : z₁ ∈ D := Metric.mem_ball_self (by positivity)
  have hz₁U₀ : z₁ ∈ U₀ \ {(0 : ℂ)} := ⟨hBU₀ (hDB hz₁D), hDne0 z₁ hz₁D⟩
  -- Step 1: r₀ = r₀', hence Fhat 0 B = Wext.sec B = diagSec 1 B
  have hF0D : Fhat 0 D = Wext.sec D := by
    rw [honp 0 D hDo hDp]
    simp [exVMHS, exF]
  have hr₀_eq : r₀' = r₀ := by
    by_contra hne
    have hlt : r₀' < r₀ := lt_of_le_of_ne hr₀ hne
    let last : Fin r₀ := ⟨r₀', hlt⟩
    have hlast_sec : b₀ last ∈ Wext.sec D := by
      rw [hb₀.2.1 D hDo (hDB.trans hBU₀)]
      have hU := (hb₀.2.1 U₀ hU₀o Subset.rfl (b₀ last)).mp (hb₀.1 last)
      refine ⟨⟨hU.1.1.mono (preimage_mono (sdiff_subset_sdiff_left (hDB.trans hBU₀))),
        fun u hu => hU.1.2 u ⟨hBU₀ (hDB hu.1), hu.2⟩⟩,
        fun j _ => if j = last then 1 else 0,
        fun _ => by dsimp; split_ifs <;> exact differentiableOn_const _,
        fun _ _ => by simp⟩
    rw [← hF0D, had₀ D hDo (hDB.trans hBU₀)] at hlast_sec
    rcases hlast_sec with ⟨_, f, hf, hfeq⟩
    let fext : Fin r₀ → ℂ → ℂ := fun i z =>
      if hi : i.val < r₀' then f ⟨i.val, hi⟩ z else 0
    have hfext_d : ∀ i : Fin r₀, DifferentiableOn ℂ (fext i) D := fun i => by
      dsimp [fext]
      split_ifs with hi
      · exact hf ⟨i.val, hi⟩
      · exact differentiableOn_const 0
    have hsum_eq : ∀ u, covMap u ∈ D \ {(0 : ℂ)} →
        ∑ i : Fin r₀, fext i (covMap u) • b₀ i u =
          ∑ i : Fin r₀, (if i = last then (1 : ℂ) else 0) • b₀ i u := by
      intro u hu
      have hL2 : ∑ i : Fin r₀, fext i (covMap u) • b₀ i u =
          ∑ j : Fin r₀', f j (covMap u) • b₀ (Fin.castLE hr₀ j) u := by
        have hsplit : ∑ i : Fin r₀, fext i (covMap u) • b₀ i u =
            ∑ i ∈ Finset.univ.filter (fun i : Fin r₀ => i.val < r₀'),
              fext i (covMap u) • b₀ i u := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          rw [Finset.mem_filter] at hi
          have hni : ¬ i.val < r₀' := fun h => hi ⟨Finset.mem_univ i, h⟩
          simp [fext, hni]
        rw [hsplit]
        refine Finset.sum_bij
          (fun (i : Fin r₀) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r₀'))
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h =>
            Fin.ext (show i₁.val = i₂.val from congrArg (fun x : Fin r₀' => x.val) h))
          (fun j _ => ⟨Fin.castLE hr₀ j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by simp [fext, (Finset.mem_filter.mp hi).2, Fin.castLE])
      rw [hL2, ← hfeq u hu]
      simp
    have h01 := hb₀.2.2 D hDo (hDB.trans hBU₀) fext
      (fun i _ => if i = last then 1 else 0) hfext_d
      (fun i => by by_cases h : i = last <;> simp [h, differentiableOn_const])
      hsum_eq last z₁ hz₁D
    simp [fext, last] at h01
  let _ := hz₁U₀
  have hF0B : Fhat 0 B = Wext.sec B := by
    ext s
    rw [had₀ B hBo hBU₀, hb₀.2.1 B hBo hBU₀]
    subst hr₀_eq
    simp [Fin.castLE]
  -- Step 2: Every section in Wext.sec D lies in grDenSec 2 0 D, hence m = 0
  have hW2C : complexifySub (exVMHS.weight 2) = ⊤ := by simp [exVMHS, exW, complexifySub_top]
  have hW1C : complexifySub (exVMHS.weight (2 - 1)) = Submodule.span ℂ {e0C} := by
    simp [exVMHS, exW, complexifySub_span_e0]
  have hall_den_D : ∀ s ∈ Wext.sec D, s ∈ grDenSec exVMHS Wext Fhat 2 0 D := by
    intro s hs
    have hs1 : s ∈ diagSec 1 D := heq D hDo (hDB.trans hBR) ▸ hs
    rcases hs1 with ⟨_, f, hf, hfeq⟩
    let s₁ : ℂ → CpxVec 2 := fun u => f 1 (covMap u) • genF1 u
    let s₂ : ℂ → CpxVec 2 := fun u =>
      (f 0 (covMap u) - f 1 (covMap u) / covMap u) • frameVec 1 0 u
    have hinv_d : DifferentiableOn ℂ (fun z : ℂ => f 1 z / z) D :=
      (hf 1).div differentiableOn_id hDne0
    have hs₁_eq : ∀ u, covMap u ∈ D \ {(0 : ℂ)} →
        s₁ u = ∑ j : Fin 2, (![fun z => f 1 z / z, f 1] j) (covMap u) • frameVec 1 j u := by
      intro u _
      rw [sum_frameVec_apply]
      ext i; fin_cases i <;>
        simp [s₁, genF1, pow_one, div_mul_cancel₀ _ (covMap_ne_zero u)]
    have hs₁_d : s₁ ∈ diagSec 1 D := by
      have hlc := linComb_isVSec 1 (U := D) (f := ![fun z => f 1 z / z, f 1])
        (fun j => by fin_cases j; exact hinv_d; exact hf 1)
      refine ⟨⟨hlc.1.congr fun u hu => hs₁_eq u hu, fun u hu => ?_⟩,
        ![fun z => f 1 z / z, f 1],
        fun j => by fin_cases j; exact hinv_d; exact hf 1, hs₁_eq⟩
      have hu1 : covMap (u + 1) ∈ D \ {(0 : ℂ)} := (covMap_add_one u).symm ▸ hu
      rw [hs₁_eq (u + 1) hu1, hs₁_eq u hu]
      exact hlc.2 u hu
    have hs₁_W : s₁ ∈ Wext.sec D := (heq D hDo (hDB.trans hBR)).symm ▸ hs₁_d
    have hs₁_F1 : s₁ ∈ Fhat 1 D := by
      rw [honp 1 D hDo hDp]
      refine ⟨hs₁_W, fun u _ => ?_⟩
      simp [exVMHS, exF, s₁, Submodule.mem_span_singleton]
    have hs₂_d : s₂ ∈ diagSec 1 D :=
      smul_mem_diagSec 1 ((hf 0).sub hinv_d) (frameVec_mem_diagSec 1 D 0)
    have hs₂_W : s₂ ∈ Wext.sec D := (heq D hDo (hDB.trans hBR)).symm ▸ hs₂_d
    refine ⟨hs, s₁, ⟨hs₁_F1, hs₁_W, fun _ _ => by simp [hW2C]⟩,
      s₂, ⟨hs₂_W, fun u _ => by rw [hW1C, mem_span_e0C_iff]; simp [s₂, frameVec]⟩,
      fun u hu => ?_⟩
    rw [hfeq u hu, sum_frameVec_apply]
    ext i
    fin_cases i
    · simp [s₁, s₂, genF1, frameVec, sub_mul, div_mul_cancel₀ _ (covMap_ne_zero u)]
    · simp [s₁, s₂, genF1, frameVec]
  have hm0 : m = 0 := by
    by_contra hmne
    have hmpos : 0 < m := Nat.pos_of_ne_zero hmne
    let j0 : Fin m := ⟨0, hmpos⟩
    have hgj0_D : g j0 ∈ Wext.sec D :=
      Wext.restrict Ug D hUgo hDo (hDB.trans hBUg) hUgd (hgb.1 j0).2.1
    let c₁ : Fin m → ℂ → ℂ := fun j _ => if j = j0 then 1 else 0
    let c₂ : Fin m → ℂ → ℂ := fun _ _ => 0
    have hden : (fun u => ∑ j : Fin m, (c₁ j (covMap u) - c₂ j (covMap u)) • g j u) ∈
        grDenSec exVMHS Wext Fhat 2 0 D := by
      have hsimp : (fun u => ∑ j : Fin m, (c₁ j (covMap u) - c₂ j (covMap u)) • g j u) = g j0 := by
        funext u; simp [c₁, c₂]
      rw [hsimp]
      exact hall_den_D (g j0) hgj0_D
    have h10 := hgb.2.2 D hDo (hDB.trans hBUg) c₁ c₂
      (fun _ => by dsimp [c₁]; split_ifs <;> exact differentiableOn_const _)
      (fun _ => differentiableOn_const 0) hden j0 z₁ hz₁D
    simp [c₁, c₂] at h10
  -- Step 3: Apply IsLocalGrBasis 2 0 on B with m = 0 to s = frameVec 1 1
  subst hm0
  have hs_B : frameVec 1 1 ∈ grNumSec exVMHS Wext Fhat 2 0 B := by
    have hsec : frameVec 1 1 ∈ Wext.sec B :=
      (heq B hBo hBR).symm ▸ frameVec_mem_diagSec 1 B 1
    exact ⟨hF0B.symm ▸ hsec, hsec, fun _ _ => by simp [hW2C]⟩
  obtain ⟨c, _, hdenB⟩ := hgb.2.1 B hBo hBUg (frameVec 1 1) hs_B
  rcases hdenB with ⟨_, s₁, hs₁, s₂, hs₂, hsumB⟩
  have hs₁_diag : s₁ ∈ diagSec 1 B := heq B hBo hBR ▸ hsub 1 B hBo hBd hs₁.1
  have hs₂_diag : s₂ ∈ diagSec 1 B := heq B hBo hBR ▸ hs₂.1
  rcases hs₁_diag with ⟨_, f, hf, hf_eq⟩
  rcases hs₂_diag with ⟨_, q, hq, hq_eq⟩
  -- For every z ∈ B \ {0}, q 1 z = 0 and hence f 1 z = 1
  have hf1_one : ∀ z ∈ B, f 1 z = 1 := by
    refine eqOn_of_eqOn_diff_zero hBo (hf 1) (differentiableOn_const 1) fun z hz => ?_
    obtain ⟨u, _, hcov⟩ := exists_covMap_eq ⟨hBd hz.1, hz.2⟩
    have hu : covMap u ∈ B \ {(0 : ℂ)} := hcov.symm ▸ hz
    have hq1 : q 1 (covMap u) = 0 := by
      have hw := hs₂.2 u hu
      rw [hW1C, mem_span_e0C_iff, hq_eq u hu, sum_frameVec_apply] at hw
      exact (mul_eq_zero.mp hw).resolve_right (halfSec_ne_zero u)
    have h1 := congrFun (hsumB u hu) 1
    have hsum1 : frameVec 1 1 u 1 = s₁ u 1 + s₂ u 1 := by simpa using h1
    have hs1_1 : s₁ u 1 = f 1 (covMap u) * halfSec u := by
      rw [hf_eq u hu, sum_frameVec_apply]; rfl
    have hs2_1 : s₂ u 1 = 0 := by
      rw [hq_eq u hu, sum_frameVec_apply]; simp [hq1]
    rw [hs1_1, hs2_1, add_zero] at hsum1
    change halfSec u = f 1 (covMap u) * halfSec u at hsum1
    rw [← hcov]
    exact mul_right_cancel₀ (halfSec_ne_zero u) (by simpa only [one_mul] using hsum1.symm)
  -- Restrict s₁ ∈ Fhat 1 B to B \ {0} via the adapted subbundle had₁ on B ⊆ U₁
  have hs₁_F1_punct : s₁ ∈ Fhat 1 (B \ {(0 : ℂ)}) := by
    have hadB := (had₁ B hBo hBU₁ s₁).mp hs₁.1
    rcases hadB with ⟨hvs, φ, hφ, hφ_eq⟩
    rw [had₁ (B \ {(0 : ℂ)}) (hBo.sdiff isClosed_singleton) (sdiff_subset.trans hBU₁)]
    have hdd : (B \ {(0 : ℂ)}) \ {(0 : ℂ)} = B \ {(0 : ℂ)} := by simp
    exact ⟨by rwa [hdd], φ, fun j => (hφ j).mono sdiff_subset, by simpa [hdd] using hφ_eq⟩
  have hBp : B \ {(0 : ℂ)} ⊆ punctDisc := fun z hz => ⟨hBd hz.1, hz.2⟩
  rw [honp 1 (B \ {(0 : ℂ)}) (hBo.sdiff isClosed_singleton) hBp] at hs₁_F1_punct
  -- Hence f 1 z = z * f 0 z for all z ∈ B \ {0}
  have hf_rel : ∀ z ∈ B, f 1 z = z * f 0 z := by
    refine eqOn_of_eqOn_diff_zero hBo (hf 1) (differentiableOn_id.mul (hf 0)) fun z hz => ?_
    obtain ⟨u, _, hcov⟩ := exists_covMap_eq (hBp hz)
    have hu : covMap u ∈ B \ {(0 : ℂ)} := hcov.symm ▸ hz
    have hmem := hs₁_F1_punct.2 u hu
    simp only [exVMHS, exF, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte,
      mem_span_genF1_iff, hf_eq u hu, sum_frameVec_apply, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
    have heq1 := mul_right_cancel₀ (halfSec_ne_zero u) hmem
    rw [← hcov, heq1, mul_comm]
  have h0B : (0 : ℂ) ∈ B := Metric.mem_ball_self hε
  have h1 : f 1 0 = 1 := hf1_one 0 h0B
  have h0 : f 1 0 = 0 := by simpa using hf_rel 0 h0B
  exact one_ne_zero (h1.symm.trans h0)

/-! ### Section 7: Deligne uniqueness for `badSplit` and main disproof -/

private lemma holo_ext_of_sylvester_ode {R : ℝ} (hR : 0 < R)
    {BL BR : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hBL : ∀ i j : Fin 2, DifferentiableOn ℂ (fun z => BL z i j) (Metric.ball (0 : ℂ) R))
    (hBR : ∀ i j : Fin 2, DifferentiableOn ℂ (fun z => BR z i j) (Metric.ball (0 : ℂ) R))
    {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ i j : Fin 2,
      DifferentiableOn ℂ (fun z => X z i j) (Metric.ball (0 : ℂ) R \ {(0 : ℂ)}))
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) R \ {(0 : ℂ)},
      ∀ i j : Fin 2, z * deriv (fun w => X w i j) z =
        (X z * BR z - BL z * X z) i j)
    (hsylv : ∀ k : ℕ, 1 ≤ k → ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (k : ℂ) • M + M * BR 0 - BL 0 * M = 0 → M = 0) :
    ∃ Xext : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j : Fin 2, DifferentiableOn ℂ (fun z => Xext z i j) (Metric.ball (0 : ℂ) (R / 2))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (R / 2) \ {(0 : ℂ)}, Xext z = X z) := by
  let r₀ : ℝ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  have hr₀_lt : r₀ < R := half_lt_self hR
  have hcb_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hr₀_lt
  have hsp_sub : Metric.sphere (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) R \ {(0 : ℂ)} := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    refine ⟨by rw [Metric.mem_ball, dist_zero_right, hz]; exact hr₀_lt, ?_⟩
    intro h0; subst h0; rw [norm_zero] at hz; linarith
  -- Uniform bound K on entries of BL and BR on closedBall 0 r₀
  have hBcont : ContinuousOn (fun z : ℂ =>
      ∑ i : Fin 2, ∑ j : Fin 2, (‖BL z i j‖ + ‖BR z i j‖)) (Metric.closedBall (0 : ℂ) r₀) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hBL i j).continuousOn.mono hcb_sub).norm.add
        ((hBR i j).continuousOn.mono hcb_sub).norm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn hBcont
  -- Uniform bound C on Frobenius norm squared of X on sphere 0 r₀
  let frobSq : Matrix (Fin 2) (Fin 2) ℂ → ℝ :=
    fun M => ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (M i j)
  have hXcont : ContinuousOn (fun z : ℂ => frobSq (X z)) (Metric.sphere (0 : ℂ) r₀) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      Complex.continuous_normSq.comp_continuousOn ((hX i j).continuousOn.mono hsp_sub)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r₀).exists_bound_of_continuousOn hXcont
  -- Choose N : ℕ with 4 * max K 0 + 1 ≤ N
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * max K 0 + 1)
  have hN_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀,
      ∀ i j : Fin 2, ‖BL z i j‖ ≤ max K 0 ∧ ‖BR z i j‖ ≤ max K 0 := by
    intro z hz i j
    have htot : ∑ a : Fin 2, ∑ b : Fin 2, (‖BL z a b‖ + ‖BR z a b‖) ≤ max K 0 := by
      have h1 := hK z hz
      have hnn : 0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, (‖BL z a b‖ + ‖BR z a b‖) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      rw [Real.norm_of_nonneg hnn] at h1
      exact h1.trans (le_max_left K 0)
    have hij : ‖BL z i j‖ + ‖BR z i j‖ ≤
        ∑ a : Fin 2, ∑ b : Fin 2, (‖BL z a b‖ + ‖BR z a b‖) := by
      have h1 : ‖BL z i j‖ + ‖BR z i j‖ ≤ ∑ b : Fin 2, (‖BL z i b‖ + ‖BR z i b‖) :=
        Finset.single_le_sum (f := fun b : Fin 2 => ‖BL z i b‖ + ‖BR z i b‖)
          (fun _ _ => by positivity) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum
        (f := fun a : Fin 2 => ∑ b : Fin 2, (‖BL z a b‖ + ‖BR z a b‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
    exact ⟨by linarith [norm_nonneg (BR z i j)], by linarith [norm_nonneg (BL z i j)]⟩
  -- Radial monotonicity of t ↦ t^(2*N) * frobSq (X (t * ζ)) on (0, r₀]
  have hmod : ∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)},
      ‖z‖ ^ (2 * N) * frobSq (X z) ≤ r₀ ^ (2 * N) * max C 0 := by
    intro z hz
    have hzne : z ≠ 0 := hz.2
    let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hzne
    have hr_lt : r < r₀ := by simpa [Metric.mem_ball, dist_zero_right, r] using hz.1
    let ζ : ℂ := z / (r : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    have hrζ : (r : ℂ) * ζ = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    let ψ : ℝ → ℝ := fun t => t ^ (2 * N) * frobSq (X ((t : ℂ) * ζ))
    have ht_mem : ∀ t ∈ Icc r r₀, (t : ℂ) * ζ ∈ Metric.ball (0 : ℂ) R \ {(0 : ℂ)} := by
      intro t ht
      have htp : 0 < t := hr_pos.trans_le ht.1
      have hnorm : ‖(t : ℂ) * ζ‖ = t := by
        rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg htp.le]
      refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact ht.2.trans_lt hr₀_lt, ?_⟩
      intro h0; rw [h0, norm_zero] at hnorm; linarith
    have hψ_deriv : ∀ t ∈ Icc r r₀, ∃ d : ℝ, HasDerivAt ψ d t ∧ 0 ≤ d := by
      intro t ht
      have htp : 0 < t := hr_pos.trans_le ht.1
      let w : ℂ := (t : ℂ) * ζ
      have hw : w ∈ Metric.ball (0 : ℂ) R \ {(0 : ℂ)} := ht_mem t ht
      have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hζ_norm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg htp.le]
        exact ht.2
      have hopenP : IsOpen (Metric.ball (0 : ℂ) R \ {(0 : ℂ)}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hentry : ∀ i j : Fin 2,
          HasDerivAt (fun s : ℝ => Complex.normSq (X ((s : ℂ) * ζ) i j))
            (2 * t⁻¹ * (star (X w i j) * (X w * BR w - BL w * X w) i j).re) t := by
        intro i j
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ((1 : ℂ) * ζ) t :=
            (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
          rwa [one_mul] at h1
        have hXij : HasDerivAt (fun s : ℝ => X ((s : ℂ) * ζ) i j)
            (deriv (fun q => X q i j) w * ζ) t :=
          HasDerivAt.comp (h₂ := fun q => X q i j) (h := fun s : ℝ => (s : ℂ) * ζ) t
            ((hX i j).differentiableAt (hopenP.mem_nhds hw)).hasDerivAt hlin
        have hnsq : HasDerivAt (fun s : ℝ => Complex.normSq (X ((s : ℂ) * ζ) i j))
            (2 * (star (X w i j) * (deriv (fun q => X q i j) w * ζ)).re) t := by
          have hr1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hXij)
          have hi1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hXij)
          have hsq := (hr1.mul hr1).add (hi1.mul hi1)
          have hfn : (fun s : ℝ => Complex.normSq (X ((s : ℂ) * ζ) i j)) =
              (fun s : ℝ => (X ((s : ℂ) * ζ) i j).re * (X ((s : ℂ) * ζ) i j).re +
                (X ((s : ℂ) * ζ) i j).im * (X ((s : ℂ) * ζ) i j).im) :=
            funext fun s => Complex.normSq_apply _
          have hdeq :
              (deriv (fun q => X q i j) w * ζ).re * (X w i j).re +
                (X w i j).re * (deriv (fun q => X q i j) w * ζ).re +
                ((deriv (fun q => X q i j) w * ζ).im * (X w i j).im +
                  (X w i j).im * (deriv (fun q => X q i j) w * ζ).im) =
              2 * (star (X w i j) * (deriv (fun q => X q i j) w * ζ)).re := by
            simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
            ring
          rw [hfn, ← hdeq]
          exact hsq
        have hdw : deriv (fun q => X q i j) w * ζ =
            ((t : ℂ)⁻¹) * (X w * BR w - BL w * X w) i j := by
          have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
          apply mul_left_cancel₀ htne
          calc (t : ℂ) * (deriv (fun q => X q i j) w * ζ)
              = w * deriv (fun q => X q i j) w := by dsimp [w]; ring
            _ = (X w * BR w - BL w * X w) i j := hode w hw i j
            _ = (t : ℂ) * ((t : ℂ)⁻¹ * (X w * BR w - BL w * X w) i j) := by
                rw [← mul_assoc, mul_inv_cancel₀ htne, one_mul]
        rw [hdw] at hnsq
        convert hnsq using 1
        have hre_inv : ∀ c : ℂ, (star (X w i j) * ((t : ℂ)⁻¹ * c)).re =
            t⁻¹ * (star (X w i j) * c).re := fun c => by
          rw [← Complex.ofReal_inv, mul_left_comm, Complex.re_ofReal_mul]
        rw [hre_inv]
        ring
      have hfrob : HasDerivAt (fun s : ℝ => frobSq (X ((s : ℂ) * ζ)))
          (∑ i : Fin 2, ∑ j : Fin 2,
            2 * t⁻¹ * (star (X w i j) * (X w * BR w - BL w * X w) i j).re) t :=
        HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hentry i j
      have hpow : HasDerivAt (fun s : ℝ => s ^ (2 * N))
          (((2 * N : ℕ) : ℝ) * t ^ (2 * N - 1)) t := hasDerivAt_pow (2 * N) t
      have hprod := hpow.mul hfrob
      refine ⟨_, hprod, ?_⟩
      by_cases hN0 : N = 0
      · exfalso; subst hN0; simp at hN; linarith [le_max_right K 0]
      have ht_pow : t ^ (2 * N) * t⁻¹ = t ^ (2 * N - 1) := by
        cases h : 2 * N with
        | zero => omega
        | succ m => rw [pow_succ, mul_assoc, mul_inv_cancel₀ htp.ne', mul_one]; rfl
      let S : ℝ := ∑ i : Fin 2, ∑ j : Fin 2,
        (star (X w i j) * (X w * BR w - BL w * X w) i j).re
      have hrewrite : ((2 * N : ℕ) : ℝ) * t ^ (2 * N - 1) * frobSq (X w) +
          t ^ (2 * N) * (∑ i : Fin 2, ∑ j : Fin 2,
            2 * t⁻¹ * (star (X w i j) * (X w * BR w - BL w * X w) i j).re) =
          2 * t ^ (2 * N - 1) * ((N : ℝ) * frobSq (X w) + S) := by
        have hpull : (∑ i : Fin 2, ∑ j : Fin 2,
            2 * t⁻¹ * (star (X w i j) * (X w * BR w - BL w * X w) i j).re) =
            (2 * t⁻¹) * S := by
          simp only [S, Finset.mul_sum]
        rw [hpull, show t ^ (2 * N) * (2 * t⁻¹ * S) = 2 * (t ^ (2 * N) * t⁻¹) * S by ring,
          ht_pow, Nat.cast_mul, Nat.cast_ofNat]
        ring
      change 0 ≤ ((2 * N : ℕ) : ℝ) * t ^ (2 * N - 1) * frobSq (X w) + _
      rw [hrewrite]
      refine mul_nonneg (by positivity) ?_
      -- Bound S ≥ -(4 * max K 0 * frobSq (X w)) using 2 ab ≤ a² + b²
      let M0 : ℝ := max K 0
      have hS_ge : -(4 * M0 * frobSq (X w)) ≤ S := by
        have hterm : ∀ i j : Fin 2,
            -(M0 * (2 * Complex.normSq (X w i j) +
              (1 / 2) * ∑ k : Fin 2,
                (Complex.normSq (X w i k) + Complex.normSq (X w k j)))) ≤
            (star (X w i j) * (X w * BR w - BL w * X w) i j).re := by
          intro i j
          have hnorm_le : ‖star (X w i j) * (X w * BR w - BL w * X w) i j‖ ≤
              M0 * (2 * Complex.normSq (X w i j) +
                (1 / 2) * ∑ k : Fin 2,
                  (Complex.normSq (X w i k) + Complex.normSq (X w k j))) := by
            rw [norm_mul, norm_star]
            have hmat : ‖(X w * BR w - BL w * X w) i j‖ ≤
                M0 * ∑ k : Fin 2, (‖X w i k‖ + ‖X w k j‖) := by
              simp only [Matrix.sub_apply, Matrix.mul_apply]
              calc ‖(∑ k : Fin 2, X w i k * BR w k j) - ∑ k : Fin 2, BL w i k * X w k j‖
                  ≤ ‖∑ k : Fin 2, X w i k * BR w k j‖ + ‖∑ k : Fin 2, BL w i k * X w k j‖ :=
                    norm_sub_le _ _
                _ ≤ (∑ k : Fin 2, ‖X w i k‖ * ‖BR w k j‖) +
                    (∑ k : Fin 2, ‖BL w i k‖ * ‖X w k j‖) :=
                    add_le_add
                      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le))
                      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le))
                _ ≤ (∑ k : Fin 2, ‖X w i k‖ * M0) + (∑ k : Fin 2, M0 * ‖X w k j‖) :=
                    add_le_add
                      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                        (hN_bound w hw_cb k j).2 (norm_nonneg _))
                      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
                        (hN_bound w hw_cb i k).1 (norm_nonneg _))
                _ = M0 * ∑ k : Fin 2, (‖X w i k‖ + ‖X w k j‖) := by
                    simp only [Fin.sum_univ_two]; ring
            have hamgm : ‖X w i j‖ * (∑ k : Fin 2, (‖X w i k‖ + ‖X w k j‖)) ≤
                2 * Complex.normSq (X w i j) +
                  (1 / 2) * ∑ k : Fin 2,
                    (Complex.normSq (X w i k) + Complex.normSq (X w k j)) := by
              simp only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
              linarith [sq_nonneg (‖X w i j‖ - ‖X w i 0‖),
                sq_nonneg (‖X w i j‖ - ‖X w i 1‖),
                sq_nonneg (‖X w i j‖ - ‖X w 0 j‖),
                sq_nonneg (‖X w i j‖ - ‖X w 1 j‖)]
            calc ‖X w i j‖ * ‖(X w * BR w - BL w * X w) i j‖
                ≤ ‖X w i j‖ * (M0 * ∑ k : Fin 2, (‖X w i k‖ + ‖X w k j‖)) :=
                  mul_le_mul_of_nonneg_left hmat (norm_nonneg _)
              _ = M0 * (‖X w i j‖ * ∑ k : Fin 2, (‖X w i k‖ + ‖X w k j‖)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hamgm (le_max_right K 0)
          have hre_ge : -‖star (X w i j) * (X w * BR w - BL w * X w) i j‖ ≤
              (star (X w i j) * (X w * BR w - BL w * X w) i j).re :=
            neg_le_of_abs_le (Complex.abs_re_le_norm _)
          linarith
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
          Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hterm i j
        have hlhs : (∑ i : Fin 2, ∑ j : Fin 2,
            -(M0 * (2 * Complex.normSq (X w i j) +
              (1 / 2) * ∑ k : Fin 2,
                (Complex.normSq (X w i k) + Complex.normSq (X w k j))))) =
            -(4 * M0 * frobSq (X w)) := by
          simp only [frobSq, Fin.sum_univ_two]
          ring
        rw [← hlhs]
        exact hsum_le
      have hfrob_nn : 0 ≤ frobSq (X w) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      nlinarith
    have hψ_cont : ContinuousOn ψ (Icc r r₀) := fun t ht =>
      (hψ_deriv t ht).choose_spec.1.continuousAt.continuousWithinAt
    have hmono : MonotoneOn ψ (Icc r r₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc r r₀) hψ_cont
        (fun t ht => (hψ_deriv t (interior_subset ht)).choose_spec.1.differentiableAt
          |>.differentiableWithinAt)
        (fun t ht => by
          obtain ⟨d, hd, hnn⟩ := hψ_deriv t (interior_subset ht)
          rw [hd.deriv]; exact hnn)
    have hle : ψ r ≤ ψ r₀ := hmono (left_mem_Icc.mpr hr_lt.le) (right_mem_Icc.mpr hr_lt.le)
      hr_lt.le
    have hsp_r0 : (r₀ : ℂ) * ζ ∈ Metric.sphere (0 : ℂ) r₀ := by
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, hζ_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr₀.le]
    have hfrob_r0 : frobSq (X ((r₀ : ℂ) * ζ)) ≤ max C 0 := by
      have h1 := hC _ hsp_r0
      have hnn : 0 ≤ frobSq (X ((r₀ : ℂ) * ζ)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      rw [Real.norm_of_nonneg hnn] at h1
      exact h1.trans (le_max_left C 0)
    have hψr : ψ r = ‖z‖ ^ (2 * N) * frobSq (X z) := by simp [ψ, hrζ, r]
    rw [← hψr]
    exact hle.trans (mul_le_mul_of_nonneg_left hfrob_r0 (by positivity))
  -- Step B: G_{N+1}(z) = z^(N+1) • X(z) (0 at 0) is holomorphic on ball 0 r₀
  have hdesc : ∀ k : ℕ,
      (∃ G : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ i j : Fin 2, DifferentiableOn ℂ (fun z => G z i j) (Metric.ball (0 : ℂ) r₀)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)}, G z = z ^ k • X z)) →
      ∃ Xext : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ i j : Fin 2, DifferentiableOn ℂ (fun z => Xext z i j) (Metric.ball (0 : ℂ) r₀)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)}, Xext z = X z) := by
    intro k
    induction k with
    | zero =>
        rintro ⟨G, hG, heq⟩
        exact ⟨G, hG, fun z hz => by simpa using heq z hz⟩
    | succ m ih =>
        rintro ⟨G, hG, heq⟩
        apply ih
        have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := Metric.mem_ball_self hr₀
        have hGode : ∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)},
            z • (fun i j => deriv (fun w => G w i j) z) =
              ((m + 1 : ℕ) : ℂ) • G z + G z * BR z - BL z * G z := by
          intro z hz
          have hzR : z ∈ Metric.ball (0 : ℂ) R \ {(0 : ℂ)} :=
            ⟨Metric.ball_subset_ball hr₀_lt.le hz.1, hz.2⟩
          have hopen0 : IsOpen (Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)}) :=
            Metric.isOpen_ball.sdiff isClosed_singleton
          have hopenR : IsOpen (Metric.ball (0 : ℂ) R \ {(0 : ℂ)}) :=
            Metric.isOpen_ball.sdiff isClosed_singleton
          ext i j
          have hev : (fun w => G w i j) =ᶠ[𝓝 z] (fun w => w ^ (m + 1) * X w i j) := by
            filter_upwards [hopen0.mem_nhds hz] with w hw
            simp [heq w hw]
          have hd : HasDerivAt (fun w => w ^ (m + 1) * X w i j)
              (((m + 1 : ℕ) : ℂ) * z ^ m * X z i j +
                z ^ (m + 1) * deriv (fun w => X w i j) z) z :=
            (hasDerivAt_pow (m + 1) z).mul
              ((hX i j).differentiableAt (hopenR.mem_nhds hzR)).hasDerivAt
          have hlhs : z * deriv (fun w => G w i j) z =
              ((m + 1 : ℕ) : ℂ) * (z ^ (m + 1) * X z i j) +
                z ^ (m + 1) * (z * deriv (fun w => X w i j) z) := by
            rw [hev.deriv_eq, hd.deriv]
            ring
          change z * deriv (fun w => G w i j) z =
            ((m + 1 : ℕ) : ℂ) * G z i j +
              (∑ l : Fin 2, G z i l * BR z l j) - (∑ l : Fin 2, BL z i l * G z l j)
          rw [hlhs, hode z hzR i j]
          simp only [heq z hz, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
            smul_eq_mul, Fin.sum_univ_two]
          ring
        have hG0_eq : ((m + 1 : ℕ) : ℂ) • G 0 + G 0 * BR 0 - BL 0 * G 0 = 0 := by
          ext i j
          let seq : ℕ → ℂ := fun n => ((r₀ / ((n : ℝ) + 2) : ℝ) : ℂ)
          have hmem : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)} := fun n => by
            have hp : 0 < r₀ / ((n : ℝ) + 2) := div_pos hr₀ (by positivity)
            have hl : r₀ / ((n : ℝ) + 2) < r₀ :=
              div_lt_self hr₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            refine ⟨?_, Complex.ofReal_ne_zero.mpr hp.ne'⟩
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hp.le]
            exact hl
          have hseq : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
            have hr : Tendsto (fun n : ℕ => r₀ / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
              tendsto_const_nhds.div_atTop
                (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
            have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
            rwa [Complex.ofReal_zero] at hc
          let lhsFn : ℂ → ℂ := fun z => z * deriv (fun w => G w i j) z
          let rhsFn : ℂ → ℂ := fun z =>
            (((m + 1 : ℕ) : ℂ) • G z + G z * BR z - BL z * G z) i j
          have hlhs_c : ContinuousAt lhsFn 0 :=
            continuousAt_id.mul (((hG i j).deriv Metric.isOpen_ball).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds h0_mem))
          have hBR0 : ∀ a b, ContinuousAt (fun z => BR z a b) 0 := fun a b =>
            (hBR a b).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
          have hBL0 : ∀ a b, ContinuousAt (fun z => BL z a b) 0 := fun a b =>
            (hBL a b).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
          have hG0c : ∀ a b, ContinuousAt (fun z => G z a b) 0 := fun a b =>
            (hG a b).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
          have hrhs_c : ContinuousAt rhsFn 0 := by
            simp only [rhsFn, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
              Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
            exact (((continuousAt_const.mul (hG0c i j)).add
              (((hG0c i 0).mul (hBR0 0 j)).add ((hG0c i 1).mul (hBR0 1 j)))).sub
              (((hBL0 i 0).mul (hG0c 0 j)).add ((hBL0 i 1).mul (hG0c 1 j))))
          have ht1 : Tendsto (lhsFn ∘ seq) atTop (𝓝 (0 : ℂ)) := by
            simpa [lhsFn] using hlhs_c.tendsto.comp hseq
          have ht2 : Tendsto (rhsFn ∘ seq) atTop (𝓝 (rhsFn 0)) := hrhs_c.tendsto.comp hseq
          have hfn_eq : lhsFn ∘ seq = rhsFn ∘ seq := funext fun n => by
            have := congrFun (congrFun (hGode (seq n) (hmem n)) i) j
            exact this
          rw [hfn_eq] at ht1
          exact tendsto_nhds_unique ht2 ht1
        have hG0 : G 0 = 0 := hsylv (m + 1) (Nat.succ_pos m) (G 0) hG0_eq
        refine ⟨fun z i j => dslope (fun w => G w i j) 0 z, fun i j => ?_, fun z hz => ?_⟩
        · exact (Complex.differentiableOn_dslope
            (Metric.isOpen_ball.mem_nhds h0_mem)).mpr (hG i j)
        · ext i j
          have hzne : z ≠ 0 := hz.2
          change dslope (fun w => G w i j) 0 z = z ^ m * X z i j
          rw [dslope_of_ne (fun w => G w i j) hzne, slope_def_field,
            show G 0 i j = 0 by simp [hG0], sub_zero, sub_zero,
            show G z i j = z ^ (m + 1) * X z i j by simp [heq z hz], pow_succ]
          field_simp
  apply hdesc (N + 1)
  let Ginit : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z => if z = 0 then 0 else z ^ (N + 1) • X z
  refine ⟨Ginit, fun i j => ?_, fun z hz => if_neg hz.2⟩
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))]
  refine ⟨?_, ?_⟩
  · have hdiff : DifferentiableOn ℂ (fun z => z ^ (N + 1) * X z i j)
        (Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)}) :=
      (differentiableOn_id.pow (N + 1)).mul
        ((hX i j).mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hr₀_lt.le)))
    exact hdiff.congr fun z hz => by
      have hzne : z ≠ 0 := hz.2
      simp [Ginit, hzne]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let Bnd : ℝ := r₀ ^ N * Real.sqrt (max C 0) + 1
    have hBnd_pos : 0 < Bnd := by positivity
    refine ⟨min r₀ (ε / Bnd), lt_min hr₀ (div_pos hε hBnd_pos), fun z hz => ?_⟩
    simp only [Ginit, if_pos rfl, Matrix.zero_apply, dist_zero_right] at hz ⊢
    by_cases hz0 : z = 0
    · simp [hz0, hε]
    · simp only [if_neg hz0, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, pow_succ]
      have hzmem : z ∈ Metric.ball (0 : ℂ) r₀ \ {(0 : ℂ)} :=
        ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_le (min_le_left _ _), hz0⟩
      have hsq_le : (‖z‖ ^ N * ‖X z i j‖) ^ 2 ≤ (r₀ ^ N * Real.sqrt (max C 0)) ^ 2 := by
        have hij : Complex.normSq (X z i j) ≤ frobSq (X z) := by
          have h1 : Complex.normSq (X z i j) ≤ ∑ b : Fin 2, Complex.normSq (X z i b) :=
            Finset.single_le_sum (f := fun b : Fin 2 => Complex.normSq (X z i b))
              (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
          exact h1.trans (Finset.single_le_sum
            (f := fun a : Fin 2 => ∑ b : Fin 2, Complex.normSq (X z a b))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
            (Finset.mem_univ i))
        calc (‖z‖ ^ N * ‖X z i j‖) ^ 2
            = ‖z‖ ^ (2 * N) * Complex.normSq (X z i j) := by
                rw [mul_pow, ← pow_mul, mul_comm N 2, ← Complex.normSq_eq_norm_sq]
          _ ≤ ‖z‖ ^ (2 * N) * frobSq (X z) :=
                mul_le_mul_of_nonneg_left hij (by positivity)
          _ ≤ r₀ ^ (2 * N) * max C 0 := hmod z hzmem
          _ = (r₀ ^ N * Real.sqrt (max C 0)) ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm N 2, Real.sq_sqrt (le_max_right C 0)]
      have hpt_le : ‖z‖ ^ N * ‖X z i j‖ ≤ Bnd :=
        (le_of_sq_le_sq hsq_le (by positivity)).trans (lt_add_one _).le
      calc ‖z‖ ^ N * ‖z‖ * ‖X z i j‖
          = ‖z‖ * (‖z‖ ^ N * ‖X z i j‖) := by ring
        _ ≤ ‖z‖ * Bnd := mul_le_mul_of_nonneg_left hpt_le (norm_nonneg z)
        _ < (ε / Bnd) * Bnd := mul_lt_mul_of_pos_right
            (hz.trans_le (min_le_right _ _)) hBnd_pos
        _ = ε := div_mul_cancel₀ ε hBnd_pos.ne'

private lemma vec_zero_of_not_eigenvalue {A : Matrix (Fin 2) (Fin 2) ℂ}
    (heig : ∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v) → μ ∈ Set.range badSplit)
    {ν : ℂ} (hν : ν ∉ Set.range badSplit) :
    (∀ v : Fin 2 → ℂ, A.mulVec v = ν • v → v = 0) ∧
    (∀ v : Fin 2 → ℂ, Aᵀ.mulVec v = ν • v → v = 0) := by
  have hcol : ∀ v : Fin 2 → ℂ, A.mulVec v = ν • v → v = 0 := by
    intro v hv
    by_contra hne
    exact hν (heig ν ⟨v, hne, hv⟩)
  refine ⟨hcol, fun v hv => ?_⟩
  have hsub : (Aᵀ - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
  by_contra hne
  have hdet0 : (Aᵀ - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hsub⟩
  have hdetA : (A - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    have ht : (A - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᵀ =
        Aᵀ - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [Matrix.transpose_sub]
    rw [← Matrix.det_transpose, ht, hdet0]
  obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetA
  have hw : A.mulVec w = ν • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw0
    exact hw0
  exact hwne (hcol w hw)

private lemma inv_mat_2x2_comm {M N : Matrix (Fin 2) (Fin 2) ℂ} (h : M * N = 1) :
    N * M = 1 := by
  have h00 : M 0 0 * N 0 0 + M 0 1 * N 1 0 = 1 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] using
      congrFun (congrFun h 0) 0
  have h01 : M 0 0 * N 0 1 + M 0 1 * N 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
  have h10 : M 1 0 * N 0 0 + M 1 1 * N 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
  have h11 : M 1 0 * N 0 1 + M 1 1 * N 1 1 = 1 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] using
      congrFun (congrFun h 1) 1
  let d : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  have hde : d * (N 0 0 * N 1 1 - N 0 1 * N 1 0) = 1 := by
    calc d * (N 0 0 * N 1 1 - N 0 1 * N 1 0)
        = (M 0 0 * N 0 0 + M 0 1 * N 1 0) * (M 1 0 * N 0 1 + M 1 1 * N 1 1) -
            (M 0 0 * N 0 1 + M 0 1 * N 1 1) * (M 1 0 * N 0 0 + M 1 1 * N 1 0) := by ring
      _ = 1 := by rw [h00, h11, h01, h10]; ring
  have hdne : d ≠ 0 := left_ne_zero_of_mul_eq_one hde
  have hn00 : d * N 0 0 = M 1 1 := by linear_combination M 1 1 * h00 - M 0 1 * h10
  have hn10 : d * N 1 0 = -M 1 0 := by linear_combination M 0 0 * h10 - M 1 0 * h00
  have hn01 : d * N 0 1 = -M 0 1 := by linear_combination M 1 1 * h01 - M 0 1 * h11
  have hn11 : d * N 1 1 = M 0 0 := by linear_combination M 0 0 * h11 - M 1 0 * h01
  ext a c
  apply mul_left_cancel₀ hdne
  fin_cases a <;> fin_cases c <;>
    simp only [Fin.mk_zero, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.zero_ne_one, one_ne_zero]
  · linear_combination M 0 0 * hn00 + M 1 0 * hn01
  · linear_combination M 0 1 * hn00 + M 1 1 * hn01
  · linear_combination M 0 0 * hn10 + M 1 0 * hn11
  · linear_combination M 0 1 * hn10 + M 1 1 * hn11

private lemma inv_gauge_ode {U : Set ℂ} (hUo : IsOpen U)
    (Amat : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (Dmat : Matrix (Fin 2) (Fin 2) ℂ)
    (P Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hPdiff : ∀ i j : Fin 2, DifferentiableOn ℂ (fun z => P z i j) U)
    (hQdiff : ∀ i j : Fin 2, DifferentiableOn ℂ (fun z => Q z i j) U)
    (hPode : ∀ z ∈ U, ∀ i j : Fin 2,
      z * deriv (fun w => P w i j) z = (P z * Amat z - Dmat * P z) i j)
    (hPQ : ∀ z ∈ U, P z * Q z = 1) :
    ∀ z ∈ U, ∀ i j : Fin 2,
      z * deriv (fun w => Q w i j) z = (Q z * Dmat - Amat z * Q z) i j := by
  intro z hz
  have hQPz : Q z * P z = 1 := inv_mat_2x2_comm (hPQ z hz)
  let dP : Matrix (Fin 2) (Fin 2) ℂ := fun a c => deriv (fun w => P w a c) z
  let dQ : Matrix (Fin 2) (Fin 2) ℂ := fun a c => deriv (fun w => Q w a c) z
  have hprod_zero : dQ * P z + Q z * dP = 0 := by
    ext a c
    have hentry : ∀ k : Fin 2, HasDerivAt (fun w => Q w a k * P w k c)
        (dQ a k * P z k c + Q z a k * dP k c) z := fun k =>
      ((hQdiff a k).differentiableAt (hUo.mem_nhds hz)).hasDerivAt.mul
        ((hPdiff k c).differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have hsum : HasDerivAt (fun w => ∑ k : Fin 2, Q w a k * P w k c)
        (∑ k : Fin 2, (dQ a k * P z k c + Q z a k * dP k c)) z :=
      HasDerivAt.fun_sum fun k _ => hentry k
    have hev : (fun w => ∑ k : Fin 2, Q w a k * P w k c) =ᶠ[nhds z]
        fun _ => ((1 : Matrix (Fin 2) (Fin 2) ℂ) a c) :=
      Filter.eventually_of_mem (hUo.mem_nhds hz) fun w hw =>
        congrFun (congrFun (inv_mat_2x2_comm (hPQ w hw)) a) c
    have h0 : HasDerivAt (fun w => ∑ k : Fin 2, Q w a k * P w k c) 0 z :=
      (hasDerivAt_const z _).congr_of_eventuallyEq hev
    have hu := hsum.unique h0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two] at hu ⊢
    linear_combination hu
  have hzdP : z • dP = P z * Amat z - Dmat * P z := Matrix.ext (hPode z hz)
  have h1 : (z • dQ) * P z = -(Q z * (z • dP)) := by
    ext a c
    have h0 := congrFun (congrFun hprod_zero a) c
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.zero_apply, Fin.sum_univ_two, smul_eq_mul] at h0 ⊢
    linear_combination z * h0
  have hsub1 : Q z * (P z * Amat z - Dmat * P z) * Q z = Amat z * Q z - Q z * Dmat := by
    rw [mul_sub, sub_mul, ← Matrix.mul_assoc (Q z) (P z) (Amat z), hQPz,
      Matrix.one_mul, ← Matrix.mul_assoc (Q z) Dmat (P z),
      Matrix.mul_assoc (Q z * Dmat) (P z) (Q z), hPQ z hz, Matrix.mul_one]
  have hzdQ : z • dQ = Q z * Dmat - Amat z * Q z :=
    calc z • dQ = ((z • dQ) * P z) * Q z := by
            rw [Matrix.mul_assoc, hPQ z hz, Matrix.mul_one]
      _ = -(Q z * (P z * Amat z - Dmat * P z) * Q z) := by rw [h1, hzdP, neg_mul]
      _ = Q z * Dmat - Amat z * Q z := by rw [hsub1, neg_sub]
  intro i j
  exact congrFun (congrFun hzdQ i) j

private lemma gauge_extend_bad {R : ℝ} (hR0 : 0 < R)
    (Amat : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hAdiff : ∀ i j : Fin 2, DifferentiableOn ℂ (fun z => Amat z i j) (Metric.ball 0 R))
    (hAeig : ∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (Amat 0).mulVec v = μ • v) →
      μ ∈ Set.range badSplit)
    (P Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hPdiff : ∀ i j : Fin 2,
      DifferentiableOn ℂ (fun z => P z i j) (Metric.ball 0 R \ {(0 : ℂ)}))
    (hQdiff : ∀ i j : Fin 2,
      DifferentiableOn ℂ (fun z => Q z i j) (Metric.ball 0 R \ {(0 : ℂ)}))
    (hPode : ∀ z ∈ Metric.ball 0 R \ {(0 : ℂ)}, ∀ i j : Fin 2,
      z * deriv (fun w => P w i j) z =
        (P z * Amat z - Matrix.diagonal (![(1 : ℂ), -(1 / 2 : ℂ)]) * P z) i j)
    (hPQ : ∀ z ∈ Metric.ball 0 R \ {(0 : ℂ)}, P z * Q z = 1) :
    (∃ Pext : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j : Fin 2, DifferentiableOn ℂ (fun z => Pext z i j) (Metric.ball 0 (R / 2))) ∧
      ∀ z ∈ Metric.ball 0 (R / 2) \ {(0 : ℂ)}, Pext z = P z) ∧
    (∃ Qext : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j : Fin 2, DifferentiableOn ℂ (fun z => Qext z i j) (Metric.ball 0 (R / 2))) ∧
      ∀ z ∈ Metric.ball 0 (R / 2) \ {(0 : ℂ)}, Qext z = Q z) := by
  let Bstar : Set ℂ := Metric.ball (0 : ℂ) R \ {(0 : ℂ)}
  have hBso : IsOpen Bstar := Metric.isOpen_ball.sdiff isClosed_singleton
  let dval : Fin 2 → ℂ := ![(1 : ℂ), -(1 / 2 : ℂ)]
  let Dmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal dval
  have hQode := inv_gauge_ode hBso Amat Dmat P Q hPdiff hQdiff hPode hPQ
  have hd_range : ∀ i : Fin 2, dval i ∈ Set.range badSplit := fun i => by
    fin_cases i
    · exact ⟨0, by simpa [dval] using badSplit_zero⟩
    · exact ⟨QuotientAddGroup.mk (1 / 2 : ℂ), badSplit_half⟩
  have hPsylv : ∀ k : ℕ, 1 ≤ k → ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (k : ℂ) • M + M * Amat 0 - Dmat * M = 0 → M = 0 := by
    intro k hk M hM
    ext i j
    have hrow : (Amat 0).transpose.mulVec (fun l => M i l) =
        (dval i - (k : ℂ)) • (fun l => M i l) := by
      ext l
      have h0 := congrFun (congrFun hM i) l
      have hdM : (Dmat * M) i l = dval i * M i l := Matrix.diagonal_mul dval M i l
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, hdM] at h0
      have hmul : (M * Amat 0) i l = M i 0 * Amat 0 0 l + M i 1 * Amat 0 1 l := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul] at h0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]
      linear_combination h0
    have hnot : dval i - (k : ℂ) ∉ Set.range badSplit := by
      have hkne : (-(k : ℤ)) ≠ 0 := by omega
      have h1 := not_mem_range_add_int isSplitting_badSplit (hd_range i) hkne
      rwa [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at h1
    exact congrFun ((vec_zero_of_not_eigenvalue hAeig hnot).2 _ hrow) j
  have hQsylv : ∀ k : ℕ, 1 ≤ k → ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (k : ℂ) • M + M * Dmat - Amat 0 * M = 0 → M = 0 := by
    intro k hk M hM
    ext i j
    have hcol : (Amat 0).mulVec (fun l => M l j) = (dval j + (k : ℂ)) • (fun l => M l j) := by
      ext l
      have h0 := congrFun (congrFun hM l) j
      have hMd : (M * Dmat) l j = M l j * dval j := Matrix.mul_diagonal dval M l j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, hMd] at h0
      have hmul : (Amat 0 * M) l j = Amat 0 l 0 * M 0 j + Amat 0 l 1 * M 1 j := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul] at h0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      linear_combination -h0
    have hnot : dval j + (k : ℂ) ∉ Set.range badSplit := by
      have hkne : (k : ℤ) ≠ 0 := by omega
      have h1 := not_mem_range_add_int isSplitting_badSplit (hd_range j) hkne
      rwa [Int.cast_natCast] at h1
    exact congrFun ((vec_zero_of_not_eigenvalue hAeig hnot).1 _ hcol) i
  have hDdiff : ∀ i j : Fin 2,
      DifferentiableOn ℂ (fun _ : ℂ => Dmat i j) (Metric.ball 0 R) :=
    fun i j => differentiableOn_const (Dmat i j)
  exact ⟨holo_ext_of_sylvester_ode hR0 (BL := fun _ => Dmat) (BR := Amat)
      hDdiff hAdiff hPdiff hPode hPsylv,
    holo_ext_of_sylvester_ode hR0 (BL := Amat) (BR := fun _ => Dmat)
      hAdiff hDdiff hQdiff hQode hQsylv⟩

private lemma not_isCanonical_and_nice_bad (Vhat : LogExtension exVMHS)
    (hcan : IsCanonicalExtension badSplit exVMHS Vhat) :
    ¬ HasNiceHodgeExtension exVMHS Vhat := by
  obtain ⟨U, r, b, A, hUo, hUd, h0U, hb, hAdiff, hAconn, hAeig⟩ := hcan
  obtain ⟨R, hR0, hRball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hR1 : R ≤ 1 := by
    by_contra hgt_not
    have hgt : 1 < R := lt_of_not_ge hgt_not
    let w : ℂ := (((1 + min R 2) / 2 : ℝ) : ℂ)
    have hltR : (1 + min R 2) / 2 < R := by
      have : min R 2 ≤ R := min_le_left R 2
      have : 1 < min R 2 := lt_min hgt one_lt_two
      linarith
    have hgt1 : 1 < (1 + min R 2) / 2 := by
      have : 1 < min R 2 := lt_min hgt one_lt_two
      linarith
    have hwU : w ∈ U := hRball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact hltR)
    have hwD : ‖w‖ < 1 := by simpa [unitDisc, Metric.mem_ball, dist_zero_right] using hUd hwU
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hwD
    linarith
  have hz_sample : ((R / 2 : ℝ) : ℂ) ∈ U \ {(0 : ℂ)} :=
    ⟨hRball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hR0).le]
      exact half_lt_self hR0),
      Complex.ofReal_ne_zero.mpr (half_pos hR0).ne'⟩
  have hr2 : r = 2 := localBasis_rank_eq_two hUo hUd hb hz_sample
  subst hr2
  let Bstar : Set ℂ := Metric.ball (0 : ℂ) R \ {(0 : ℂ)}
  have hBso : IsOpen Bstar := Metric.isOpen_ball.sdiff isClosed_singleton
  have hBsp : Bstar ⊆ punctDisc := fun z hz =>
    ⟨Metric.ball_subset_ball hR1 hz.1, hz.2⟩
  have hBsU : Bstar ⊆ U := sdiff_subset.trans hRball
  -- Transition matrices P (b = P · frameVec 1) and Q (frameVec 1 = Q · b) on Bstar
  have hexP : ∀ j : Fin 2, ∃ p : Fin 2 → ℂ → ℂ,
      (∀ i, DifferentiableOn ℂ (p i) Bstar) ∧
      ∀ u, covMap u ∈ Bstar → b j u = ∑ i : Fin 2, p i (covMap u) • frameVec 1 i u := by
    intro j
    have hvsU := ((hb.2.1 U hUo Subset.rfl (b j)).mp (hb.1 j)).1
    have hvs : IsVSec exVMHS Bstar (b j) :=
      ⟨hvsU.1.mono (preimage_mono (sdiff_subset_sdiff_left hRball)),
        fun u hu => hvsU.2 u ⟨hRball hu.1, hu.2⟩⟩
    have hm : b j ∈ (diagExt 1).sec Bstar := by
      rw [(diagExt 1).on_punctured Bstar hBso hBsp]; exact hvs
    rcases hm with ⟨_, p, hp, hpeq⟩
    have hdd : Bstar \ {(0 : ℂ)} = Bstar := by simp [Bstar]
    exact ⟨p, hp, by simpa [hdd] using hpeq⟩
  have hexQ : ∀ j : Fin 2, ∃ q : Fin 2 → ℂ → ℂ,
      (∀ i, DifferentiableOn ℂ (q i) Bstar) ∧
      ∀ u, covMap u ∈ Bstar → frameVec 1 j u = ∑ i : Fin 2, q i (covMap u) • b i u := by
    intro j
    have hm : frameVec 1 j ∈ Vhat.sec Bstar := by
      rw [Vhat.on_punctured Bstar hBso hBsp]; exact frameVec_isVSec 1 Bstar j
    rcases ((hb.2.1 Bstar hBso hBsU (frameVec 1 j)).mp hm).2 with ⟨q, hq, hqeq⟩
    have hdd : Bstar \ {(0 : ℂ)} = Bstar := by simp [Bstar]
    exact ⟨q, hq, by simpa [hdd] using hqeq⟩
  choose p hp_diff hp_eq using hexP
  choose q hq_diff hq_eq using hexQ
  let P : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z i j => p j i z
  let Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z i j => q j i z
  let Amat : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z i j => A i j z
  let dval : Fin 2 → ℂ := ![1, -(1 / 2 : ℂ)]
  let Dmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal dval
  have hlog_frame1 : ∀ (i : Fin 2) (u : ℂ),
      OMA.S_mo_489625.logDeriv (frameVec 1 i) u = dval i • frameVec 1 i u := by
    intro i u
    fin_cases i
    · simpa [dval] using logDeriv_frameVec_zero 1 u
    · exact logDeriv_frameVec_one 1 u
  -- Differential equation z * P'(z) = (P(z) * A(z) - D * P(z)) on Bstar
  have hPode : ∀ z ∈ Bstar, ∀ i j : Fin 2,
      z * deriv (fun w => P w i j) z = (P z * Amat z - Dmat * P z) i j := by
    intro z hz i j
    obtain ⟨u, _, hcov⟩ := exists_covMap_eq (hBsp hz)
    have hu : covMap u ∈ Bstar := hcov.symm ▸ hz
    have huU : covMap u ∈ U \ {(0 : ℂ)} := ⟨hRball hu.1, hu.2⟩
    have hopen : IsOpen (covMap ⁻¹' Bstar) := hBso.preimage differentiable_covMap.continuous
    have hev : b j =ᶠ[𝓝 u] (fun w => p j 0 (covMap w) • frameVec 1 0 w +
        p j 1 (covMap w) • frameVec 1 1 w) := by
      filter_upwards [hopen.mem_nhds hu] with w hw
      simpa only [Fin.sum_univ_two] using hp_eq j w hw
    have hd : ∀ k : Fin 2, DifferentiableAt ℂ (fun w => p j k (covMap w) • frameVec 1 k w) u :=
      fun k => (((hp_diff j k).differentiableAt (hBso.mem_nhds hu)).comp u
        (differentiable_covMap u)).smul
        ((frameVec_isVSec 1 Bstar k).1.differentiableAt (hopen.mem_nhds hu))
    have hdd : Bstar \ {(0 : ℂ)} = Bstar := by simp [Bstar]
    have hLHS : OMA.S_mo_489625.logDeriv (b j) u =
        ∑ k : Fin 2, (covMap u * deriv (p j k) (covMap u) + dval k * p j k (covMap u)) •
          frameVec 1 k u := by
      have h1 : OMA.S_mo_489625.logDeriv (b j) u =
          OMA.S_mo_489625.logDeriv (fun w => p j 0 (covMap w) • frameVec 1 0 w) u +
          OMA.S_mo_489625.logDeriv (fun w => p j 1 (covMap w) • frameVec 1 1 w) u := by
        unfold OMA.S_mo_489625.logDeriv; rw [hev.deriv_eq, deriv_fun_add (hd 0) (hd 1), smul_add]
      rw [h1,
        logDeriv_mul_sec hBso (hp_diff j 0) (by rw [hdd]; exact (frameVec_isVSec 1 Bstar 0).1)
          (by rwa [hdd]),
        logDeriv_mul_sec hBso (hp_diff j 1) (by rw [hdd]; exact (frameVec_isVSec 1 Bstar 1).1)
          (by rwa [hdd]),
        hlog_frame1 0 u, hlog_frame1 1 u]
      simp only [Fin.sum_univ_two, add_smul, smul_smul,
        mul_comm (p j 0 (covMap u)), mul_comm (p j 1 (covMap u))]
    have hRHS : OMA.S_mo_489625.logDeriv (b j) u =
        ∑ k : Fin 2, (∑ l : Fin 2, p l k (covMap u) * A l j (covMap u)) • frameVec 1 k u := by
      rw [hAconn j u huU]
      simp only [hp_eq _ u hu, Fin.sum_univ_two, smul_add, smul_smul, add_smul]
      ext m; fin_cases m <;> (simp [frameVec]; ring)
    have heq_vec := hLHS.symm.trans hRHS
    have hcoeff : z * deriv (p j i) z + dval i * p j i z =
        ∑ l : Fin 2, p l i z * A l j z := by
      fin_cases i
      · have h0 := congrFun heq_vec 0
        simp only [Fin.sum_univ_two, frameVec, pow_one, hcov, Pi.add_apply, Pi.smul_apply,
          Matrix.cons_val_zero, smul_eq_mul, mul_zero, add_zero] at h0
        change z * deriv (p j 0) z + dval 0 * p j 0 z = ∑ l : Fin 2, p l 0 z * A l j z
        rw [Fin.sum_univ_two]
        exact mul_right_cancel₀ hz.2 h0
      · have h1 := congrFun heq_vec 1
        simp only [Fin.sum_univ_two, frameVec, hcov, Pi.add_apply, Pi.smul_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_add] at h1
        change z * deriv (p j 1) z + dval 1 * p j 1 z = ∑ l : Fin 2, p l 1 z * A l j z
        rw [Fin.sum_univ_two]
        exact mul_right_cancel₀ (halfSec_ne_zero u) h1
    change z * deriv (p j i) z =
      (∑ l : Fin 2, p l i z * A l j z) - (Dmat * P z) i j
    have hD : (Dmat * P z) i j = dval i * p j i z := Matrix.diagonal_mul dval (P z) i j
    rw [hD]
    linear_combination hcoeff
  -- Algebraic inverse identity Q(z) * P(z) = 1 on Bstar, hence z * Q'(z) = Q(z) * D - A(z) * Q(z)
  have hPQ : ∀ z ∈ Bstar, P z * Q z = 1 := by
    intro z hz
    obtain ⟨u, _, hcov⟩ := exists_covMap_eq (hBsp hz)
    have hu : covMap u ∈ Bstar := hcov.symm ▸ hz
    ext i j
    have heq : frameVec 1 j u = ∑ k : Fin 2, (P z * Q z) k j • frameVec 1 k u := by
      calc frameVec 1 j u = ∑ l : Fin 2, q j l z • b l u := by rw [← hcov]; exact hq_eq j u hu
        _ = ∑ k : Fin 2, (P z * Q z) k j • frameVec 1 k u := by
            have hmul : ∀ k : Fin 2,
                (P z * Q z) k j = p 0 k z * q j 0 z + p 1 k z * q j 1 z := fun k => by
              rw [Matrix.mul_apply, Fin.sum_univ_two]
            ext m
            simp only [hp_eq _ u hu, hcov, hmul, Fin.sum_univ_two,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
    fin_cases i
    · have h0 := (congrFun heq 0).symm
      simp only [Fin.sum_univ_two, frameVec, pow_one, hcov, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, mul_zero, add_zero] at h0
      fin_cases j
      · have h0' : (P z * Q z) 0 0 * z = 1 * z := by simpa [hcov] using h0
        exact mul_right_cancel₀ hz.2 h0'
      · exact mul_right_cancel₀ hz.2 (by simpa using h0)
    · have h1 := (congrFun heq 1).symm
      simp only [Fin.sum_univ_two, frameVec, hcov, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_add] at h1
      fin_cases j
      · exact mul_right_cancel₀ (halfSec_ne_zero u) (by simpa using h1)
      · have h1' : (P z * Q z) 1 1 * halfSec u = 1 * halfSec u := by simpa using h1
        exact mul_right_cancel₀ (halfSec_ne_zero u) h1'
  obtain ⟨⟨Pext, hPext_d, hPext_eq⟩, ⟨Qext, hQext_d, hQext_eq⟩⟩ :=
    gauge_extend_bad hR0 Amat (fun i j => (hAdiff i j).mono hRball) hAeig P Q
      (fun i j => hp_diff j i) (fun i j => hq_diff j i) hPode hPQ
  -- Hence Vhat.sec U' = diagSec 1 U' for every open U' ⊆ ball 0 (R / 2)
  refine not_hasNiceHodgeExtension_of_local_eq_bad Vhat (half_pos hR0)
    ((half_lt_self hR0).le.trans hR1) fun U' hU'o hU'sub => ?_
  have hU'U : U' ⊆ U := hU'sub.trans ((Metric.ball_subset_ball (half_lt_self hR0).le).trans hRball)
  ext s
  rw [hb.2.1 U' hU'o hU'U]
  simp only [diagSec, mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨f, hf, hfeq⟩
    refine ⟨fun i z => ∑ j : Fin 2, Pext z i j * f j z,
      fun i => DifferentiableOn.fun_sum fun j _ => ((hPext_d i j).mono hU'sub).mul (hf j),
      fun u hu => ?_⟩
    have hu0 : covMap u ∈ Metric.ball (0 : ℂ) (R / 2) \ {(0 : ℂ)} := ⟨hU'sub hu.1, hu.2⟩
    have huBs : covMap u ∈ Bstar :=
      ⟨Metric.ball_subset_ball (half_lt_self hR0).le hu0.1, hu0.2⟩
    rw [hfeq u hu]
    simp only [hPext_eq _ hu0, P, hp_eq _ u huBs, Fin.sum_univ_two, smul_add, smul_smul, add_smul]
    ext m; fin_cases m <;> (simp [frameVec]; ring)
  · rintro ⟨f, hf, hfeq⟩
    refine ⟨fun i z => ∑ j : Fin 2, Qext z i j * f j z,
      fun i => DifferentiableOn.fun_sum fun j _ => ((hQext_d i j).mono hU'sub).mul (hf j),
      fun u hu => ?_⟩
    have hu0 : covMap u ∈ Metric.ball (0 : ℂ) (R / 2) \ {(0 : ℂ)} := ⟨hU'sub hu.1, hu.2⟩
    have huBs : covMap u ∈ Bstar :=
      ⟨Metric.ball_subset_ball (half_lt_self hR0).le hu0.1, hu0.2⟩
    rw [hfeq u hu]
    simp only [hQext_eq _ hu0, Q, hq_eq _ u huBs, Fin.sum_univ_two, smul_add, smul_smul, add_smul]
    ext m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma not_isTauAdmissible_badSplit : ¬ IsTauAdmissible badSplit exVMHS := by
  rintro ⟨_, Vhat, hcan, hnice⟩
  exact not_isCanonical_and_nice_bad Vhat hcan hnice

theorem disproof : ¬ (type_of% @OMA.S_mo_489625.main) := by
  rintro (h1 | h2)
  · exact not_isTauAdmissible_badSplit
      ((h1 2 exVMHS stdUpper badSplit isUpperSplitting_stdUpper.1 isSplitting_badSplit).mp
        isTauAdmissible_stdUpper)
  · exact not_isCanonical_and_nice_bad (diagExt 1) isCanonical_bad
      (h2 2 exVMHS (diagExt 1) fun τ hτ =>
        (eq_stdUpper_of_isUpperSplitting hτ).symm ▸ isTauAdmissible_stdUpper)

end

end Mo489625Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489625.main) := Mo489625Disproof.disproof
