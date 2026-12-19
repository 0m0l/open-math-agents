import OMAStatements.S_mo_485574
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace Interval Real

namespace OMA.S_mo_485574

private noncomputable abbrev MomentSpace := Lp ℂ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))

private noncomputable def monomial (n : ℕ) : MomentSpace :=
  MemLp.toLp (fun t : ℝ ↦ (↑(t ^ n : ℝ) : ℂ)) <| by
    have hc : Continuous (fun t : ℝ ↦ (↑(t ^ n : ℝ) : ℂ)) := by fun_prop
    refine MemLp.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Icc (-1 : ℝ) 1)
      measurableSet_Icc] with t ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) n

private lemma inner_toLp_real {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (Set.Icc a b)))
    (hg : MemLp (fun x ↦ (g x : ℂ)) 2 (volume.restrict (Set.Icc a b))) :
    ⟪hf.toLp _, hg.toLp _⟫_ℂ = (↑(∫ x in a..b, f x * g x) : ℂ) := by
  rw [L2.inner_def]
  trans ∫ x in Set.Icc a b, (↑(f x * g x) : ℂ)
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [hfx, hgx, RCLike.inner_apply, mul_comm]
  · rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma cosine_sine_inner (m n : ℕ) :
    ⟪oddCos m, oddSin n⟫_ℂ =
      (↑(∫ x in (0 : ℝ)..π / 2, Real.cos (frequency m * x) *
        Real.sin (frequency n * x)) : ℂ) := by
  exact inner_toLp_real (by positivity) _ _

private lemma sine_cosine_inner (m n : ℕ) :
    ⟪oddSin m, oddCos n⟫_ℂ =
      (↑(∫ x in (0 : ℝ)..π / 2, Real.sin (frequency m * x) *
        Real.cos (frequency n * x)) : ℂ) := by
  exact inner_toLp_real (by positivity) _ _

private lemma monomial_inner (m n : ℕ) :
    ⟪monomial m, monomial n⟫_ℂ = (↑(∫ t in (-1 : ℝ)..1, t ^ (m + n)) : ℂ) := by
  simp_rw [pow_add]
  exact inner_toLp_real (by norm_num) _ _

private lemma sine_integral_eq_moment (m n : ℕ) :
    (∫ x in (0 : ℝ)..π / 2, Real.sin ((frequency m + frequency n) * x)) =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, t ^ (m + n) := by
  have hc : (0 : ℝ) < frequency m + frequency n := by unfold frequency; positivity
  rw [intervalIntegral.integral_comp_mul_left Real.sin hc.ne', integral_sin, integral_pow]
  have hangle : (frequency m + frequency n) * (π / 2) = ((m + n + 1 : ℕ) : ℝ) * π := by
    unfold frequency
    push_cast
    ring
  rw [hangle, Real.cos_nat_mul_pi]
  simp only [mul_zero, Real.cos_zero, one_pow, smul_eq_mul]
  have hfreq : frequency m + frequency n = 2 * ((m + n : ℕ) + 1 : ℝ) := by
    unfold frequency
    push_cast
    ring
  rw [hfreq]
  push_cast
  have hmn : (m : ℝ) + n + 1 ≠ 0 := by positivity
  field_simp [hmn]

-- The symmetric part has a Gram matrix of monomials on [-1, 1].
private lemma moment_matrix (U : H →L[ℂ] H)
    (hU : ∀ k : ℕ, U (oddCos k) = oddSin k) (m n : ℕ) :
    ⟪oddCos m, (U + star U) (oddCos n)⟫_ℂ =
      (1 / 2 : ℂ) * ⟪monomial m, monomial n⟫_ℂ := by
  rw [add_apply, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, hU, hU, cosine_sine_inner,
    sine_cosine_inner, monomial_inner, ← Complex.ofReal_add]
  have hf : Continuous (fun x : ℝ ↦ Real.cos (frequency m * x) *
      Real.sin (frequency n * x)) := by fun_prop
  have hg : Continuous (fun x : ℝ ↦ Real.sin (frequency m * x) *
      Real.cos (frequency n * x)) := by fun_prop
  rw [← intervalIntegral.integral_add (hf.intervalIntegrable 0 (π / 2)) (hg.intervalIntegrable 0 (π / 2))]
  have htrig (x : ℝ) : Real.cos (frequency m * x) * Real.sin (frequency n * x) +
      Real.sin (frequency m * x) * Real.cos (frequency n * x) =
      Real.sin ((frequency m + frequency n) * x) := by
    rw [add_mul, Real.sin_add]
    exact add_comm _ _
  simp only [htrig, sine_integral_eq_moment, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private lemma nonneg_on_cosine_span (U : H →L[ℂ] H)
    (hU : ∀ k : ℕ, U (oddCos k) = oddSin k)
    {v : H} (hv : v ∈ Submodule.span ℂ (Set.range oddCos)) :
    0 ≤ (⟪v, (U + star U) v⟫_ℂ).re := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  simp only [Finsupp.sum]
  let w : MomentSpace := ∑ i ∈ c.support, c i • monomial i
  suffices h : ⟪∑ i ∈ c.support, c i • oddCos i, (U + star U)
      (∑ i ∈ c.support, c i • oddCos i)⟫_ℂ = (1 / 2 : ℂ) * ⟪w, w⟫_ℂ by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h, hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (inner_self_nonneg (𝕜 := ℂ))
  simp only [w, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    moment_matrix U hU, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma nonneg_quadratic (U : H →L[ℂ] H)
    (hU : ∀ k : ℕ, U (oddCos k) = oddSin k)
    (hcos : Dense (↑(Submodule.span ℂ (Set.range oddCos)) : Set H)) :
    ∀ v : H, 0 ≤ (⟪v, (U + star U) v⟫_ℂ).re := by
  have hclosed : IsClosed {v : H | 0 ≤ (⟪v, (U + star U) v⟫_ℂ).re} := by
    apply isClosed_le continuous_const
    fun_prop
  have hAll (v : H) : 0 ≤ (⟪v, (U + star U) v⟫_ℂ).re := by
    have hsub : closure (↑(Submodule.span ℂ (Set.range oddCos)) : Set H) ⊆
        {v : H | 0 ≤ (⟪v, (U + star U) v⟫_ℂ).re} :=
      closure_minimal (fun _ hv ↦ nonneg_on_cosine_span U hU hv) hclosed
    rw [hcos.closure_eq] at hsub
    exact hsub (Set.mem_univ v)
  exact hAll

private lemma series_generator {A : Type*} [CStarAlgebra A]
    (U : unitary A) (hRe : ∀ z ∈ spectrum ℂ (U : A), 0 ≤ z.re) :
    let W : A := (2 : ℂ)⁻¹ • (1 - (U : A))
    ∃ G : A, HasSum (fun n : ℕ ↦
      (Complex.I * ((n : ℂ) + 1)⁻¹) • (W ^ (n + 1) - (star W) ^ (n + 1))) G ∧
      IsSelfAdjoint G ∧ NormedSpace.exp (Complex.I • G) = (U : A) := by
  let S := spectrum ℂ (U : A)
  have : CompactSpace S :=
    isCompact_iff_compactSpace.mp (spectrum.isCompact (𝕜 := ℂ) (U : A))
  let Z : C(S, ℂ) := (ContinuousMap.id ℂ).restrict S
  let W : C(S, ℂ) := (2 : ℂ)⁻¹ • (1 - Z)
  have hW : ‖W‖ ≤ 3 / 4 := by
    refine (ContinuousMap.norm_le W (by norm_num)).2 fun z ↦ ?_
    change ‖(2 : ℂ)⁻¹ * (1 - (z : ℂ))‖ ≤ _
    have hnorm := spectrum.norm_eq_one_of_unitary U.property z.property
    have hsq := Complex.norm_sub_one_sq_eq_of_norm_eq_one hnorm
    rw [norm_sub_rev] at hsq
    rw [norm_mul, norm_inv]
    norm_num
    have hz := hRe z z.property
    have hle : ‖1 - (z : ℂ)‖ ≤ 3 / 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      linarith
    linarith
  let f (n : ℕ) : C(S, ℂ) := ((n : ℂ) + 1)⁻¹ • W ^ (n + 1)
  have hf : Summable f := by
    have hgeom : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective
    refine hgeom.of_norm_bounded fun n ↦ ?_
    simp only [f, norm_smul, norm_inv]
    have hcoef : ‖(n : ℂ) + 1‖⁻¹ ≤ 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    calc
      _ ≤ ‖W ^ (n + 1)‖ := by simpa using mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ ≤ ‖W‖ ^ (n + 1) := norm_pow_le' _ (Nat.succ_pos _)
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hW _
  let L : C(S, ℂ) := ∑' n, f n
  have hL : HasSum f L := hf.hasSum
  let B : C(S, ℂ) := Complex.I • (L - star L)
  have hB : IsSelfAdjoint B := by
    change star (Complex.I • (L - star L)) = _
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  have hExp : NormedSpace.exp (Complex.I • B) = Z := by
    ext z
    have hw : ‖W z‖ < 1 := (W.norm_coe_le_norm z).trans_lt (hW.trans_lt (by norm_num))
    have hpoint : L z = -Complex.log (1 - W z) := by
      trans ∑' n, f n z
      · exact (ContinuousMap.tsum_apply hf z).symm
      · simpa [f, div_eq_mul_inv, mul_comm, smul_eq_mul] using
          (Complex.hasSum_taylorSeries_neg_log' hw).tsum_eq
    have hw₀ : 1 - W z ≠ 0 := by
      intro heq
      rw [← eq_of_sub_eq_zero heq] at hw
      simp at hw
    have he : Complex.exp (-(L z)) = 1 - W z := by
      rw [hpoint, neg_neg, Complex.exp_log hw₀]
    have hec : Complex.exp (-conj (L z)) = conj (1 - W z) := by
      rw [← map_neg, Complex.exp_conj, he]
    rw [NormedSpace.exp_continuousMap_eq]
    change NormedSpace.exp (Complex.I * (Complex.I * (L z - conj (L z)))) = (z : ℂ)
    rw [← Complex.exp_eq_exp_ℂ, ← mul_assoc, Complex.I_mul_I]
    have harg : (-1 : ℂ) * (L z - conj (L z)) = -(L z) - -conj (L z) := by ring
    rw [harg, Complex.exp_sub, he, hec]
    have hc : conj (1 - W z) ≠ 0 :=
      ((isUnit_iff_ne_zero.mpr hw₀).map (starRingEnd ℂ)).ne_zero
    apply (div_eq_iff hc).2
    have hshift : 1 - W z = (1 + (z : ℂ)) / 2 := by
      change 1 - (2 : ℂ)⁻¹ * (1 - (z : ℂ)) = _
      ring
    have hzconj : (z : ℂ) * conj (z : ℂ) = 1 := by
      rw [Complex.mul_conj', spectrum.norm_eq_one_of_unitary U.property z.property]
      norm_num
    rw [hshift, map_div₀, map_add, map_one, map_ofNat]
    calc
      (1 + (z : ℂ)) / 2 = ((z : ℂ) + 1) / 2 := by rw [add_comm 1]
      _ = ((z : ℂ) + (z : ℂ) * conj (z : ℂ)) / 2 := by rw [hzconj]
      _ = (z : ℂ) * ((1 + conj (z : ℂ)) / 2) := by ring
  let φ := cfcHom (R := ℂ) (inferInstance : IsStarNormal (U : A))
  have hφ : Continuous φ := cfcHom_continuous _
  have hφZ : φ Z = (U : A) := cfcHom_id _
  have hφW : φ W = (2 : ℂ)⁻¹ • (1 - (U : A)) := by
    simp [W, hφZ]
  have hstar := hL.map (starAddEquiv : C(S, ℂ) ≃+ C(S, ℂ)) continuous_star
  have hsum : HasSum (fun n : ℕ ↦
      (Complex.I * ((n : ℂ) + 1)⁻¹) • (W ^ (n + 1) - (star W) ^ (n + 1))) B := by
    have hstar' : HasSum (fun n ↦ star (f n)) (star L) := hstar
    have h := (hL.sub hstar').const_smul Complex.I
    simpa [B, f, smul_smul, star_smul, Complex.star_def, smul_sub] using h
  refine ⟨φ B, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, map_smul, map_sub, map_pow, map_star, hφW] using hsum.map φ hφ
  · exact IsSelfAdjoint.map hB φ
  · let +nondep : Algebra ℚ A := .restrictScalars ℚ ℂ A
    rw [← map_smul φ, ← NormedSpace.map_exp φ hφ, hExp, hφZ]

end OMA.S_mo_485574

open OMA.S_mo_485574 in
theorem OMA.solution : type_of% @OMA.S_mo_485574.main := by
  intro U hU hcos
  have hAll := nonneg_quadratic (U : H →L[ℂ] H) hU hcos
  have hinner (v : H) : 0 ≤ (⟪(U : H →L[ℂ] H) v, v⟫_ℂ).re := by
    have h := hAll v
    rw [add_apply, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, Complex.add_re] at h
    have hsym := inner_re_symm (𝕜 := ℂ) v ((U : H →L[ℂ] H) v)
    rw [RCLike.re_eq_complex_re] at hsym
    linarith
  have hnorm : ‖(U : H →L[ℂ] H) - 1‖ ≤ Real.sqrt 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    change ‖(U : H →L[ℂ] H) v - v‖ ≤ Real.sqrt 2 * ‖v‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [norm_sub_sq (𝕜 := ℂ), Unitary.norm_map U, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      RCLike.re_eq_complex_re]
    linarith [hinner v]
  have hnorm_sq : ‖(U : H →L[ℂ] H) - 1‖ ^ 2 ≤ 2 := by
    simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hs (z : ℂ) (hz : z ∈ spectrum ℂ (U : H →L[ℂ] H)) : 0 ≤ z.re := by
    have h := Unitary.two_mul_one_sub_le_norm_sub_one_sq U.property hz
    linarith
  exact series_generator U hs
