import FormalConjectures.Paper.RiemannZetaZeros
import Mathlib

-- Reduction DirichletCharacter.simple_prop_one_hundred.R3 of DirichletCharacter.simple_prop_one_hundred
-- Credit: @connoranderson

/-!
# A sparse frequency criterion for simple critical zeros

For the dyadic zero multiset with scaled ordinates v = Im(ρ) log T, let
F(t) be the exponential sum over those ordinates. Integrate |F|² over the
difference of two unit intervals with arbitrary translates. Sum over pairs of
intervals. The cosine kernel then has nonnegative transform because it is a
sum of two squares. Every equal-ordinate pair contributes exactly r² where
r is the number of intervals. An off-line zero has a reflected partner,
and multiple zeros already contribute an excess on the diagonal.

H1 controls the central windows via a Lorentzian pair weight. H2 needs only
an upper bound on the sum of the remaining windows, for arbitrarily large
finite families of translates fixed before T tends to infinity. In particular
there is no GRH hypothesis, no count of positive gaps as an input, and no
pointwise asymptotic or uniformity requirement on the individual translates.

For context on using equal ordinates without assuming RH see Goldston,
Lee, Schettler and Suriajaya, arXiv:2503.15449. The shifted-window
argument extends the distinctness estimate of my reduction #266433.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R3
open ZetaZeros Filter
open scoped Topology

section Reflection
open Classical Set
-- Window finiteness and order lemmas from the first reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11f3af44b6a934401f9f7b1f4e3e6fb67fa9e6c4/reductions/DirichletCharacter.simple_prop_one_hundred.R1.lean
lemma finite_window_LFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite := by
  by_cases h1 : χ = 1
  · have hM1 : M = 1 := by
      have hc := hχ
      rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst hM1
    have hEq : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    rw [hEq]
    apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
    intro z ⟨hz0, hr0, hr1, hi0, hi1⟩
    refine ⟨?_, hz0⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
    linarith
  · have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction h1
    have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have h2ne : DirichletCharacter.LFunction χ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) (by norm_num)
    have hloc : ∀ z : ℂ, ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0}).Finite := by
      intro z
      rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hcod
      · exact absurd (hzero (mem_univ (2 : ℂ))) h2ne
      · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
        obtain ⟨t, ht, hfin⟩ := hcod z (mem_univ z)
        refine ⟨t, ht, hfin.subset ?_⟩
        rintro s ⟨hst, hs0⟩
        exact ⟨hst, mem_univ s, by simpa using hs0⟩
    set Kbox : Set ℂ := (Icc (0 : ℝ) 1) ×ℂ (Icc T (2 * T))
    have hKc : IsCompact Kbox := isCompact_Icc.reProdIm isCompact_Icc
    choose t ht hfin using hloc
    obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
    have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0})).Finite :=
      I.finite_toSet.biUnion fun z _ => hfin z
    refine hfinU.subset ?_
    rintro ρ ⟨hρ0, hr0, hr1, hi0, hi1⟩
    have hρK : ρ ∈ Kbox := ⟨⟨hr0.le, hr1.le⟩, ⟨hi0.le, hi1⟩⟩
    obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
    exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ0⟩

lemma one_le_mult_LFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) {z : ℂ} (hz0 : DirichletCharacter.LFunction χ z = 0) (hz1 : z ≠ 1) :
    1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) z := by
  by_cases h1 : χ = 1
  · have hM1 : M = 1 := by
      have hc := hχ
      rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst hM1
    have hEq : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    rw [hEq] at hz0 ⊢
    have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    have han : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := hdiff.analyticOnNhd hopen
    have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
      have hdim : Module.rank ℝ ℂ = 2 := by simp [Complex.rank_real_complex]
      exact (isConnected_compl_singleton_of_one_lt_rank (by rw [hdim]; norm_num) (1 : ℂ)).isPreconnected
    have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
    have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
    have hne0 : analyticOrderAt riemannZeta z ≠ 0 := (han z hz1).analyticOrderAt_ne_zero.mpr hz0
    have hnetop : analyticOrderAt riemannZeta z ≠ ⊤ := by
      refine han.analyticOrderAt_ne_top_of_isPreconnected hconn h2mem hz1 ?_
      rw [(han 2 h2mem).analyticOrderAt_eq_zero.mpr h2ne]
      exact ENat.zero_ne_top
    unfold analyticOrderNatAt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
    rw [← hn] at hne0 ⊢
    simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
    omega
  · have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction h1
    have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have h2ne : DirichletCharacter.LFunction χ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) (by norm_num)
    have hne0 : analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ 0 :=
      (han z (mem_univ z)).analyticOrderAt_ne_zero.mpr hz0
    have hnetop : analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ ⊤ := by
      refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ z) ?_
      rw [(han 2 (mem_univ 2)).analyticOrderAt_eq_zero.mpr h2ne]
      exact ENat.zero_ne_top
    unfold analyticOrderNatAt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
    rw [← hn] at hne0 ⊢
    simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
    omega

lemma toNat_eq_one_iff (e : ENat) : e.toNat = 1 ↔ e = 1 := by
  cases e with
  | top => simp
  | coe n =>
    simp only [ENat.toNat_natCast]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact_mod_cast h


-- Reflection and conjugation by @Oceanswave.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11f3af44b6a934401f9f7b1f4e3e6fb67fa9e6c4/proofs/DirichletCharacter.simple_prop_one_hundred.R1.H1.R1.H1.lean
theorem symmetry :
  (∀ χ : DirichletCharacter ℂ 2, ¬ χ.IsPrimitive) ∧
  (∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ⁻¹.IsPrimitive ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
      DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0) ∧
    (∀ s : ℂ, s ≠ 1 →
      DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ s) =
        starRingEnd ℂ (DirichletCharacter.LFunction χ s))) := by
  refine ⟨?_, ?_⟩
  · intro χ hχ
    have htriv : χ = 1 := by
      apply MulChar.ext
      intro a
      have ha : a = 1 := by
        apply Units.ext
        have hlt : a.val.val < 2 := a.val.isLt
        have h01 : a.val.val = 0 ∨ a.val.val = 1 := by omega
        rcases h01 with h0 | h1
        · have hv0 : a.val = 0 := Fin.ext h0
          have hmul := a.val_inv
          rw [hv0, zero_mul] at hmul
          exact absurd hmul zero_ne_one
        · exact Fin.ext h1
      rw [ha]
      simp
    rw [DirichletCharacter.isPrimitive_def, htriv, DirichletCharacter.conductor_one] at hχ
    omega
  · intro M _ χ hχ
    have hinv_prim : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hχ
    refine ⟨hinv_prim, ?_, ?_⟩
    · intro s hs_pos hs_lt hs0
      have hs_ne0 : s ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at hs_pos
        linarith
      have hgamma_ne0 : DirichletCharacter.gammaFactor χ s ≠ 0 := by
        rcases χ.even_or_odd with hev | hodd
        · rw [hev.gammaFactor_def]
          exact Complex.Gammaℝ_ne_zero_of_re_pos hs_pos
        · rw [hodd.gammaFactor_def]
          have hre : 0 < (s + 1).re := by
            simp only [Complex.add_re, Complex.one_re]
            linarith
          exact Complex.Gammaℝ_ne_zero_of_re_pos hre
      have hcomp : DirichletCharacter.completedLFunction χ s = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0)] at hs0
        exact (div_eq_zero_iff.mp hs0).resolve_right hgamma_ne0
      have hcomp_ref : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 := by
        rw [DirichletCharacter.IsPrimitive.completedLFunction_one_sub hinv_prim s, inv_inv, hcomp,
          mul_zero]
      have h1s_ne0 : 1 - s ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne0),
        hcomp_ref, zero_div]
    · intro s hs1
      have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        exact Cardinal.one_lt_two
      have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
      have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        norm_num
      have hf : AnalyticOnNhd ℂ (fun z : ℂ => χ⁻¹.LFunction z) ({1}ᶜ : Set ℂ) := by
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
        exact (DirichletCharacter.differentiableAt_LFunction χ⁻¹ z (Or.inl hz)).differentiableWithinAt
      have hg : AnalyticOnNhd ℂ ((starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ)) ({1}ᶜ : Set ℂ) := by
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
        refine (differentiableAt_conj_conj_iff.mpr ?_).differentiableWithinAt
        refine DirichletCharacter.differentiableAt_LFunction χ (starRingEnd ℂ z) (Or.inl ?_)
        intro h1
        have h1' : z = 1 := by simpa using congrArg (starRingEnd ℂ) h1
        exact hz h1'
      have hev : (fun z : ℂ => χ⁻¹.LFunction z) =ᶠ[nhds (2 : ℂ)]
          ((starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ)) := by
        have hU : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (1 : ℝ) < (2 : ℂ).re)
        filter_upwards [hU] with z hz
        have hz' : 1 < (starRingEnd ℂ z).re := by
          rw [Complex.conj_re]
          exact hz
        simp only [Function.comp_apply]
        rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz,
          DirichletCharacter.LFunction_eq_LSeries χ hz']
        rw [LSeries, LSeries, Complex.conj_tsum]
        refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · rw [LSeries.term_zero, LSeries.term_zero, map_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
          have hnum : starRingEnd ℂ (χ (n : ZMod M)) = χ⁻¹ (n : ZMod M) :=
            MulChar.star_apply' χ (n : ZMod M)
          have harg : (n : ℂ).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Real.pi_ne_zero.symm
          have hden : starRingEnd ℂ ((n : ℂ) ^ (starRingEnd ℂ z)) = (n : ℂ) ^ z := by
            have hcp := Complex.conj_cpow (n : ℂ) z harg
            rw [map_natCast] at hcp
            exact hcp.symm
          rw [hnum, hden]
      have hs1_star : starRingEnd ℂ s ∈ ({1}ᶜ : Set ℂ) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h1
        have h1' : s = 1 := by simpa using congrArg (starRingEnd ℂ) h1
        exact hs1 h1'
      have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hpc h2mem hev hs1_star
      simpa only [Function.comp_apply, Complex.conj_conj] using hEq

theorem reflected {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) {T : ℝ} {z : ℂ} (hz : z ∈ nontrivialZeros
      (DirichletCharacter.LFunction χ) T (2*T)) :
    starRingEnd ℂ (1-z) ∈ nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) := by
  obtain ⟨hz0,hlo,hhi,hT,h2T⟩ := hz
  obtain ⟨hi,he,_⟩ := symmetry.2 M χ hχ
  have hz' := he z hlo hhi hz0
  have hne : 1 - z ≠ 1 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have hconj := (symmetry.2 M χ⁻¹ hi).2.2 (1-z) hne
  rw [inv_inv,hz',map_zero] at hconj
  refine ⟨hconj,?_,?_,?_,?_⟩ <;> simp <;> linarith

end Reflection

open Finset MeasureTheory

/-- The triangular window is the difference of two uniform unit intervals.
Its cosine transform is the inner product of two integrated unit vectors. -/
lemma window (a b d : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a+t)-(b+u))*d)) =
    (∫ t in (0:ℝ)..1, Real.cos ((a+t)*d)) * (∫ u in (0:ℝ)..1, Real.cos ((b+u)*d)) +
    (∫ t in (0:ℝ)..1, Real.sin ((a+t)*d)) * (∫ u in (0:ℝ)..1, Real.sin ((b+u)*d)) := by
  have aux (t : ℝ) :
      (∫ u in (0:ℝ)..1, Real.cos (((a+t)-(b+u))*d)) =
      Real.cos ((a+t)*d) * (∫ u in (0:ℝ)..1, Real.cos ((b+u)*d)) +
      Real.sin ((a+t)*d) * (∫ u in (0:ℝ)..1, Real.sin ((b+u)*d)) := by
    simp_rw [sub_mul, Real.cos_sub]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [aux]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma window_pos (r : ℕ) (a : ℕ → ℝ) (d : ℝ) :
    0 ≤ ∑ i ∈ range r, ∑ j ∈ range r,
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a i+t)-(a j+u))*d) := by
  simp_rw [window, sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma window_zero (r : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ range r, ∑ j ∈ range r,
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a i+t)-(a j+u))*0)) = (r:ℝ)^2 := by
  simp [intervalIntegral.integral_const, sq]

lemma reorder {ι : Type*} (s : Finset ι) (r : ℕ) (g : ℕ → ℕ → ι → ι → ℝ) :
    (∑ i ∈ range r, ∑ j ∈ range r, ∑ x ∈ s, ∑ y ∈ s, g i j x y) =
      ∑ x ∈ s, ∑ y ∈ s, ∑ i ∈ range r, ∑ j ∈ range r, g i j x y := by
  calc
    _ = ∑ i ∈ range r, ∑ x ∈ s, ∑ j ∈ range r, ∑ y ∈ s, g i j x y := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x ∈ s, ∑ i ∈ range r, ∑ j ∈ range r, ∑ y ∈ s, g i j x y := sum_comm
    _ = ∑ x ∈ s, ∑ i ∈ range r, ∑ y ∈ s, ∑ j ∈ range r, g i j x y := by
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by exact sum_congr rfl fun _ _ => sum_comm

lemma tri_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ)
    (hf : ∀ x, Continuous (F x).uncurry) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, ∑ x ∈ s, F x t u) =
       ∑ x ∈ s, ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, F x t u := by
  have inner (t : ℝ) :
      (∫ u in (0:ℝ)..1, ∑ x ∈ s, F x t u) = ∑ x ∈ s, ∫ u in (0:ℝ)..1, F x t u := by
    apply intervalIntegral.integral_finsetSum
    intro x _
    exact ((hf x).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp_rw [inner]
  apply intervalIntegral.integral_finsetSum
  intro x _
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (hf x) 0 1).intervalIntegrable _ _

lemma expand_square {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (t : ℝ) :
    (∑ x ∈ s, (m x : ℝ) * Real.cos (t * v x))^2 +
    (∑ x ∈ s, (m x : ℝ) * Real.sin (t * v x))^2 =
    ∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y * Real.cos (t * (v x - v y)) := by
  simp only [sq, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_sub, Real.cos_sub]
  ring

lemma expand_window {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (a b : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
      (∑ x ∈ s, (m x : ℝ) * Real.cos (((a+t)-(b+u)) * v x))^2 +
      (∑ x ∈ s, (m x : ℝ) * Real.sin (((a+t)-(b+u)) * v x))^2) =
    ∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y *
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a+t)-(b+u))*(v x-v y)) := by
  simp_rw [expand_square]
  rw [tri_sum s (fun x t u => ∑ y ∈ s, (m x : ℝ) * m y *
      Real.cos (((a+t)-(b+u))*(v x-v y))) (by intro x; unfold Function.uncurry; fun_prop)]
  refine sum_congr rfl fun x _ => ?_
  rw [tri_sum s (fun y t u => (m x : ℝ) * m y *
      Real.cos (((a+t)-(b+u))*(v x-v y))) (by intro y; unfold Function.uncurry; fun_prop)]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [intervalIntegral.integral_const_mul]

/-- The triangle has Fourier transform bounded by 5/(1+d²). -/
lemma decay (d : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos ((t-u)*d)) ≤ 5/(1+d^2) := by
  let W := ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos ((t-u)*d)
  have trivial_bound (F : ℝ → ℝ) (h : ∀ t, |F t| ≤ 1) :
      |∫ t in (0:ℝ)..1, F t| ≤ 1 := by
    have h' := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (f := F) (C := 1) (fun t _ => by simpa using h t)
    simpa using h'
  have hW : W ≤ 1 := (le_abs_self _).trans (trivial_bound _ (fun _ =>
    trivial_bound _ (fun _ => Real.abs_cos_le_one _)))
  have hw : W =
      (∫ t in (0:ℝ)..1, Real.cos (t*d))^2 + (∫ t in (0:ℝ)..1, Real.sin (t*d))^2 := by
    simpa only [zero_add,sq] using window 0 0 d
  have hc : d * (∫ t in (0:ℝ)..1, Real.cos (t*d)) = Real.sin d := by
    simpa only [smul_eq_mul,zero_mul,one_mul,integral_cos,Real.sin_zero,sub_zero] using
      intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) Real.cos d
  have hs : d * (∫ t in (0:ℝ)..1, Real.sin (t*d)) = 1 - Real.cos d := by
    simpa only [smul_eq_mul,zero_mul,one_mul,integral_sin,Real.cos_zero] using
      intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) Real.sin d
  have hD : d^2 * W ≤ 4 := by
    rw [hw,mul_add,← mul_pow,← mul_pow,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq d,Real.neg_one_le_cos d]
  change W ≤ 5/(1+d^2)
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma central {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (a : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
      (∑ x ∈ s, (m x : ℝ) * Real.cos (((a+t)-(a+u)) * v x))^2 +
      (∑ x ∈ s, (m x : ℝ) * Real.sin (((a+t)-(a+u)) * v x))^2) ≤
    5 * (∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y / (1+(v x-v y)^2)) := by
  rw [expand_window, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp_rw [add_sub_add_left_eq_sub]
  refine (mul_le_mul_of_nonneg_left (decay (v x - v y))
    (show 0 ≤ (m x : ℝ) * m y by positivity)).trans_eq ?_
  ring

lemma horizontal {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ)
    (r : ℕ) (a : ℕ → ℝ) (good : ι → Prop) [DecidablePred good]
    (partner : ∀ x ∈ s, m x = 1 → ¬good x →
      ∃ y ∈ s, x ≠ y ∧ 1 ≤ m y ∧ v y = v x) :
    (r:ℝ)^2 * (2 * (∑ x ∈ s, (m x : ℝ)) - (s.filter good).card) ≤
    ∑ i ∈ range r, ∑ j ∈ range r, ∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y *
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a i+t)-(a j+u))*(v x-v y)) := by
  classical
  have hcount : ((s.filter good).card:ℝ) = ∑ x ∈ s, (if good x then (1:ℝ) else 0) := by
    rw [← sum_filter]; simp
  rw [reorder, hcount, mul_sum (a := 2), ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x hx => ?_
  simp_rw [← mul_sum]
  let G (y : ι) := (m x : ℝ) * m y *
    (∑ i ∈ range r, ∑ j ∈ range r,
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a i+t)-(a j+u))*(v x-v y)))
  have hpos (y : ι) (_ : y ∈ s) : 0 ≤ G y :=
    mul_nonneg (by positivity) (window_pos r a _)
  have gsame (y : ι) (hy : v y = v x) : G y = (m x:ℝ) * m y * (r:ℝ)^2 := by
    unfold G
    rw [hy,sub_self,window_zero]
  have hs : G x ≤ ∑ y ∈ s, G y := single_le_sum hpos hx
  rw [gsame x rfl] at hs
  by_cases gx : good x
  · rw [if_pos gx]
    apply le_trans _ hs
    rw [mul_comm _ ((r:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((m x:ℝ)-1)]) (by positivity)
  rw [if_neg gx,sub_zero]
  by_cases hm : m x = 1
  · obtain ⟨y,hy,hne,hm',hv⟩ := partner x hx hm gx
    have hsub : ({x,y} : Finset ι) ⊆ s := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hh : ∑ z ∈ ({x,y} : Finset ι), G z ≤ ∑ z ∈ s, G z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hpos z hz)
    rw [sum_pair hne,gsame x rfl,gsame y hv] at hh
    apply le_trans _ hh
    rw [hm]
    have hey : 1 ≤ (m y:ℝ) := by exact_mod_cast hm'
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hey (sq_nonneg (r:ℝ))]
  · apply le_trans _ hs
    rw [mul_comm _ ((r:ℝ)^2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rcases show m x = 0 ∨ 2 ≤ m x by omega with h|h
    · simp [h]
    · have hn : 2 ≤ (m x:ℝ) := by exact_mod_cast h
      nlinarith

lemma sparse_bound {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (a : ℕ → ℝ)
    (good : ι → Prop) [DecidablePred good]
    (partner : ∀ x ∈ s, m x = 1 → ¬good x →
      ∃ y ∈ s, x ≠ y ∧ 1 ≤ m y ∧ v y = v x)
    (r : ℕ) (C k : ℝ) (hk : 0 < k) (hr : 0 < (r:ℝ)) (hr' : k*C ≤ (r:ℝ))
    (E : ℕ → ℕ → ℝ)
    (hE : ∀ i j, E i j =
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
        (∑ x ∈ s, (m x : ℝ) * Real.cos (((a i+t)-(a j+u)) * v x))^2 +
        (∑ x ∈ s, (m x : ℝ) * Real.sin (((a i+t)-(a j+u)) * v x))^2)
    (h0 : ∀ i ∈ range r, E i i ≤ C * (∑ x ∈ s, (m x:ℝ)))
    (h1 : (∑ i ∈ range r, ∑ j ∈ (range r).erase i, E i j) ≤
      (r:ℝ)^2 * ((1 + 1/k) * (∑ x ∈ s, (m x:ℝ)))) :
    (k-2) * (∑ x ∈ s, (m x:ℝ)) ≤ k * ((s.filter good).card:ℝ) := by
  let W := ∑ x ∈ s, (m x:ℝ)
  have hw : 0 ≤ W := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hb : (∑ i ∈ range r, ∑ j ∈ range r, E i j) ≤
      (r:ℝ) * (C*W) + (r:ℝ)^2 * ((1+1/k)*W) := by
    calc
      _ = ∑ i ∈ range r, (E i i + ∑ j ∈ (range r).erase i, E i j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [add_comm, sum_erase_add _ _ hi]
      _ = (∑ i ∈ range r, E i i) + ∑ i ∈ range r, ∑ j ∈ (range r).erase i, E i j :=
        sum_add_distrib
      _ ≤ _ := add_le_add
        (show (∑ i ∈ range r, E i i) ≤ (r:ℝ) * (C * W) by
          simpa using (sum_le_sum h0 : (∑ i ∈ range r, E i i) ≤ ∑ _i ∈ range r, C * W)) h1
  simp_rw [hE, expand_window] at hb
  have ht := (horizontal s m v r a good partner).trans hb
  change (r:ℝ)^2 * (2*W - (s.filter good).card) ≤ _ at ht
  have hc : (r:ℝ)*C ≤ (r:ℝ)^2/k := by
    rw [le_div_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_left hr' hr.le]
  have hq := mul_le_mul_of_nonneg_right hc hw
  have hs : 2*W - (s.filter good).card ≤ (1+2/k)*W := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    refine ht.trans ?_
    calc
      _ = (r:ℝ)*C*W + (r:ℝ)^2*((1+1/k)*W) := by ring
      _ ≤ (r:ℝ)^2/k*W + (r:ℝ)^2*((1+1/k)*W) := by gcongr
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hs hk.le
  have heq : k * ((1 + 2/k) * W) = (k + 2)*W := by field_simp
  rw [heq] at hh
  change (k-2)*W ≤ k * ((s.filter good).card:ℝ)
  linarith

/-- A bounded local pair count at the inverse-logarithm scale, with
Lorentzian weight and multiplicities. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
      (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) →
      let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
      let v := fun z : ℂ => Real.log T * z.im
      (∑ z ∈ Z, ∑ w ∈ Z, (m z : ℝ) * m w / (1 + (v z - v w)^2))
        ≤ C * (N (DirichletCharacter.LFunction χ) T (2*T) : ℝ)

/-- A sparse averaged upper estimate on frequency triangles. The shifts can
depend on the character, requested size and tolerance, but are fixed before
letting the height grow. No pointwise estimates at individual shifts occur. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ ∃ a : ℕ → ℝ,
    ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
      (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) →
      let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
      let v := fun z : ℂ => Real.log T * z.im
      (∑ i ∈ range r, ∑ j ∈ (range r).erase i,
        ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
          (∑ z ∈ Z, (m z : ℝ) * Real.cos (((a i+t)-(a j+u)) * v z))^2 +
          (∑ z ∈ Z, (m z : ℝ) * Real.sin (((a i+t)-(a j+u)) * v z))^2)
        ≤ (r:ℝ)^2 * ((1+ε) * (N (DirichletCharacter.LFunction χ) T (2*T) : ℝ))

theorem simple_ratio (h0 : H1) (h1 : H2) (M : ℕ) [NeZero M]
    (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) (k : ℕ) (hk : 1 ≤ k) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (k - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        k * Ns (DirichletCharacter.LFunction χ) T (2 * T) := by
  classical
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let K := 2*(k:ℝ)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨C,hC,hzero⟩ := h0 M χ hχ
  obtain ⟨R,hR⟩ := exists_nat_gt (K*(5*C))
  obtain ⟨r,hrR,a,hshift⟩ := h1 M χ hχ (1/K) (by positivity) R
  have hr : K*(5*C) < (r:ℝ) := hR.trans_le (by exact_mod_cast hrR)
  have hr' : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) hr
  let f := DirichletCharacter.LFunction χ
  let m := analyticOrderNatAt f
  let v (T : ℝ) (z : ℂ) := Real.log T * z.im
  let E (T : ℝ) (Z : Finset ℂ) (i j : ℕ) :=
    ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
      (∑ z ∈ Z, (m z : ℝ) * Real.cos (((a i+t)-(a j+u)) * v T z))^2 +
      (∑ z ∈ Z, (m z : ℝ) * Real.sin (((a i+t)-(a j+u)) * v T z))^2
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop (0:ℝ), hzero, hshift] with T hT hcentral hupper
  let Z := (finite_window_LFunction χ hχ hT).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros f T (2*T) := Set.Finite.coe_toFinset _
  have hW : (∑ z ∈ Z, (m z : ℝ)) = (N f T (2*T) : ℝ) := by
    dsimp only [N, Complex.zeroCountOn, m]
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  let good (z : ℂ) := z.re = 1/2 ∧ analyticOrderAt f z = 1
  have hN : Ns f T (2*T) = (Z.filter good).card := by
    simp only [Ns, ← hZ, ← Set.ncard_coe_finset, Finset.coe_filter,Finset.mem_coe,good]
  have partner : ∀ z ∈ Z, m z = 1 → ¬good z →
      ∃ w ∈ Z, z ≠ w ∧ 1 ≤ m w ∧ v T w = v T z := by
    intro z hz em hg
    have hz' : z ∈ nontrivialZeros f T (2*T) := by rwa [← hZ]
    have hv := reflected χ hχ hz'
    refine ⟨starRingEnd ℂ (1-z),?_,?_,?_,?_⟩
    · exact Finset.mem_coe.mp (hZ.symm ▸ hv)
    · intro he
      apply hg
      have hr := congrArg Complex.re he
      simp only [Complex.conj_re,Complex.sub_re,Complex.one_re] at hr
      exact ⟨by linarith,(toNat_eq_one_iff _).mp em⟩
    · apply one_le_mult_LFunction χ hχ hv.1
      intro he
      have hr := hv.2.2.1
      rw [he,Complex.one_re] at hr
      exact (lt_irrefl _ hr)
    · simp [v]
  have hlo (i : ℕ) (_ : i ∈ range r) : E T Z i i ≤ (5*C) * (∑ z ∈ Z, (m z : ℝ)) := by
    rw [hW,mul_assoc]
    exact (central Z m (v T) (a i)).trans (mul_le_mul_of_nonneg_left (hcentral Z hZ) (by norm_num))
  have hhi : (∑ i ∈ range r, ∑ j ∈ (range r).erase i, E T Z i j) ≤
      (r:ℝ)^2 * ((1+1/K) * (∑ z ∈ Z, (m z : ℝ))) := by
    rw [hW]
    exact hupper Z hZ
  have he := sparse_bound Z m (v T) a good partner r (5*C) K hK hr' hr.le (E T Z)
    (fun _ _ => rfl) hlo hhi
  rw [hW, ← hN] at he
  have ht : ((k:ℝ)-1) * (N f T (2*T) : ℝ) ≤ (k:ℝ) * (Ns f T (2*T):ℝ) := by
    unfold K at he
    linarith
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk] at ht
  exact_mod_cast ht

-- Asymptotic conversion adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/11f3af44b6a934401f9f7b1f4e3e6fb67fa9e6c4/proofs/DirichletCharacter.simple_prop_one_hundred.R1.H2.R1.H1.lean
open Asymptotics
namespace OMAdirH1

lemma frac_le (k a b : ℕ) (hk : 1 ≤ k) (h : (k - 1) * a ≤ k * b) :
    ((a : ℝ) - b) / a ≤ 1 / k := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp only [Nat.cast_zero, zero_sub, div_zero]; positivity
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : ((k - 1 : ℕ) : ℝ) * a ≤ k * b := by exact_mod_cast h
  rw [Nat.cast_sub hk, Nat.cast_one] at hr
  rw [div_le_div_iff₀ ha' hk']
  nlinarith

lemma bound (a b : ℕ) : (1 - max 0 (((a : ℝ) - b) / a)) * a ≤ b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rcases le_total (((a : ℝ) - b) / a) 0 with h | h
  · rw [max_eq_left h]
    rw [div_nonpos_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  · rw [max_eq_right h]
    have : (1 - ((a : ℝ) - b) / a) * a = b := by field_simp; ring
    rw [this]

end OMAdirH1

/-- The exact asymptotic conclusion of the parent problem under the two
frequency estimates alone. -/
theorem simple_critical (h0 : H1) (h1 : H2) (M : ℕ) [NeZero M]
    (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧ ∀ T > 0,
      (1 - o T) * N (DirichletCharacter.LFunction χ) T (2*T) ≤
        Ns (DirichletCharacter.LFunction χ) T (2*T) := by
  refine ⟨fun T => max 0 (((N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)
      - (Ns (DirichletCharacter.LFunction χ) T (2 * T) : ℝ))
      / (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)), ?_, fun T _ => OMAdirH1.bound _ _⟩
  show _ =o[atTop] (fun _ => (1 : ℝ))
  rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk0
    omega
  have h1k : 1 / (k : ℝ) < δ := by
    rw [div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hδ] at hk
    linarith
  obtain ⟨T₀, hT₀⟩ := simple_ratio h0 h1 M χ hχ k hk1
  refine ⟨T₀, fun T hT => ?_⟩
  have hf := OMAdirH1.frac_le k _ _ hk1 (hT₀ T hT)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
  exact max_lt hδ (by linarith)

theorem main : H1 → H2 → type_of% @DirichletCharacter.simple_prop_one_hundred := by
  intro h0 h1 M _ χ hχ
  exact simple_critical h0 h1 M χ hχ

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R3
