import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2

/-!
# Galois fields that are neither totally real nor CM: reflection and the real segment

`ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R2.H2` asks for non-vanishing of every Dedekind zeta
continuation `Z` of a Galois number field that is neither totally real nor CM on the strip
`1 / 2 < re s ≤ 31 / 32`.

The Dirichlet coefficients of `dedekindZeta K` are natural numbers, so
`star (dedekindZeta K (star s)) = dedekindZeta K s` on `re s > 1`.  The function
`s ↦ star (Z (star s))` is again holomorphic on `ℂ \ {1}`, and the identity theorem on the
connected open set `ℂ \ {1}` gives the Schwarz reflection `star (Z (star s)) = Z s` for all
`s ≠ 1`.  This is proved here, so zeros below the real axis are reflected to zeros above it.
The remaining strip splits into two genuinely different problems:

* `H1`: no real zero `σ ∈ (1/2, 31/32]` (the exceptional / Siegel-zero question);
* `H2`: no zero in the open upper half-strip `1/2 < re s ≤ 31/32`, `im s > 0`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1

open NumberField

private lemma differentiableOn_star_comp_star {Z : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z {1}ᶜ) :
    DifferentiableOn ℂ (fun s : ℂ => star (Z (star s))) {1}ᶜ := by
  intro s₀ hs₀
  have hs₀_ne : s₀ ≠ 1 := hs₀
  have hstar_ne : star s₀ ≠ (1 : ℂ) := by
    intro h
    apply hs₀_ne
    have h' := congrArg star h
    rw [star_star, star_one] at h'
    exact h'
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_iff.mpr isClosed_singleton
  have hdiff : DifferentiableAt ℂ Z (star s₀) := hZ.differentiableAt (hopen.mem_nhds hstar_ne)
  have ho : (fun w : ℂ => Z w - Z (star s₀) - (w - star s₀) • deriv Z (star s₀)) =o[nhds (star s₀)]
      (fun w : ℂ => w - star s₀) :=
    hasDerivAt_iff_isLittleO.mp hdiff.hasDerivAt
  have hcomp := ho.comp_tendsto (continuous_star.tendsto s₀)
  have hderiv : HasDerivAt (fun s : ℂ => star (Z (star s))) (star (deriv Z (star s₀))) s₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    rw [Asymptotics.isLittleO_iff] at hcomp
    intro c hc
    filter_upwards [hcomp hc] with s hs
    have hlhs :
        star (Z (star s)) - star (Z (star s₀)) - (s - s₀) • star (deriv Z (star s₀)) =
        star (Z (star s) - Z (star s₀) - (star s - star s₀) • deriv Z (star s₀)) := by
      simp only [smul_eq_mul, star_sub, star_mul', star_star]
    have hrhs : star s - star s₀ = star (s - s₀) := (star_sub s s₀).symm
    rw [hlhs, norm_star]
    dsimp only [Function.comp_apply] at hs
    conv_rhs at hs => rw [hrhs, norm_star]
    exact hs
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma star_dedekindZeta_star (K : Type) [Field K] [NumberField K] (s : ℂ) :
    star (NumberField.dedekindZeta K (star s)) = NumberField.dedekindZeta K s := by
  unfold NumberField.dedekindZeta LSeries
  rw [Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [← Complex.star_def]
  unfold LSeries.term
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn, star_zero]
  · rw [if_neg hn, if_neg hn, star_div₀, star_natCast]
    congr 1
    have harg : (n : ℂ).arg ≠ Real.pi := by
      have h0 : (n : ℂ).arg = 0 := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm]
        exact Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)
      rw [h0]
      exact Real.pi_ne_zero.symm
    simp_rw [Complex.star_def]
    rw [Complex.cpow_conj (n : ℂ) s harg, map_natCast, Complex.conj_conj]

/-- Schwarz reflection for every Dedekind zeta continuation, away from the pole. -/
private lemma reflection (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ)
    (hZ : ERH.IsDedekindZeta K Z) (s : ℂ) (hs : s ≠ 1) : star (Z (star s)) = Z s := by
  let G : ℂ → ℂ := fun z => star (Z (star z))
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_iff.mpr isClosed_singleton
  have hG : DifferentiableOn ℂ G {1}ᶜ := differentiableOn_star_comp_star hZ.1
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have heq : Set.EqOn G Z {1}ᶜ := by
    apply (hG.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
      (hZ.1.analyticOnNhd hopen) hpre h2_mem
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hre : 1 < (star z).re := by
      rw [Complex.star_def, Complex.conj_re]
      exact hz
    dsimp only [G]
    rw [hZ.2 (star z) hre, star_dedekindZeta_star K z, hZ.2 z hz]
  exact heq hs

/-- No real zero in `(1/2, 31/32]` for Galois fields that are neither totally real nor CM. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
      ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 31 / 32 → Z (σ : ℂ) ≠ 0

/-- No zero in the open upper half-strip for Galois fields that are neither totally real nor CM. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 31 / 32 → 0 < s.im → Z s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2.H2 := by
  intro hreal hupper K _ _ _ hK Z hZ s hlo hhi
  rcases lt_trichotomy s.im 0 with him | him | him
  · have hs1 : s ≠ 1 := by
      intro hs
      rw [hs, Complex.one_re] at hhi
      linarith
    have hre' : 1 / 2 < (star s).re := by
      rw [Complex.star_def, Complex.conj_re]
      exact hlo
    have hle' : (star s).re ≤ 31 / 32 := by
      rw [Complex.star_def, Complex.conj_re]
      exact hhi
    have him' : 0 < (star s).im := by
      rw [Complex.star_def, Complex.conj_im]
      linarith
    have hne : Z (star s) ≠ 0 := hupper K hK Z hZ (star s) hre' hle' him'
    intro h0
    apply hne
    have hsym := reflection K Z hZ s hs1
    rw [h0] at hsym
    have hst := congrArg star hsym
    rw [star_star, star_zero] at hst
    exact hst
  · have hs : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hs]
    exact hreal K hK Z hZ s.re hlo hhi
  · exact hupper K hK Z hZ s hlo hhi him

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1
