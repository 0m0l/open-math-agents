import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R1.H1.R1.H1`

We prove Schwarz reflection symmetry on `ℂ \ {1}` for every Dedekind zeta continuation `Z`:
1. If `Z` is holomorphic on `{1}ᶜ`, then `G s := star (Z (star s))` is holomorphic on `{1}ᶜ`
   (since `s ≠ 1 → star s ≠ 1` and `G` has complex derivative `star (deriv Z (star s₀))` at `s₀`).
2. Since `NumberField.dedekindZeta K` is an `LSeries` with natural-number coefficients,
   `Complex.conj_tsum` and `Complex.cpow_conj` yield `star (dedekindZeta K (star s)) = dedekindZeta K s`.
3. On the open right half-plane `Re s > 1` (a neighborhood of `2 : ℂ` inside `{1}ᶜ`), `G` agrees
   with `Z`. Because `{1}ᶜ` is open and preconnected in `ℂ`, the identity theorem gives `G s = Z s`
   for every `s ≠ 1`.
-/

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

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro K _ _ Z hZ s hs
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
