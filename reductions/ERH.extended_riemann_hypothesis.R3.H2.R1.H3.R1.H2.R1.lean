import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Schwarz Reflection Symmetry & Upper Half-Strip Zero-Freeness for Dedekind Zeta Functions (`3/4 < Re s ≤ 31/32`)

`ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R1.H2` asks that for every number field `K` and
every Dedekind zeta continuation `Z : ℂ → ℂ` (`ERH.IsDedekindZeta K Z`), `Z s ≠ 0` throughout
the vertical strip `3 / 4 < s.re ≤ 31 / 32`.

Because `NumberField.dedekindZeta K` has natural-number Dirichlet coefficients, it satisfies
`star (dedekindZeta K (star s)) = dedekindZeta K s`. By Schwarz reflection and the identity
theorem on the connected open domain `ℂ \ {1}`, every continuation `Z` with `ERH.IsDedekindZeta K Z`
satisfies `star (Z (star s)) = Z s` for all `s ≠ 1`, halving the strip to `0 ≤ s.im`:
* `H1`: **Schwarz Reflection on `ℂ \ {1}`**: for every number field `K` and `Z` satisfying
  `ERH.IsDedekindZeta K Z`, `∀ s : ℂ, s ≠ 1 → star (Z (star s)) = Z s`.
* `H2`: **Upper Half-Strip Zero-Freeness**: non-vanishing of `Z` on the upper half-strip
  `3 / 4 < s.re ∧ s.re ≤ 31 / 32 ∧ 0 ≤ s.im`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1

/-- Schwarz reflection symmetry on `ℂ \ {1}` for Dedekind zeta continuations: any `Z : ℂ → ℂ`
holomorphic away from `1` and matching `NumberField.dedekindZeta K` on `1 < s.re` satisfies
`star (Z (star s)) = Z s` for all `s ≠ 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, s ≠ 1 → star (Z (star s)) = Z s

/-- Upper half-strip zero-freeness for Dedekind zeta continuations on
`{s : ℂ | 3 / 4 < s.re ∧ s.re ≤ 31 / 32 ∧ 0 ≤ s.im}`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 3 / 4 < s.re → s.re ≤ 31 / 32 → 0 ≤ s.im → Z s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 K _ _ Z hZ s hre hle
  rcases le_total 0 s.im with him | him
  · exact h2 K Z hZ s hre hle him
  · have hs1 : s ≠ 1 := by
      intro hs
      rw [hs, Complex.one_re] at hle
      linarith
    have hre' : 3 / 4 < (star s).re := by
      rw [Complex.star_def, Complex.conj_re]
      exact hre
    have hle' : (star s).re ≤ 31 / 32 := by
      rw [Complex.star_def, Complex.conj_re]
      exact hle
    have him' : 0 ≤ (star s).im := by
      rw [Complex.star_def, Complex.conj_im]
      linarith
    have hne : Z (star s) ≠ 0 := h2 K Z hZ (star s) hre' hle' him'
    intro h0
    apply hne
    have hsym := h1 K Z hZ s hs1
    rw [h0] at hsym
    have hst := congrArg star hsym
    rw [star_star, star_zero] at hst
    exact hst

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1
