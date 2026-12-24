import Mathlib

/-!
# Wiener-Ikehara Theorem and Signal Processing

Source: https://mathoverflow.net/questions/245739
Credit: @pankajarm

What is stated: the question quotes the trigonometric lemma behind the Montgomery-Vaughan proof of
the Wiener-Ikehara theorem and asks how such a construction is achieved. `main` is the existence
statement of that lemma (a proof has to carry out a construction): for every eps > 0 there are a
band limit T > 0 and two integrable real functions lo, hi on the line whose Fourier transforms
vanish outside (-T, T), with lo below and hi above the one-sided exponential at every point, and
1 - eps < integral of lo < integral of hi < 1 + eps.

Reading choices:
* The one-sided exponential. The question writes e^(-x) times the indicator of the negative reals.
  Read literally that function is at least 1 on a half-line, so no integrable function lies above
  it and its mass is not 1; the sign is a slip. The function of mass 1 used in the Wiener-Ikehara
  argument is e^(-x) on the positive half-line and 0 on the negative one; the other possible
  repair is its reflection e^(x) on the negative half-line. `main` proves the lemma for both:
  the second conjunct is the first with the target reflected in the origin.
* The value at the origin, where the target jumps, is not fixed by the question. `oneSidedExp c`
  takes the value c there. The minorant is required to stay below the target with value 0 at the
  origin and the majorant above the target with value 1 at the origin. This is the most demanding
  choice and implies the inequalities for any value in [0, 1] at the origin.
* T is found depending on eps, as in the question, where T is not prescribed in advance. Because
  T is existential, the normalisation of the Fourier transform (Mathlib uses the kernel
  e^(-2 pi i x t)) plays no role. We also record T > 0.
* L^1 means `Integrable` for Lebesgue measure; the Fourier transform is taken of the function
  viewed as complex-valued; inequalities are pointwise at every real x.

Asks left out: the informal closing question (why the proof resembles signal processing) and the
Wiener-Ikehara theorem itself, which the question only recalls as background.
-/

namespace OMA.S_mo_245739

open MeasureTheory FourierTransform

/-- `e^(-x)` for `x > 0`, `0` for `x < 0`, and the chosen value `c` at `x = 0`. -/
noncomputable def oneSidedExp (c x : ℝ) : ℝ :=
  if x < 0 then 0 else if x = 0 then c else Real.exp (-x)

/-- `f` is integrable and its Fourier transform vanishes at every frequency `t` with `T ≤ |t|`. -/
def BandLimitedL1 (T : ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ ∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => (f x : ℂ)) t = 0

/-- There are band-limited integrable `lo ≤ below` and `hi ≥ above` whose integrals lie strictly
between `1 - ε` and `1 + ε`, in increasing order. -/
def HasBandLimitedSandwich (below above : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ lo hi : ℝ → ℝ,
    BandLimitedL1 T lo ∧ BandLimitedL1 T hi ∧
    (∀ x : ℝ, lo x ≤ below x) ∧ (∀ x : ℝ, above x ≤ hi x) ∧
    1 - ε < ∫ x, lo x ∧ (∫ x, lo x) < ∫ x, hi x ∧ (∫ x, hi x) < 1 + ε

theorem main : ∀ ε : ℝ, 0 < ε →
    HasBandLimitedSandwich (oneSidedExp 0) (oneSidedExp 1) ε ∧
    HasBandLimitedSandwich (fun x => oneSidedExp 0 (-x)) (fun x => oneSidedExp 1 (-x)) ε := by sorry

end OMA.S_mo_245739
