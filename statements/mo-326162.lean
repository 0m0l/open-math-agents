import Mathlib

/-!
# Injection of Besov spaces in $L^p$

Source: https://mathoverflow.net/questions/326162
Asked by Bazin.

For each dimension and each finite exponent p at least 2, every element of
the inhomogeneous Besov space B^0_{p,2} on Euclidean space has an L^p
representative, with its L^p norm bounded by a constant times its Besov norm.

The question writes p ≥ 2, and the answer at https://mathoverflow.net/a/326229
gives the range 2 ≤ p < ∞ for this inclusion. The notation B^0_{p,2} and
the answer's dyadic decomposition specify the inhomogeneous convention.
We use a smooth radial cutoff χ equal to 1 on the unit ball and vanishing
outside the radius-2 ball. The symbols are χ and the differences between
successive dilates of χ. The question's R^n and L^p use Euclidean space
with Lebesgue measure. We use complex scalars, as in Mathlib's Fourier
transform of tempered distributions. Equality with the distribution induced
by an L^p class specifies the natural inclusion. The Besov norm is the
square root of the sum of the squared L^p norms of the blocks.

Not stated here: the reverse inclusion at p = 2, mentioned parenthetically.
The theorem states the continuous injection named in the title.

Numerical controls used inverse discrete Fourier transforms in dimension 1
for a low-frequency bump and for four separated frequency bumps. The six
blocks reconstructed each input to within 2e-16 in maximum pointwise error.
At p = 2 and 4, the L^p norm divided by the Besov norm was 1 for the single
bump and approximately 1.1013 and 1.2730 for the separated bumps.
-/

namespace OMA.S_mo_326162

open MeasureTheory
open scoped ENNReal

abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev LebesgueLp (n : ℕ) (p : ℝ≥0∞) :=
  Lp ℂ p (volume : Measure (Domain n))

def cutoff (n : ℕ) : ContDiffBump (0 : Domain n) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def dyadicSymbol (n : ℕ) : ℕ → Domain n → ℂ
  | 0, ξ => Complex.ofReal (cutoff n ξ)
  | j + 1, ξ =>
    Complex.ofReal
      (cutoff n (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - cutoff n (((2 : ℝ) ^ j)⁻¹ • ξ))

noncomputable def dyadicBlock {n : ℕ} (j : ℕ)
    (u : TemperedDistribution (Domain n) ℂ) : TemperedDistribution (Domain n) ℂ :=
  TemperedDistribution.fourierMultiplierCLM ℂ (dyadicSymbol n j) u

def HasBesovBlocks {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TemperedDistribution (Domain n) ℂ) (blocks : ℕ → LebesgueLp n p) : Prop :=
  (∀ j, Lp.toTemperedDistribution (blocks j) = dyadicBlock j u) ∧
    Summable (fun j => ‖blocks j‖ ^ 2)

theorem main :
    ∀ (n : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p), p < ⊤ →
      letI : Fact (1 ≤ p) := ⟨le_trans (by norm_num) hp⟩
      ∃ C : ℝ, 0 < C ∧
        ∀ (u : TemperedDistribution (Domain n) ℂ) (blocks : ℕ → LebesgueLp n p),
          HasBesovBlocks u blocks →
            ∃ f : LebesgueLp n p,
                Lp.toTemperedDistribution f = u ∧
                ‖f‖ ≤ C * Real.sqrt (∑' j, ‖blocks j‖ ^ 2) := by
  sorry

end OMA.S_mo_326162

