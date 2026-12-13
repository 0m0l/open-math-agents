import Mathlib

/-!
# MathOverflow Question 507826: Toeplitz arrays and unique ergodicity

Let $G = \mathbb{Z}$ act on $A^G = \{0, 1\}^{\mathbb{Z}}$ by the shift
$(s_g x)(h) = x(h + g)$. A point $x \in \{0, 1\}^{\mathbb{Z}}$ is regularly
recurrent if for every open neighborhood $U$ of $x$ there is a finite-index
subgroup $H \le \mathbb{Z}$ such that $s_h(x) \in U$ for all $h \in H$.
A subshift is regularly recurrent if it is the orbit closure of a regularly
recurrent point.

The question cites an argument concluding that every regularly recurrent
system is uniquely ergodic (as an almost one-to-one extension of a uniquely
ergodic odometer), while noting Williams' counterexamples of non-uniquely
ergodic Toeplitz subshifts in $\{0, 1\}^{\mathbb{Z}}$.

We formalize the claim that every regularly recurrent subshift over
$\{0, 1\}^{\mathbb{Z}}$ is uniquely ergodic.

Not stated here: the characterization of regularly recurrent subshifts as
almost one-to-one extensions of odometers.
-/

namespace OMA.S_mo_507826

open MeasureTheory

/-- Shift action of `ℤ` on `{0, 1}^ℤ`: `(shift g x) h = x (h + g)`. -/
def shift (g : ℤ) (x : ℤ → Bool) : ℤ → Bool :=
  fun h => x (h + g)

/-- A point `x ∈ {0, 1}^ℤ` is regularly recurrent if for every open
neighborhood `U` of `x`, there is a finite-index subgroup `H ≤ ℤ` whose shifts
keep `x` inside `U`. -/
def IsRegularlyRecurrent (x : ℤ → Bool) : Prop :=
  ∀ U : Set (ℤ → Bool), IsOpen U → x ∈ U →
    ∃ H : AddSubgroup ℤ, H.FiniteIndex ∧ ∀ h ∈ H, shift h x ∈ U

/--
Claim from MathOverflow Question 507826: every regularly recurrent subshift in
`{0, 1}^ℤ` (orbit closure of a regularly recurrent point) is uniquely ergodic,
i.e. admits a unique shift-invariant Borel probability measure supported on it.
-/
theorem main :
    ∀ x : ℤ → Bool, IsRegularlyRecurrent x →
      ∃! μ : Measure (ℤ → Bool), IsProbabilityMeasure μ ∧
        μ (closure (Set.range fun g : ℤ => shift g x))ᶜ = 0 ∧
        ∀ g : ℤ, MeasurePreserving (shift g) μ μ := by
  sorry

end OMA.S_mo_507826
