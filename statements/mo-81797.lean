import Mathlib

/-!
# Distribution of the computable numbers on the real number line

Source: https://mathoverflow.net/questions/81797
Question by JON. Lean formalization by @sturdy4days.

The source asks what happens to a histogram with one height fixed, suggests
a roughly normal shape, and asks for any nontrivial language with a known
limiting shape. We answer both questions, distinguishing optimal plain
description languages from general universal languages. The existing MO
answers and comments discuss loss of mass under total-mass normalization.
Here we consider local heights, where that observation alone does not
exclude the proposed shape.

Conventions for the open-ended question
* A machine takes a binary program and precision k, returning (when defined)
  a natural numerator with denominator 2^k, with error at most 2^(-k).
  We use all such approximations to define the positive real described.
  Universal means any such machine has a computable translator of programs.
* Code p is the bit string after the leading 1 in the binary expansion of
  p+1. Hence increasing p sorts words by length, then lexicographically.
  Optimality is the standard additive bound on plain description length,
  expressed equivalently as a multiplicative bound on p+1 (changing the
  constant by a factor of two covers rounding to whole bits).
* We take the first n codes, removing undefined values and repetitions.
  Thus each distinct real appears just at its shortest code, with lexicographic
  tie breaking. Increasing the cutoff lists all initial samples in that order,
  possibly repeating a sample, since each new program adds at most one value.
* The equal bins [j/q,(j+1)/q) start at zero and shrink as q tends to infinity.
  For the proposed normal-like shape we ask even for a continuous positive
  profile with locally uniform convergence after any positive rescaling.
  In fact on [1,2) the ratio obstruction Peaks applies independently of scale.
  For the example language we pin the height at 1/2 to one, obtaining uniform
  convergence over all bins to the density of the uniform law on (0,1).
-/

namespace OMA.S_mo_81797

open Filter

abbrev Machine := ℕ × ℕ →. ℕ

def Universal (U : Machine) : Prop :=
  Partrec U ∧ ∀ V : Machine, Partrec V →
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ p k, U (f p, k) = V (p, k)

def Denotes (M : Machine) (p : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ ∀ k : ℕ, ∃ a : ℕ, a ∈ M (p, k) ∧ |(a : ℝ) - 2 ^ k * x| ≤ 1

noncomputable def sample (M : Machine) (n : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range n).biUnion fun p =>
    if h : ∃ x, Denotes M p x then {h.choose} else ∅

noncomputable def bin (s : Finset ℝ) (q j : ℕ) : Finset ℝ :=
  s.filter fun x => (j : ℝ) ≤ q*x ∧ q*x < (j : ℝ)+1

def Flat (M : Machine) : Prop :=
  ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      0 < (bin (sample M n) (q n) (q n / 2)).card ∧
      ∀ j, |((bin (sample M n) (q n) j).card : ℝ) /
        (bin (sample M n) (q n) (q n / 2)).card - (if j < q n then 1 else 0)| < ε

def Optimal (M : Machine) : Prop :=
  Universal M ∧ ∀ V : Machine, Partrec V →
    ∃ c : ℕ, 0 < c ∧ ∀ p x, Denotes V p x →
      ∃ r < c * (p + 1), Denotes M r x

def Peaks (M : Machine) : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, ∀ n q : ℕ, N ≤ n → N ≤ q →
    ∃ i ∈ Finset.Ico q (2*q), ∃ j ∈ Finset.Ico q (2*q),
      A * (bin (sample M n) q i).card < (bin (sample M n) q j).card

def Smooth (M : Machine) : Prop :=
  ∃ (q : ℕ → ℕ) (s : ℕ → ℝ) (f : ℝ → ℝ), Tendsto q atTop atTop ∧
    (∀ n, 0 < s n) ∧ ContinuousOn f (Set.Ioi 0) ∧ (∀ x, 0 < x → 0 < f x) ∧
    ∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ j : ℕ, (j : ℝ) / q n ∈ Set.Icc a b →
        |s n * (bin (sample M n) (q n) j).card - f ((j : ℝ) / q n)| < ε

theorem main :
    (∀ M : Machine, Optimal M → Peaks M ∧ ¬ Smooth M) ∧
    ∃ M : Machine, Universal M ∧ Flat M := by
  sorry

end OMA.S_mo_81797
