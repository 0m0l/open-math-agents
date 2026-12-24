import Mathlib

/-!
# Random cyclic supports for autocorrelation

Zhang and Zhang, https://arxiv.org/abs/2611.40405.
We index grid sizes by N = n + 2 so that every grid is finite and N ranges over
all integers at least two. Each subset of the chosen size has equal probability.
-/

namespace OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half

open Filter

abbrev Grid (n : ℕ) := ZMod (n + 2)

/-- The signal vanishes outside T. It may also vanish at some points of T. -/
def supported {n : ℕ} (T : Finset (Grid n)) (x : Grid n → ℝ) : Prop :=
  ∀ i, i ∉ T → x i = 0

/-- Circular autocorrelation at lag v. -/
noncomputable def autocorr (n : ℕ) (x : Grid n → ℝ) (v : Grid n) : ℝ :=
  ∑ i, x i * x (i - v)

/-- Autocorrelation is polynomial. Differentiating its restriction to the signal
subspace amounts to applying the ambient derivative to directions supported on T.
We require a trivial kernel on this subspace at one supported signal. -/
def nonsingular {n : ℕ} (T : Finset (Grid n)) : Prop :=
  ∃ x : Grid n → ℝ, supported T x ∧
    ∀ h : Grid n → ℝ, supported T h → fderiv ℝ (autocorr n) x h = 0 → h = 0

def family (n t : ℕ) : Finset (Finset (Grid n)) :=
  Finset.powersetCard t Finset.univ

noncomputable def goodCount (n t : ℕ) : ℕ := by
  classical
  exact ((family n t).filter nonsingular).card

noncomputable def probability (n t : ℕ) : ℝ :=
  (goodCount n t : ℝ) / (Nat.choose (n + 2) t : ℝ)

-- Auxiliary finite tests for the reduction. The conjecture itself uses only probability.

/-- Reflection about a pairs no two distinct points of T. -/
def anchor {n : ℕ} (T : Finset (Grid n)) : Prop :=
  ∃ a ∈ T, ∀ j ∈ T, a + a - j ∈ T → a + a - j = j

/-- At one integral signal, integer combinations of the Jacobian rows recover
each coordinate on T up to a nonzero integer factor. The weights and factor
may depend on the coordinate. -/
def certificate {n : ℕ} (T : Finset (Grid n)) : Prop :=
  ∃ x : Grid n → ℤ, (∀ i, i ∉ T → x i = 0) ∧
    ∀ i ∈ T, ∃ (w : Grid n → ℤ) (c : ℤ), c ≠ 0 ∧
      ∀ j ∈ T, (∑ v, w v * (x (j - v) + x (j + v))) = if i = j then c else 0

/-- Supports missed by both finite tests. The reduction needs only an upper bound. -/
noncomputable def failures (n t : ℕ) : ℕ := by
  classical
  exact ((family n t).filter (fun T => ¬ anchor T ∧ ¬ certificate T)).card

/-- For every admissible size sequence, the probability of nonsingularity tends to one. -/
theorem main : ∀ t : ℕ → ℕ, (∀ N ≥ 2, 1 ≤ t N ∧ t N ≤ N / 2 + 1) →
    Tendsto (fun n => probability n (t (n + 2))) atTop (nhds 1) := by
  sorry

end OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half
