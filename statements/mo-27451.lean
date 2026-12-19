import Mathlib

/-!
# Inferring individual protein fold changes from shared peptide ratios

Source: https://mathoverflow.net/questions/27451
Credit: @dr-jun

Dost et al. (2012), doi:10.1089/cmb.2009.0267, model the shared-peptide
observations by linear constraints. Here we test an individual fold change
even when the underlying abundance vector is underdetermined.

In the source's noiseless ratio-of-sums model, determine which individual
fold changes the observations permit. Denominators of observed ratios must
be positive. Absolute abundances lie in [0,1], and a component fold change
is evaluated only where its own denominator is positive.

For each proposed value, equality, a smaller value, and a larger value
are decided by feasibility of three ordinary closed linear systems.
The equality test together with failure of the two strict alternatives
certifies that the proposed fold change is uniquely determined.
-/

namespace OMA.S_mo_27451

def total {n : ℕ} (pool : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ p ∈ pool, x p

def Fits {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (x y : Fin n → ℝ) : Prop :=
  (∀ p, x p ∈ Set.Icc 0 1 ∧ y p ∈ Set.Icc 0 1) ∧
  ∀ i, 0 < total (P i) y ∧ total (P i) x / total (P i) y = r i

def Relation (s : Ordering) (v c : ℝ) : Prop :=
  match s with
  | .lt => v < c
  | .eq => v = c
  | .gt => c < v

def UnitTest (s : Ordering) (contrast : ℝ) : Prop :=
  match s with
  | .lt => contrast ≤ -1
  | .eq => contrast = 0
  | .gt => 1 ≤ contrast

/-- A feasibility problem in 2n nonnegative variables. All constraints
are weak linear inequalities or equalities with known coefficients. -/
def LinearTest {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (j : Fin n) (c : ℝ) (s : Ordering) : Prop :=
  ∃ X Y : Fin n → ℝ, (∀ p, 0 ≤ X p ∧ 0 ≤ Y p) ∧ 1 ≤ Y j ∧
    (∀ i, 1 ≤ total (P i) Y ∧ total (P i) X = r i * total (P i) Y) ∧
    UnitTest s (X j - c * Y j)

theorem main : ∀ {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (j : Fin n) (c : ℝ),
    (∀ s, (∃ x y, Fits P r x y ∧ 0 < y j ∧ Relation s (x j / y j) c) ↔
      LinearTest P r j c s) ∧
    ((∃ x y, Fits P r x y ∧ 0 < y j) ∧
      (∀ x y, Fits P r x y → 0 < y j → x j / y j = c) ↔
      LinearTest P r j c .eq ∧ ¬ LinearTest P r j c .lt ∧ ¬ LinearTest P r j c .gt) := by
  sorry

end OMA.S_mo_27451
