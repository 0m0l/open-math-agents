import Mathlib

/-!
# Best approximation factor for pairwise maximin share (PMMS) allocations

Source: https://lefttosolve.com/cs/p/g-pmms-approximation-constant
References: https://arxiv.org/abs/2612.33791 (the constant is at least 4/5),
https://arxiv.org/abs/2612.06515 (the constant is at most (√79 - 5)/4 ≈ 0.97205)

`n` agents share `m` indivisible goods and have nonnegative additive valuations.  A complete
allocation, with bundles `A 1, ..., A n`, is `α`-PMMS if, for every pair of agents `i ≠ j`, agent `i`
values her bundle at least at `α` times the best minimum value that she can get by splitting
`A i ∪ A j` into two parts (possibly empty).  Let `alphaPMMS` be the largest `α` such that every
instance has a complete `α`-PMMS allocation.

The source asks for this constant to within 0.01 and accepts as an answer a proof that it is greater
than 4/5 or that it is less than (√79 - 5)/4.  `main` states the second bound.  Its negation says that
`alphaPMMS ≥ (√79 - 5)/4`, which is greater than 4/5.  A proof of `main` and a proof of its negation
are therefore both answers.  The disjunction of the two bounds is not used as the statement, because
4/5 < (√79 - 5)/4 makes it true for every real number.
-/

namespace OMA.S_g_pmms_approximation_constant

/-- The goods that the complete allocation `a` gives to agent `j`; `a g` is the owner of `g`. -/
def bundle {n m : ℕ} (a : Fin m → Fin n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => a g = j

/-- The maximin share of the set `B` for two parts and the additive valuation `w`: the maximum over
all splits of `B` into `T` and `B \ T` of the smaller of the two values. -/
noncomputable def pairShare {m : ℕ} (w : Fin m → ℝ) (B : Finset (Fin m)) : ℝ :=
  B.powerset.sup' (Finset.powerset_nonempty B) fun T => min (∑ g ∈ T, w g) (∑ g ∈ B \ T, w g)

/-- The complete allocation `a` is `α`-PMMS for the additive valuations `v`. -/
def IsPMMS {n m : ℕ} (α : ℝ) (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    α * pairShare (v i) (bundle a i ∪ bundle a j) ≤ ∑ g ∈ bundle a i, v i g

/-- Every instance has a complete `α`-PMMS allocation. -/
def Guaranteed (α : ℝ) : Prop :=
  ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 ≤ v i g) →
    ∃ a : Fin m → Fin n, IsPMMS α v a

/-- The largest factor that can be guaranteed in every instance. -/
noncomputable def alphaPMMS : ℝ := sSup {α : ℝ | Guaranteed α}

/-- The universal PMMS constant is less than `(√79 - 5) / 4`. -/
theorem main : alphaPMMS < (Real.sqrt 79 - 5) / 4 := by
  sorry

end OMA.S_g_pmms_approximation_constant
