import Mathlib

/-!
# Are random sparse crystal supports locally determined by their diffraction pattern?

Source: Zhang and Zhang (2026)
Problem page: https://lefttosolve.com/chemistry/p/sparse-crystal-random-supports-locally-stable-up-to-half
Credit: @nlhoahiep

Let `N ≥ 2` and `R_N = ⌊N/2⌋ + 1`. For `x ∈ ℝ^(ℤ_N)` let `A(x)_v = ∑_{i ∈ ℤ_N} x_i x_{i-v}`. For `T ⊆ ℤ_N`, `T` is
nonsingular if at some `x ∈ ℝ^T` (signals supported in `T`) the derivative of the restricted map
`A : ℝ^T → ℝ^(ℤ_N)` is injective. Prove or disprove: for every sequence `t(N)` with `1 ≤ t(N) ≤ R_N`, a uniformly
random `t(N)`-element subset `T_N` of `ℤ_N` is nonsingular with probability tending to 1.

Formalisation: `ℤ_N` is `Fin N`, whose subtraction is modulo `N`. The derivative of `A` at `x` in a direction `h` is
`h ↦ (v ↦ ∑_i (h_i x_{i-v} + x_i h_{i-v}))`; restricted to `ℝ^T` it is injective when its only zero supported in `T`
is `h = 0`. The probability is the fraction of the `t(N)`-element subsets that are nonsingular; only `N ≥ 2` matters
for the limit.
-/

namespace OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half

open Filter Topology

/-- The derivative of the autocorrelation `A` at `x` in the direction `h`. -/
def derivative {N : ℕ} (x h : Fin N → ℝ) (v : Fin N) : ℝ :=
  ∑ i, (h i * x (i - v) + x i * h (i - v))

/-- `T` is nonsingular. -/
def IsNonsingular {N : ℕ} (T : Finset (Fin N)) : Prop :=
  ∃ x : Fin N → ℝ, (∀ i, i ∉ T → x i = 0) ∧
    ∀ h : Fin N → ℝ, (∀ i, i ∉ T → h i = 0) → derivative x h = 0 → h = 0

open scoped Classical in
/-- The probability that a uniformly random `t`-element subset of `ℤ_N` is nonsingular. -/
noncomputable def probability (N t : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).powersetCard t).filter IsNonsingular).card / (N.choose t : ℝ)

/-- Random supports of any size up to `⌊N/2⌋ + 1` are nonsingular with probability tending to 1. -/
theorem main : ∀ t : ℕ → ℕ, (∀ N, 2 ≤ N → 1 ≤ t N ∧ t N ≤ N / 2 + 1) →
    Tendsto (fun N => probability N (t N)) atTop (𝓝 1) := by
  sorry

end OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half
