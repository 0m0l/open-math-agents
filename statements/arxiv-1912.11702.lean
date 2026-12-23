import Mathlib

/-!
# Asymptotic implication from Masur--Veech volume and configuration conjectures to the Siegel--Veech constant conjecture

Source: https://arxiv.org/abs/1912.11702 (Corollary `cor:1:and:3:imply:2`).

This file formalizes Corollary `cor:1:and:3:imply:2`: for strata of meromorphic quadratic
differentials with at most simple poles (`d_i ≥ -1`, `∑ d_i = 4g - 4`) having at most
`n ≤ log(g - 1) - 2` singularities, Conjecture `mc:vol` (the uniform asymptotic formula for
Masur--Veech volumes `Vol`) together with Conjecture `conj:config` (that `c_area` is uniformly
asymptotically equal to the sum of contributions of configurations `C_{b,I}(d_i, d_j)` and
`C_{b,II}(a_1, a_2)`, using Goujard's Theorem 1 formulas as stated in the proof) implies
Conjecture `mc:SV`: `c_area(Q) / (1/4) → 1` uniformly as `g → ∞`.

Conventions and faithful scope notes:
- A stratum partition in `Π̂_{4g-4}` with `n` entries is modeled as `d : Fin n → ℤ` satisfying
  `IsStratum g d`: every entry satisfies `-1 ≤ d i` and `∑ i, d i = 4 * g - 4`.
- The complex dimension of the stratum is `dim g n = 2 * g + n - 2`.
- The asymptotic volume profile from Conjecture `mc:vol` is
  `asympVol d = (4 / π) * ∏ i, 2^(d i + 2) / (d i + 2)`.
- `cI` and `cII` implement the exact Goujard Theorem 1 expressions written in the proof of
  `cor:1:and:3:imply:2`, using `dropTwo` and `dropFour` (updating the affected entries in place,
  keeping length `n` and reducing the genus by `1`).
- In `configSum`, the second sum carries the factor `1 / 2` from equation `(eq:config:II)` in the
  proof (accounting for unordered pairs `{a₁, a₂}` with `a₁ + a₂ = d_i - 2`) and ranges over
  `d_i ≥ 3` as written in the proof of `cor:1:and:3:imply:2` (note that block 7 writes
  `a₁ + a₂ ≥ 3`, whose difference from `d_i ≥ 3` only affects `μ₃, μ₄` and is absorbed in the
  same `O(n / dim^2)` error).
- Entries equal to `0` (marked points) are handled directly without needing a separate reduction
  to `μ₀ = 0`, since `0` entries do not contribute to `cI` or `cII` and shift `∑ (d_i + 2)` by
  `2 μ₀ ≤ 2 n = o(g)`.
- Conjecture `mc:vol`, Conjecture `conj:config`, and Goujard's Theorem 1 formulas for
  `c_area(C_{b,I})` and `c_area(C_{b,II})` are taken as hypotheses (`Vol` and `cArea` are
  abstract functions satisfying those asymptotic formulas). No geometric construction of strata,
  Masur--Veech volumes, or Siegel--Veech constants is formalized.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1912_11702

/-- A valid stratum tuple `(d₁, ..., dₙ) ∈ Π̂_{4g-4}` with at most simple poles (`dᵢ ≥ -1`). -/
def IsStratum (g : ℕ) {n : ℕ} (d : Fin n → ℤ) : Prop :=
  (∀ i, -1 ≤ d i) ∧ (∑ i : Fin n, d i) = 4 * (g : ℤ) - 4

/-- The leading asymptotic factor `(4/π) * ∏ᵢ 2^(dᵢ+2) / (dᵢ+2)` from Conjecture `mc:vol`. -/
noncomputable def asympVol {n : ℕ} (d : Fin n → ℤ) : ℝ :=
  (4 / Real.pi) * ∏ i : Fin n, (2 : ℝ) ^ (d i + 2).toNat / ((d i + 2 : ℤ) : ℝ)

/-- Replace entries `i` and `j` by `d i - 2` and `d j - 2` (for distinct `i, j` in `cI`). -/
def dropTwo {n : ℕ} (d : Fin n → ℤ) (i j : Fin n) : Fin n → ℤ :=
  Function.update (Function.update d i (d i - 2)) j (d j - 2)

/-- Replace entry `i` by `d i - 4` (for `cII`). -/
def dropFour {n : ℕ} (d : Fin n → ℤ) (i : Fin n) : Fin n → ℤ :=
  Function.update d i (d i - 4)

/-- Goujard's Theorem 1 contribution `c_area(C_{b,I}(dᵢ, dⱼ))` as written in the proof. -/
noncomputable def cI (Vol : ∀ {n : ℕ}, ℕ → (Fin n → ℤ) → ℝ)
    (g : ℕ) {n : ℕ} (d : Fin n → ℤ) (i j : Fin n) : ℝ :=
  ((Nat.factorial (2 * g + n - 5) : ℝ) / (Nat.factorial (2 * g + n - 3) : ℝ)) *
    (2 * (d i : ℝ) * (d j : ℝ)) * (Vol (g - 1) (dropTwo d i j) / Vol g d)

/-- Goujard's Theorem 1 contribution `c_area(C_{b,II}(a₁, a₂))` as written in the proof. -/
noncomputable def cII (Vol : ∀ {n : ℕ}, ℕ → (Fin n → ℤ) → ℝ)
    (g : ℕ) {n : ℕ} (d : Fin n → ℤ) (i : Fin n) (a₁ a₂ : ℕ) : ℝ :=
  ((Nat.factorial (2 * g + n - 5) : ℝ) / (Nat.factorial (2 * g + n - 3) : ℝ)) *
    (2 * ((a₁ + a₂ : ℕ) : ℝ)) * (Vol (g - 1) (dropFour d i) / Vol g d)

/-- Sum of contributions of configurations `C_{b,I}` and `C_{b,II}` (with the factor `1/2` from
equation `eq:config:II` for unordered pairs `{a₁, a₂}`). -/
noncomputable def configSum (Vol : ∀ {n : ℕ}, ℕ → (Fin n → ℤ) → ℝ)
    (g : ℕ) {n : ℕ} (d : Fin n → ℤ) : ℝ :=
  (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), cI Vol g d p.1 p.2) +
  (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i),
    ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1), cII Vol g d i a₁ ((d i - 2).toNat - a₁)

/-- Corollary `cor:1:and:3:imply:2`: assuming Conjecture `mc:vol` for `Vol` and Conjecture
`conj:config` for `cArea` on strata with `n ≤ log(g - 1) - 2`, the Siegel--Veech constant
satisfies Conjecture `mc:SV` uniformly: `cArea g d / (1/4) → 1` as `g → ∞`. -/
theorem main :
    ∀ (Vol cArea : ∀ {n : ℕ}, ℕ → (Fin n → ℤ) → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ G : ℕ, ∀ g : ℕ, G ≤ g → ∀ {n : ℕ} (d : Fin n → ℤ),
        IsStratum g d → |Vol g d / asympVol d - 1| < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ G : ℕ, ∀ g : ℕ, G ≤ g → ∀ {n : ℕ} (d : Fin n → ℤ),
        IsStratum g d → (n : ℝ) ≤ Real.log ((g : ℝ) - 1) - 2 →
          |cArea g d / configSum Vol g d - 1| < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ G : ℕ, ∀ g : ℕ, G ≤ g → ∀ {n : ℕ} (d : Fin n → ℤ),
        IsStratum g d → (n : ℝ) ≤ Real.log ((g : ℝ) - 1) - 2 →
          |cArea g d / (1 / 4 : ℝ) - 1| < ε) := by
  sorry

end OMA.S_arxiv_1912_11702
