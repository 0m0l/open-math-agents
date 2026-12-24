import Mathlib

/-!
# Is the Boolean-cube Bohnenblust–Hille constant bounded uniformly in the degree?

Source: A. Defant, M. Mastyło and A. Pérez, On the Fourier spectrum of functions on Boolean
cubes, Math. Ann. 374 (2019) (`BH_d ≤ C^{√(d log d)}`); A. Eskenazis and P. Ivanisvili, Learning
low-degree functions from a logarithmic number of random queries, STOC 2022.
Problem: https://lefttosolve.com/cs/p/boolean-bohnenblust-hille-uniform
Credit: @nlhoahiep

For `d ≥ 1` let `p_d = 2d/(d+1)` and `BH_d` the least `C` such that
`(∑_{|S| ≤ d} |f̂(S)|^{p_d})^{1/p_d} ≤ C · max_x |f(x)|` for all `n` and all `f : {±1}ⁿ → ℝ` of
degree at most `d`. Is `sup_d BH_d < ∞`?

Conventions:
* The cube `{±1}ⁿ` is `Fin n → Bool`, `true` standing for `-1`. The character of `S ⊆ {0,…,n-1}`
  is `χ_S(x) = ∏_{i ∈ S} xᵢ` (`-1` for `true`, `1` for `false`), and
  `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. `f` has degree at most `d` when `f̂(S) = 0` for `|S| > d`
  (then the sum over `|S| ≤ d` is the sum over all `S`).
* `sup_d BH_d < ∞` means: one constant `C` works for every `d ≥ 1`. `main` states this; its
  negation (`sup_d BH_d = ∞`) answers the question too.
-/

namespace OMA.S_boolean_bohnenblust_hille_uniform

/-- The character `χ_S(x) = ∏_{i ∈ S} xᵢ` (`true` is `-1`). -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then -1 else 1

/-- The Fourier coefficient `f̂(S)`. -/
noncomputable def fourier {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x, f x * chi S x) / 2 ^ n

/-- The Bohnenblust–Hille norm `(∑_S |f̂(S)|^p)^{1/p}`. -/
noncomputable def bhNorm {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) : ℝ :=
  (∑ S, |fourier f S| ^ p) ^ (1 / p)

/-- The Boolean Bohnenblust–Hille constants are bounded uniformly in the degree. (A proof of the
negation answers the question too.) -/
theorem main : ∃ C : ℝ, ∀ (d n : ℕ) (f : (Fin n → Bool) → ℝ), 1 ≤ d →
    (∀ S : Finset (Fin n), d < S.card → fourier f S = 0) →
    ∀ M : ℝ, (∀ x, |f x| ≤ M) → bhNorm f (2 * d / (d + 1)) ≤ C * M := by
  sorry

end OMA.S_boolean_bohnenblust_hille_uniform
