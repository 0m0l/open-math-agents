import Mathlib

/-!
# Quadratic uncertainty principle: AND needs 2^(Ω(n)) quadratic phases

Source: https://arxiv.org/abs/2305.10277
Credit: @nlhoahiep

Conjecture, as the problem states it: "Let r(n) be the least r such that
AND_n(x) = Σ_{j=1}^r cⱼ (−1)^{qⱼ(x)} for all x ∈ F2ⁿ, with cⱼ real (equivalently complex) and
qⱼ: F2ⁿ→F2 polynomials of degree ≤ 2. Conjecture: r(n) ≥ 2^{εn} for some ε > 0 and all large n."

Conventions:
* `F2 = ZMod 2`; the `qⱼ` are `MvPolynomial (Fin n) (ZMod 2)` of total degree at most `2`, evaluated
  at `x : Fin n → ZMod 2`. `(−1)^v` for `v ∈ F2` is `1` if `v = 0` and `−1` otherwise.
* `AND_n(x)` is `1` if every `x i = 1` and `0` otherwise. A representation with `r = 2ⁿ` terms
  exists, so `r n` (the `sInf`) is attained.

`main` states the conjecture. Its negation disproves it.
-/

namespace OMA.S_quadratic_uncertainty_principle

/-- `(−1)^v` for `v ∈ F₂`. -/
noncomputable def sgn (v : ZMod 2) : ℝ := if v = 0 then 1 else -1

/-- `AND_n`. -/
noncomputable def AND {n : ℕ} (x : Fin n → ZMod 2) : ℝ := if ∀ i, x i = 1 then 1 else 0

/-- `AND_n` is a real combination of `r` quadratic phases. -/
def Represents (n r : ℕ) : Prop :=
  ∃ (c : Fin r → ℝ) (q : Fin r → MvPolynomial (Fin n) (ZMod 2)), (∀ j, (q j).totalDegree ≤ 2) ∧
    ∀ x : Fin n → ZMod 2, AND x = ∑ j, c j * sgn (MvPolynomial.eval x (q j))

/-- `r(n)`: the least number of quadratic phases representing `AND_n`. -/
noncomputable def r (n : ℕ) : ℕ := sInf {k | Represents n k}

/-- `r(n) ≥ 2^{εn}` for some `ε > 0` and all large `n`. -/
theorem main : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (r n : ℝ) := by
  sorry

end OMA.S_quadratic_uncertainty_principle
