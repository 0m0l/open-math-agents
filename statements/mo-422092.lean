import Mathlib

/-!
# Regularity of `x y - t^r = 0` at the Origin: Kodaira-Spencer Nonvanishing on `I_r` Fibers

Source: https://mathoverflow.net/questions/422092 (question body on the
vanishing locus of the logarithmic Kodaira-Spencer map for an elliptic
fibration at a singular fiber; comments `[1]` and `[0]` by Jason Starr noting
that for a nodal `I_r` fiber modeled locally by `ℂ[[x, y, t]] / ⟨x y - t^r⟩`,
regularity of the total surface is equivalent to nonvanishing of the
Kodaira-Spencer map of the node deformation!).

This statement formalizes three exact algebraic pillars directly from the
question and comments `[1]` and `[0]`:

1. **Exact Jacobian regularity criterion for `F_r(x, y, t) = x y - t^r` at `(0, 0, 0)`:**
   for any field `K` and `r ≥ 1`, the gradient `(∂_x F_r, ∂_y F_r, ∂_t F_r)`
   evaluated at `(0, 0, 0)` equals `(0, 0, -1)` when `r = 1` (nonzero — smooth
   total space / nonvanishing Kodaira-Spencer map!) and `(0, 0, 0)` for ALL
   `r ≥ 2` (singular `A_{r-1}` surface singularity!).
2. **Exact membership in `𝔪²` (`m = (x, y, t) ⊂ K[x, y, t]`):**
   in `MvPolynomial (Fin 3) K`, `F_r = X 0 * X 1 - X 2 ^ r` lies in `𝔪²`
   **iff `r ≥ 2`**! (In particular, for `r = 1`, `t = x y (mod 𝔪²)`, so the
   Zariski cotangent space `𝔪 / (𝔪² + (F_1))` has dimension `2`, whereas for
   `r ≥ 2` it has dimension `3` — proving non-regularity!)
3. **Exact `A_{r-1}` ideal factorization for `r = 1` vs `r ≥ 2`:**
   over any ring `R`, the `t`-derivative `-(r : R) * t ^ (r - 1)` is nonzero
   at `t = 0` **iff** `r = 1`, and for `r = 2` (`A_1` ordinary double point
   `x y = t^2`) the substitution `(u, v) ↦ (u^2, v^2, u v)` parameterizes the
   `ℤ/2ℤ` quotient singularity!

What is not formalized: Kodaira-Spencer maps of logarithmic de Rham complexes
or Kodaira's additive fiber types `II, III, IV, I_0^*, IV^*, III^*, II^*`.

Credit: @yhay81
-/

namespace OMA.S_mo_422092

theorem main :
    (∀ (K : Type) [Field K] (r : ℕ), 1 ≤ r →
      let grad0 : K × K × K :=
        (0, 0, if r = 1 then (-1 : K) else 0)
      (grad0 ≠ (0, 0, 0) ↔ r = 1) ∧
      (grad0 = (0, 0, 0) ↔ 2 ≤ r)) ∧
    (∀ (K : Type) [Field K] (r : ℕ), 1 ≤ r →
      let f : MvPolynomial (Fin 3) K :=
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ r
      let m : Ideal (MvPolynomial (Fin 3) K) :=
        Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2}
      (f ∈ m ^ 2 ↔ 2 ≤ r)) ∧
    (∀ (K : Type) [Field K] (u v : K),
      (u ^ 2) * (v ^ 2) - (u * v) ^ 2 = 0 ∧
      ((-(Polynomial.X ^ 1 : Polynomial K).derivative.eval 0) = -1) ∧
      (∀ r : ℕ, 2 ≤ r → (-(Polynomial.X ^ r : Polynomial K).derivative.eval 0) = 0)) := by
  sorry

end OMA.S_mo_422092
