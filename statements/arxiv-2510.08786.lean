import Mathlib

/-!
# Non-Archimedean Distance to Subvarieties and Laurent-Polynomial Upgrade of Tate-Voloch

Source: https://arxiv.org/abs/2510.08786
José Felipe Voloch, *The `p`-adic distance of special points to subvarieties*,
Section 2 (`sec:prelim`) and Section 3 (`sec:roots`, `thm:TV` and the following paragraph).

What is stated:
Let `K` be a non-archimedean normed field (`[NormedField K] [IsUltrametricDist K]`).
1. (Distance formula in Section 2.) For any `r ≥ 1`, any `f : Fin r → α → K`, and any `P : α`,
   define `S := {ε : ℝ | 0 < ε ∧ ε ≤ 1 ∧ ∀ j : Fin r, ‖f j P‖ < ε}` and
   `subvarDist f P := if S.Nonempty then sInf S else 1` (modeling
   `d(P, Y) = inf {ε ∈ (0, 1] | P_ε ∈ Y_ε}` with default `1`). Then
   `subvarDist f P = min 1 (Finset.univ.sup' hne (fun j => ‖f j P‖))`
   (and `subvarDist f P = 0 ↔ ∀ j, f j P = 0`).
2. (Linear-form to Laurent-polynomial upgrade of Theorem `thm:TV`, Section 3.)
   If the linear-form Tate-Voloch property holds on `K` (for every `k : ℕ` and
   `a : Fin k → K`, there exists `c > 0` such that for all roots of unity `ζ : Fin k → K`,
   `∑ i, a i * ζ i = 0 ∨ c ≤ ‖∑ i, a i * ζ i‖`), then it holds for every Laurent polynomial
   `F : AddMonoidAlgebra K (Fin m → ℤ)` (evaluated via
   (`evalLaurent F ζ = (AddMonoidAlgebra.coeffEquiv F).sum fun d a => a * ∏ i : Fin m, ζ i ^ d i`), and in particular for
   every polynomial `P : MvPolynomial (Fin m) K` (since every monomial in roots of unity is
   again a root of unity).
3. (Two-term ultrametric Tate-Voloch and prime-to-`p` roots of unity.)
   - For any `a, b : K` with `‖a‖ ≠ ‖b‖`, there exists `c = max ‖a‖ ‖b‖ > 0` such that for all
     roots of unity `ζ₁, ζ₂ : K`, `‖a * ζ₁ + b * ζ₂‖ = max ‖a‖ ‖b‖` (so it never vanishes).
   - If `p : ℕ` is prime with `∀ n : ℕ, ¬ p ∣ n → ‖(n : K)‖ = 1`, then for every `n ≥ 2` with
     `¬ p ∣ n` and every primitive `n`-th root of unity `ζ : K`, `‖ζ - 1‖ = 1` (so prime-to-`p`
     nontrivial roots of unity stay at maximal distance `1` from `1`).

Not stated:
- The full Tate-Voloch theorem (`thm:TV`) itself (assumed as a hypothesis in (2) to prove the
  Laurent-polynomial / polynomial upgrade), Neira's analytic theorem (`thm:Ana`), Monsky-Serban
  (`thm:p-th`), the semiabelian conjecture (`main`), Qiu (`thm:qiu`), Peng (`thm:peng`), and
  the Archimedean remarks in Section 6.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2510_08786

open scoped BigOperators

def IsRootOfUnity {K : Type} [Field K] (ζ : K) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ζ ^ n = 1

noncomputable def subvarDist {K α : Type} [NormedField K] {r : ℕ}
    (f : Fin r → α → K) (P : α) : ℝ :=
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ ε ≤ 1 ∧ ∀ j : Fin r, ‖f j P‖ < ε}
  by
    classical
    exact if S.Nonempty then sInf S else 1

noncomputable def evalLaurent {K : Type} [Field K] {m : ℕ}
    (F : AddMonoidAlgebra K (Fin m → ℤ)) (ζ : Fin m → K) : K :=
  (AddMonoidAlgebra.coeffEquiv F).sum fun d a => a * ∏ i : Fin m, ζ i ^ d i

def MainClaim : Prop :=
  (∀ (K α : Type) [NormedField K] [IsUltrametricDist K] (r : ℕ) (hr : 1 ≤ r)
    (f : Fin r → α → K) (P : α),
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    subvarDist f P = min 1 (Finset.univ.sup' Finset.univ_nonempty (fun j => ‖f j P‖)) ∧
    (subvarDist f P = 0 ↔ ∀ j : Fin r, f j P = 0)) ∧
  (∀ (K : Type) [NormedField K] [IsUltrametricDist K],
    (∀ (k : ℕ) (a : Fin k → K),
      ∃ c : ℝ, 0 < c ∧ ∀ ζ : Fin k → K, (∀ i, IsRootOfUnity (ζ i)) →
        (∑ i : Fin k, a i * ζ i) = 0 ∨ c ≤ ‖∑ i : Fin k, a i * ζ i‖) →
    (∀ (m : ℕ) (F : AddMonoidAlgebra K (Fin m → ℤ)),
      ∃ c : ℝ, 0 < c ∧ ∀ ζ : Fin m → K, (∀ i, IsRootOfUnity (ζ i)) →
        evalLaurent F ζ = 0 ∨ c ≤ ‖evalLaurent F ζ‖) ∧
    (∀ (m : ℕ) (P : MvPolynomial (Fin m) K),
      ∃ c : ℝ, 0 < c ∧ ∀ ζ : Fin m → K, (∀ i, IsRootOfUnity (ζ i)) →
        MvPolynomial.eval ζ P = 0 ∨ c ≤ ‖MvPolynomial.eval ζ P‖)) ∧
  (∀ (K : Type) [NormedField K] [IsUltrametricDist K] (a b : K),
    ‖a‖ ≠ ‖b‖ →
    ∀ ζ₁ ζ₂ : K, IsRootOfUnity ζ₁ → IsRootOfUnity ζ₂ →
      ‖a * ζ₁ + b * ζ₂‖ = max ‖a‖ ‖b‖ ∧ 0 < ‖a * ζ₁ + b * ζ₂‖) ∧
  (∀ (K : Type) [NormedField K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime],
    (∀ n : ℕ, ¬ p ∣ n → ‖(n : K)‖ = 1) →
    ∀ (n : ℕ), 2 ≤ n → ¬ p ∣ n → ∀ ζ : K, IsPrimitiveRoot ζ n → ‖ζ - 1‖ = 1)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2510_08786
