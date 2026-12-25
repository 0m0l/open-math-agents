import Mathlib

/-!
# Hodge-Number Symmetry and Even Betti Dimension of Intermediate Jacobians

Source: https://mathoverflow.net/questions/334522 (question body on the
Griffiths intermediate Jacobian `IJ(H^{2r+1}(X))` being an abelian variety;
answer `[1]` noting the necessary condition that the only nonzero Hodge numbers
of weight `2r + 1` are the middle pair `h^{r, r+1}` and `h^{r+1, r}`).

This statement formalizes four exact Hodge-theoretic/linear-algebraic pillars
directly from the question and answer `[1]`:

1. **Evenness of every odd-weight Betti number `b_{2r+1} = ∑_{p+q=2r+1} h^{p,q}`:**
   for any `r : ℕ` and any Hodge-symmetric table `h : ℕ → ℕ → ℕ`
   (`∀ p q, h p q = h q p`), the sum `∑ p ∈ Finset.range (2 * r + 2), h p (2 * r + 1 - p)`
   equals `2 * ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p)` — hence is
   **strictly even**, giving the complex dimension `dim IJ = b_{2r+1} / 2`!
2. **Middle-pair specialization (`answer [1]`):**
   if `h p (2 * r + 1 - p) = 0` for all `p ∉ {r, r + 1}`, then
   `b_{2r+1} = 2 * h r (r + 1)` (so `dim IJ = h^{r, r+1}`, matching an abelian
   variety of dimension `h^{r, r+1}`!).
3. **Complex-structure torus dimension (`dim_ℝ = 2 * dim_ℂ`):**
   for any `ℂ`-vector space `V` of finite dimension `d`,
   `Module.finrank ℝ V = 2 * d` (and for any lattice `Λ ≅ ℤ^{2d}`, `V / Λ` is a
   compact real torus of real dimension `2 * d`).
4. **Odd-weight Hodge numbers never have a diagonal `(p, p)` term:**
   for all `p, q, r : ℕ`, `p + q = 2 * r + 1 → p ≠ q`!

What is not formalized: Griffiths intermediate Jacobians as complex tori,
algebraic cycles modulo homological equivalence, or descent over number fields.

Credit: @yhay81
-/

namespace OMA.S_mo_334522

theorem main :
    (∀ (r : ℕ) (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) →
      ∑ p ∈ Finset.range (2 * r + 2), h p (2 * r + 1 - p) =
        2 * ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p)) ∧
    (∀ (r : ℕ) (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) →
      (∀ p : ℕ, p < 2 * r + 2 → p ≠ r → p ≠ r + 1 → h p (2 * r + 1 - p) = 0) →
      ∑ p ∈ Finset.range (2 * r + 2), h p (2 * r + 1 - p) = 2 * h r (r + 1)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V],
      Module.finrank ℝ V = 2 * Module.finrank ℂ V) ∧
    (∀ p q r : ℕ, p + q = 2 * r + 1 → p ≠ q) := by
  sorry

end OMA.S_mo_334522
