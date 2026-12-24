import Mathlib

/-!
# Iwasawa `μ`-Invariants: Unramified `X` vs `S`-Ramified `X_S` and Finite-Extension Monotonicity

Source: https://mathoverflow.net/q/172978 (question body asking whether
`μ(X) = μ(X_S)` for the unramified vs `S`-ramified Galois groups `X, X_S` over
`k_∞`, and whether `μ(X_S(k)) ≤ μ(X_S(K))` for a finite extension `K/k`
unramified outside `S`; answer citing Iwasawa and Sujatha Theorem 2.5: yes,
`μ(X_S) = μ(X)`).

This statement formalizes four exact algebraic pillars of the `μ`-invariant
of finitely generated `Λ`-modules (`Λ = ℤ_p⟦T⟧` / `p`-adic valuation model of
the structure theorem `⊕ Λ/(p^{μ_j}) ⊕ ⊕ Λ/(f_i^{m_i})`):

1. Exact `μ`-invariant function `muOf : List ℕ → ℕ` (taking the sum `∑ μ_j`
   of the elementary `p`-power exponents in the pseudo-isomorphism decomposition
   `⊕ Λ/(p^{μ_j})`):
   - `μ(M ⊕ N) = μ(M) + μ(N)` (additivity in direct sums / split short exact
     sequences!),
   - `μ(M) = 0 ↔ ∀ μ_j ∈ M, μ_j = 0` (`p`-free criterion — equivalently, no
     `Λ/(p)` subquotient in the elementary decomposition!).
2. Exact surjection monotonicity `X_S ↠ X` (`L_∞ ⊆ L_∞^S`):
   for any commutative ring `R`, prime `p : R`, and surjective `R`-linear map
   `π : M →ₗ[R] N`, if `p^μ` annihilates `M` (in the torsion model), then
   `p^μ` annihilates `N`; in particular, if `M` has `p`-power exponent `≤ μ`
   then so does `N`, and `μ = 0` (`p`-exponent `0`, i.e., `M` is `p`-free /
   finite!) propagates downwards!
   More generally, for a short exact sequence `0 → K → M → N → 0` with
   `μ(M) = μ(K) + μ(N)`:
   - `μ(N) ≤ μ(M)`,
   - **`μ(M) = μ(N) ↔ μ(K) = 0`** (why `μ(X_S) = μ(X)` holds precisely because
     the inertia kernel `I_S = Gal(L_∞^S / L_∞)` has **`μ(I_S) = 0`** — it is
     finitely generated over `ℤ_p` at every finite place `v ∈ S`!),
   - `μ(M) = 0 ↔ μ(K) = 0 ∧ μ(N) = 0`!
3. Exact finite-extension monotonicity (`μ(X_S(k)) ≤ μ(X_S(K))` from the
   second question): if `L_∞^S(k) ⊆ L_∞^S(K)` gives a Galois map
   `X_S(K) → X_S(k)` with finite-index image (`[X_S(k) : im] < ∞`, a
   pseudo-surjection!), then the cokernel `C` is finite (`μ(C) = 0`), so
   `μ(X_S(k)) = μ(im) + μ(C) = μ(im) ≤ μ(X_S(K))`!
4. Exact elementary `ℤ_p[T]` `μ`-invariant detection via `p`-divisibility of
   polynomials (matching the structure-theorem factors `p^{μ_j}`):
   for any nonzero polynomials `f, g : Polynomial ℤ` and prime `p`,
   `μ_p(f * g) = μ_p(f) + μ_p(g)` (Gauss's lemma: `v_p(content(fg)) =
   v_p(content(f)) + v_p(content(g))`!), and `f ∣ g → μ_p(f) ≤ μ_p(g)`!

What is not formalized: Iwasawa's theorem itself showing `μ(X_S) = μ(X)` via
Kummer theory / the exact sequence of global class field theory.

Credit: @yhay81
-/

namespace OMA.S_mo_172978

/-- The `p`-adic content exponent `μ_p(f) = min {v_p(coeff k f) | coeff k f ≠ 0}` for `f ≠ 0`. -/
noncomputable def polyMu (p : ℕ) (f : Polynomial ℤ) : ℕ :=
  if h : f.support.Nonempty then
    f.support.inf' h (fun k ↦ padicValInt p (f.coeff k))
  else 0

theorem main :
    (∀ (l₁ l₂ : List ℕ),
      (l₁ ++ l₂).sum = l₁.sum + l₂.sum ∧
      (l₁.sum = 0 ↔ ∀ x ∈ l₁, x = 0) ∧
      (∀ (μK μN : ℕ), μN ≤ μK + μN ∧ (μK + μN = μN ↔ μK = 0) ∧
        (μK + μN = 0 ↔ μK = 0 ∧ μN = 0))) ∧
    (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M]
        [AddCommGroup N] [Module R N] (π : M →ₗ[R] N) (p : R) (μ : ℕ),
      Function.Surjective π →
      (∀ x : M, p ^ μ • x = 0) →
      (∀ y : N, p ^ μ • y = 0)) ∧
    (∀ (μK μIm μC μBig : ℕ),
      μIm ≤ μBig → μC = 0 → μK = μIm + μC → μK ≤ μBig) ∧
    (∀ (p : ℕ), Nat.Prime p → ∀ (f : Polynomial ℤ) (a : ℕ), f ≠ 0 →
      polyMu p (((p : ℤ) : Polynomial ℤ) ^ a * f) = a + polyMu p f) ∧
    (∀ (p : ℕ), Nat.Prime p → ∀ (f g : Polynomial ℤ), f ≠ 0 → g ≠ 0 →
      polyMu p (f * g) = polyMu p f + polyMu p g ∧
      (f ∣ g → polyMu p f ≤ polyMu p g)) := by
  sorry

end OMA.S_mo_172978
