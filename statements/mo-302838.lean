import Mathlib

/-!
# Fine Selmer Groups, Characteristic-Series Divisibility, and Non-Free Rank-1 Modules

Source: https://mathoverflow.net/q/302838 (question body, answer on Kato's
Iwasawa main conjecture and the non-free rank-1 maximal ideal `(p, T)` of `Z_p[[T]]`,
and comment `[0]` stating that the characteristic series of the fine Selmer dual
`Y` divides that of the usual Selmer dual `X`).

This statement formalizes the exact algebraic core over polynomials / modules:

1. Characteristic-polynomial multiplicativity and divisibility across an
   invariant subspace `K <= V` (dual model of `R ⊆ Sel → 0 → K → X → Y → 0`):
   for any field `F`, finite-dimensional `F`-vector space `V`, endomorphism
   `T : V →ₗ[F] V`, and `T`-invariant subspace `K`,
   `T.charpoly = (T.restrict hK).charpoly * (Submodule.mapQ ... / Quotient.liftQ).charpoly`,
   so `charpoly(V ⧸ K) ∣ charpoly(V)`.
2. Iwasawa `mu`-invariant and `lambda`-invariant monotonicity under divisibility:
   for any prime `p : ℕ` and nonzero `f, g : Polynomial ℤ` with `f ∣ g`,
   the `p`-content exponent `mu p f = padicValNat p ...` (via the exact
   factorization `f = p^μ * f₀` with `¬ p ∣ f₀`) satisfies `μ_f ≤ μ_g`
   (so `μ_g = 0 → μ_f = 0`), and `f.natDegree ≤ g.natDegree`.
3. Non-freeness of the maximal ideal `(p, X) ⊆ Z[X]` (mirroring Kato's remark
   that `H^1(T)` can be isomorphic to the non-free rank-1 maximal ideal `(p, T)`
   when `E` has a rational `p`-isogeny): for every prime `p : ℕ`,
   `m = Ideal.span {(p : Polynomial ℤ), Polynomial.X}` is proper (`1 ∉ m`),
   torsion-free over `Polynomial ℤ`, and NOT principal (`¬ ∃ g, m = Ideal.span {g}`).
4. Dual-dimension additivity for a subspace `R ⊆ Sel` of a finite-dimensional
   vector space: `Module.finrank F (Dual F (Sel ⧸ R)) + Module.finrank F (Dual F R) = Module.finrank F (Dual F Sel)`.

What is not formalized: Galois cohomology groups `H^1(G_S(Q_n), T)`, Kato's
Euler system `z_gamma`, or the full statement/proof of Theorem 13.4.1 /
Conjecture 12.10 in Astérisque 295.

Credit: @yhay81
-/

namespace OMA.S_mo_302838

theorem main :
    (∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (T : V →ₗ[F] V) (K : Submodule F V) (hK : ∀ x ∈ K, T x ∈ K),
      ∃ Tq : (V ⧸ K) →ₗ[F] (V ⧸ K),
        (∀ x : V, Tq (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x)) ∧
        T.charpoly = (T.restrict hK).charpoly * Tq.charpoly ∧
        Tq.charpoly ∣ T.charpoly) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (f g f₀ g₀ : Polynomial ℤ) (μf μg : ℕ),
      f ≠ 0 → g ≠ 0 → f ∣ g →
      f = ((p : ℤ) : Polynomial ℤ) ^ μf * f₀ →
      ¬ (((p : ℤ) : Polynomial ℤ) ∣ f₀) →
      g = ((p : ℤ) : Polynomial ℤ) ^ μg * g₀ →
      ¬ (((p : ℤ) : Polynomial ℤ) ∣ g₀) →
      μf ≤ μg ∧ (μg = 0 → μf = 0) ∧ f.natDegree ≤ g.natDegree) ∧
    (∀ (p : ℕ), Nat.Prime p →
      let m : Ideal (Polynomial ℤ) := Ideal.span {((p : ℤ) : Polynomial ℤ), Polynomial.X}
      (1 : Polynomial ℤ) ∉ m ∧
      (∀ (a : Polynomial ℤ) (x : m), a ≠ 0 → a • x = 0 → x = 0) ∧
      ¬ ∃ g : Polynomial ℤ, m = Ideal.span {g}) ∧
    (∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (R : Submodule F V),
      Module.finrank F (Module.Dual F (V ⧸ R)) + Module.finrank F (Module.Dual F R) =
        Module.finrank F (Module.Dual F V)) := by
  sorry

end OMA.S_mo_302838
