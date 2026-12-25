import Mathlib

/-!
# Selmer Subgroup Kernel Formula, Finite Kummer Descent, and Inverting p

Source: https://mathoverflow.net/questions/260796 (question body giving
`Sel^n(A/K) = ker(H^1(K, A[n]) -> prod_v H^1(K_v, A))` and comment noting that
primes dividing the order of a Galois module must be inverted on `Spec O_K[1/p]`).

This statement formalizes three exact algebraic cores:
1. **Selmer subgroup characterization:**
   for any additive abelian group `M`, index type `V`, family of additive abelian
   groups `L : V → Type`, and localization maps `loc : ∀ v, M →+ L v`, the
   intersection `⨅ v, (loc v).ker` equals `{x : M | ∀ v, loc v x = 0}`, and for
   any family of local conditions `U : ∀ v, AddSubgroup (L v)`,
   `x ∈ ⨅ v, (U v).comap (loc v) ↔ ∀ v, loc v x ∈ U v`.
2. **Finite Kummer `n`-multiplication balance (Herbrand quotient `= 1`):**
   for any finite additive abelian group `A` and any `n : ℕ`, letting
   `μ : A →+ A` be `x ↦ n • x`, we have
   `Nat.card μ.ker = Nat.card (A ⧸ μ.range)` and `Nat.card μ.range * Nat.card μ.ker = Nat.card A`.
3. **Invertibility of `p` in `Localization.Away (p : ℤ)`:**
   for every prime `p`, the image of `(p : ℤ)` in `Localization.Away (p : ℤ)` is
   a unit (so every `p`-primary torsion element is killed by a unit — Wait:
   `IsUnit` of `p` makes multiplication by `p` bijective on every `Z[1/p]`-module!).

What is not formalized: etale cohomology of Neron models or pushforwards along
`Spec K ↪ Spec O_K[1/p]`.

Credit: @yhay81
-/

namespace OMA.S_mo_260796

theorem main : (∀ (M V : Type) [AddCommGroup M] (L : V → Type) [∀ v, AddCommGroup (L v)] (loc : ∀ v, M →+ L v) (U : ∀ v, AddSubgroup (L v)) (x : M), (x ∈ ⨅ v, (loc v).ker ↔ ∀ v, loc v x = 0) ∧ (x ∈ ⨅ v, (U v).comap (loc v) ↔ ∀ v, loc v x ∈ U v)) ∧ (∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ), let μ : A →+ A := nsmulAddMonoidHom n; Nat.card μ.range * Nat.card μ.ker = Nat.card A ∧ Nat.card μ.ker = Nat.card (A ⧸ μ.range)) ∧ (∀ (p : ℕ), Nat.Prime p → IsUnit (algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ))) := by sorry

end OMA.S_mo_260796
