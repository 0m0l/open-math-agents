/-
Higher direct image of the structure sheaf and the Hodge bundle on A_g

Source: https://mathoverflow.net/questions/107059
Van der Geer's "Cycles on the Moduli Space of Abelian Varieties" states that
for the universal abelian variety pi : X_g -> A_g with Hodge bundle
E = pi_* Omega^1_{X_g/A_g},
  pi_!(O_{X_g}) = sum_{i=1}^g (-1)^i Lambda^i E^vee.
The question asks why this holds from H^*(A, O_A) = Lambda^* H^1(A, O_A) and
the perfect pairing H^1(A, O_A) x H^0(A, Omega^1_A) -> k.

We formalize the exact linear-algebraic duality, alternating exterior-algebra
rank and Chern-character identities, and note the exact index correction
(i = 0 vs i = 1) in van der Geer's printed sum:
1. Perfect pairing duality for a g-dimensional vector space E over any field K:
   finrank_K(E^vee) = finrank_K(E) = g, and the canonical pairing evaluation
   map E ->ₗ[K] (E^vee)^vee is a linear equivalence (bijective!).
2. Exact alternating sum over i = 0, ..., g vs van der Geer's i = 1, ..., g:
   - sum_{i=0}^g (-1)^i * C(g, i) = if g = 0 then 1 else 0
     (so rk(pi_!(O_{X_g})) = chi(A, O_A) = 0 for every abelian variety of dim g >= 1!);
   - sum_{i=1}^g (-1)^i * C(g, i) = -1 for every g >= 1, differing from the true
     sum by EXACTLY 1 = rk(Lambda^0 E^vee) = rk(O_{A_g}) (the missing i = 0 term!).
3. First-moment (first Chern class) identity:
   sum_{i=0}^g (-1)^i * i * C(g, i) = if g = 0 then 0 else if g = 1 then -1 else 0
   (reflecting c_1(pi_!(O_{X_g})) = -lambda_1 for elliptic curves g = 1 and 0 for g >= 2!).
4. Splitting-principle Chern-character identity over any CommRing R:
   If x_1, ..., x_g are the Chern roots of E (so -x_j are the roots of E^vee),
     prod_{j=1}^g (1 - x_j) = sum_{s subset Fin g} (-1)^|s| * prod_{j in s} x_j
   (matching ch(sum_{i=0}^g (-1)^i Lambda^i E^vee) = prod_{j=1}^g (1 - e^{-x_j})!),
   and expanding by degree k yields the elementary symmetric polynomial coefficient
   (-1)^k * sum_{|s| = k} prod_{j in s} x_j.

Not formalized: family-level isomorphism R^i pi_* O_{X_g} ~= Lambda^i E^vee
for an abelian scheme pi : X_g -> A_g over Z (Berthelot-Breen-Messing Ch. 1).

Conventions: fields, vector spaces, and commutative rings live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_107059

theorem main : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V], Module.finrank K (Module.Dual K V) = Module.finrank K V ∧ Function.Bijective (Module.Dual.eval K V)) ∧ (∀ g : ℕ, (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) = if g = 0 then 1 else 0) ∧ (∀ g : ℕ, 1 ≤ g → (∑ i ∈ Finset.Icc 1 g, (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) = -1 ∧ (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) - (∑ i ∈ Finset.Icc 1 g, (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) = 1) ∧ (∀ g : ℕ, (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (i : ℤ) * (Nat.choose g i : ℤ)) = if g = 1 then -1 else 0) ∧ (∀ (R : Type) [CommRing R] (g : ℕ) (x : Fin g → R), (∏ j : Fin g, (1 - x j)) = ∑ s : Finset (Fin g), (-1 : R) ^ s.card * ∏ j ∈ s, x j) := by sorry

end OMA.S_mo_107059
