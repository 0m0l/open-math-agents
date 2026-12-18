import Mathlib

/-!
# Induced hermitian module

Source: https://mathoverflow.net/questions/59299
Credit: @pankajarm

What is stated:
Given a group G, a subgroup H of G, a commutative ring k with an involution,
and an H-representation (V, rho) equipped with a k-sesquilinear hermitian form B
that is hermitian with respect to the involution h -> h^{-1} on k[H]
(meaning B (rho h v) w = B v (rho h^{-1} w)), there exists a k-sesquilinear
hermitian form B_G on the induced G-representation Ind_H^G(V) that is hermitian
with respect to g -> g^{-1} on k[G], restricts to B along the canonical
inclusion V -> Ind_H^G(V), and is non-degenerate whenever B is non-degenerate.

Reading choices:
- An H-module over k[H] is represented as a k-linear representation
  rho : Representation k H V, and its induction to G is Mathlib's
  Representation.ind H.subtype rho on Representation.IndV H.subtype rho.
- A hermitian form on V with respect to the involution h -> h^{-1} on k[H]
  is formalized as a k-sesquilinear form B : V ->_l[k] V ->_sl[starRingEnd k] k
  satisfying star (B v w) = B w v and B (rho h v) w = B v (rho h^{-1} w).
- Compatibility on the induced G-module requires both G-hermiticity
  (B_G (ind g x) y = B_G x (ind g^{-1} y)) and agreement with B on the
  canonical copy of V via IndV.mk 1, ruling out the trivial zero form.
  Preservation of non-degeneracy is also included.

Asks left out:
The secondary reference request for beginner-level reading is not a
mathematical statement and is omitted.

How it is settled:
Proved affirmatively for arbitrary groups G and subgroups H (no finiteness
assumption needed) by decomposing Ind_H^G(V) as a direct sum (Finsupp) of
copies of V indexed by right cosets of H in G and taking the orthogonal direct
sum of copies of B.
-/

namespace OMA.S_mo_59299

theorem main :
    ∀ (k G V : Type) [CommRing k] [StarRing k] [Group G] (H : Subgroup G)
      [AddCommGroup V] [Module k V] (ρ : Representation k H V)
      (B : V →ₗ[k] V →ₛₗ[starRingEnd k] k),
      (∀ v w, star (B v w) = B w v) →
      (∀ (h : H) (v w : V), B (ρ h v) w = B v (ρ h⁻¹ w)) →
      ∃ B_G : Representation.IndV H.subtype ρ →ₗ[k]
          Representation.IndV H.subtype ρ →ₛₗ[starRingEnd k] k,
        (∀ x y, star (B_G x y) = B_G y x) ∧
        (∀ (g : G) (x y : Representation.IndV H.subtype ρ),
          B_G (Representation.ind H.subtype ρ g x) y =
            B_G x (Representation.ind H.subtype ρ g⁻¹ y)) ∧
        (∀ v w : V,
          B_G (Representation.IndV.mk H.subtype ρ 1 v)
            (Representation.IndV.mk H.subtype ρ 1 w) = B v w) ∧
        ((∀ v, (∀ w, B v w = 0) → v = 0) →
          ∀ x, (∀ y, B_G x y = 0) → x = 0) := by
  sorry

end OMA.S_mo_59299
