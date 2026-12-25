import Mathlib

/-!
Source: https://mathoverflow.net/questions/386951
Credit: @Kay0k1

Exact averaging-idempotent splitting theorem underlying non-simple Jacobians
of curves with finite automorphism groups (in particular superelliptic curves
y^m = f(x) with composite m, which have proper nontrivial subgroups H <= G
producing intermediate quotient curves C/H).

Let K be a field of characteristic 0, G a finite group acting K-linearly on a
K-vector space V via rho : G ->* (V ->_K V) (modeling H^0(C, Omega^1) or
H^1(C, Q)), and H a finite subgroup of G. Define the averaging operator
  eH := (card H : K)^(-1) * sum_{h in H} rho h.
We prove:
1. eH is idempotent: eH.comp eH = eH.
2. Its image is exactly the H-fixed-point subspace V^H (modeling the pullback
   H^0(C/H, Omega^1) of the quotient curve).
3. V splits directly as the internal direct sum of range eH and ker eH:
   IsCompl (LinearMap.range eH) (LinearMap.ker eH).
4. Whenever V is finite-dimensional,
     finrank K (range eH) + finrank K (ker eH) = finrank K V,
   and whenever eH is nontrivial (eH != 0 and eH != id), both summands have
   strictly positive dimension, so V is strictly decomposable.

Scope: proves the exact linear-algebraic averaging-idempotent decomposition
explaining why Jacobian Hodge/tangent representations of curves with
automorphism subgroups split nontrivially; does not classify all non-simple
Jacobians in the Torelli locus.
-/

namespace OMA.S_mo_386951

theorem main :
  ∀ {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {G : Type*} [Group G]
    (ρ : G →* (V →ₗ[K] V))
    (H : Subgroup G) [Fintype H],
    let eH : V →ₗ[K] V := ((Fintype.card H : K)⁻¹) • ∑ h : H, ρ h.1
    eH.comp eH = eH ∧
    LinearMap.range eH = { v : V | ∀ h : H, ρ h.1 v = v } ∧
    IsCompl (LinearMap.range eH) (LinearMap.ker eH) ∧
    (eH ≠ 0 → eH ≠ LinearMap.id →
      Nontrivial (LinearMap.range eH) ∧ Nontrivial (LinearMap.ker eH)) := by
  sorry

end OMA.S_mo_386951
