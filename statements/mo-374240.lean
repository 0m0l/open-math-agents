import Mathlib

/-!
# The commutator filtration of the jet groups G(n,k)
Source: https://mathoverflow.net/questions/374240

The asker studies G(n,k), the group of k-jets of self-maps of (C^n,0) with identity linear part,
i.e. the C-algebra automorphisms of J = C[[x_1,...,x_n]]/m^(k+1) = C[x_1,...,x_n]/m^(k+1) with
phi(x_m) - x_m in m^2 for every variable x_m, and asks for the space of its conjugacy classes and
for a reasonable combinatorial system describing the fibres of the map from G(2,k) to its set of
conjugacy classes.

Claim formalized (all n, k): for i, j >= 1 let G_i be the set of automorphisms phi of J with
phi(x_m) - x_m in m^i for all m (so G(n,k) = G_2 and G_(k+1) = 1). Then the commutator of an
element of G_i and an element of G_j lies in G_(i+j-1).

Consequences, which give the inductive structure of the conjugacy classes: the kernel G_k of the
truncation map G(n,k) -> G(n,k-1) is central in G(n,k) (take i = k, j = 2: the commutator lies in
G_(k+1) = 1); conjugate elements of G(n,k) have the same 2-jet (i = j = 2); G(n,k) is nilpotent
of class at most k-1. Hence the conjugacy classes of G(n,k) lying over a conjugacy class of
G(n,k-1) are the cosets in the vector group G_k (homogeneous degree-k vector fields) of the
subgroups formed by the commutators [h, f] that land in G_k: an iterated central extension, which
is the combinatorial system for the fibres.
-/

namespace OMA.S_mo_374240

open MvPolynomial

/-- The k-jet algebra C[x_1,...,x_n]/m^(k+1), m the ideal of the variables. -/
abbrev Jet (n k : ℕ) : Type := MvPolynomial (Fin n) ℂ ⧸ (idealOfVars (Fin n) ℂ) ^ (k + 1)

/-- The coordinate function x_m in the jet algebra. -/
noncomputable abbrev xJ (n k : ℕ) (m : Fin n) : Jet n k := Ideal.Quotient.mk _ (X m)

/-- The maximal ideal of the jet algebra. -/
noncomputable abbrev mJ (n k : ℕ) : Ideal (Jet n k) :=
  (idealOfVars (Fin n) ℂ).map (Ideal.Quotient.mk _)

theorem main : ∀ (n k i j : ℕ) (φ ψ : Jet n k ≃ₐ[ℂ] Jet n k), 1 ≤ i → 1 ≤ j →
    (∀ m, φ (xJ n k m) - xJ n k m ∈ mJ n k ^ i) →
    (∀ m, ψ (xJ n k m) - xJ n k m ∈ mJ n k ^ j) →
    ∀ m, (φ * ψ * φ⁻¹ * ψ⁻¹) (xJ n k m) - xJ n k m ∈ mJ n k ^ (i + j - 1) := by
  sorry

end OMA.S_mo_374240
