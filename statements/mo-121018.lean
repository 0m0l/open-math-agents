import Mathlib

/-!
# Noncentral intersections of a minisotropic torus of GL_n(k) with a Levi subgroup
Source: https://mathoverflow.net/questions/121018

The asker wants to know when the F-points T^F of a minisotropic maximal torus of a split
reductive group can meet a Levi subgroup L^F of a proper parabolic outside the center, and
guesses (for GL(4,k)) that this does happen. We settle the question for the Coxeter-type
tori of GL_n(k): T^F = E^x acting by multiplication on the k-vector space E, where E/k is a
field extension of degree n >= 2 of a finite field k (inside G^F = GL_k(E); the center
Z is the group of scalars k^x).

* T^F is minisotropic: T^F stabilises no k-subspace except 0 and E (a subgroup of GL_k(E)
  lies in a proper parabolic iff it stabilises a proper nonzero subspace).
* T^F meets the Levi subgroup of a proper parabolic non-centrally if and only if n is not prime.
  A Levi subgroup of a proper parabolic is the stabiliser of a decomposition of E into at
  least two nonzero subspaces; it lies in the stabiliser of a two-block coarsening, so it
  suffices to quantify over decompositions E = V1 (+) V2 with V1, V2 nonzero (every Levi
  is conjugate to a standard one, so ranging over all decompositions covers all conjugates).
  For n prime this recovers the asker's case (b) (GL(p,k)), and for n = 4 it proves the
  asker's belief for GL(4,k).
-/

namespace OMA.S_mo_121018

theorem main : ∀ (k E : Type) [Field k] [Finite k] [Field E] [Algebra k E] (n : ℕ),
    Module.finrank k E = n → 2 ≤ n →
    ((∀ W : Submodule k E, (∀ x : Eˣ, ∀ w ∈ W, (x : E) * w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ((∃ V1 V2 : Submodule k E, IsCompl V1 V2 ∧ V1 ≠ ⊥ ∧ V2 ≠ ⊥ ∧
        ∃ x : Eˣ, (x : E) ∉ Set.range (algebraMap k E) ∧
          (∀ v ∈ V1, (x : E) * v ∈ V1) ∧ (∀ v ∈ V2, (x : E) * v ∈ V2)) ↔ ¬ n.Prime)) := by
  sorry

end OMA.S_mo_121018
