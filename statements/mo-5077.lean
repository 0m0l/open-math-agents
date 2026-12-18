import Mathlib

/-!
# MathOverflow 5077: Continuous representations G_F \to GL_n(C) are actually continuous for the discrete topology.

Source: https://mathoverflow.net/questions/5077
Credit: @YevhenDiachenko0

For the absolute Galois group G_F of a finite extension F of Q_p, every continuous representation
G_F -> GL_n(C) is continuous for the discrete topology on GL_n(C). The question asks for a proof using
only that G_F is totally disconnected, and: does this statement hold for any totally disconnected group?

`main` is that last claim, read literally: for every topological group `G` whose underlying space is
totally disconnected (Mathlib's `TotallyDisconnectedSpace`; no compactness or local compactness is
assumed, as in the question), every `n` and every continuous homomorphism `ρ : G →* GL (Fin n) ℂ`
(usual topology on `GL (Fin n) ℂ`), the preimage of EVERY subset of `GL (Fin n) ℂ` is open, i.e. `ρ` is
continuous for the discrete topology on the target.
(The claim is false as stated: the rationals with their usual topology and q -> exp q for n = 1.
It does hold for locally compact totally disconnected groups, by van Dantzig and no small subgroups.)
-/

namespace OMA.S_mo_5077

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] (n : ℕ) (ρ : G →* GL (Fin n) ℂ), Continuous ρ →
    ∀ U : Set (GL (Fin n) ℂ), IsOpen (ρ ⁻¹' U) := by
  sorry

end OMA.S_mo_5077
