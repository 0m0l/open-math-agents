import Mathlib

/-!
# Orbifold resolution via hyperkahler quotients: the D2 ALF manifold

Arnav Tripathy and Max Zimet, *Orbifold resolution via hyperkahler quotients: the
D2 ALF manifold*, lemma labelled lem:regRep in Section 2 (subsection The flat
orbifold quotient).
https://arxiv.org/abs/2203.13730

Credit: @pankajarm

Lemma: for a finite group G and a unitary G-representation V, there is a vector v in V
such that the orbit G v is an orthonormal basis of V if and only if V is the regular
representation of G.

Formalization: V is a finite-dimensional complex inner product space and the unitary
representation is a group homomorphism rho from G to the linear isometry equivalences
of V. The orbit G v being an orthonormal basis is expressed by the family g to rho g v,
indexed by G, being orthonormal and spanning V. The regular representation is
EuclideanSpace C G (functions on G with the standard Hermitian inner product) with
G acting by left translation, (g f)(h) = f (g^-1 h); V is the regular representation
when there is a G-equivariant linear isometry equivalence between them (the paper
notes in its proof that unitary representations isomorphic as linear representations
are isomorphic as unitary representations, so this is the same notion).
-/

namespace OMA.S_arxiv_2203_13730

/-- Left regular action of `G` on `EuclideanSpace ℂ G`. -/
noncomputable def regular {G : Type} [Group G] [Fintype G] (g : G) (f : EuclideanSpace ℂ G) :
    EuclideanSpace ℂ G :=
  WithLp.toLp 2 (fun h => f (g⁻¹ * h))

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)),
    (∃ v : V, Orthonormal ℂ (fun g => ρ g v) ∧
        Submodule.span ℂ (Set.range (fun g => ρ g v)) = ⊤) ↔
    ∃ T : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] V, ∀ (g : G) (f : EuclideanSpace ℂ G),
        T (regular g f) = ρ g (T f) := by
  sorry

end OMA.S_arxiv_2203_13730
