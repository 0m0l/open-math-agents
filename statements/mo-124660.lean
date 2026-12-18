import Mathlib

/-!
# Correspondences T -> T for a finite Galois extension: Cor_k(T,T) is Z[G]
Source: https://mathoverflow.net/questions/124660
Exercise 1.11 of Mazza-Voevodsky-Weibel: for a finite Galois extension L/k with group G, T = Spec L,
Cor_k(T,T) is canonically Z[G], the morphism T -> S -> T being the sum of all g in G.
By definition Cor_k(T,T) is the free abelian group on the irreducible closed subsets of
T x_k T = Spec (L tensor_k L) (the finiteness and surjectivity over T are automatic since T is a point).
We prove: the irreducible closed subsets of Spec (L tensor_k L) are in canonical bijection with G,
the one attached to g being the graph of g, namely V(ker (a tensor b |-> a * g b)); and L tensor_k L is
reduced, so each of these components has multiplicity one (hence T -> S -> T, whose cycle is the whole
scheme T x_S T = T x_k T, is the sum of all graphs of g in G).
This covers the first two claims of the exercise (no separability hypothesis on k beyond Galois).
-/

open scoped TensorProduct

namespace OMA.S_mo_124660

/-- The graph morphism of `g`: `a tensor b |-> a * g b`. -/
noncomputable def graphMap (k L : Type*) [Field k] [Field L] [Algebra k L] (g : L ≃ₐ[k] L) :
    L ⊗[k] L →ₐ[k] L :=
  Algebra.TensorProduct.lift (AlgHom.id k L) g.toAlgHom (fun _ _ => Commute.all _ _)

theorem main : ∀ (k L : Type*) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [IsGalois k L],
    ∃ e : (L ≃ₐ[k] L) ≃ TopologicalSpace.IrreducibleCloseds (PrimeSpectrum (L ⊗[k] L)),
      (∀ g, (e g : Set (PrimeSpectrum (L ⊗[k] L))) =
        PrimeSpectrum.zeroLocus (RingHom.ker (graphMap k L g) : Set (L ⊗[k] L))) ∧
      IsReduced (L ⊗[k] L) := by
  sorry

end OMA.S_mo_124660
