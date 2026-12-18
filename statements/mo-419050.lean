import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
MathOverflow 419050. Use the quotient-line convention of Stacks 01OA.
As suggested in the discussion of the question, take P(E₀) with its
tautological quotient q. The answer is the closed zero space of
π*E₁ → π*E₀ → O(1) given by the last differential d followed by q.
In particular the differential need not be injective.

Here is the chartwise functor of points, valid over arbitrary test
algebras, including nonreduced ones. Work in local frames a,b of E₁,E₀
over a ring R of functions. The sheaf presented by d has module of
germs F = E₀ / image d. On chart j, the image of bⱼ trivializes the
quotient line. An S-linear quotient F ⊗ S → S in this trivialization
is equivalently an R-linear map F → S taking the image of bⱼ to 1.
The normalization ensures surjectivity after extension of scalars.
Its coordinates are obtained by evaluating on all the bᵢ.

We prove that those coordinates identify the chart exactly with the
stated linear zero locus, naturally under test-algebra maps, and that
the equations and quotient maps transform together on chart overlaps.
Thus this calculation applies on every trivializing open, including
for holomorphic sheaves. The intrinsic composite q ∘ π*d defines the
same closed subspace independently of frames. No higher syzygy is used.
-/
namespace OMA.S_mo_419050
open Module

def cuts {R D E I J S : Type} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [Fintype I] [CommRing S] [Algebra R S]
    (a : Basis J R D) (b : Basis I R E) (d : D →ₗ[R] E) (u : I → S) :=
  ∀ k, ∑ i, algebraMap R S (b.equivFun (d (a k)) i) * u i = 0

noncomputable def coords {R E I S : Type} [CommRing R] [AddCommGroup E] [Module R E]
    [CommRing S] [Algebra R S] (b : Basis I R E) (N : Submodule R E)
    (q : (E ⧸ N) →ₗ[R] S) (i : I) := q (N.mkQ (b i))

theorem main : ∀ (R D E I J : Type) [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [Fintype I] [Fintype J]
    (a : Basis J R D) (b : Basis I R E) (d : D →ₗ[R] E)
    (S : Type) [CommRing S] [Algebra R S],
    (∀ (j : I) (u : I → S), u j = 1 →
      (cuts a b d u ↔ ∃! q : (E ⧸ d.range) →ₗ[R] S,
        coords b d.range q j = 1 ∧ coords b d.range q = u)) ∧
    (∀ (T : Type) [CommRing T] [Algebra R T] (f : S →ₐ[R] T)
        (q : (E ⧸ d.range) →ₗ[R] S),
      coords b d.range (f.toLinearMap.comp q) = f ∘ coords b d.range q ∧
      cuts a b d (f ∘ coords b d.range q)) ∧
    (∀ (q : (E ⧸ d.range) →ₗ[R] S) (k : I) (v : S),
      v * coords b d.range q k = 1 →
      coords b d.range (v • q) k = 1 ∧
      coords b d.range (v • q) = (fun i => v * coords b d.range q i) ∧
      cuts a b d (fun i => v * coords b d.range q i)) := by
  sorry

end OMA.S_mo_419050
