import Mathlib

/-!
# Does the following first order approximation of the Kapranov-Vasserot infinitesimal loops still do any job?

Source: https://mathoverflow.net/questions/159831
Credit: @pankajarm

What is stated: the functor of points of the scheme of sections L^1(X), computed for affine
X = Spec A over a field k. The cone C_{T,0}(X) is Spec of the fiber product ring
k ×_A A[ε] (coneRing), and an R-point of L^1(X) is a section of the base change of the
projection to T, i.e. a k[ε]-algebra map from coneRing to R[ε] (a k-algebra map sending the
element ε of coneRing, coneEps, to ε). The theorem says that restricting such a map to the
elements ε·b (coneIncl, b in A) and taking the ε-coefficient (restr) is injective, and its image
is exactly the set of k-linear maps y : A → R with y 1 = 1. So L^1(Spec A) is the affine space
of unital k-linear functionals on A: it is representable in a simple way, but it only sees the
pointed vector space (A, 1) and forgets the multiplication of A.
Reading choices: X affine; the collapse of X×0 to a point is taken as the pushout of affine
schemes, whose ring is the fiber product k ×_A A[ε], encoded as the pairs (c, d) in k × A[ε]
with d mod ε equal to the image of c; R ranges over commutative k-algebras.
Asks left out: non-affine X, references to earlier occurrences, and the factorization semigroup
structure.
How it is settled: proved in the proof file by writing every element as c + ε·b and checking
that ε kills the ε-part, which forces the map to be c + ε·b ↦ c + ε·y(b).
-/

namespace OMA.S_mo_159831

open DualNumber TrivSqZeroExt

/-- The ring of functions of the first order cone over Spec A: the fiber product
k ×_A A[ε], i.e. pairs (c, d) with c in k, d in A[ε] and d mod ε equal to the image of c. -/
def coneRing (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Subalgebra k (k × DualNumber A) where
  carrier := {p | algebraMap k A p.1 = p.2.fst}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, fst_mul, map_mul] at *
    rw [hx, hy]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, fst_add, map_add] at *
    rw [hx, hy]
  algebraMap_mem' := by
    intro r
    simp [Prod.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl']

/-- The element ε of the cone ring, through which k[ε] maps to it. -/
def coneEps (k A : Type*) [Field k] [CommRing A] [Algebra k A] : coneRing k A :=
  ⟨(0, ε), by show algebraMap k A 0 = fst ε; simp⟩

/-- The element ε·b of the cone ring, for b in A. -/
def coneIncl (k A : Type*) [Field k] [CommRing A] [Algebra k A] (b : A) : coneRing k A :=
  ⟨(0, inr b), by show algebraMap k A 0 = fst (inr b : DualNumber A); simp⟩

/-- An R-point of the scheme of sections: a k[ε]-algebra map from the cone ring to R[ε],
that is a k-algebra map sending ε to ε. Its restriction to the ε·A part gives a map A → R. -/
def restr (k A R : Type*) [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
    (φ : {φ : coneRing k A →ₐ[k] DualNumber R // φ (coneEps k A) = ε}) : A → R :=
  fun b => snd (φ.1 (coneIncl k A b))

theorem main : ∀ (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A]
    (R : Type*) [CommRing R] [Algebra k R],
    Function.Injective (restr k A R) ∧
      Set.range (restr k A R) = {y : A → R | IsLinearMap k y ∧ y 1 = 1} := by sorry

end OMA.S_mo_159831
