import Mathlib

/-!
# Hopf–Borel over a polynomial ring

Source https://mathoverflow.net/questions/123053

We give a finite free counterexample over the polynomial ring over the
perfect field of two elements. The grading is recorded by a homogeneous
basis with one basis vector in each of degrees 0, 2, 4, and 6.

The conclusion rules out even an augmented algebra decomposition into two
factors both larger than the base ring. Every finite tensor decomposition
into singly generated Hopf algebras would therefore either have two
nontrivial factors (group one against the others), or identify the algebra
with a singly generated factor or the base ring.
-/

namespace OMA.S_mo_123053

open scoped TensorProduct

abbrev Base := Polynomial (ZMod 2)

/-- A homogeneous basis records the grading and its compatibility with the
product, coproduct, counit and antipode. -/
structure Grading (S A : Type) [CommRing S] [CommRing A] [HopfAlgebra S A] where
  basis : Module.Basis (Fin 4) S A
  one_eq : basis 0 = 1
  mul_homogeneous : ∀ i j k : Fin 4, k.val ≠ i.val + j.val →
    basis.repr (basis i * basis j) k = 0
  comul_homogeneous : ∀ i j k : Fin 4, j.val + k.val ≠ i.val →
    (basis.tensorProduct basis).repr (Coalgebra.comul (R := S) (basis i)) (j, k) = 0
  counit_homogeneous : ∀ i : Fin 4, i ≠ 0 → Coalgebra.counit (R := S) (basis i) = 0
  antipode_eq : ∀ i : Fin 4, HopfAlgebra.antipode S (basis i) = basis i

/-- For every binary tensor splitting preserving the augmentations, one
factor consists of scalars. -/
def TensorIndecomposable (S A : Type) [CommRing S] [CommRing A] [Algebra S A]
    (aug : A →ₐ[S] S) : Prop :=
  ∀ (B C : Type) [CommRing B] [CommRing C] [Algebra S B] [Algebra S C]
    (augB : B →ₐ[S] S) (augC : C →ₐ[S] S) (e : B ⊗[S] C ≃ₐ[S] A),
    aug.comp e.toAlgHom = Algebra.TensorProduct.lift augB augC (fun _ _ => Commute.all _ _) →
    Function.Surjective (algebraMap S B) ∨ Function.Surjective (algebraMap S C)

/-- A connected graded, cocommutative Hopf algebra over the polynomial
ring that admits no tensor decomposition of the claimed kind. -/
structure Counterexample where
  carrier : Type
  [ring : CommRing carrier]
  [hopf : HopfAlgebra Base carrier]
  cocomm : Coalgebra.IsCocomm Base carrier
  free : Module.Free Base carrier
  finite : Module.Finite Base carrier
  grading : Grading Base carrier
  not_monogenic : ∀ x : carrier, Algebra.adjoin Base ({x} : Set carrier) ≠ ⊤
  indecomposable : TensorIndecomposable Base carrier (Bialgebra.counitAlgHom Base carrier)

theorem main : Nonempty Counterexample := by sorry

end OMA.S_mo_123053
