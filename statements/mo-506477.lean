import Mathlib

/-!
# An intrinsic Hessian for Artinian Gorenstein local rings

Source: https://mathoverflow.net/questions/506477

For an Artinian local ring A with maximal ideal m, take the symmetric A-bilinear
map m × m → A given by multiplication. Its values lie in m². This defines the
form directly over the ring, including in mixed characteristic. Its matrix in a
minimal system of generators x is the matrix (x_i x_j) over A. Finite generating
systems exist, and the congruence formula below applies in particular to changes
between minimal systems.

In a Macaulay presentation A = S / Ann(F), the map [p] ↦ p · F identifies A
with the cyclic inverse system. The first-order intertwining law in
`ApolarChart` is the action of the coordinate variables under this map.
Sending each entry x_i x_j into the cyclic module gives the entire Hessian of F.
For ordinary differential apolarity these entries are iterated partial
derivatives. For monomial contraction they are iterated contractions, using
the divided-power basis. This latter convention works in any characteristic.

An intrinsic matrix here means the bilinear form together with its change of
generators law. Choosing a cyclic generator of a dualizing module identifies A
with that module. A different generator multiplies the represented entries by
a unit of A.
-/

open scoped BigOperators Pointwise

namespace OMA.S_mo_506477

/-- The symmetric multiplication form on an ideal. The intrinsic local Hessian
uses the maximal ideal. -/
def hessian {A : Type*} [CommRing A] (m : Ideal A) :
    m →ₗ[A] m →ₗ[A] A where
  toFun x :=
    { toFun := fun y => (x : A) * y
      map_add' := fun y z => mul_add (x : A) y z
      map_smul' := fun r y => by
        change (x : A) * (r * (y : A)) = r * ((x : A) * y)
        ac_rfl }
  map_add' x y := by
    ext z
    exact add_mul (x : A) y z
  map_smul' r x := by
    ext z
    change (r * (x : A)) * (z : A) = r * ((x : A) * z)
    exact mul_assoc _ _ _

/-- The entries of the form in a system of ideal generators. -/
def hessianMatrix {A ι : Type*} [CommRing A] {m : Ideal A} (x : ι → m) :
    Matrix ι ι A :=
  fun i j => hessian m (x i) (x j)

/-- A cyclic inverse-system realization of A with coordinate operators D.
In apolar notation, the underlying map sends [p] to p acting on F. -/
structure ApolarChart {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    {m : Ideal A} (x : ι → m) (D : ι → MvPolynomial ι k → MvPolynomial ι k) where
  orbit : A →ₗ[k] MvPolynomial ι k
  injective : Function.Injective orbit
  coordinate_action : ∀ i a, orbit ((x i : A) * a) = D i (orbit a)

/-- The coefficients of a functional in the monomial-dual basis, after multiplication
by a ring element. The functional is the constant coefficient in an apolar realization. -/
noncomputable def dualCoeff {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    {m : Ideal A} (x : ι → m) (ell : A →ₗ[k] k) (a : A) (d : ι →₀ ℕ) : k :=
  ell (a * MvPolynomial.aeval (fun i => (x i : A)) (MvPolynomial.monomial d (1 : k)))

/-- The existence, naturality, and coordinate formulas for the intrinsic Hessian.
For a generating tuple in a local ring, minimality means that every relation
has all its coefficients in the maximal ideal. In the coordinate change between
minimal tuples, the comparison matrix is invertible over the local ring.
The final clause gives every coefficient of the contraction Hessian directly from
the apolar functional. -/
theorem main :
    (∀ (A : Type*) [CommRing A] [IsLocalRing A] [IsArtinianRing A],
      ∃ s : Finset A, Ideal.span (s : Set A) = IsLocalRing.maximalIdeal A) ∧
    (∀ (A : Type*) [CommRing A] (m : Ideal A) (a b : m),
      hessian m a b = hessian m b a ∧ hessian m a b ∈ m ^ 2) ∧
    (∀ (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (e : A ≃+* B) (a b : IsLocalRing.maximalIdeal A)
      (a' b' : IsLocalRing.maximalIdeal B), (a' : B) = e a → (b' : B) = e b →
      hessian (IsLocalRing.maximalIdeal B) a' b' =
        e (hessian (IsLocalRing.maximalIdeal A) a b)) ∧
    (∀ (A ι κ : Type*) [CommRing A] [Fintype ι] (m : Ideal A)
      (x : ι → m) (y : κ → m) (P : Matrix κ ι A),
      (∀ i, (y i : A) = ∑ j, P i j * (x j : A)) →
      hessianMatrix y = P * hessianMatrix x * P.transpose) ∧
    (∀ (A ι : Type*) [CommRing A] [IsLocalRing A] [Fintype ι] [DecidableEq ι]
      (x y : ι → IsLocalRing.maximalIdeal A),
      Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A →
      Ideal.span (Set.range fun i => (y i : A)) = IsLocalRing.maximalIdeal A →
      (∀ c : ι → A, (∑ j, c j * (x j : A)) = 0 →
        ∀ j, c j ∈ IsLocalRing.maximalIdeal A) →
      ∃ P : Matrix ι ι A, IsUnit P ∧ hessianMatrix y = P * hessianMatrix x * P.transpose) ∧
    (∀ (k A ι : Type*) [Field k] [CommRing A] [Algebra k A]
      (m : Ideal A) (x : ι → m)
      (P : ApolarChart (k := k) x (fun i f => MvPolynomial.pderiv i f)),
      (fun i j => P.orbit (hessianMatrix x i j)) =
        fun i j => MvPolynomial.pderiv i (MvPolynomial.pderiv j (P.orbit 1))) ∧
    (∀ (k A ι : Type*) [Field k] [CommRing A] [Algebra k A]
      (m : Ideal A) (x : ι → m) (ell : A →ₗ[k] k)
      (F : MvPolynomial ι k), (∀ d, F.coeff d = dualCoeff x ell 1 d) →
      ∀ i j d, (F.divMonomial (Finsupp.single j 1) |>.divMonomial (Finsupp.single i 1)).coeff d =
        dualCoeff x ell (hessianMatrix x i j) d) := by
  sorry

end OMA.S_mo_506477
