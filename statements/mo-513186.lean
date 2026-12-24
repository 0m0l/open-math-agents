import Mathlib.Init

/-!
An obstruction even for very elementary finite presentation data.
Let S=Y=Spec ℤ, X=D(2), u the open immersion, and take the property
"has empty source", stable under arbitrary base change. On Spec A
it says A[1/2] is zero. Write eq m n for equality of natural multiples
of 1 in A. In fraction coordinates 1/1=0/1 iff they become equal
after multiplying by a power of 2. For the test schemes Wₙ=Spec ℤ/2ⁿ⁺¹
the equality is ordinary congruence.

We rule out even the following necessary local diagram of a representing
scheme T, without assuming T affine, quasi-compact or separated. Record
the centers T(𝔽₂), an affine open cover with the integer equalities on
each chart, and a factorization Wₙ→T whenever the test succeeds.
Their restrictions to Spec 𝔽₂ must coincide by uniqueness. A Wₙ has
only one point, so a chart containing its center contains the whole
map. The ring homomorphism of that chart into ℤ/2ⁿ⁺¹ must therefore
preserve all equalities of integers. We only need these necessary
conditions on the charts. The conclusion excludes any scheme, in
particular any open or closed subscheme.
-/

namespace OMA.S_mo_513186

def emptyAfterInvertingTwo (eq : Nat → Nat → Prop) : Prop :=
  ∃ k : Nat, eq (2^k * 1) (2^k * 0)

def test (n : Nat) (a b : Nat) := a % (2^(n+1)) = b % (2^(n+1))

theorem main :
    (∀ n, emptyAfterInvertingTwo (test n)) ∧
    ∀ (Center Chart : Type) (inside : Chart → Center → Prop)
      (eq : Chart → Nat → Nat → Prop),
      (∀ p, ∃ i, inside i p) →
      (∀ i, emptyAfterInvertingTwo (eq i)) →
      (∀ p q : Center, p=q) →
      ¬ (∀ n, emptyAfterInvertingTwo (test n) →
         ∃ p, ∀ i, inside i p → ∀ a b, eq i a b → test n a b) := by
  sorry
end OMA.S_mo_513186
