import Mathlib

/-!
# Singling out irreducible components

This answers the update to H. A. Helfgott's MathOverflow question, which asks whether
equations of degree $O(D^2)$ or $O(nD^2)$ suffice to single out a prescribed
top-dimensional component of an affine algebraic set defined in $n$ variables in degree
at most $D$. The update already records the failure of $O(nD)$. The Gröbner basis
remark is ancillary. [MathOverflow question](https://mathoverflow.net/questions/391224)

Both quadratic bounds fail over every algebraically closed field. For $D=m+2$, with
$m\ge1$, the three equations are $y^{m+2}-z^{m+1}=0$, $z^{m+2}-w^{m+1}=0$,
and $yw-x^m z^2=0$. The two components are the $x$-axis and the graph of the three
powers of $x$ with exponents $a=m(m+1)^2$, $b=m(m+1)(m+2)$, $c=m(m+2)^2$.
Both have dimension one. To retain the graph as the only top-dimensional component, at
least one additional equation must have total degree at least $a=(D-2)(D-1)^2$.
This rules out a bound uniform in $D$ for $n=4$. Setting the extra coordinates to zero
yields the same lower bound in any fixed $n\ge4$, so even allowing thresholds in both $n$
and $D$ gives no uniform bound $BnD^2$. This also excludes $BD^2$, since
$BD^2\le BnD^2$ for $n\ge1$.

By the Nullstellensatz over an algebraically closed field, irreducible components of the
common zero set of equations $S$ correspond to minimal primes over Ideal.span S.
Their dimensions are the Krull dimensions of the prime quotients. Intersecting with a
zero set of equations $T$ replaces the span by Ideal.span S ⊔ Ideal.span T.
The sets of equations are arbitrary, as the zero sets depend only on the generated ideals.
OnlyTopComponent requires the specified component to remain a component of the
intersection and every other component to have strictly smaller dimension.

Daniele Dona's example, which generalizes an example of Noam Elkies, gives a quadratic
lower bound in three variables. The fourth variable and the coupled power equations above
raise the lower bound to cubic. We found no prior reference for this family.
[Dona's comment](https://mathoverflow.net/questions/391224#comment997759_391224)
[Elkies's answer](https://mathoverflow.net/a/92520)
-/

namespace OMA.S_mo_391224

open MvPolynomial

abbrev Ambient (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin n) K

def a (m : ℕ) := m * (m + 1) ^ 2
def b (m : ℕ) := m * (m + 1) * (m + 2)
def c (m : ℕ) := m * (m + 2) ^ 2

def equations (K : Type*) [Field K] (m : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    Set (Ambient K n) :=
  let x : Ambient K n := X (Fin.castLE hn 0)
  let y : Ambient K n := X (Fin.castLE hn 1)
  let z : Ambient K n := X (Fin.castLE hn 2)
  let w : Ambient K n := X (Fin.castLE hn 3)
  {y ^ (m + 2) - z ^ (m + 1), z ^ (m + 2) - w ^ (m + 1), y * w - x ^ m * z ^ 2} ∪
    (X '' {i : Fin n | 4 ≤ i.val})

noncomputable def graphMap (K : Type*) [Field K] (m n : ℕ) : Ambient K n →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C fun i =>
    if i.val = 0 then Polynomial.X
    else if i.val = 1 then Polynomial.X ^ a m
    else if i.val = 2 then Polynomial.X ^ b m
    else if i.val = 3 then Polynomial.X ^ c m
    else 0

noncomputable def axisMap (K : Type*) [Field K] (n : ℕ) : Ambient K n →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C fun i => if i.val = 0 then Polynomial.X else 0

def IsTopComponent {K : Type*} [Field K] {n : ℕ}
    (I P : Ideal (Ambient K n)) : Prop :=
  P ∈ I.minimalPrimes ∧ ∀ Q ∈ I.minimalPrimes,
    ringKrullDim (Ambient K n ⧸ Q) ≤ ringKrullDim (Ambient K n ⧸ P)

def OnlyTopComponent {K : Type*} [Field K] {n : ℕ}
    (I P : Ideal (Ambient K n)) : Prop :=
  P ∈ I.minimalPrimes ∧ ∀ Q ∈ I.minimalPrimes, Q ≠ P →
    ringKrullDim (Ambient K n ⧸ Q) < ringKrullDim (Ambient K n ⧸ P)

theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K],
    (∀ m : ℕ, 1 ≤ m →
      let S := equations K m (le_refl 4)
      let P := RingHom.ker (graphMap K m 4)
      let L := RingHom.ker (axisMap K 4)
      (∀ f ∈ S, f.totalDegree ≤ m + 2) ∧
      (Ideal.span S).minimalPrimes = {P, L} ∧ P ≠ L ∧
      ringKrullDim (Ambient K 4 ⧸ P) = 1 ∧ ringKrullDim (Ambient K 4 ⧸ L) = 1 ∧
      ∀ T : Set (Ambient K 4), OnlyTopComponent (Ideal.span S ⊔ Ideal.span T) P →
        ∃ f ∈ T, a m ≤ f.totalDegree) ∧
    (¬ ∃ (B n₀ D₀ : ℕ),
      ∀ (n D : ℕ) (S : Set (Ambient K n)) (P : Ideal (Ambient K n)),
        n₀ ≤ n → D₀ ≤ D → (∀ f ∈ S, f.totalDegree ≤ D) →
        IsTopComponent (Ideal.span S) P →
        ∃ T : Set (Ambient K n),
          (∀ f ∈ T, f.totalDegree ≤ B * n * D ^ 2) ∧
          OnlyTopComponent (Ideal.span S ⊔ Ideal.span T) P) := by
  sorry

end OMA.S_mo_391224
