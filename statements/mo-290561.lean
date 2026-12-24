import Mathlib.Tactic.Ring

namespace OMA.S_mo_290561

/-- A commutative ring in which 2 and 3 are invertible (modeling a rational Chow ring CH*(X)_Q). -/
structure ChowCoeffRing (R : Type) [CommRing R] where
  inv2 : R
  inv3 : R
  two_mul_inv2 : (2 : R) * inv2 = 1
  three_mul_inv3 : (3 : R) * inv3 = 1

/-- Vector bundle K-theory class up to codimension 3, encoded by (rank, c1, c2, c3). -/
structure BundleChern (R : Type) where
  rk : R
  c1 : R
  c2 : R
  c3 : R

/-- Element of the truncated rational Chow ring CH^0 + CH^1 + CH^2 + CH^3. -/
structure ChowClass (R : Type) where
  d0 : R
  d1 : R
  d2 : R
  d3 : R

/-- Whitney sum E (+) F on Chern classes via c(E (+) F) = c(E) * c(F) mod t^4. -/
def whitneySum {R : Type} [CommRing R] (E F : BundleChern R) : BundleChern R where
  rk := E.rk + F.rk
  c1 := E.c1 + F.c1
  c2 := E.c2 + E.c1 * F.c1 + F.c2
  c3 := E.c3 + E.c2 * F.c1 + E.c1 * F.c2 + F.c3

/-- Addition in the truncated Chow ring. -/
def chowAdd {R : Type} [CommRing R] (a b : ChowClass R) : ChowClass R where
  d0 := a.d0 + b.d0
  d1 := a.d1 + b.d1
  d2 := a.d2 + b.d2
  d3 := a.d3 + b.d3

/-- Multiplication in the truncated Chow ring R[t]/(t^4). -/
def chowMul {R : Type} [CommRing R] (a b : ChowClass R) : ChowClass R where
  d0 := a.d0 * b.d0
  d1 := a.d0 * b.d1 + a.d1 * b.d0
  d2 := a.d0 * b.d2 + a.d1 * b.d1 + a.d2 * b.d0
  d3 := a.d0 * b.d3 + a.d1 * b.d2 + a.d2 * b.d1 + a.d3 * b.d0

/-- Line bundle class O(D) with rank 1, c1 = d, c2 = c3 = 0. -/
def lineBundle {R : Type} [CommRing R] (d : R) : BundleChern R where
  rk := 1
  c1 := d
  c2 := 0
  c3 := 0

/-- The Chern character ch : K_0(X) -> CH*(X)_Q up to codimension 3:
ch0 = rk, ch1 = c1, ch2 = (1/2)(c1^2 - 2 c2), ch3 = (1/6)(c1^3 - 3 c1 c2 + 3 c3). -/
def chernChar {R : Type} [CommRing R] (C : ChowCoeffRing R) (E : BundleChern R) : ChowClass R where
  d0 := E.rk
  d1 := E.c1
  d2 := C.inv2 * (E.c1 * E.c1 - 2 * E.c2)
  d3 := C.inv2 * C.inv3 * (E.c1 * E.c1 * E.c1 - 3 * E.c1 * E.c2 + 3 * E.c3)

/-- Inverse of the Chern character recovering (rk, c1, c2, c3) from (ch0, ch1, ch2, ch3)
via Newton identities. -/
def chernFromChar {R : Type} [CommRing R] (C : ChowCoeffRing R) (a : ChowClass R) :
    BundleChern R where
  rk := a.d0
  c1 := a.d1
  c2 := C.inv2 * (a.d1 * a.d1) - a.d2
  c3 := 2 * a.d3 + C.inv2 * C.inv3 * (a.d1 * a.d1 * a.d1) - a.d1 * a.d2

/-- Higher-codimension analog of Pic(X) ~= CH^1(X) via the Chern character ch : K_0(X)_Q -> CH*(X)_Q:
1. Additivity on Whitney sums: ch(E (+) F) = ch(E) + ch(F);
2. Two-sided isomorphism between bundle Chern data and rational Chow classes up to codimension 3;
3. Line-bundle multiplicativity: ch(O(d1 + d2)) = ch(O(d1)) * ch(O(d2)) in CH*(X)_Q;
4. Codimension filtration (Grothendieck-Riemann-Roch factorial scaling on gr^p K_0):
   - on F^1 (rk = 0): ch1 = c1;
   - on F^2 (rk = c1 = 0): ch0 = ch1 = 0 and ch2 = -c2;
   - on F^3 (rk = c1 = c2 = 0): ch0 = ch1 = ch2 = 0 and 2 * ch3 = c3. -/
theorem main :
    (∀ (R : Type) [CommRing R] (C : ChowCoeffRing R) (E F : BundleChern R),
      chernChar C (whitneySum E F) = chowAdd (chernChar C E) (chernChar C F)) ∧
    (∀ (R : Type) [CommRing R] (C : ChowCoeffRing R) (E : BundleChern R),
      chernFromChar C (chernChar C E) = E) ∧
    (∀ (R : Type) [CommRing R] (C : ChowCoeffRing R) (a : ChowClass R),
      chernChar C (chernFromChar C a) = a) ∧
    (∀ (R : Type) [CommRing R] (C : ChowCoeffRing R) (d₁ d₂ : R),
      chernChar C (lineBundle (d₁ + d₂)) =
        chowMul (chernChar C (lineBundle d₁)) (chernChar C (lineBundle d₂))) ∧
    (∀ (R : Type) [CommRing R] (C : ChowCoeffRing R) (E : BundleChern R),
      (E.rk = 0 → (chernChar C E).d0 = 0 ∧ (chernChar C E).d1 = E.c1) ∧
      (E.rk = 0 → E.c1 = 0 →
        (chernChar C E).d0 = 0 ∧ (chernChar C E).d1 = 0 ∧ (chernChar C E).d2 = -E.c2) ∧
      (E.rk = 0 → E.c1 = 0 → E.c2 = 0 →
        (chernChar C E).d0 = 0 ∧ (chernChar C E).d1 = 0 ∧ (chernChar C E).d2 = 0 ∧
        2 * (chernChar C E).d3 = E.c3)) := by
  sorry

end OMA.S_mo_290561
