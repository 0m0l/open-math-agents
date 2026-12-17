import Mathlib.Logic.Basic

namespace OMA.S_mo_309113

/-- A finite decomposition of a space of points into pieces labeled by strata with dimensions,
    together with the closure of each piece as a predicate on points. -/
structure FiniteDecomp (Pt Idx : Type) where
  piece : Pt → Idx
  dim : Idx → Nat
  inClosure : Idx → Pt → Prop

/-- Weak CW-skeleton condition: every point in the closure of a piece lies either in
    the piece itself or in a piece of strictly lower dimension. -/
def WeakSkeletonCond {Pt Idx : Type} (D : FiniteDecomp Pt Idx) : Prop :=
  ∀ i : Idx, ∀ x : Pt, D.inClosure i x → D.piece x = i ∨ D.dim (D.piece x) < D.dim i

/-- Stratification frontier condition: if the closure of stratum i meets stratum j,
    then the entire stratum j is contained in the closure of stratum i. -/
def FrontierCond {Pt Idx : Type} (D : FiniteDecomp Pt Idx) : Prop :=
  ∀ i j : Idx, (∃ x : Pt, D.piece x = j ∧ D.inClosure i x) →
    ∀ y : Pt, D.piece y = j → D.inClosure i y

/-- Concrete 3-point finite decomposition illustrating a 2-cell whose boundary meets only
    a proper subset of a 1-cell (satisfies CW skeleton condition, violates frontier condition). -/
def cwNotStratified : FiniteDecomp (Fin 3) (Fin 2) where
  piece x := if x.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  dim i := if i.val = 0 then 1 else 2
  inClosure i x := if i.val = 0 then x.val < 2 else x.val = 2 ∨ x.val = 0

/-- Goresky-MacPherson perversity function p : Nat -> Nat on strata of codimension k >= 2. -/
def IsPerversity (p : Nat → Nat) : Prop :=
  p 2 = 0 ∧ ∀ k : Nat, 2 ≤ k → p k ≤ p (k + 1) ∧ p (k + 1) ≤ p k + 1

/-- Complementary (dual) perversity q(k) = (k - 2) - p(k). -/
def dualPerv (p : Nat → Nat) (k : Nat) : Nat := (k - 2) - p k

def zeroPerv (_ : Nat) : Nat := 0
def topPerv (k : Nat) : Nat := k - 2
def lowerMidPerv (k : Nat) : Nat := (k - 2) / 2
def upperMidPerv (k : Nat) : Nat := (k - 1) / 2

/-- Ordinary cellular/singular Betti numbers of the suspension Sigma(L) of a connected
    closed oriented (n - 1)-manifold L with Betti profile b : Nat -> Nat. -/
def ordSuspBetti (b : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then 1
  else if i = 1 then 0
  else b (i - 1)

/-- Goresky-MacPherson intersection Betti numbers I^p b_i(Sigma L) of the n-dimensional
    stratified pseudomanifold Sigma(L) with two isolated cone singularities of codimension n,
    determined by the cone formula cutoff c_p = n - 1 - p(n) and Mayer-Vietoris. -/
def ihSuspBetti (n : Nat) (p : Nat → Nat) (b : Nat → Nat) (i : Nat) : Nat :=
  let cutoff := n - 1 - p n
  if i < cutoff then b i
  else if i = cutoff then 0
  else b (i - 1)

/-- Betti profile of the 2-torus T^2: (b_0, b_1, b_2) = (1, 2, 1). -/
def torusBetti (j : Nat) : Nat :=
  if j = 0 then 1
  else if j = 1 then 2
  else if j = 2 then 1
  else 0

/-- CW-complex cell decompositions vs stratifications and Goresky-MacPherson intersection homology:
    (1) Strict separation: cwNotStratified satisfies WeakSkeletonCond but violates FrontierCond;
    (2) Perversity bounds and duality: every perversity p satisfies p(k) <= k - 2 for k >= 2,
        its dual q = dualPerv p is a valid perversity, dualPerv is involutive on k >= 2, and
        p(k) + q(k) = k - 2;
    (3) Canonical perversities: zeroPerv, topPerv, lowerMidPerv, and upperMidPerv are all valid
        perversities, with dualPerv zeroPerv = topPerv and dualPerv lowerMidPerv = upperMidPerv
        for all k >= 2;
    (4) General Intersection Poincare Duality for suspensions: for every n >= 2, valid perversity p,
        and Poincare-duality Betti profile b of a closed oriented (n - 1)-manifold L,
        I^p b_i(Sigma L) = I^(dualPerv p) b_{n - i}(Sigma L) for all i <= n;
    (5) Contrast with cellular homology on Sigma(T^2): ordinary cellular Betti numbers violate
        Poincare duality (b_1 = 0 != 2 = b_2), whereas lower/upper middle intersection Betti
        numbers satisfy Poincare duality in all degrees i <= 3. -/
theorem main :
    (WeakSkeletonCond cwNotStratified ∧ ¬ FrontierCond cwNotStratified) ∧
    (∀ p : Nat → Nat, IsPerversity p →
      (∀ k : Nat, 2 ≤ k → p k ≤ k - 2) ∧
      IsPerversity (dualPerv p) ∧
      (∀ k : Nat, 2 ≤ k → dualPerv (dualPerv p) k = p k) ∧
      (∀ k : Nat, 2 ≤ k → p k + dualPerv p k = k - 2)) ∧
    (IsPerversity zeroPerv ∧
      IsPerversity topPerv ∧
      IsPerversity lowerMidPerv ∧
      IsPerversity upperMidPerv ∧
      (∀ k : Nat, 2 ≤ k → dualPerv zeroPerv k = topPerv k) ∧
      (∀ k : Nat, 2 ≤ k → dualPerv lowerMidPerv k = upperMidPerv k)) ∧
    (∀ (n : Nat) (p : Nat → Nat) (b : Nat → Nat),
      2 ≤ n →
      IsPerversity p →
      (∀ j : Nat, j ≤ n - 1 → b j = b (n - 1 - j)) →
      ∀ i : Nat, i ≤ n →
        ihSuspBetti n p b i = ihSuspBetti n (dualPerv p) b (n - i)) ∧
    (ordSuspBetti torusBetti 1 ≠ ordSuspBetti torusBetti 2 ∧
      ∀ i : Nat, i ≤ 3 →
        ihSuspBetti 3 lowerMidPerv torusBetti i =
          ihSuspBetti 3 upperMidPerv torusBetti (3 - i)) := by
  sorry

end OMA.S_mo_309113
