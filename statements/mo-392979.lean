import Mathlib

/-!
# Intersection of PGL₂(q₀) subgroups in PGL₂(q₀³)

Source: https://mathoverflow.net/questions/392979
Asked by Nick Gill.
Credit: @evnsnclr

This states the identity explicitly asked for in the first note. For each of the
three nontrivial intersection types, the order of the normalizer in G divided
by the order of the normalizer in H, minus one, equals the index of L in H.

The sentence introducing G and H and the reference to subfield subgroups mean
that F is the field of size q₀, K is the field of size q, and H is the image
of the entrywise field inclusion in PGL₂(K). PGL₂ is GL₂ modulo its center,
which consists of the nonzero scalar matrices. The sentence beginning
‘Now assume’ gives q = q₀³ and q₀ > 3. Following the three numbered cases,
Cₙ means a cyclic group of order n, and [q₀] means the additive group of F
(the elementary abelian group of order q₀).

Not stated here: the intersection classification for arbitrary odd extension
degree, the separate conjugacy and conjugate-count assertions, and the
suggestion of a group action. The first note singles out the normalizer identity.

For q₀ = 4 and 5, I enumerated projective matrices over the field of size q₀³
and its subfield of size q₀. For each of the two cyclic orders and the subgroup
of upper unitriangular matrices over the subfield, I counted the matrices
normalizing the subgroup and compared the quotient minus one with the index
computed from the enumerated size of H. In the order C_{q₀-1}, C_{q₀+1}, [q₀],
both sides gave 20, 12, 15 for q₀ = 4 and 30, 20, 24 for q₀ = 5.
-/

namespace OMA.S_mo_392979

abbrev PGL₂ (K : Type*) [Field K] :=
  Matrix.GeneralLinearGroup (Fin 2) K ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)

def subfieldPGL₂ {F K : Type*} [Field F] [Field K] (i : F →+* K) :
    Subgroup (PGL₂ K) :=
  ((QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K))).comp
    (Matrix.GeneralLinearGroup.map i)).range

def intersectionType (F : Type*) [Field F] (A : Type*) [Group A] : Prop :=
  (IsCyclic A ∧ Nat.card A = Nat.card F - 1) ∨
  (IsCyclic A ∧ Nat.card A = Nat.card F + 1) ∨
  Nonempty (A ≃* Multiplicative F)

theorem main :
    ∀ (F K : Type*) [Field F] [Field K] [Finite F] [Finite K] (i : F →+* K),
      3 < Nat.card F → Nat.card K = (Nat.card F) ^ 3 →
      let H := subfieldPGL₂ i
      ∀ L : Subgroup (PGL₂ K), L ≤ H → intersectionType F L →
        let N := Subgroup.normalizer (L : Set (PGL₂ K))
        Nat.card N / Nat.card (N.subgroupOf H) - 1 = L.relIndex H := by
  sorry

end OMA.S_mo_392979
