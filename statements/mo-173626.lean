import Mathlib.Tactic.Ring

namespace OMA.S_mo_173626

/-- Discriminant of the short Weierstrass elliptic curve y^2 = x^3 + A x + B over Q. -/
def weierstrassDisc (A B : Int) : Int :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- Naive height H(A, B) = max(4 |A|^3, 27 B^2) used to order rational elliptic curves. -/
def naiveHeight (A B : Int) : Nat :=
  max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

/-- Minimality condition for a short Weierstrass model: no integer u >= 2 satisfies
    u^4 | A and u^6 | B. -/
def IsMinimalShort (A B : Int) : Prop :=
  ∀ u : Nat, 2 ≤ u → ¬(((u : Int) ^ 4 ∣ A) ∧ ((u : Int) ^ 6 ∣ B))

/-- Count of curves in a finite sample whose algebraic and analytic ranks both equal r. -/
def countEq (r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (ra, ran) :: rest => (if ra = r ∧ ran = r then 1 else 0) + countEq r rest

/-- Count of curves in a finite sample with algebraic rank at least k. -/
def countGe (k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (ra, _) :: rest => (if k ≤ ra then 1 else 0) + countGe k rest

/-- Count of curves in a finite sample whose algebraic rank has parity b (mod 2). -/
def countParity (b : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (ra, _) :: rest => (if ra % 2 = b then 1 else 0) + countParity b rest

/-- Lower bound on the sum of p-Selmer group sizes across a finite sample:
    sum_E p^{rk_alg(E)} <= sum_E |Sel_p(E)|. -/
def selmerMoment (p : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (ra, _) :: rest => p ^ ra + selmerMoment p rest

/-- Proportion of rational elliptic curves of a given rank (mo-173626):
    1. Short Weierstrass scaling, constructive reduction to minimal models without
       increasing naive height, and parameterization of the singular locus.
    2. Unconditional exponential Markov tail and low-rank lower bound from p-Selmer moments.
    3. Parity-balanced sharp Bhargava-Shankar upper bounds on rank r >= 2 and tail >= 2.
    4. Exact single-Selmer sharpness and simultaneous multi-Selmer non-vanishing obstruction:
       no finite collection of Poonen-Rains p-Selmer average bounds (even with exact 50/50
       parity balance and rk_alg = rk_an) can force the proportion at any explicit r >= 2 to be 0.
    5. Asymptotic exponential tail vanishing below any positive threshold 1/D. -/
theorem main :
    (∀ A B u : Int,
      weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
      naiveHeight (u ^ 4 * A) (u ^ 6 * B) = u.natAbs ^ 12 * naiveHeight A B) ∧
    (∀ A B : Int, weierstrassDisc A B ≠ 0 →
      ∃ u : Nat, ∃ A0 B0 : Int,
        1 ≤ u ∧
        A = (u : Int) ^ 4 * A0 ∧
        B = (u : Int) ^ 6 * B0 ∧
        weierstrassDisc A0 B0 ≠ 0 ∧
        IsMinimalShort A0 B0 ∧
        naiveHeight A0 B0 ≤ naiveHeight A B) ∧
    (∀ t : Int,
      weierstrassDisc (-3 * t ^ 2) (2 * t ^ 3) = 0 ∧
      naiveHeight (-3 * t ^ 2) (2 * t ^ 3) = 108 * t.natAbs ^ 6) ∧
    (∀ p : Nat, 2 ≤ p → ∀ S : List (Nat × Nat),
      (∀ k : Nat, p ^ k * countGe k S ≤ selmerMoment p S) ∧
      (p ^ 2 - 1) * countGe 2 S + S.length ≤ selmerMoment p S) ∧
    (∀ p r : Nat, 2 ≤ p → 2 ≤ r → ∀ S : List (Nat × Nat),
      2 * countParity 0 S = S.length →
      2 * countParity 1 S = S.length →
      selmerMoment p S ≤ (p + 1) * S.length →
      2 * (p ^ r - p ^ (r % 2)) * countEq r S ≤ (p + 1) * S.length ∧
      2 * (p ^ 2 - 1) * countGe 2 S ≤ (p + 1) * S.length) ∧
    (∀ p r : Nat, 2 ≤ p → 2 ≤ r →
      ∃ S : List (Nat × Nat),
        0 < S.length ∧
        2 * countParity 0 S = S.length ∧
        2 * countParity 1 S = S.length ∧
        selmerMoment p S ≤ (p + 1) * S.length ∧
        0 < countEq r S ∧
        2 * (p ^ r - p ^ (r % 2)) * countEq r S = (p + 1) * S.length) ∧
    (∀ r : Nat, 2 ≤ r → ∀ P : List Nat, (∀ p ∈ P, 2 ≤ p) →
      ∃ S : List (Nat × Nat),
        0 < S.length ∧
        2 * countParity 0 S = S.length ∧
        2 * countParity 1 S = S.length ∧
        0 < countEq r S ∧
        ∀ p ∈ P, selmerMoment p S ≤ (p + 1) * S.length) ∧
    (∀ p D : Nat, 2 ≤ p → 1 ≤ D →
      ∃ R : Nat, ∀ S : List (Nat × Nat),
        0 < S.length →
        selmerMoment p S ≤ (p + 1) * S.length →
        D * countGe R S < S.length) := by
  sorry

end OMA.S_mo_173626
