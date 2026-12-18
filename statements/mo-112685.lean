import Mathlib.Data.Nat.Prime.Int

/-!
# Ordinary vs Non-ordinary Reduction for GL(2)-type Abelian Surfaces over Q (MO 112685)

Let `A_f` be a GL(2)-type abelian surface over `Q` attached to a weight-2 cuspidal
eigenform `f` with real quadratic Hecke eigenvalue field `K = Q(sqrt(D))` (`D > 0`).
At a good prime `p`, the Hecke eigenvalue `a_p` lies in the ring of integers `O_K`,
represented as `(x + y * sqrt(D)) / 2` with `x, y : ℤ` and `4 ∣ (x^2 - D * y^2)`,
with trace `c_1 = x` and norm `N(a_p) = (x^2 - D * y^2) / 4`.
The characteristic polynomial of Frobenius on `T_l(A_f)` is
`P_p(T) = (T^2 - a_p T + p)(T^2 - conj(a_p) T + p) = T^4 - c_1 T^3 + c_2 T^2 - p c_1 T + p^2`,
where `c_2 = 2p + N(a_p)`.

We formalize:
1. The exact Frobenius polynomial factorization over `Q(sqrt(D))`, its mod-`p` reduction,
   and the equivalence of the three `p`-rank strata (ordinary, almost ordinary, `p`-rank `0`)
   with `p`-divisibility of `N(a_p)` and `Tr(a_p)`.
2. The exact criterion for almost-ordinary (`p`-rank `1`) reduction at an odd prime `p`:
   it is realizable by an algebraic integer in `O_K` if and only if `p` splits in `K`.
3. Under the Ramanujan-Petersson / Weil bound `a_p^2 + conj(a_p)^2 ≤ 8p` (`x^2 + D y^2 ≤ 16p`)
   for `D > 0` and any inert prime `p > 16`, `A_f mod p` is non-ordinary if and only if
   `a_p = 0`, forcing `P_p(T) = (T^2 + p)^2`.
4. Under the same Weil bound for any prime `p > 16`, `p`-rank `0` reduction forces
   `Tr(a_p) = 0`, so `P_p(T) = T^4 + (2p + N(a_p)) T^2 + p^2`.
-/

namespace OMA.S_mo_112685

/-- An algebraic integer `(x + y * sqrt(D)) / 2` in `O_{Q(sqrt(D))}`, characterized
    by `x, y : ℤ` with `4 ∣ (x^2 - D * y^2)`. -/
structure QuadInt (D : ℤ) where
  x : ℤ
  y : ℤ
  norm_int : 4 ∣ (x * x - D * y * y)

/-- The trace `Tr_{K/Q}(α) = x` of `α = (x + y * sqrt(D)) / 2`. -/
def quadTr {D : ℤ} (α : QuadInt D) : ℤ := α.x

/-- The norm `N_{K/Q}(α) = (x^2 - D * y^2) / 4` of `α = (x + y * sqrt(D)) / 2`. -/
def quadNorm {D : ℤ} (α : QuadInt D) : ℤ := (α.x * α.x - D * α.y * α.y) / 4

/-- The degree-4 Frobenius characteristic polynomial
    `P_p(T) = T^4 - c_1 T^3 + c_2 T^2 - p c_1 T + p^2` of an abelian surface mod `p`. -/
def frobPoly (p : ℕ) (c₁ c₂ T : ℤ) : ℤ :=
  T ^ 4 - c₁ * T ^ 3 + c₂ * T ^ 2 - (p : ℤ) * c₁ * T + (p : ℤ) ^ 2

/-- Ordinary reduction (`p`-rank `2`): `p` does not divide the `T^2`-coefficient
    `c_2 = 2p + N(a_p)` of `P_p(T)`. -/
def IsOrdinary (p : ℕ) {D : ℤ} (α : QuadInt D) : Prop :=
  ¬ ((p : ℤ) ∣ (2 * (p : ℤ) + quadNorm α))

/-- Almost-ordinary (`p`-rank `1`) reduction: `p ∣ c_2` and `p ∤ c_1`. -/
def IsAlmostOrdinary (p : ℕ) {D : ℤ} (α : QuadInt D) : Prop :=
  ((p : ℤ) ∣ (2 * (p : ℤ) + quadNorm α)) ∧ ¬ ((p : ℤ) ∣ quadTr α)

/-- Supersingular (`p`-rank `0`) reduction: `p ∣ c_2` and `p ∣ c_1`. -/
def IsPRankZero (p : ℕ) {D : ℤ} (α : QuadInt D) : Prop :=
  ((p : ℤ) ∣ (2 * (p : ℤ) + quadNorm α)) ∧ ((p : ℤ) ∣ quadTr α)

/-- An odd prime `p` splits in `Q(sqrt(D))`: `D` is a nonzero square modulo `p`. -/
def IsSplitPrime (p : ℕ) (D : ℤ) : Prop :=
  ∃ r : ℤ, ((p : ℤ) ∣ (r * r - D)) ∧ ¬ ((p : ℤ) ∣ r)

/-- An odd prime `p` is inert in `Q(sqrt(D))`: `D` is a quadratic non-residue modulo `p`. -/
def IsInertPrime (p : ℕ) (D : ℤ) : Prop :=
  ∀ r : ℤ, ¬ ((p : ℤ) ∣ (r * r - D))

/-- The Ramanujan-Petersson / Weil bound `a_p^2 + conj(a_p)^2 ≤ 8p`,
    equivalently `x^2 + D * y^2 ≤ 16p` for `a_p = (x + y * sqrt(D)) / 2`. -/
def SatisfiesWeilBound (p : ℕ) {D : ℤ} (α : QuadInt D) : Prop :=
  α.x * α.x + D * α.y * α.y ≤ 16 * (p : ℤ)

theorem main :
    (∀ (p : ℕ) (D : ℤ) (α : QuadInt D) (T : ℤ),
      4 * frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T =
        (2 * T ^ 2 - α.x * T + 2 * (p : ℤ)) ^ 2 - D * (α.y * T) ^ 2 ∧
      ((p : ℤ) ∣ (frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T -
        T ^ 2 * (T ^ 2 - quadTr α * T + quadNorm α))) ∧
      (IsOrdinary p α ↔ ¬ ((p : ℤ) ∣ quadNorm α)) ∧
      (IsAlmostOrdinary p α ↔ ((p : ℤ) ∣ quadNorm α) ∧ ¬ ((p : ℤ) ∣ quadTr α)) ∧
      (IsPRankZero p α ↔ ((p : ℤ) ∣ quadNorm α) ∧ ((p : ℤ) ∣ quadTr α))) ∧
    (∀ (p : ℕ) (D : ℤ), Nat.Prime p → p ≠ 2 →
      ((∃ α : QuadInt D, IsAlmostOrdinary p α) ↔ IsSplitPrime p D)) ∧
    (∀ (p : ℕ) (D : ℤ) (α : QuadInt D),
      Nat.Prime p → 16 < p → 0 < D → IsInertPrime p D → SatisfiesWeilBound p α →
      (¬ IsOrdinary p α ↔ α.x = 0 ∧ α.y = 0) ∧
      (¬ IsOrdinary p α → ∀ T : ℤ,
        frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T = (T ^ 2 + (p : ℤ)) ^ 2)) ∧
    (∀ (p : ℕ) (D : ℤ) (α : QuadInt D),
      Nat.Prime p → 16 < p → 0 < D → SatisfiesWeilBound p α → IsPRankZero p α →
      quadTr α = 0 ∧
      ∀ T : ℤ, frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T =
        T ^ 4 + (2 * (p : ℤ) + quadNorm α) * T ^ 2 + (p : ℤ) ^ 2) := by
  sorry

end OMA.S_mo_112685
