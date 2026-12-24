import Mathlib.Tactic.Ring

namespace OMA.S_mo_317060

/-- Determinant of a 2x2 integer matrix given by entries m00, m01, m10, m11. -/
def det2 (m00 m01 m10 m11 : Int) : Int :=
  m00 * m11 - m01 * m10

/-- Determinant of a 3x3 integer matrix given row by row. -/
def det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int :=
  m00 * (m11 * m22 - m12 * m21)
  - m01 * (m10 * m22 - m12 * m20)
  + m02 * (m10 * m21 - m11 * m20)

/-- Multiplication in the quadratic ring Q(t, n) = Z[w] / (w^2 - t*w + n)
    with Z-basis (1, w). -/
def quadMul (t n : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - n * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + t * x.2 * y.2)

/-- Trace of left-multiplication by x in the quadratic ring Q(t, n). -/
def quadTr (t n : Int) (x : Int × Int) : Int :=
  (quadMul t n x (1, 0)).1 + (quadMul t n x (0, 1)).2

/-- Discriminant det(Tr(e_i e_j)) of the quadratic ring Q(t, n). -/
def quadDisc (t n : Int) : Int :=
  let e0 : Int × Int := (1, 0)
  let e1 : Int × Int := (0, 1)
  det2
    (quadTr t n (quadMul t n e0 e0)) (quadTr t n (quadMul t n e0 e1))
    (quadTr t n (quadMul t n e1 e0)) (quadTr t n (quadMul t n e1 e1))

/-- Discriminant det(Tr(a^i a^j)) of the monogenic suborder Z[a] inside Q(t, n). -/
def quadElemDisc (t n : Int) (a : Int × Int) : Int :=
  let b0 : Int × Int := (1, 0)
  let b1 : Int × Int := a
  det2
    (quadTr t n (quadMul t n b0 b0)) (quadTr t n (quadMul t n b0 b1))
    (quadTr t n (quadMul t n b1 b0)) (quadTr t n (quadMul t n b1 b1))

/-- An element of a Delone-Faddeev cubic ring R(a, b, c, d) with normal Z-basis (1, w, theta). -/
structure CubicElem where
  c0 : Int
  c1 : Int
  c2 : Int

/-- Addition in R(a, b, c, d). -/
def cubicAdd (x y : CubicElem) : CubicElem :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

/-- Multiplication in the Delone-Faddeev cubic ring R(a, b, c, d) with relations
    w*theta = -a*d, w^2 = -a*c + b*w - a*theta, theta^2 = -b*d + d*w - c*theta. -/
def cubicMul (a b c d : Int) (x y : CubicElem) : CubicElem :=
  ⟨x.c0 * y.c0 - a * c * x.c1 * y.c1 - a * d * (x.c1 * y.c2 + x.c2 * y.c1) - b * d * x.c2 * y.c2,
   x.c0 * y.c1 + x.c1 * y.c0 + b * x.c1 * y.c1 + d * x.c2 * y.c2,
   x.c0 * y.c2 + x.c2 * y.c0 - a * x.c1 * y.c1 - c * x.c2 * y.c2⟩

/-- Trace of left-multiplication by x in the cubic ring R(a, b, c, d). -/
def cubicTr (a b c d : Int) (x : CubicElem) : Int :=
  (cubicMul a b c d x ⟨1, 0, 0⟩).c0
  + (cubicMul a b c d x ⟨0, 1, 0⟩).c1
  + (cubicMul a b c d x ⟨0, 0, 1⟩).c2

/-- Discriminant det(Tr(e_i e_j)) of the cubic ring R(a, b, c, d). -/
def cubicDisc (a b c d : Int) : Int :=
  let e0 : CubicElem := ⟨1, 0, 0⟩
  let e1 : CubicElem := ⟨0, 1, 0⟩
  let e2 : CubicElem := ⟨0, 0, 1⟩
  det3
    (cubicTr a b c d (cubicMul a b c d e0 e0))
    (cubicTr a b c d (cubicMul a b c d e0 e1))
    (cubicTr a b c d (cubicMul a b c d e0 e2))
    (cubicTr a b c d (cubicMul a b c d e1 e0))
    (cubicTr a b c d (cubicMul a b c d e1 e1))
    (cubicTr a b c d (cubicMul a b c d e1 e2))
    (cubicTr a b c d (cubicMul a b c d e2 e0))
    (cubicTr a b c d (cubicMul a b c d e2 e1))
    (cubicTr a b c d (cubicMul a b c d e2 e2))

/-- Discriminant det(Tr(alpha^i alpha^j)) of the monogenic suborder Z[alpha] inside R(a, b, c, d). -/
def cubicElemDisc (a b c d : Int) (al : CubicElem) : Int :=
  let b0 : CubicElem := ⟨1, 0, 0⟩
  let b1 : CubicElem := al
  let b2 : CubicElem := cubicMul a b c d al al
  det3
    (cubicTr a b c d (cubicMul a b c d b0 b0))
    (cubicTr a b c d (cubicMul a b c d b0 b1))
    (cubicTr a b c d (cubicMul a b c d b0 b2))
    (cubicTr a b c d (cubicMul a b c d b1 b0))
    (cubicTr a b c d (cubicMul a b c d b1 b1))
    (cubicTr a b c d (cubicMul a b c d b1 b2))
    (cubicTr a b c d (cubicMul a b c d b2 b0))
    (cubicTr a b c d (cubicMul a b c d b2 b1))
    (cubicTr a b c d (cubicMul a b c d b2 b2))

/-- The binary cubic index form I(x, y) = a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 of R(a, b, c, d). -/
def cubicIndex (a b c d x y : Int) : Int :=
  a * x * x * x + b * x * x * y + c * x * y * y + d * y * y * y

/-- Minimal index specification for a cubic ring R(a, b, c, d):
    iota is the minimum value of disc(Z[alpha]) / disc(R) = I(x, y)^2 over primitive elements
    (those with I(x, y) != 0). -/
def IsMinIndexCubic (a b c d : Int) (iota : Int) : Prop :=
  (∀ x y : Int, cubicIndex a b c d x y ≠ 0 → iota ≤ cubicIndex a b c d x y * cubicIndex a b c d x y) ∧
  (∃ x y : Int, cubicIndex a b c d x y ≠ 0 ∧ cubicIndex a b c d x y * cubicIndex a b c d x y = iota)

/-- Finite sum of an Int-valued function on Fin n. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Minimal index of number fields of small degree (MO 317060):
    1. Quadratic rings Q(t, n): exact trace discriminant t^2 - 4n, exact suborder discriminant
       disc(Z[u + y*w]) = y^2 * disc(Q(t, n)), universal monogenicity (minimal index iota = 1),
       and exact summatory identity sum iota(K) = N over any family of N quadratic rings.
    2. Delone-Faddeev cubic rings R(a, b, c, d): genuine commutative associative unital ring
       structure, exact trace discriminant b^2 c^2 - 4ac^3 - 4b^3 d - 27a^2 d^2 + 18abcd,
       and exact index-form identity disc(Z[u + x*w + y*theta]) = I(x, y)^2 * disc(R(a, b, c, d))
       (invariant under translation by u in Z).
    3. Dedekind-Engstrom common index divisor theorem for cubic fields:
       - 2 divides I(x, y) for all x, y iff 2 | a, 2 | d, and 2 | (b + c), in which case
         every primitive element has discriminant ratio >= 4 (non-monogenic, iota >= 4).
       - No odd divisor p (satisfying p | 2z -> p | z) can divide I(x, y) for all x, y
         without dividing all four coefficients a, b, c, d (so primitive/maximal cubic orders
         have no odd common index divisors).
    4. Concrete maximal cubic number fields and summatory lower bound:
       - R(1, 0, -1, 1) has squarefree discriminant -23 (hence maximal order O_K) and iota = 1.
       - Dedekind's cubic field R(2, 1, -1, 2) has squarefree discriminant -503 (hence maximal
         order O_K) and exact minimal index iota = 4.
       - For any finite family of N cubic rings with minimal indices iota_k, if every ring has
         iota_k >= 1 and a subset of M rings has common index divisor 2 (iota_k >= 4), then
         sum_k iota_k >= N + 3*M. -/
theorem main :
    (∀ t n : Int,
      quadDisc t n = t * t - 4 * n ∧
      (∀ u y : Int, quadElemDisc t n (u, y) = y * y * quadDisc t n) ∧
      (∀ y : Int, y ≠ 0 → 1 ≤ y * y) ∧
      quadElemDisc t n (0, 1) = quadDisc t n) ∧
    (∀ (N : Nat) (ι : Fin N → Int),
      (∀ k, ι k = 1) → sumFin ι = (N : Int)) ∧
    (∀ a b c d : Int,
      (∀ x y, cubicMul a b c d x y = cubicMul a b c d y x) ∧
      (∀ x y z, cubicMul a b c d (cubicMul a b c d x y) z =
        cubicMul a b c d x (cubicMul a b c d y z)) ∧
      (∀ x, cubicMul a b c d ⟨1, 0, 0⟩ x = x) ∧
      (∀ x y z, cubicMul a b c d x (cubicAdd y z) =
        cubicAdd (cubicMul a b c d x y) (cubicMul a b c d x z)) ∧
      cubicDisc a b c d =
        b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d
        - 27 * a * a * d * d + 18 * a * b * c * d ∧
      (∀ u x y : Int,
        cubicElemDisc a b c d ⟨u, x, y⟩ =
          cubicIndex a b c d x y * cubicIndex a b c d x y * cubicDisc a b c d)) ∧
    (∀ a b c d : Int,
      ((∀ x y : Int, 2 ∣ cubicIndex a b c d x y) ↔ (2 ∣ a ∧ 2 ∣ d ∧ 2 ∣ (b + c))) ∧
      (2 ∣ a → 2 ∣ d → 2 ∣ (b + c) →
        ∀ x y : Int, cubicIndex a b c d x y ≠ 0 →
          4 ≤ cubicIndex a b c d x y * cubicIndex a b c d x y) ∧
      (∀ p : Int, (∀ z : Int, p ∣ 2 * z → p ∣ z) →
        (∀ x y : Int, p ∣ cubicIndex a b c d x y) →
        p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d)) ∧
    ((cubicDisc 1 0 (-1) 1 = -23 ∧
      (∀ m : Int, m * m ∣ cubicDisc 1 0 (-1) 1 → m = 1 ∨ m = -1) ∧
      IsMinIndexCubic 1 0 (-1) 1 1) ∧
     (cubicDisc 2 1 (-1) 2 = -503 ∧
      (∀ m : Int, m * m ∣ cubicDisc 2 1 (-1) 2 → m = 1 ∨ m = -1) ∧
      IsMinIndexCubic 2 1 (-1) 2 4) ∧
     (∀ (N : Nat) (ι : Fin N → Int) (hasCid2 : Fin N → Bool),
      (∀ k, 1 ≤ ι k) →
      (∀ k, hasCid2 k = true → 4 ≤ ι k) →
      (N : Int) + 3 * sumFin (fun k => if hasCid2 k = true then 1 else 0) ≤ sumFin ι)) := by
  sorry

end OMA.S_mo_317060
